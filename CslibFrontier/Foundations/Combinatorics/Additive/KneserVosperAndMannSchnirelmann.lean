/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

/-!
# Kneser's Addition Theorem, Vosper's Theorem, Scherk's Theorem, and Schnirelmann Density

This module develops inverse additive combinatorics and sumset density bounds using purely
elementary group-theoretic and `ℕ`-combinatorial proofs (with zero `Real` or `Complex` imports):

1. **Sumset stabilizer and Kneser's addition theorem** (`sumsetStabilizer`,
   `mem_sumsetStabilizer_iff`, `mem_sumsetStabilizer_iff_mem_addActionStabilizer`,
   `sumsetStabilizer_add_eq`, `kneser_add_le`, `kneser_card_add_le`,
   `two_le_card_sumsetStabilizer_of_lt`, `kneser_sum_finset_le`): proves Kneser's binary and
   `k`-fold addition theorems over every (finite or infinite) abelian group via a self-contained
   two-coset stabilizer descent, without quotient-group machinery. (In Mathlib,
   `Mathlib.Combinatorics.Additive.CauchyDavenport` and
   `Mathlib.Combinatorics.Additive.ETransform` provide `ZMod.cauchy_davenport` and
   `Finset.addDysonETransform`—reused below in Vosper's and Scherk's proofs—without Kneser's
   addition theorem; `Mathlib.Algebra.Pointwise.Stabilizer` characterizes the pointwise subgroup
   `AddAction.stabilizer G S`, to which the computable `Finset` stabilizer `sumsetStabilizer S` is
   bridged for nonempty `S`; and `Mathlib.Combinatorics.Schnirelmann` defines Schnirelmann density
   over `Real`, where Mann's theorem remains a `TODO`.)
2. **Composite coset sharpness and non-abelian `S₃` / `S₄` failures**
   (`exists_kneser_coset_ap_eq_zmod`, `exists_nonabelian_twoSided_kneser_failure_perm3`,
   `exists_nonabelian_left_right_kneser_failure_perm4`): unit-exact attainment of Kneser's bound by
   coset progressions in `ZMod (q * d)`, alongside explicit counterexamples showing that two-sided,
   coset-expanded, left-stabilizer, and right-stabilizer analogues of Kneser's inequality fail in
   non-abelian symmetric groups `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`.
3. **Vosper's complete inverse Cauchy–Davenport theorem** (`IsFinsetAP`,
   `card_add_of_isFinsetAP_zmod`, `vosper_card_add_eq_pred_iff`, `vosper_zmod_iff`,
   `exists_vosper_pred_non_ap_zmod`): characterizes critical pairs in `ZMod p` at both
   `#(A + B) = p - 1` (via translated complements) and `#(A + B) ≤ p - 2` (common-step arithmetic
   progressions), together with the `p ≥ 7` `{0, 1, 3}` sharpness witness at `#(A + B) = p - 1`.
4. **Scherk's unique-sum theorem and Dyson–Mann Schnirelmann density**
   (`scherk_card_add_le_of_unique_add`, `dyson_mann_schnirelmann_unified`,
   `mann_schnirelmann_density`, `mann_schnirelmann_kFold_and_cover`,
   `exists_mann_schnirelmann_periodic_exact`): proves `#A + #B ≤ #(A + B) + 1` from a single unique
   sum in any abelian group, and proves the unified Dyson–Mann and binary/`k`-fold Mann
   Schnirelmann density theorems `σ(A + B) ≥ min(1, σ(A) + σ(B))` and finite additive-basis cover
   in exact division-free `ℕ`, paired with periodic sharpness on `Icc 1 (d * k)`.

## Main definitions

* `Cslib.Combinatorics.Additive.sumsetStabilizer`: computable `Finset` stabilizer
  `{g ∈ S - S | ∀ s ∈ S, g + s ∈ S}`.
* `Cslib.Combinatorics.Additive.IsFinsetAP`: predicate that `A : Finset G` is an arithmetic
  progression `{a₀ + i • d | i < #A}`.

## Main results

* `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff`,
  `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff_mem_addActionStabilizer`,
  `Cslib.Combinatorics.Additive.sumsetStabilizer_add_eq`: membership characterization, equivalence
  with `AddAction.stabilizer G S`, invariance `S + sumsetStabilizer S = S`, and Lagrange
  divisibility `#(sumsetStabilizer S) ∣ #S` for nonempty finite subsets `S`.
* `Cslib.Combinatorics.Additive.kneser_add_le`,
  `Cslib.Combinatorics.Additive.kneser_card_add_le`,
  `Cslib.Combinatorics.Additive.two_le_card_sumsetStabilizer_of_lt`: Kneser's binary addition
  theorem and nontrivial-stabilizer consequence over any `AddCommGroup`.
* `Cslib.Combinatorics.Additive.kneser_sum_finset_le`: `k`-fold Kneser addition theorem.
* `Cslib.Combinatorics.Additive.exists_kneser_coset_ap_eq_zmod`: unit-exact coset-progression
  attainment of Kneser's bound in `ZMod (q * d)`.
* `Cslib.Combinatorics.Additive.exists_nonabelian_twoSided_kneser_failure_perm3`,
  `Cslib.Combinatorics.Additive.exists_nonabelian_left_right_kneser_failure_perm4`: failures of
  two-sided, coset, left, and right Kneser inequalities in `S₃` and `S₄`.
* `Cslib.Combinatorics.Additive.card_add_of_isFinsetAP_zmod`,
  `Cslib.Combinatorics.Additive.vosper_card_add_eq_pred_iff`,
  `Cslib.Combinatorics.Additive.vosper_zmod_iff`,
  `Cslib.Combinatorics.Additive.exists_vosper_pred_non_ap_zmod`: Vosper's complete inverse
  Cauchy–Davenport characterizations and `p ≥ 7` sharpness at `#(A + B) = p - 1`.
* `Cslib.Combinatorics.Additive.scherk_card_add_le_of_unique_add`: Scherk's unique-sum bound.
* `Cslib.Combinatorics.Additive.dyson_mann_schnirelmann_unified`,
  `Cslib.Combinatorics.Additive.mann_schnirelmann_density`,
  `Cslib.Combinatorics.Additive.mann_schnirelmann_kFold_and_cover`,
  `Cslib.Combinatorics.Additive.exists_mann_schnirelmann_periodic_exact`: Dyson–Mann and Mann
  Schnirelmann density bounds, finite additive-basis cover, and periodic sharpness.

## References

* M. Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953),
  459–484, and *Ein Satz über abelsche Gruppen mit Anwendungen auf die Geometrie der Zahlen*,
  Math. Z. 61 (1955), 429–434.
* M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, in *Combinatorial and
  Additive Number Theory — CANT 2011 and 2012*, Springer Proc. Math. Stat. **101** (2014), 39–41
  (arXiv:1303.3539, DOI `10.1007/978-1-4939-1601-6_3`).
* A. G. Vosper, *The critical pairs of subsets of a group of prime order*, J. London Math. Soc.
  31 (1956), 200–205 (addendum pp. 280–282).
* P. Scherk, *Distinct elements in a set of sums*, Amer. Math. Monthly 62 (1955), 46–47.
* H. B. Mann, *A proof of the fundamental theorem on the density of sums of sets of positive
  integers*, Ann. of Math. (2) 43 (1942), 523–527.
* F. J. Dyson, *A theorem on the densities of sets of integers*, J. London Math. Soc. 20 (1945),
  8–14.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

/-! ### Part 1. Sumset Stabilizer & Kneser's (1953/1955) Addition Theorem in Every Abelian Group -/

/-- Computable `Finset` stabilizer `{g ∈ S - S | ∀ s ∈ S, g + s ∈ S}` of a finite subset `S`.
Whenever `S` is nonempty, its elements coincide with `AddAction.stabilizer G S`. -/
@[expose] def sumsetStabilizer {G : Type u} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) : Finset G :=
  (S - S).filter fun g => ∀ s ∈ S, g + s ∈ S

/-- Membership in `sumsetStabilizer S` for a nonempty finite subset `S` is equivalent to
stabilizing `S` under left addition. -/
theorem mem_sumsetStabilizer_iff {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) {g : G} :
    g ∈ sumsetStabilizer S ↔ ∀ s ∈ S, g + s ∈ S := by
  rw [sumsetStabilizer, mem_filter]
  refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
  obtain ⟨s₀, hs₀⟩ := hS
  exact mem_sub.mpr ⟨g + s₀, h s₀ hs₀, s₀, hs₀, add_sub_cancel_right g s₀⟩

/-- For a nonempty finite subset `S`, membership in the computable `Finset` stabilizer
`sumsetStabilizer S` coincides with membership in the pointwise subgroup
`AddAction.stabilizer G S`. -/
theorem mem_sumsetStabilizer_iff_mem_addActionStabilizer {G : Type u} [AddCommGroup G]
    [DecidableEq G] {S : Finset G} (hS : S.Nonempty) {g : G} :
    g ∈ sumsetStabilizer S ↔ g ∈ AddAction.stabilizer G S := by
  rw [mem_sumsetStabilizer_iff hS, AddAction.mem_stabilizer_finset']
  rfl

private def IsFinAddSubgrp {G : Type u} [AddCommGroup G] (K : Finset G) : Prop :=
  0 ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ ∀ x ∈ K, -x ∈ K

private theorem isFinAddSubgrp_sumsetStabilizer {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) : IsFinAddSubgrp (sumsetStabilizer S) := by
  refine ⟨(mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mpr
      (AddAction.stabilizer G S).zero_mem, ?_, ?_⟩
  · intro x hx y hy
    exact (mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mpr
      ((AddAction.stabilizer G S).add_mem
        ((mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mp hx)
        ((mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mp hy))
  · intro x hx
    exact (mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mpr
      ((AddAction.stabilizer G S).neg_mem
        ((mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mp hx))

private theorem isFinAddSubgrp_inter {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₁ K₂ : Finset G} (h₁ : IsFinAddSubgrp K₁) (h₂ : IsFinAddSubgrp K₂) :
    IsFinAddSubgrp (K₁ ∩ K₂) := by
  rcases h₁ with ⟨h0₁, ha₁, hn₁⟩
  rcases h₂ with ⟨h0₂, ha₂, hn₂⟩
  refine ⟨mem_inter.mpr ⟨h0₁, h0₂⟩, ?_, ?_⟩
  · intro x hx y hy
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
    exact mem_inter.mpr ⟨ha₁ x hx₁ y hy₁, ha₂ x hx₂ y hy₂⟩
  · intro x hx
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    exact mem_inter.mpr ⟨hn₁ x hx₁, hn₂ x hx₂⟩

private theorem IsFinAddSubgrp.sub_mem {G : Type u} [AddCommGroup G] {K : Finset G}
    (hK : IsFinAddSubgrp K) {x y : G} (hx : x ∈ K) (hy : y ∈ K) : x - y ∈ K := by
  rcases hK with ⟨_, ha, hn⟩
  rw [sub_eq_add_neg]
  exact ha x hx (-y) (hn y hy)

private theorem IsFinAddSubgrp.card_pos {G : Type u} [AddCommGroup G] {K : Finset G}
    (hK : IsFinAddSubgrp K) : 1 ≤ #K :=
  Finset.card_pos.mpr ⟨0, hK.left⟩

private theorem add_eq_left_iff_of_zero_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {D K : Finset G} (h0 : 0 ∈ K) : D + K = D ↔ ∀ d ∈ D, ∀ k ∈ K, d + k ∈ D := by
  refine ⟨fun h d hd k hk => h ▸ mem_add.mpr ⟨d, hd, k, hk, rfl⟩, fun h => ?_⟩
  refine Subset.antisymm ?_ (subset_add_left D h0)
  intro z hz
  obtain ⟨d, hd, k, hk, rfl⟩ := mem_add.mp hz
  exact h d hd k hk

private theorem add_self_of_isFinAddSubgrp {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) : K + K = K :=
  (add_eq_left_iff_of_zero_mem hK.left).mpr hK.right.left

private theorem mem_singleton_add_iff {G : Type u} [AddCommGroup G] [DecidableEq G]
    {x y : G} {K : Finset G} : y ∈ {x} + K ↔ y - x ∈ K := by
  simp only [mem_add, mem_singleton, exists_eq_left]
  exact ⟨fun ⟨k, hk, hxk⟩ => by rw [← hxk, add_sub_cancel_left]; exact hk,
    fun h => ⟨y - x, h, add_sub_cancel x y⟩⟩

private theorem singleton_add_eq_of_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) {x y : G} (hy : y ∈ {x} + K) :
    {y} + K = {x} + K := by
  have hyx : y - x ∈ K := mem_singleton_add_iff.mp hy
  ext z
  simp only [mem_singleton_add_iff]
  refine ⟨fun hzy => ?_, fun hzx => ?_⟩
  · have hsum : (z - y) + (y - x) ∈ K := hK.right.left _ hzy _ hyx
    simpa only [sub_add_sub_cancel] using hsum
  · have hdiff : (z - x) - (y - x) ∈ K := hK.sub_mem hzx hyx
    simpa only [sub_sub_sub_cancel_right] using hdiff

private theorem disjoint_singleton_add_of_notMem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) {x y : G} (hy : y ∉ {x} + K) :
    Disjoint ({x} + K) ({y} + K) := by
  rw [disjoint_left]
  intro z hzx hzy
  apply hy
  rw [← singleton_add_eq_of_mem hK hzx, singleton_add_eq_of_mem hK hzy]
  exact mem_singleton_add_iff.mpr (by simpa only [sub_self] using hK.left)

private theorem sdiff_add_eq_of_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {E C K : Finset G} (hK : IsFinAddSubgrp K) (hE : E + K = E) (hC : C + K = C) :
    (E \ C) + K = E \ C := by
  rw [add_eq_left_iff_of_zero_mem hK.left]
  intro d hd k hk
  rw [mem_sdiff] at hd ⊢
  refine ⟨(add_eq_left_iff_of_zero_mem hK.left).mp hE d hd.left k hk, fun hdk => hd.right ?_⟩
  have hback := (add_eq_left_iff_of_zero_mem hK.left).mp hC (d + k) hdk (-k) (hK.right.right k hk)
  simpa only [add_neg_cancel_right] using hback

private theorem card_dvd_of_add_eq_left {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) :
    ∀ n : ℕ, ∀ {D : Finset G}, #D = n → D + K = D → #K ∣ #D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hcard hD
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [card_empty, dvd_zero]
    · have hsub : {x} + K ⊆ D := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hy
        exact (add_eq_left_iff_of_zero_mem hK.left).mp hD x hx k hk
      have hcoset : ({x} + K) + K = {x} + K := by
        rw [add_assoc, add_self_of_isFinAddSubgrp hK]
      have hsdiff_inv : (D \ ({x} + K)) + K = D \ ({x} + K) :=
        sdiff_add_eq_of_add_eq hK hD hcoset
      have hcx : #({x} + K) = #K := card_singleton_add x K
      have hle : #K ≤ #D := hcx ▸ card_le_card hsub
      have hlt : #(D \ ({x} + K)) < n := by
        rw [card_sdiff_of_subset hsub, hcx, hcard]
        have hkpos := hK.card_pos
        omega
      have hdvd : #K ∣ #(D \ ({x} + K)) := ih _ hlt rfl hsdiff_inv
      rw [card_sdiff_of_subset hsub, hcx] at hdvd
      exact (Nat.dvd_sub_iff_left hle (dvd_refl #K)).mp hdvd

/-- Any nonempty finite set `S` is invariant under adding `sumsetStabilizer S`, whose cardinality
is positive and divides `#S`. -/
theorem sumsetStabilizer_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) :
    S + sumsetStabilizer S = S ∧ #(sumsetStabilizer S) ∣ #S ∧ 1 ≤ #(sumsetStabilizer S) := by
  have hK := isFinAddSubgrp_sumsetStabilizer hS
  have hinv : S + sumsetStabilizer S = S := by
    rw [add_eq_left_iff_of_zero_mem hK.left]
    intro s hs g hg
    rw [add_comm]
    exact (mem_sumsetStabilizer_iff hS).mp hg s hs
  exact ⟨hinv, card_dvd_of_add_eq_left hK #S rfl hinv, hK.card_pos⟩

private theorem two_mul_le_of_dvd_of_lt {a b : ℕ} (hdvd : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 2 ≤ m := by
    by_contra hm
    have hm1 : m ≤ 1 := by omega
    have hle : a * m ≤ a * 1 := Nat.mul_le_mul_left a hm1
    omega
  calc
    2 * a = a * 2 := Nat.mul_comm 2 a
    _ ≤ a * m := Nat.mul_le_mul_left a hm

private theorem card_coset_inter_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₂ K₃ : Finset G} (hK₂ : IsFinAddSubgrp K₂) (hK₃ : IsFinAddSubgrp K₃) (x y : G) :
    #(({x} + K₂) ∩ ({y} + K₃)) ≤ #(K₂ ∩ K₃) := by
  rcases (({x} + K₂) ∩ ({y} + K₃)).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · rw [hemp, card_empty]
    exact Nat.zero_le _
  · rcases mem_inter.mp hw with ⟨hw₂, hw₃⟩
    rw [← singleton_add_eq_of_mem hK₂ hw₂, ← singleton_add_eq_of_mem hK₃ hw₃]
    have hsub : (({w} + K₂) ∩ ({w} + K₃)) ⊆ {w} + (K₂ ∩ K₃) := by
      intro u hu
      rcases mem_inter.mp hu with ⟨hu₂, hu₃⟩
      exact mem_singleton_add_iff.mpr
        (mem_inter.mpr ⟨mem_singleton_add_iff.mp hu₂, mem_singleton_add_iff.mp hu₃⟩)
    exact (card_le_card hsub).trans_eq (card_singleton_add w (K₂ ∩ K₃))

private theorem exists_two_cosets_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K D : Finset G} (hK : IsFinAddSubgrp K) (hD : D + K = D) (hcard : 2 * #K ≤ #D) :
    ∃ x₁ x₂ : G, ({x₁} + K) ∪ ({x₂} + K) ⊆ D ∧ #(({x₁} + K) ∪ ({x₂} + K)) = 2 * #K := by
  have hkpos := hK.card_pos
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₁, hx₁⟩ := hDne
  have hsub₁ : {x₁} + K ⊆ D := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    exact (add_eq_left_iff_of_zero_mem hK.left).mp hD x₁ hx₁ k hk
  have hsdiff_pos : 0 < #(D \ ({x₁} + K)) := by
    rw [card_sdiff_of_subset hsub₁, card_singleton_add]
    omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hsdiff_pos
  rcases mem_sdiff.mp hx₂ with ⟨hx₂D, hx₂not⟩
  have hsub₂ : {x₂} + K ⊆ D := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    exact (add_eq_left_iff_of_zero_mem hK.left).mp hD x₂ hx₂D k hk
  have hdisj := disjoint_singleton_add_of_notMem hK hx₂not
  refine ⟨x₁, x₂, union_subset hsub₁ hsub₂, ?_⟩
  rw [card_union_of_disjoint hdisj, card_singleton_add, card_singleton_add, two_mul]

private theorem card_inter_add_le_card {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K K₂ K₃ C₂ C₃ : Finset G} {z : G}
    (hK : IsFinAddSubgrp K) (hK₂ : IsFinAddSubgrp K₂) (hK₃ : IsFinAddSubgrp K₃)
    (hK₂K : K₂ ⊆ K) (hK₃K : K₃ ⊆ K)
    (hC₂ : C₂ ⊆ {z} + K) (hC₃ : C₃ ⊆ {z} + K)
    (hinv₂ : C₂ + K₂ = C₂) (hinv₃ : C₃ + K₃ = C₃)
    (hlt₂ : #C₂ + #K₂ < #K) (hlt₃ : #C₃ + #K₃ < #K) :
    #(C₂ ∩ C₃) + #K₂ + #K₃ ≤ #K := by
  set Z := {z} + K
  have hZcard : #Z = #K := card_singleton_add z K
  have hZK₂ : Z + K₂ = Z := by
    rw [add_eq_left_iff_of_zero_mem hK₂.left]
    intro u hu k₂ hk₂
    have huz : u - z ∈ K := mem_singleton_add_iff.mp hu
    refine mem_singleton_add_iff.mpr ?_
    have hsum : (u - z) + k₂ ∈ K := hK.right.left _ huz _ (hK₂K hk₂)
    simpa only [add_sub_right_comm] using hsum
  have hZK₃ : Z + K₃ = Z := by
    rw [add_eq_left_iff_of_zero_mem hK₃.left]
    intro u hu k₃ hk₃
    have huz : u - z ∈ K := mem_singleton_add_iff.mp hu
    refine mem_singleton_add_iff.mpr ?_
    have hsum : (u - z) + k₃ ∈ K := hK.right.left _ huz _ (hK₃K hk₃)
    simpa only [add_sub_right_comm] using hsum
  set D₂ := Z \ C₂
  set D₃ := Z \ C₃
  have hpart : Z \ (C₂ ∩ C₃) = D₂ ∪ D₃ := by
    ext w
    simp only [D₂, D₃, mem_sdiff, mem_inter, mem_union]
    tauto
  have hsumZ : #(C₂ ∩ C₃) + #(D₂ ∪ D₃) = #K := by
    have hsub : C₂ ∩ C₃ ⊆ Z := inter_subset_left.trans hC₂
    have hs := card_sdiff_add_card_eq_card hsub
    rw [hpart, hZcard, add_comm] at hs
    exact hs
  suffices hgoal : #K₂ + #K₃ ≤ #(D₂ ∪ D₃) by omega
  have hD₂inv : D₂ + K₂ = D₂ := sdiff_add_eq_of_add_eq hK₂ hZK₂ hinv₂
  have hD₃inv : D₃ + K₃ = D₃ := sdiff_add_eq_of_add_eq hK₃ hZK₃ hinv₃
  have hD₂card : 2 * #K₂ ≤ #D₂ := by
    refine two_mul_le_of_dvd_of_lt (card_dvd_of_add_eq_left hK₂ #D₂ rfl hD₂inv) ?_
    rw [card_sdiff_of_subset hC₂, hZcard]
    omega
  have hD₃card : 2 * #K₃ ≤ #D₃ := by
    refine two_mul_le_of_dvd_of_lt (card_dvd_of_add_eq_left hK₃ #D₃ rfl hD₃inv) ?_
    rw [card_sdiff_of_subset hC₃, hZcard]
    omega
  set K₀ := K₂ ∩ K₃
  have hK₀ : IsFinAddSubgrp K₀ := isFinAddSubgrp_inter hK₂ hK₃
  have hK₀_le₂ : #K₀ ≤ #K₂ := card_le_card inter_subset_left
  have hK₀_le₃ : #K₀ ≤ #K₃ := card_le_card inter_subset_right
  rcases eq_or_lt_of_le hK₀_le₂ with h_eq₂ | h_lt₂
  · have hsub : #D₃ ≤ #(D₂ ∪ D₃) := card_le_card subset_union_right
    omega
  · rcases eq_or_lt_of_le hK₀_le₃ with h_eq₃ | h_lt₃
    · have hsub : #D₂ ≤ #(D₂ ∪ D₃) := card_le_card subset_union_left
      omega
    · have hK₂K₀ : K₂ + K₀ = K₂ :=
        (add_eq_left_iff_of_zero_mem hK₀.left).mpr fun x hx k hk =>
          hK₂.right.left x hx k (inter_subset_left hk)
      have hK₃K₀ : K₃ + K₀ = K₃ :=
        (add_eq_left_iff_of_zero_mem hK₀.left).mpr fun x hx k hk =>
          hK₃.right.left x hx k (inter_subset_right hk)
      have h2K₀₂ : 2 * #K₀ ≤ #K₂ :=
        two_mul_le_of_dvd_of_lt (card_dvd_of_add_eq_left hK₀ #K₂ rfl hK₂K₀) h_lt₂
      have h2K₀₃ : 2 * #K₀ ≤ #K₃ :=
        two_mul_le_of_dvd_of_lt (card_dvd_of_add_eq_left hK₀ #K₃ rfl hK₃K₀) h_lt₃
      obtain ⟨x₁, x₂, hU₂sub, hU₂card⟩ := exists_two_cosets_subset hK₂ hD₂inv hD₂card
      obtain ⟨y₁, y₂, hU₃sub, hU₃card⟩ := exists_two_cosets_subset hK₃ hD₃inv hD₃card
      set U₂ := ({x₁} + K₂) ∪ ({x₂} + K₂)
      set U₃ := ({y₁} + K₃) ∪ ({y₂} + K₃)
      have hinter_eq : U₂ ∩ U₃ =
          ((({x₁} + K₂) ∩ ({y₁} + K₃)) ∪ (({x₁} + K₂) ∩ ({y₂} + K₃))) ∪
          ((({x₂} + K₂) ∩ ({y₁} + K₃)) ∪ (({x₂} + K₂) ∩ ({y₂} + K₃))) := by
        ext w
        simp only [U₂, U₃, mem_inter, mem_union]
        tauto
      have hinter_le : #(U₂ ∩ U₃) ≤ 4 * #K₀ := by
        rw [hinter_eq]
        have h11 : #(({x₁} + K₂) ∩ ({y₁} + K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x₁ y₁
        have h12 : #(({x₁} + K₂) ∩ ({y₂} + K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x₁ y₂
        have h21 : #(({x₂} + K₂) ∩ ({y₁} + K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x₂ y₁
        have h22 : #(({x₂} + K₂) ∩ ({y₂} + K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x₂ y₂
        have hu1 := card_union_le (({x₁} + K₂) ∩ ({y₁} + K₃)) (({x₁} + K₂) ∩ ({y₂} + K₃))
        have hu2 := card_union_le (({x₂} + K₂) ∩ ({y₁} + K₃)) (({x₂} + K₂) ∩ ({y₂} + K₃))
        have hu := card_union_le
          ((({x₁} + K₂) ∩ ({y₁} + K₃)) ∪ (({x₁} + K₂) ∩ ({y₂} + K₃)))
          ((({x₂} + K₂) ∩ ({y₁} + K₃)) ∪ (({x₂} + K₂) ∩ ({y₂} + K₃)))
        omega
      have hu_eq := card_union_add_card_inter U₂ U₃
      have hU_sub : #(U₂ ∪ U₃) ≤ #(D₂ ∪ D₃) :=
        card_le_card (union_subset_union hU₂sub hU₃sub)
      omega

private theorem inter_singleton_add_eq_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K L : Finset G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K) (S : Finset G) (y : G) :
    (S + L) ∩ ({y} + K) = (S ∩ ({y} + K)) + L := by
  ext w
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rcases mem_inter.mp hw with ⟨hwSL, hwy⟩
    obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hwSL
    refine mem_add.mpr ⟨s, mem_inter.mpr ⟨hs, ?_⟩, l, hl, rfl⟩
    have hwz : (s + l) - y ∈ K := mem_singleton_add_iff.mp hwy
    have hsz : ((s + l) - y) - l ∈ K := hK.sub_mem hwz (hLK hl)
    have heq : (s + l - y) - l = s - y := by abel
    exact mem_singleton_add_iff.mpr (heq ▸ hsz)
  · obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hw
    rcases mem_inter.mp hs with ⟨hsS, hsy⟩
    refine mem_inter.mpr ⟨mem_add.mpr ⟨s, hsS, l, hl, rfl⟩, ?_⟩
    have hsz : s - y ∈ K := mem_singleton_add_iff.mp hsy
    have hwz : (s - y) + l ∈ K := hK.right.left _ hsz _ (hLK hl)
    have heq : (s - y) + l = (s + l) - y := by abel
    exact mem_singleton_add_iff.mpr (heq ▸ hwz)

private theorem card_add_subgrp_single_coset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X K L : Finset G} {a : G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K) (ha : a ∈ X) :
    #(X + L) + #K ≤ #((X ∩ ({a} + K)) + L) + #(X + K) := by
  have hZsub : {a} + K ⊆ (X + K) ∩ ({a} + K) := by
    intro u hu
    refine mem_inter.mpr ⟨?_, hu⟩
    obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    exact mem_add.mpr ⟨a, ha, k, hk, rfl⟩
  have hXKZ : #((X + K) ∩ ({a} + K)) = #K := by
    rw [Subset.antisymm inter_subset_right hZsub]
    exact card_singleton_add a K
  have hsdiff : #((X + L) \ ({a} + K)) ≤ #((X + K) \ ({a} + K)) :=
    card_le_card (sdiff_subset_sdiff (add_subset_add_left hLK) Subset.rfl)
  have hsplitL := card_inter_add_card_sdiff (X + L) ({a} + K)
  have hsplitK := card_inter_add_card_sdiff (X + K) ({a} + K)
  rw [inter_singleton_add_eq_add hK hLK X a] at hsplitL
  omega

private theorem card_add_subgrp_two_coset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X K L : Finset G} {a b : G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K)
    (ha : a ∈ X) (hb : b ∈ X) (hdisj : Disjoint ({a} + K) ({b} + K)) :
    #(X + L) + 2 * #K ≤
      #((X ∩ ({a} + K)) + L) + #((X ∩ ({b} + K)) + L) + #(X + K) := by
  set Z := ({a} + K) ∪ ({b} + K)
  have hZsub : Z ⊆ (X + K) ∩ Z := by
    intro u hu
    refine mem_inter.mpr ⟨?_, hu⟩
    rcases mem_union.mp hu with hua | hub
    · obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hua
      exact mem_add.mpr ⟨a, ha, k, hk, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hub
      exact mem_add.mpr ⟨b, hb, k, hk, rfl⟩
  have hXKZ : #((X + K) ∩ Z) = 2 * #K := by
    rw [Subset.antisymm inter_subset_right hZsub, card_union_of_disjoint hdisj,
      card_singleton_add, card_singleton_add, two_mul]
  have hXLZ_eq : (X + L) ∩ Z = ((X + L) ∩ ({a} + K)) ∪ ((X + L) ∩ ({b} + K)) :=
    inter_union_distrib_left _ _ _
  have hXLZ_le : #((X + L) ∩ Z) ≤ #((X ∩ ({a} + K)) + L) + #((X ∩ ({b} + K)) + L) := by
    rw [hXLZ_eq, inter_singleton_add_eq_add hK hLK X a, inter_singleton_add_eq_add hK hLK X b]
    exact card_union_le _ _
  have hsdiff : #((X + L) \ Z) ≤ #((X + K) \ Z) :=
    card_le_card (sdiff_subset_sdiff (add_subset_add_left hLK) Subset.rfl)
  have hsplitL := card_inter_add_card_sdiff (X + L) Z
  have hsplitK := card_inter_add_card_sdiff (X + K) Z
  omega

private theorem sumsetStabilizer_singleton_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (x : G) :
    sumsetStabilizer ({x} + S) = sumsetStabilizer S := by
  have hxS : ({x} + S).Nonempty := (singleton_nonempty x).add hS
  ext g
  rw [mem_sumsetStabilizer_iff hxS, mem_sumsetStabilizer_iff hS]
  refine ⟨fun h s hs => ?_, fun h u hu => ?_⟩
  · have hmem : g + (x + s) ∈ {x} + S :=
      h (x + s) (mem_add.mpr ⟨x, mem_singleton_self x, s, hs, rfl⟩)
    obtain ⟨t, ht, hxt⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hmem
    have hgs : g + s = t := add_left_cancel (a := x) (by rw [hxt]; abel)
    exact hgs ▸ ht
  · obtain ⟨s, hs, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    refine mem_add.mpr ⟨x, mem_singleton_self x, g + s, h s hs, by abel⟩

private theorem kneser_subcoset_props {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁)))
    {S K C U V : Finset G} {z : G}
    (hN : #S = N) (hK : IsFinAddSubgrp K) (hCS : C ⊆ S) (hCK : C + K = C) (hCpos : 1 ≤ #C)
    (hnotSub : ¬ ({z} + K ⊆ S)) (hdisjC : Disjoint ({z} + K) C)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hUV_coset : U + V ⊆ {z} + K) (hUV_S : U + V ⊆ S) :
    ∃ K' : Finset G,
      IsFinAddSubgrp K' ∧ (U + V) + K' = U + V ∧ K' ⊆ K ∧ #K' < #K ∧
      Disjoint C (U + V) ∧ #(U + K') + #(V + K') ≤ #(U + V) + #K' ∧
      (C ∪ (U + V)) + K' = C ∪ (U + V) := by
  let C' := U + V
  have hC'ne : C'.Nonempty := hUne.add hVne
  have hdisjCC' : Disjoint C C' := (hdisjC.mono_left hUV_coset).symm
  have hCC'le : #C + #C' ≤ N := by
    rw [← card_union_of_disjoint hdisjCC', ← hN]
    exact card_le_card (union_subset hCS hUV_S)
  have hC'ltN : #C' < N := by omega
  let K' := sumsetStabilizer C'
  have hK' : IsFinAddSubgrp K' := isFinAddSubgrp_sumsetStabilizer hC'ne
  have hC'inv : C' + K' = C' := (sumsetStabilizer_add_eq hC'ne).left
  have hK'K : K' ⊆ K := by
    have ⟨c, hc⟩ := hC'ne
    have hccoset : {c} + K = {z} + K := singleton_add_eq_of_mem hK (hUV_coset hc)
    intro g hg
    have hgc : g + c ∈ {c} + K :=
      hccoset.symm ▸ hUV_coset ((mem_sumsetStabilizer_iff hC'ne).mp hg c hc)
    have hg_sub : (g + c) - c ∈ K := mem_singleton_add_iff.mp hgc
    rwa [add_sub_cancel_right] at hg_sub
  have hC'ltK : #C' < #K := by
    rw [← card_singleton_add z K]
    refine card_lt_card ⟨hUV_coset, fun hsub => hnotSub (hsub.trans hUV_S)⟩
  have hK'ltK : #K' < #K := by
    have ⟨c, hc⟩ := hC'ne
    have hcK' : {c} + K' ⊆ C' := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
      exact (add_eq_left_iff_of_zero_mem hK'.left).mp hC'inv c hc g hg
    have hle : #K' ≤ #C' := card_singleton_add c K' ▸ card_le_card hcK'
    omega
  have hCK' : (C ∪ C') + K' = C ∪ C' := by
    rw [union_add, hC'inv,
      (add_eq_left_iff_of_zero_mem hK'.left).mpr fun c hc g hg =>
        (add_eq_left_iff_of_zero_mem hK.left).mp hCK c hc g (hK'K hg)]
  exact ⟨K', hK', hC'inv, hK'K, hK'ltK, hdisjCC', ihN hUne hVne hC'ltN, hCK'⟩

private theorem kneser_two_coset_branch {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁)))
    {A B' K C C₂ K₂ : Finset G} {a b : G}
    (hN : #(A + B') = N) (hK : IsFinAddSubgrp K)
    (hC₁C : (A ∩ B') + (A ∪ B') ⊆ C) (hCAB' : C ⊆ A + B') (hCK : C + K = C) (hCpos : 1 ≤ #C)
    (hbound : #A + #B' + #((A ∪ B') + K) ≤ #C + #K + #(A ∪ B'))
    (haA : a ∈ A) (hbB' : b ∈ B') (hba : b ∉ {a} + K)
    (hnotSub : ¬ ({a + b} + K ⊆ A + B')) (hdisjC : Disjoint ({a + b} + K) C)
    (hK₂ : IsFinAddSubgrp K₂) (hC₂inv : C₂ + K₂ = C₂) (hK₂K : K₂ ⊆ K) (hK₂ltK : #K₂ < #K)
    (hdisjCC₂ : Disjoint C C₂) (hC₂coset : C₂ ⊆ {a + b} + K) (hC₂AB' : C₂ ⊆ A + B')
    (hih₂ : #((A ∩ ({a} + K)) + K₂) + #((B' ∩ ({b} + K)) + K₂) ≤ #C₂ + #K₂)
    (hCK₂ : (C ∪ C₂) + K₂ = C ∪ C₂) :
    ∃ K' C' : Finset G, #K' < #K ∧ IsFinAddSubgrp K' ∧
      (A ∩ B') + (A ∪ B') ⊆ C' ∧ C' ⊆ A + B' ∧ C' + K' = C' ∧
      #A + #B' + #((A ∪ B') + K') ≤ #C' + #K' + #(A ∪ B') := by
  have hdisjab : Disjoint ({a} + K) ({b} + K) := disjoint_singleton_add_of_notMem hK hba
  have hXZa_K : ∀ {L : Finset G}, L ⊆ K → #(((A ∪ B') ∩ ({a} + K)) + L) ≤ #K := by
    intro L hLK
    rw [← inter_singleton_add_eq_add hK hLK (A ∪ B') a, ← card_singleton_add a K]
    exact card_le_card inter_subset_right
  have hXZb_K : ∀ {L : Finset G}, L ⊆ K → #(((A ∪ B') ∩ ({b} + K)) + L) ≤ #K := by
    intro L hLK
    rw [← inter_singleton_add_eq_add hK hLK (A ∪ B') b, ← card_singleton_add b K]
    exact card_le_card inter_subset_right
  have h1u_for : ∀ L : Finset G,
      #(((A ∪ B') ∩ ({a} + K)) + L) ≤ #((A ∩ ({a} + K)) + L) + #((B' ∩ ({a} + K)) + L) := by
    intro L
    rw [union_inter_distrib_right A B' ({a} + K), union_add]
    exact card_union_le _ _
  have h2u_for : ∀ L : Finset G,
      #(((A ∪ B') ∩ ({b} + K)) + L) ≤ #((A ∩ ({b} + K)) + L) + #((B' ∩ ({b} + K)) + L) := by
    intro L
    rw [union_inter_distrib_right A B' ({b} + K), union_add]
    exact card_union_le _ _
  by_cases hbranch₂ : #K ≤ #C₂ + #K₂ ∨
      #((B' ∩ ({a} + K)) + K₂) ≤ #((B' ∩ ({b} + K)) + K₂) ∨
      #((A ∩ ({b} + K)) + K₂) ≤ #((A ∩ ({a} + K)) + K₂)
  · have hsum_le :
        #(((A ∪ B') ∩ ({a} + K)) + K₂) + #(((A ∪ B') ∩ ({b} + K)) + K₂) ≤
          #K + #C₂ + #K₂ := by
      have h1k := hXZa_K hK₂K
      have h2k := hXZb_K hK₂K
      have h1u := h1u_for K₂
      have h2u := h2u_for K₂
      rcases hbranch₂ with hK_le | hB₃_le | hA₃_le <;> omega
    have htc := card_add_subgrp_two_coset_le (X := A ∪ B') hK hK₂K
      (mem_union_left B' haA) (mem_union_right A hbB') hdisjab
    have hcu := card_union_of_disjoint hdisjCC₂
    exact ⟨K₂, C ∪ C₂, hK₂ltK, hK₂, hC₁C.trans subset_union_left,
      union_subset hCAB' hC₂AB', hCK₂, by omega⟩
  · push Not at hbranch₂
    rcases hbranch₂ with ⟨hlt₂, hB₃gt, hA₃gt⟩
    have hB₃ne : (B' ∩ ({a} + K)).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp, empty_add, card_empty] at hB₃gt
      omega
    have hA₃ne : (A ∩ ({b} + K)).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp, empty_add, card_empty] at hA₃gt
      omega
    have hC₃coset : (A ∩ ({b} + K)) + (B' ∩ ({a} + K)) ⊆ {a + b} + K := by
      intro w hw
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw
      have hub : u - b ∈ K := mem_singleton_add_iff.mp (mem_inter.mp hu).right
      have hva : v - a ∈ K := mem_singleton_add_iff.mp (mem_inter.mp hv).right
      refine mem_singleton_add_iff.mpr ?_
      have hsum : (v - a) + (u - b) ∈ K := hK.right.left _ hva _ hub
      have heq : (u + v) - (a + b) = (v - a) + (u - b) := by abel
      exact heq ▸ hsum
    have hC₃AB' : (A ∩ ({b} + K)) + (B' ∩ ({a} + K)) ⊆ A + B' :=
      add_subset_add inter_subset_left inter_subset_left
    obtain ⟨K₃, hK₃, hC₃inv, hK₃K, hK₃ltK, hdisjCC₃, hih₃, hCK₃⟩ :=
      kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC hA₃ne hB₃ne hC₃coset hC₃AB'
    let C₃ := (A ∩ ({b} + K)) + (B' ∩ ({a} + K))
    by_cases hbranch₃ : #K ≤ #C₃ + #K₃
    · have h1k := hXZa_K hK₃K
      have h2k := hXZb_K hK₃K
      have htc := card_add_subgrp_two_coset_le (X := A ∪ B') hK hK₃K
        (mem_union_left B' haA) (mem_union_right A hbB') hdisjab
      have hcu : #(C ∪ C₃) = #C + #C₃ := card_union_of_disjoint hdisjCC₃
      exact ⟨K₃, C ∪ C₃, hK₃ltK, hK₃, hC₁C.trans subset_union_left,
        union_subset hCAB' hC₃AB', hCK₃, by omega⟩
    · have hlt₃ : #C₃ + #K₃ < #K := by omega
      have hK₀ : IsFinAddSubgrp (K₂ ∩ K₃) := isFinAddSubgrp_inter hK₂ hK₃
      have hK₀K₂ : K₂ ∩ K₃ ⊆ K₂ := inter_subset_left
      have hK₀K₃ : K₂ ∩ K₃ ⊆ K₃ := inter_subset_right
      have hK₀K : K₂ ∩ K₃ ⊆ K := hK₀K₂.trans hK₂K
      have hK₀ltK : #(K₂ ∩ K₃) < #K := (card_le_card hK₀K₂).trans_lt hK₂ltK
      have h1u : #(((A ∪ B') ∩ ({a} + K)) + (K₂ ∩ K₃)) ≤
          #((A ∩ ({a} + K)) + K₂) + #((B' ∩ ({a} + K)) + K₃) :=
        (h1u_for (K₂ ∩ K₃)).trans (Nat.add_le_add
          (card_le_card (add_subset_add_left hK₀K₂))
          (card_le_card (add_subset_add_left hK₀K₃)))
      have h2u : #(((A ∪ B') ∩ ({b} + K)) + (K₂ ∩ K₃)) ≤
          #((A ∩ ({b} + K)) + K₃) + #((B' ∩ ({b} + K)) + K₂) :=
        (h2u_for (K₂ ∩ K₃)).trans (Nat.add_le_add
          (card_le_card (add_subset_add_left hK₀K₃))
          (card_le_card (add_subset_add_left hK₀K₂)))
      have hcomp : #(C₂ ∩ C₃) + #K₂ + #K₃ ≤ #K :=
        card_inter_add_le_card hK hK₂ hK₃ hK₂K hK₃K
          hC₂coset hC₃coset hC₂inv hC₃inv hlt₂ hlt₃
      have hC₂C₃u : #(C₂ ∪ C₃) + #(C₂ ∩ C₃) = #C₂ + #C₃ := card_union_add_card_inter C₂ C₃
      have hdisjC₂₃ : Disjoint C (C₂ ∪ C₃) := disjoint_union_right.mpr ⟨hdisjCC₂, hdisjCC₃⟩
      have hcu : #(C ∪ (C₂ ∪ C₃)) = #C + #(C₂ ∪ C₃) := card_union_of_disjoint hdisjC₂₃
      have hCK₀ : (C ∪ (C₂ ∪ C₃)) + (K₂ ∩ K₃) = C ∪ (C₂ ∪ C₃) := by
        rw [union_add, union_add,
          (add_eq_left_iff_of_zero_mem hK₀.left).mpr fun c hc g hg =>
            (add_eq_left_iff_of_zero_mem hK.left).mp hCK c hc g (hK₀K hg),
          (add_eq_left_iff_of_zero_mem hK₀.left).mpr fun c hc g hg =>
            (add_eq_left_iff_of_zero_mem hK₂.left).mp hC₂inv c hc g (hK₀K₂ hg),
          (add_eq_left_iff_of_zero_mem hK₀.left).mpr fun c hc g hg =>
            (add_eq_left_iff_of_zero_mem hK₃.left).mp hC₃inv c hc g (hK₀K₃ hg)]
      have htc := card_add_subgrp_two_coset_le (X := A ∪ B') hK hK₀K
        (mem_union_left B' haA) (mem_union_right A hbB') hdisjab
      have hih₃' : #((A ∩ ({b} + K)) + K₃) + #((B' ∩ ({a} + K)) + K₃) ≤ #C₃ + #K₃ := hih₃
      exact ⟨K₂ ∩ K₃, C ∪ (C₂ ∪ C₃), hK₀ltK, hK₀, hC₁C.trans subset_union_left,
        union_subset hCAB' (union_subset hC₂AB' hC₃AB'), hCK₀, by omega⟩

private theorem kneser_descent_aux {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁)))
    {A B' : Finset G} (hAB'ne : (A + B').Nonempty) (hN : #(A + B') = N)
    (hC₁ne : ((A ∩ B') + (A ∪ B')).Nonempty) :
    ∀ k : ℕ, ∀ {K C : Finset G}, #K = k →
      IsFinAddSubgrp K → (A ∩ B') + (A ∪ B') ⊆ C → C ⊆ A + B' → C + K = C →
      #A + #B' + #((A ∪ B') + K) ≤ #C + #K + #(A ∪ B') →
      #A + #B' ≤ #(A + B') + #(sumsetStabilizer (A + B')) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihK =>
    intro K C hk hK hC₁C hCAB' hCK hbound
    by_cases hAB'K : (A + B') + K = A + B'
    · have hKsubH : K ⊆ sumsetStabilizer (A + B') := by
        intro g hg
        rw [mem_sumsetStabilizer_iff hAB'ne]
        intro s hs
        rw [add_comm g s]
        exact (add_eq_left_iff_of_zero_mem hK.left).mp hAB'K s hs g hg
      have hKle : #K ≤ #(sumsetStabilizer (A + B')) := card_le_card hKsubH
      have hCle : #C ≤ #(A + B') := card_le_card hCAB'
      have hXle : #(A ∪ B') ≤ #((A ∪ B') + K) :=
        card_le_card (subset_add_left (A ∪ B') hK.left)
      omega
    · have hnotall : ¬ ∀ s ∈ A + B', ∀ g ∈ K, s + g ∈ A + B' := fun h =>
        hAB'K ((add_eq_left_iff_of_zero_mem hK.left).mpr h)
      push Not at hnotall
      obtain ⟨s₀, hs₀, g₀, hg₀K, hnotAB'⟩ := hnotall
      obtain ⟨a, haA, b, hbB', rfl⟩ := mem_add.mp hs₀
      have hnotSub : ¬ ({a + b} + K ⊆ A + B') := fun hsub =>
        hnotAB' (hsub (mem_add.mpr ⟨a + b, mem_singleton_self _, g₀, hg₀K, rfl⟩))
      have hdisjC : Disjoint ({a + b} + K) C := by
        rw [disjoint_left]
        intro w hwab hwC
        apply hnotSub
        rw [← singleton_add_eq_of_mem hK hwab]
        intro u hu
        obtain ⟨g, hg, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
        exact hCAB' ((add_eq_left_iff_of_zero_mem hK.left).mp hCK w hwC g hg)
      have haZ : a ∈ {a} + K :=
        mem_add.mpr ⟨a, mem_singleton_self a, 0, hK.left, add_zero a⟩
      have hbZ : b ∈ {b} + K :=
        mem_add.mpr ⟨b, mem_singleton_self b, 0, hK.left, add_zero b⟩
      have hA₂ne : (A ∩ ({a} + K)).Nonempty := ⟨a, mem_inter.mpr ⟨haA, haZ⟩⟩
      have hB₂ne : (B' ∩ ({b} + K)).Nonempty := ⟨b, mem_inter.mpr ⟨hbB', hbZ⟩⟩
      have hC₂coset : (A ∩ ({a} + K)) + (B' ∩ ({b} + K)) ⊆ {a + b} + K := by
        intro w hw
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw
        have hua : u - a ∈ K := mem_singleton_add_iff.mp (mem_inter.mp hu).right
        have hvb : v - b ∈ K := mem_singleton_add_iff.mp (mem_inter.mp hv).right
        refine mem_singleton_add_iff.mpr ?_
        have hsum : (u - a) + (v - b) ∈ K := hK.right.left _ hua _ hvb
        have heq : (u + v) - (a + b) = (u - a) + (v - b) := by abel
        exact heq ▸ hsum
      have hC₂AB' : (A ∩ ({a} + K)) + (B' ∩ ({b} + K)) ⊆ A + B' :=
        add_subset_add inter_subset_left inter_subset_left
      have hCpos : 1 ≤ #C := Nat.le_trans (Finset.card_pos.mpr hC₁ne) (card_le_card hC₁C)
      obtain ⟨K₂, hK₂, hC₂inv, hK₂K, hK₂ltK, hdisjCC₂, hih₂, hCK₂⟩ :=
        kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC hA₂ne hB₂ne hC₂coset hC₂AB'
      by_cases hba : b ∈ {a} + K
      · have hcos_eq : {b} + K = {a} + K := singleton_add_eq_of_mem hK hba
        have hXZ : (A ∪ B') ∩ ({a} + K) = (A ∩ ({a} + K)) ∪ (B' ∩ ({b} + K)) := by
          rw [hcos_eq]
          exact union_inter_distrib_right A B' ({a} + K)
        have hXZ_le : #(((A ∪ B') ∩ ({a} + K)) + K₂) ≤
            #((A ∩ ({a} + K)) + (B' ∩ ({b} + K))) + #K₂ := by
          rw [hXZ, union_add]
          exact (card_union_le _ _).trans hih₂
        have hsc := card_add_subgrp_single_coset_le (X := A ∪ B') hK hK₂K
          (mem_union_left B' haA)
        have hcu := card_union_of_disjoint hdisjCC₂
        exact ihK #K₂ (hk ▸ hK₂ltK) rfl hK₂ (hC₁C.trans subset_union_left)
          (union_subset hCAB' hC₂AB') hCK₂ (by omega)
      · obtain ⟨K', C', hK'lt, hK'grp, hC₁C', hC'AB', hC'K', hbound'⟩ :=
          kneser_two_coset_branch ihN hN hK hC₁C hCAB' hCK hCpos hbound haA hbB' hba
            hnotSub hdisjC hK₂ hC₂inv hK₂K hK₂ltK hdisjCC₂ hC₂coset hC₂AB' hih₂ hCK₂
        exact ihK #K' (hk ▸ hK'lt) rfl hK'grp hC₁C' hC'AB' hC'K' hbound'

private theorem kneser_step_of_lt {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁))) :
    ∀ m : ℕ, ∀ {A B : Finset G}, A.Nonempty → B.Nonempty → #(A + B) = N → #A = m →
      #A + #B ≤ #(A + B) + #(sumsetStabilizer (A + B)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihA =>
    intro A B hA hB hN hm
    by_cases hconv : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B, b + (a₂ - a₁) ∈ B
    · have ⟨a₁, ha₁⟩ := hA
      have hABne : (A + B).Nonempty := hA.add hB
      have hAsub : A.image (fun a => a - a₁) ⊆ sumsetStabilizer (A + B) := by
        intro g hg
        obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp hg
        rw [mem_sumsetStabilizer_iff hABne]
        intro s hs
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
        have hmem : b + (a₂ - a₁) ∈ B := hconv a₁ ha₁ a₂ ha₂ b hb
        refine mem_add.mpr ⟨a, ha, b + (a₂ - a₁), hmem, by abel⟩
      have hBsub : B.image (fun b => a₁ + b) ⊆ A + B := by
        intro u hu
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
        exact mem_add.mpr ⟨a₁, ha₁, b, hb, rfl⟩
      have hAle : #A ≤ #(sumsetStabilizer (A + B)) := by
        rw [← card_image_of_injective A (sub_left_injective)]
        exact card_le_card hAsub
      have hBle : #B ≤ #(A + B) := by
        rw [← card_image_of_injective B (add_right_injective a₁)]
        exact card_le_card hBsub
      omega
    · push Not at hconv
      obtain ⟨a₁, ha₁, a₂, ha₂, b₀, hb₀, hb₀_not⟩ := hconv
      set B' := {a₁ - b₀} + B
      have hB'ne : B'.Nonempty := (singleton_nonempty (a₁ - b₀)).add hB
      have hB'card : #B' = #B := card_singleton_add (a₁ - b₀) B
      have hAB'_eq : A + B' = {a₁ - b₀} + (A + B) := by
        ext u
        refine ⟨fun hu => ?_, fun hu => ?_⟩
        · obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.mp hu
          obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.mp hb'
          rw [mem_singleton.mp hx]
          exact mem_add.mpr ⟨a₁ - b₀, mem_singleton_self _, a + b,
            mem_add.mpr ⟨a, ha, b, hb, rfl⟩, by abel⟩
        · obtain ⟨x, hx, ab, hab, rfl⟩ := mem_add.mp hu
          rw [mem_singleton.mp hx]
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hab
          exact mem_add.mpr ⟨a, ha, a₁ - b₀ + b,
            mem_add.mpr ⟨a₁ - b₀, mem_singleton_self _, b, hb, rfl⟩, by abel⟩
      have hAB'ne : (A + B').Nonempty := hA.add hB'ne
      have hAB'card : #(A + B') = #(A + B) := by
        rw [hAB'_eq, card_singleton_add]
      have hH_eq : sumsetStabilizer (A + B') = sumsetStabilizer (A + B) := by
        rw [hAB'_eq, sumsetStabilizer_singleton_add (hA.add hB)]
      set A₁ := A ∩ B'
      set X := A ∪ B'
      have ha₁B' : a₁ ∈ B' :=
        mem_add.mpr ⟨a₁ - b₀, mem_singleton_self _, b₀, hb₀, sub_add_cancel a₁ b₀⟩
      have ha₁A₁ : a₁ ∈ A₁ := mem_inter.mpr ⟨ha₁, ha₁B'⟩
      have ha₂notB' : a₂ ∉ B' := by
        intro ha₂B'
        obtain ⟨b, hb, heq⟩ := by
          simpa only [B', mem_add, mem_singleton, exists_eq_left] using ha₂B'
        apply hb₀_not
        have hb_eq : b = b₀ + (a₂ - a₁) := by
          calc
            b = (a₁ - b₀ + b) - (a₁ - b₀) := (add_sub_cancel_left (a₁ - b₀) b).symm
            _ = a₂ - (a₁ - b₀) := by rw [heq]
            _ = b₀ + (a₂ - a₁) := by abel
        exact hb_eq ▸ hb
      have hA₁ne : A₁.Nonempty := ⟨a₁, ha₁A₁⟩
      have hXne : X.Nonempty := hA.mono subset_union_left
      have hA₁lt : #A₁ < m := by
        rw [← hm]
        refine card_lt_card ⟨inter_subset_left, fun hsub => ha₂notB' ?_⟩
        exact (mem_inter.mp (hsub ha₂)).right
      have hcardAX : #A₁ + #X = #A + #B := by
        have hu : #X + #A₁ = #A + #B' := card_union_add_card_inter A B'
        rw [hB'card] at hu
        omega
      set C₁ := A₁ + X
      have hC₁sub : C₁ ⊆ A + B' := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
        rcases mem_inter.mp hu with ⟨huA, huB'⟩
        rcases mem_union.mp hv with hvA | hvB'
        · rw [add_comm u v]
          exact mem_add.mpr ⟨v, hvA, u, huB', rfl⟩
        · exact mem_add.mpr ⟨u, huA, v, hvB', rfl⟩
      have hC₁le : #C₁ ≤ N := hN ▸ hAB'card ▸ card_le_card hC₁sub
      rcases eq_or_lt_of_le hC₁le with hC₁eq | hC₁lt
      · have hC₁_eq_AB' : C₁ = A + B' :=
          eq_of_subset_of_card_le hC₁sub (by rw [hAB'card, hN, hC₁eq])
        have hstep : #A₁ + #X ≤ #C₁ + #(sumsetStabilizer C₁) :=
          ihA #A₁ hA₁lt hA₁ne hXne hC₁eq rfl
        rw [hC₁_eq_AB', hAB'card, hH_eq] at hstep
        omega
      · set H₁ := sumsetStabilizer C₁
        have hC₁ne : C₁.Nonempty := hA₁ne.add hXne
        have hH₁sub : IsFinAddSubgrp H₁ := isFinAddSubgrp_sumsetStabilizer hC₁ne
        have hC₁inv : C₁ + H₁ = C₁ := (sumsetStabilizer_add_eq hC₁ne).left
        have hih₁ : #(A₁ + H₁) + #(X + H₁) ≤ #C₁ + #H₁ := ihN hA₁ne hXne hC₁lt
        have hA₁H₁ : #A₁ ≤ #(A₁ + H₁) :=
          card_le_card (subset_add_left A₁ hH₁sub.left)
        have hbound₁ : #A + #B' + #((A ∪ B') + H₁) ≤ #C₁ + #H₁ + #(A ∪ B') := by
          change #A + #B' + #(X + H₁) ≤ #C₁ + #H₁ + #X
          omega
        have hdesc := kneser_descent_aux ihN hAB'ne (hAB'card.trans hN) hC₁ne
          #H₁ rfl hH₁sub Subset.rfl hC₁sub hC₁inv hbound₁
        rw [hB'card, hAB'card, hH_eq] at hdesc
        exact hdesc

private theorem kneser_add_le_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ N : ℕ, ∀ {A B : Finset G}, A.Nonempty → B.Nonempty → #(A + B) = N →
      #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) ≤
        #(A + B) + #(sumsetStabilizer (A + B)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro A B hA hB hN
    set H := sumsetStabilizer (A + B)
    have hABne : (A + B).Nonempty := hA.add hB
    have hK : IsFinAddSubgrp H := isFinAddSubgrp_sumsetStabilizer hABne
    have hABH : (A + B) + H = A + B := (sumsetStabilizer_add_eq hABne).left
    have hHne : H.Nonempty := ⟨0, hK.left⟩
    have hsum_eq : (A + H) + (B + H) = A + B := by
      calc
        (A + H) + (B + H) = (A + B) + (H + H) := by abel
        _ = (A + B) + H := by rw [add_self_of_isFinAddSubgrp hK]
        _ = A + B := hABH
    have hstep := kneser_step_of_lt
      (fun hA₁ hB₁ hlt => ihN _ hlt hA₁ hB₁ rfl)
      #(A + H) (hA.add hHne) (hB.add hHne) (hsum_eq.symm ▸ hN) rfl
    simpa only [hsum_eq] using hstep

/-- **Kneser's Addition Theorem (1953/1955)** over every abelian group `G`: for nonempty
`A, B : Finset G` with `H := sumsetStabilizer (A + B)`, `#(A + H) + #(B + H) ≤ #(A + B) + #H`. -/
theorem kneser_add_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) ≤
      #(A + B) + #(sumsetStabilizer (A + B)) :=
  kneser_add_le_aux #(A + B) hA hB rfl

/-- Unexpanded cardinality corollary of Kneser's addition theorem:
`#A + #B ≤ #(A + B) + #(sumsetStabilizer (A + B))`. -/
theorem kneser_card_add_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B ≤ #(A + B) + #(sumsetStabilizer (A + B)) := by
  have h0 : 0 ∈ sumsetStabilizer (A + B) :=
    (isFinAddSubgrp_sumsetStabilizer (hA.add hB)).left
  exact (Nat.add_le_add (card_le_card (subset_add_left A h0))
    (card_le_card (subset_add_left B h0))).trans (kneser_add_le hA hB)

/-- Whenever `#(A + B) + 1 < #A + #B` for nonempty `A, B`, the sumset `A + B` has a nontrivial
periodic stabilizer of cardinality at least `2`. -/
theorem two_le_card_sumsetStabilizer_of_lt {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (hlt : #(A + B) + 1 < #A + #B) :
    2 ≤ #(sumsetStabilizer (A + B)) := by
  have hk := kneser_card_add_le hA hB
  omega

private theorem sum_fin_nonempty {G : Type u} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} {A : Fin k → Finset G}, (∀ i : Fin k, (A i).Nonempty) →
      (∑ i : Fin k, A i).Nonempty
  | 0, _, _ => by simp only [univ_eq_empty, sum_empty]; exact singleton_nonempty 0
  | k + 1, A, hA => by
    rw [Fin.sum_univ_castSucc]
    exact (sum_fin_nonempty fun j => hA j.castSucc).add (hA (Fin.last k))

private theorem sum_fin_add_const_of_add_self {G : Type u} [AddCommGroup G] [DecidableEq G]
    {H : Finset G} (hH : H + H = H) :
    ∀ {m : ℕ} (A : Fin (m + 1) → Finset G),
      (∑ i : Fin (m + 1), (A i + H)) = (∑ i : Fin (m + 1), A i) + H
  | 0, A => by
    rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_castSucc (n := 0),
      Fin.sum_univ_zero, Fin.sum_univ_zero, zero_add, zero_add]
  | m + 1, A => by
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1),
      sum_fin_add_const_of_add_self hH (fun i => A i.castSucc)]
    calc
      ((∑ i : Fin (m + 1), A i.castSucc) + H) + (A (Fin.last (m + 1)) + H)
        = ((∑ i : Fin (m + 1), A i.castSucc) + A (Fin.last (m + 1))) + (H + H) := by abel
      _ = ((∑ i : Fin (m + 1), A i.castSucc) + A (Fin.last (m + 1))) + H := by rw [hH]

private theorem kneser_sum_finset_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ {A : Fin (m + 1) → Finset G}, (∀ i : Fin (m + 1), (A i).Nonempty) →
      (∑ i : Fin (m + 1), #(A i + sumsetStabilizer (∑ j : Fin (m + 1), A j))) ≤
        #(∑ j : Fin (m + 1), A j) + m * #(sumsetStabilizer (∑ j : Fin (m + 1), A j))
  | 0, A, hA => by
    rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add, zero_mul, add_zero]
    have hsum1 : (∑ j : Fin (0 + 1), A j) = A (Fin.last 0) := by
      rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add]
    rw [hsum1, (sumsetStabilizer_add_eq (hA (Fin.last 0))).left]
  | m + 1, A, hA => by
    set S := ∑ j : Fin (m + 2), A j
    set H := sumsetStabilizer S
    have hSne : S.Nonempty := sum_fin_nonempty hA
    have hHgrp : IsFinAddSubgrp H := isFinAddSubgrp_sumsetStabilizer hSne
    have hHH : H + H = H := add_self_of_isFinAddSubgrp hHgrp
    have hHne : H.Nonempty := ⟨0, hHgrp.left⟩
    set B : Fin (m + 2) → Finset G := fun i => A i + H
    have hBne : ∀ i : Fin (m + 2), (B i).Nonempty := fun i => (hA i).add hHne
    have hBH : ∀ i : Fin (m + 2), B i + H = B i := fun i => by
      dsimp only [B]
      rw [add_assoc, hHH]
    set T' := ∑ j : Fin (m + 1), B j.castSucc
    have hT'ne : T'.Nonempty := sum_fin_nonempty fun j => hBne j.castSucc
    have hT'_eq : T' = (∑ j : Fin (m + 1), A j.castSucc) + H :=
      sum_fin_add_const_of_add_self hHH (fun j => A j.castSucc)
    have hT'H : T' + H = T' := by rw [hT'_eq, add_assoc, hHH]
    have hT'B_eq : T' + B (Fin.last (m + 1)) = S := by
      have hSsplit : S = (∑ j : Fin (m + 1), A j.castSucc) + A (Fin.last (m + 1)) :=
        Fin.sum_univ_castSucc A
      calc
        T' + B (Fin.last (m + 1))
          = ((∑ j : Fin (m + 1), A j.castSucc) + H) + (A (Fin.last (m + 1)) + H) := by
            rw [hT'_eq]
        _ = ((∑ j : Fin (m + 1), A j.castSucc) + A (Fin.last (m + 1))) + (H + H) := by abel
        _ = S + H := by rw [← hSsplit, hHH]
        _ = S := (sumsetStabilizer_add_eq hSne).left
    have hstab_T' : sumsetStabilizer T' = H := by
      ext g
      rw [mem_sumsetStabilizer_iff hT'ne, mem_sumsetStabilizer_iff hSne]
      refine ⟨fun hg s hs => ?_, fun hg t ht => ?_⟩
      · have hs' : s ∈ T' + B (Fin.last (m + 1)) := hT'B_eq.symm ▸ hs
        obtain ⟨t, ht, b, hb, rfl⟩ := mem_add.mp hs'
        exact hT'B_eq ▸ mem_add.mpr ⟨g + t, hg t ht, b, hb, add_assoc g t b⟩
      · rw [add_comm g t]
        exact (add_eq_left_iff_of_zero_mem hHgrp.left).mp hT'H t ht g
          ((mem_sumsetStabilizer_iff hSne).mpr hg)
    have hih := kneser_sum_finset_aux m (A := fun j : Fin (m + 1) => B j.castSucc)
      (fun j => hBne j.castSucc)
    change (∑ i : Fin (m + 1), #(B i.castSucc + sumsetStabilizer T')) ≤
      #T' + m * #(sumsetStabilizer T') at hih
    rw [hstab_T'] at hih
    have hih' : (∑ i : Fin (m + 1), #(B i.castSucc)) ≤ #T' + m * #H := by
      simpa only [hBH] using hih
    have hbin := kneser_card_add_le hT'ne (hBne (Fin.last (m + 1)))
    rw [hT'B_eq] at hbin
    change #T' + #(B (Fin.last (m + 1))) ≤ #S + #H at hbin
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (m + 1), #(B i.castSucc)) + #(B (Fin.last (m + 1))) ≤ #S + (m + 1) * #H
    have hmul : (m + 1) * #H = m * #H + #H := Nat.succ_mul m #H
    omega

/-- **`k`-fold Kneser Addition Theorem:** for `k ≥ 1` nonempty finsets `A i` with sumset
`S := ∑ i : Fin k, A i` and stabilizer `H := sumsetStabilizer S`,
`∑ i, #(A i + H) ≤ #S + (k - 1) * #H` and `∑ i, #(A i) ≤ #S + (k - 1) * #H`. -/
theorem kneser_sum_finset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) {A : Fin k → Finset G} (hA : ∀ i : Fin k, (A i).Nonempty) :
    let S := ∑ i : Fin k, A i
    let H := sumsetStabilizer S
    (∑ i : Fin k, #(A i + H)) ≤ #S + (k - 1) * #H ∧
      (∑ i : Fin k, #(A i)) ≤ #S + (k - 1) * #H := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  dsimp only
  have hmain := kneser_sum_finset_aux m hA
  have h0 : 0 ∈ sumsetStabilizer (∑ i : Fin (m + 1), A i) :=
    (isFinAddSubgrp_sumsetStabilizer (sum_fin_nonempty hA)).left
  have hle : (∑ i : Fin (m + 1), #(A i)) ≤
      ∑ i : Fin (m + 1), #(A i + sumsetStabilizer (∑ j : Fin (m + 1), A j)) :=
    Finset.sum_le_sum fun i _ => card_le_card (subset_add_left (A i) h0)
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub]
  exact ⟨hmain, hle.trans hmain⟩

/-! ### Part 2. Unit-Exact Composite Coset-AP Sharpness & Non-Abelian `S₃` / `S₄` Failures -/

private def cosetAP (q d k : ℕ) : Finset (ZMod (q * d)) :=
  (Finset.range k ×ˢ Finset.range d).image fun p => ((p.fst + p.snd * q : ℕ) : ZMod (q * d))

private theorem val_add_mod_left_zmod {q d : ℕ} [NeZero (q * d)] (x y : ZMod (q * d)) :
    (x + y).val % q = (x.val % q + y.val % q) % q := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right q d), Nat.add_mod]

private theorem card_cosetAP {q d k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q) :
    #(cosetAP q d k) = k * d := by
  have hqpos : 0 < q := by omega
  rw [cosetAP, card_image_of_injOn, card_product, card_range, card_range]
  intro p₁ hp₁ p₂ hp₂ heq
  rcases mem_product.mp hp₁ with ⟨hi₁, ht₁⟩
  rcases mem_product.mp hp₂ with ⟨hi₂, ht₂⟩
  rw [mem_range] at hi₁ ht₁ hi₂ ht₂
  have hlt₁ : p₁.fst + p₁.snd * q < q * d := by
    calc
      p₁.fst + p₁.snd * q < q + p₁.snd * q := Nat.add_lt_add_right (lt_of_lt_of_le hi₁ hk) _
      _ = (p₁.snd + 1) * q := by ring
      _ ≤ d * q := Nat.mul_le_mul_right q ht₁
      _ = q * d := Nat.mul_comm d q
  have hlt₂ : p₂.fst + p₂.snd * q < q * d := by
    calc
      p₂.fst + p₂.snd * q < q + p₂.snd * q := Nat.add_lt_add_right (lt_of_lt_of_le hi₂ hk) _
      _ = (p₂.snd + 1) * q := by ring
      _ ≤ d * q := Nat.mul_le_mul_right q ht₂
      _ = q * d := Nat.mul_comm d q
  have hnat : p₁.fst + p₁.snd * q = p₂.fst + p₂.snd * q := by
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
  have hfst : p₁.fst = p₂.fst := by
    have hm := congrArg (· % q) hnat
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi₁ hk),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi₂ hk)] at hm
  have hsnd : p₁.snd = p₂.snd := by
    have hdiv := congrArg (· / q) hnat
    rwa [Nat.add_mul_div_right _ _ hqpos, Nat.add_mul_div_right _ _ hqpos,
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hi₁ hk)),
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hi₂ hk)),
      zero_add, zero_add] at hdiv
  exact Prod.ext hfst hsnd

private theorem mem_cosetAP_iff {q d k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q)
    [NeZero (q * d)] (x : ZMod (q * d)) :
    x ∈ cosetAP q d k ↔ x.val % q < k := by
  have hqpos : 0 < q := by omega
  rw [cosetAP, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rcases mem_product.mp hp with ⟨hi, ht⟩
    rw [mem_range] at hi ht
    have hlt : p.fst + p.snd * q < q * d := by
      calc
        p.fst + p.snd * q < q + p.snd * q := Nat.add_lt_add_right (lt_of_lt_of_le hi hk) _
        _ = (p.snd + 1) * q := by ring
        _ ≤ d * q := Nat.mul_le_mul_right q ht
        _ = q * d := Nat.mul_comm d q
    rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi hk)]
    exact hi
  · intro hxmod
    refine ⟨(x.val % q, x.val / q), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_range.mpr hxmod, mem_range.mpr ?_⟩
      exact (Nat.div_lt_iff_lt_mul hqpos).mpr (Nat.mul_comm q d ▸ ZMod.val_lt x)
    · dsimp only
      have hdiv : x.val % q + (x.val / q) * q = x.val := by
        rw [Nat.mul_comm (x.val / q) q, Nat.mod_add_div]
      rw [hdiv, ZMod.natCast_zmod_val]

private theorem natCast_mem_cosetAP {q d m j : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm : m ≤ q) (hj : j < m) [NeZero (q * d)] :
    ((j : ZMod (q * d)).val % q = j) ∧ ((j : ZMod (q * d)) ∈ cosetAP q d m) := by
  have hj_qd : j < q * d := lt_of_lt_of_le (lt_of_lt_of_le hj hm)
    (Nat.le_mul_of_pos_right q (by omega))
  have hval : (j : ZMod (q * d)).val % q = j := by
    rw [ZMod.val_natCast_of_lt hj_qd, Nat.mod_eq_of_lt (lt_of_lt_of_le hj hm)]
  exact ⟨hval, (mem_cosetAP_iff hq hm (j : ZMod (q * d))).mpr (by omega)⟩

private theorem cosetAP_add {q d r s : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ q + 1) :
    cosetAP q d r + cosetAP q d s = cosetAP q d (r + s - 1) := by
  have : NeZero (q * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  have hrq : r ≤ q := by omega
  have hsq : s ≤ q := by omega
  have hrsq : r + s - 1 ≤ q := by omega
  ext x
  rw [mem_add, mem_cosetAP_iff hq hrsq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hamod := (mem_cosetAP_iff hq hrq a).mp ha
    have hbmod := (mem_cosetAP_iff hq hsq b).mp hb
    rw [val_add_mod_left_zmod, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hxmod
    set u := x.val % q
    set i := min u (r - 1)
    have hi_r : i < r := by omega
    set a : ZMod (q * d) := (i : ZMod (q * d))
    have ⟨haval, ha⟩ : a.val % q = i ∧ a ∈ cosetAP q d r :=
      natCast_mem_cosetAP hq hd hrq hi_r
    refine ⟨a, ha, x - a, ?_, add_sub_cancel a x⟩
    rw [mem_cosetAP_iff hq hsq]
    have hsum : (a + (x - a)).val % q = u := by
      rw [add_sub_cancel]
    rw [val_add_mod_left_zmod, haval] at hsum
    have hb_lt_q : (x - a).val % q < q := Nat.mod_lt _ (by omega)
    have hi_le_u : i ≤ u := Nat.min_le_left u (r - 1)
    have hbmod_eq : (x - a).val % q = u - i := by
      by_cases hwrap : i + (x - a).val % q < q
      · rw [Nat.mod_eq_of_lt hwrap] at hsum
        omega
      · have hwrap' : (i + (x - a).val % q) % q = i + (x - a).val % q - q := by
          have hlt2q : i + (x - a).val % q < 2 * q := by omega
          have hsub_lt : i + (x - a).val % q - q < q := by omega
          have heq : i + (x - a).val % q = (i + (x - a).val % q - q) + 1 * q := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
        rw [hwrap'] at hsum
        omega
    omega

private theorem sumsetStabilizer_cosetAP {q d m : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm₁ : 1 ≤ m) (hmq : m < q) :
    sumsetStabilizer (cosetAP q d m) = cosetAP q d 1 := by
  have : NeZero (q * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  have hml : m ≤ q := by omega
  have h1q : 1 ≤ q := by omega
  have hne : (cosetAP q d m).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_cosetAP hq hml]
    exact Nat.mul_pos (by omega) (by omega)
  ext g
  rw [mem_sumsetStabilizer_iff hne, mem_cosetAP_iff hq h1q]
  refine ⟨?_, ?_⟩
  · intro hg
    by_contra hgnz
    set c := g.val % q
    have hc_pos : 1 ≤ c := by omega
    have hc_lt : c < q := Nat.mod_lt _ (by omega)
    set j := min (m - 1) (q - 1 - c)
    have hj_lt_m : j < m := by omega
    set x : ZMod (q * d) := (j : ZMod (q * d))
    have ⟨hxval, hxmem⟩ : x.val % q = j ∧ x ∈ cosetAP q d m :=
      natCast_mem_cosetAP hq hd hml hj_lt_m
    have hgx := (mem_cosetAP_iff hq hml (g + x)).mp (hg x hxmem)
    rw [val_add_mod_left_zmod, hxval] at hgx
    have hcj_lt_q : c + j < q := by omega
    rw [Nat.mod_eq_of_lt hcj_lt_q] at hgx
    omega
  · intro hg0 x hx
    rw [mem_cosetAP_iff hq hml] at hx ⊢
    have hg0' : g.val % q = 0 := by omega
    rw [val_add_mod_left_zmod, hg0', zero_add, Nat.mod_mod]
    exact hx

/-- Unit-exact attainment of Kneser's inequality (and strict `d - 1` failure of Cauchy–Davenport)
by unions of cosets of the order-`d` subgroup of `ZMod (q * d)` for all `q, d ≥ 2` and
`r + s ≤ q`. -/
theorem exists_kneser_coset_ap_eq_zmod {q d r s : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ q) :
    ∃ A B : Finset (ZMod (q * d)),
      #A = r * d ∧ #B = s * d ∧ #(A + B) = (r + s - 1) * d ∧
      #(sumsetStabilizer (A + B)) = d ∧
      #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) =
        #(A + B) + #(sumsetStabilizer (A + B)) ∧
      #(A + B) + 1 < #A + #B := by
  refine ⟨cosetAP q d r, cosetAP q d s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact card_cosetAP hq (by omega)
  · exact card_cosetAP hq (by omega)
  · rw [cosetAP_add hq hd hr hs (by omega)]
    exact card_cosetAP hq (by omega)
  · rw [cosetAP_add hq hd hr hs (by omega),
      sumsetStabilizer_cosetAP hq hd (by omega) (by omega),
      card_cosetAP hq (by omega), one_mul]
  · rw [cosetAP_add hq hd hr hs (by omega),
      sumsetStabilizer_cosetAP hq hd (by omega) (by omega),
      cosetAP_add hq hd hr (le_refl 1) (by omega),
      cosetAP_add hq hd hs (le_refl 1) (by omega),
      Nat.add_sub_cancel, Nat.add_sub_cancel,
      card_cosetAP hq (by omega), card_cosetAP hq (by omega),
      card_cosetAP hq (by omega), card_cosetAP hq (by omega), one_mul]
    have hsplit : (r + s - 1) * d + d = r * d + s * d := by
      have h1 : r + s - 1 + 1 = r + s := by omega
      calc
        (r + s - 1) * d + d = (r + s - 1 + 1) * d := by ring
        _ = (r + s) * d := by rw [h1]
        _ = r * d + s * d := Nat.add_mul r s d
    exact hsplit.symm
  · rw [cosetAP_add hq hd hr hs (by omega),
      card_cosetAP hq (by omega), card_cosetAP hq (by omega),
      card_cosetAP hq (by omega)]
    have hsplit : (r + s - 1) * d + d = r * d + s * d := by
      have h1 : r + s - 1 + 1 = r + s := by omega
      calc
        (r + s - 1) * d + d = (r + s - 1 + 1) * d := by ring
        _ = (r + s) * d := by rw [h1]
        _ = r * d + s * d := Nat.add_mul r s d
    omega

/-- Non-abelian failure in `S₃ = Equiv.Perm (Fin 3)` (order `6`): both two-sided stabilizer Kneser
(`4 + 1 < 2 + 4`) and coset-expanded Kneser (`4 + 2 < 2 + 6`) fail. -/
theorem exists_nonabelian_twoSided_kneser_failure_perm3 :
    ∃ A B : Finset (Equiv.Perm (Fin 3)),
      A.Nonempty ∧ B.Nonempty ∧
      let HL := univ.filter fun g : Equiv.Perm (Fin 3) => ∀ s ∈ A * B, g * s ∈ A * B
      let H2 := univ.filter fun g : Equiv.Perm (Fin 3) =>
        (∀ s ∈ A * B, g * s ∈ A * B) ∧ (∀ s ∈ A * B, s * g ∈ A * B)
      #H2 = 1 ∧ #(A * B) + #H2 < #A + #B ∧ #(A * B) + #HL < #(A * HL) + #(B * HL) := by
  refine ⟨{1, Equiv.swap 0 1}, univ.filter fun σ : Equiv.Perm (Fin 3) => σ 0 ≠ 2, ?_⟩
  decide

/-- Non-abelian failure of single-sided Kneser in `S₄ = Equiv.Perm (Fin 4)` (order `24`): there
exist nonempty `A, B` with trivial left stabilizer `#HL = 1` yet `#(A * B) + #HL < #A + #B`
(`6 + 1 < 6 + 2`), and symmetrically with trivial right stabilizer `#HR = 1`. -/
theorem exists_nonabelian_left_right_kneser_failure_perm4 :
    (∃ A B : Finset (Equiv.Perm (Fin 4)),
      A.Nonempty ∧ B.Nonempty ∧
      #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, g * s ∈ A * B} = 1 ∧
      #(A * B) + #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, g * s ∈ A * B} < #A + #B) ∧
    (∃ A B : Finset (Equiv.Perm (Fin 4)),
      A.Nonempty ∧ B.Nonempty ∧
      #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, s * g ∈ A * B} = 1 ∧
      #(A * B) + #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, s * g ∈ A * B} < #A + #B) := by
  let A₀ : Finset (Equiv.Perm (Fin 4)) :=
    univ.filter fun σ =>
      (σ 2 = 1 ∧ σ 3 = 0) ∨ (σ 2 = 0 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 3)
  let B₀ : Finset (Equiv.Perm (Fin 4)) := {1, Equiv.swap 0 1}
  exact ⟨⟨A₀, B₀, by decide⟩, ⟨B₀, A₀.image (·⁻¹), by decide⟩⟩

/-! ### Part 3. Vosper's (1956) Complete Inverse Cauchy–Davenport Theorem in `ZMod p` -/

/-- `A` is an arithmetic progression in `G` with initial term `a₀` and common difference `d`. -/
@[expose] def IsFinsetAP {G : Type u} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (a₀ d : G) : Prop :=
  A = (Finset.range #A).image fun i => a₀ + i • d

private theorem sumsetStabilizer_eq_zero_zmod_of_lt {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hlt : #S < p) :
    sumsetStabilizer S = {0} := by
  have hp_prime : p.Prime := Fact.out
  set H := sumsetStabilizer S
  have hH : IsFinAddSubgrp H := isFinAddSubgrp_sumsetStabilizer hS
  have huniv_inv : (univ : Finset (ZMod p)) + H = univ :=
    (add_eq_left_iff_of_zero_mem hH.left).mpr fun _ _ _ _ => mem_univ _
  have hdvd_p : #H ∣ p := by
    have hd := card_dvd_of_add_eq_left hH #(univ : Finset (ZMod p)) rfl huniv_inv
    rwa [card_univ, ZMod.card p] at hd
  have hdvd_S : #H ∣ #S := (sumsetStabilizer_add_eq hS).right.left
  have hSpos : 0 < #S := Finset.card_pos.mpr hS
  have hH_le_S : #H ≤ #S := Nat.le_of_dvd hSpos hdvd_S
  rcases hp_prime.eq_one_or_self_of_dvd #H hdvd_p with h1 | hp_eq
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hH.left)
      (by rw [card_singleton]; omega)).symm
  · omega

private theorem ap_injOn_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) (a₀ : ZMod p) :
    Set.InjOn (fun i : ℕ => a₀ + i • d) (Finset.range k) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  intro i₁ hi₁ i₂ hi₂ heq
  rw [mem_coe, mem_range] at hi₁ hi₂
  have hmul : (i₁ : ZMod p) * d = (i₂ : ZMod p) * d := by
    simpa only [nsmul_eq_mul] using add_left_cancel heq
  have hcast : (i₁ : ZMod p) = (i₂ : ZMod p) := mul_right_cancel₀ hd hmul
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hi₁ hk),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hi₂ hk)] at hv

private theorem card_ap_image_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) (a₀ : ZMod p) :
    #((Finset.range k).image fun i => a₀ + i • d) = k := by
  rw [card_image_of_injOn (ap_injOn_zmod hd hk a₀), card_range]

private theorem ap_image_add_ap_image {G : Type u} [AddCommGroup G] [DecidableEq G]
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (a₀ b₀ d : G) :
    ((Finset.range r).image fun i => a₀ + i • d) +
      ((Finset.range s).image fun j => b₀ + j • d) =
      (Finset.range (r + s - 1)).image fun k => (a₀ + b₀) + k • d := by
  ext z
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rw [mem_range] at hi hj
    refine mem_image.mpr ⟨i + j, mem_range.mpr (by omega), ?_⟩
    rw [add_nsmul]
    abel
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    rw [mem_range] at hk
    set i := min k (r - 1)
    set j := k - i
    have hij : i + j = k := by omega
    refine mem_add.mpr ⟨a₀ + i • d, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
      b₀ + j • d, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [← hij, add_nsmul]
    abel

/-- Exact sumset cardinality `#(A + B) = min p (#A + #B - 1)` for nonempty arithmetic progressions
`A, B : Finset (ZMod p)` sharing a nonzero common difference `d`. -/
theorem card_add_of_isFinsetAP_zmod {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {a₀ b₀ d : ZMod p} (hA : A.Nonempty) (hB : B.Nonempty) (hd : d ≠ 0)
    (hAp : IsFinsetAP A a₀ d) (hBp : IsFinsetAP B b₀ d) :
    #(A + B) = min p (#A + #B - 1) := by
  have hr : 1 ≤ #A := Finset.card_pos.mpr hA
  have hs : 1 ≤ #B := Finset.card_pos.mpr hB
  set M := #A + #B - 1
  have hAB_eq : A + B = (Finset.range M).image fun k => (a₀ + b₀) + k • d := by
    conv_lhs => rw [hAp, hBp]
    exact ap_image_add_ap_image hr hs a₀ b₀ d
  rw [hAB_eq]
  by_cases hMp : M ≤ p
  · rw [card_ap_image_zmod hd hMp, Nat.min_eq_right hMp]
  · have hpM : p ≤ M := by omega
    have hsub : ((Finset.range p).image fun k => (a₀ + b₀) + k • d) ⊆
        (Finset.range M).image fun k => (a₀ + b₀) + k • d :=
      image_subset_image (Finset.range_subset_range.mpr hpM)
    have hge : p ≤ #((Finset.range M).image fun k => (a₀ + b₀) + k • d) := by
      have hc := card_ap_image_zmod hd (le_refl p) (a₀ + b₀)
      have hcard_le := card_le_card hsub
      omega
    have hle : #((Finset.range M).image fun k => (a₀ + b₀) + k • d) ≤ p :=
      (card_le_univ _).trans_eq (ZMod.card p)
    rw [Nat.min_eq_left hpM]
    omega

/-- **Vosper's Theorem, Part 1 (`#(A + B) = p - 1` complement characterization):** for nonempty
`A, B : Finset (ZMod p)` with `#A + #B = p`, `#(A + B) = p - 1` iff `B = univ \ (z - A)` for some
`z : ZMod p`. -/
theorem vosper_card_add_eq_pred_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hsum : #A + #B = p) :
    #(A + B) = p - 1 ↔ ∃ z : ZMod p, B = univ \ A.image (fun a => z - a) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hmiss_iff : ∀ z : ZMod p, z ∉ A + B ↔ B = univ \ A.image (fun a => z - a) := by
    intro z
    have himg_card : #(A.image fun a => z - a) = #A :=
      card_image_of_injective A (sub_right_injective)
    have hcomp_card : #(univ \ A.image fun a => z - a) = #B := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p, himg_card]
      omega
    refine ⟨fun hnot => ?_, fun hBeq hzAB => ?_⟩
    · have hBsub : B ⊆ univ \ A.image fun a => z - a := by
        intro b hb
        rw [mem_sdiff]
        refine ⟨mem_univ b, fun hmem => hnot ?_⟩
        obtain ⟨a, ha, hza⟩ := mem_image.mp hmem
        exact mem_add.mpr ⟨a, ha, b, hb, by rw [← hza, add_sub_cancel]⟩
      exact eq_of_subset_of_card_le hBsub (by rw [hcomp_card])
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp hzAB
      rw [hBeq, mem_sdiff] at hb
      exact hb.right (mem_image.mpr ⟨a, ha, by rw [← hab, add_sub_cancel_left]⟩)
  refine ⟨fun hcard => ?_, fun ⟨z, hBeq⟩ => ?_⟩
  · have hsdiff_pos : 0 < #(univ \ (A + B)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p, hcard]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
    exact ⟨z, (hmiss_iff z).mp (mem_sdiff.mp hz).right⟩
  · have hznot : z ∉ A + B := (hmiss_iff z).mpr hBeq
    have hsub : A + B ⊆ univ.erase z := by
      intro w hw
      exact mem_erase.mpr ⟨fun hwz => hznot (hwz ▸ hw), mem_univ w⟩
    have hle : #(A + B) ≤ p - 1 := by
      have hc := card_le_card hsub
      rwa [card_erase_of_mem (mem_univ z), card_univ, ZMod.card p] at hc
    have hge := ZMod.cauchy_davenport hp_prime hA hB
    rw [hsum, Nat.min_eq_right (by omega)] at hge
    omega

private theorem ap_range_univ_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    (a₀ : ZMod p) :
    ((Finset.range p).image fun i => a₀ + i • d) = univ :=
  eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, ZMod.card p, card_ap_image_zmod hd (le_refl p) a₀])

private theorem isFinsetAP_of_card_add_pair {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {d : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (hd : d ≠ 0)
    (hadd : #(S + {0, d}) ≤ #S + 1) :
    ∃ s₀ : ZMod p, IsFinsetAP S s₀ d := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hsdiff_u : 0 < #(univ \ S) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hsdiff_u
  have hunot : u ∉ S := (mem_sdiff.mp hu).right
  obtain ⟨s_any, hs_any⟩ := hS
  have hs_univ : s_any ∈ (Finset.range p).image fun k => u + k • d := by
    rw [ap_range_univ_zmod hd u]
    exact mem_univ s_any
  obtain ⟨k_any, hk_any, huks⟩ := mem_image.mp hs_univ
  set I := (Finset.range p).filter fun k => u + k • d ∈ S
  have hIne : I.Nonempty := ⟨k_any, mem_filter.mpr ⟨hk_any, huks.symm ▸ hs_any⟩⟩
  set m₀ := I.min' hIne
  have hm₀I : m₀ ∈ I := min'_mem I hIne
  rcases mem_filter.mp hm₀I with ⟨hm₀_lt, hs₀_mem⟩
  rw [mem_range] at hm₀_lt
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra hm₀0
    have hm₀z : m₀ = 0 := by omega
    rw [hm₀z, zero_nsmul, add_zero] at hs₀_mem
    exact hunot hs₀_mem
  set s₀ := u + m₀ • d
  have hs₀_prev_not : s₀ - d ∉ S := by
    have hprev_lt : m₀ - 1 < m₀ := by omega
    have hprev_notI : m₀ - 1 ∉ I := fun hmem => by
      have hle := min'_le I (m₀ - 1) hmem
      omega
    have hprev_range : m₀ - 1 ∈ Finset.range p := mem_range.mpr (by omega)
    have hprev_notS : u + (m₀ - 1) • d ∉ S := fun hmem =>
      hprev_notI (mem_filter.mpr ⟨hprev_range, hmem⟩)
    have heq : s₀ - d = u + (m₀ - 1) • d := by
      have hm_eq : m₀ = (m₀ - 1) + 1 := by omega
      calc
        s₀ - d = u + m₀ • d - d := rfl
        _ = u + ((m₀ - 1) + 1) • d - d := by rw [← hm_eq]
        _ = u + (m₀ - 1) • d + d - d := by rw [succ_nsmul, add_assoc]
        _ = u + (m₀ - 1) • d := add_sub_cancel_right _ d
    exact heq ▸ hprev_notS
  let φ : ℕ → ZMod p := fun i => s₀ + i • d
  have hφ_inj : Set.InjOn φ (Finset.range p) := ap_injOn_zmod hd (le_refl p) s₀
  have hφ_univ : (Finset.range p).image φ = univ := ap_range_univ_zmod hd s₀
  set Idx := (Finset.range p).filter fun i => φ i ∈ S
  have hIdx_img : Idx.image φ = S := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).right
    · have hxu : x ∈ (Finset.range p).image φ := hφ_univ.symm ▸ mem_univ x
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hxu
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩
  have hIdx_card : #Idx = #S := by
    rw [← hIdx_img, card_image_of_injOn (hφ_inj.mono (filter_subset _ _))]
  have h0_Idx : 0 ∈ Idx :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [φ, zero_nsmul, add_zero] using hs₀_mem⟩
  have hpred_not_Idx : p - 1 ∉ Idx := by
    intro hp_mem
    have hφp : φ (p - 1) ∈ S := (mem_filter.mp hp_mem).right
    have hφp_eq : φ (p - 1) = s₀ - d := by
      have hp_add : (p - 1) + 1 = p := by omega
      have hzero : p • d = 0 := by
        rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
      calc
        φ (p - 1) = s₀ + (p - 1) • d + d - d := (add_sub_cancel_right _ d).symm
        _ = s₀ + ((p - 1) + 1) • d - d := by rw [add_assoc, ← succ_nsmul]
        _ = s₀ + p • d - d := by rw [hp_add]
        _ = s₀ - d := by rw [hzero, add_zero]
    exact hs₀_prev_not (hφp_eq ▸ hφp)
  have hS_sub_add : S ⊆ S + {0, d} := subset_add_left S (mem_insert_self 0 {d})
  have hsdiff_le : #((S + {0, d}) \ S) ≤ 1 := by
    rw [card_sdiff_of_subset hS_sub_add]
    omega
  set Exit := Idx.filter fun i => i + 1 ∉ Idx
  have hExit_le : #Exit ≤ 1 := by
    have hmap : Exit.image (fun i => φ (i + 1)) ⊆ (S + {0, d}) \ S := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rcases mem_filter.mp hi with ⟨hiIdx, hi1_not⟩
      rcases mem_filter.mp hiIdx with ⟨hi_range, hφi_S⟩
      rw [mem_range] at hi_range
      have hi_lt_pred : i < p - 1 := by
        by_contra hge
        have heq : i = p - 1 := by omega
        exact hpred_not_Idx (heq ▸ hiIdx)
      have hi1_range : i + 1 ∈ Finset.range p := mem_range.mpr (by omega)
      have hφi1_notS : φ (i + 1) ∉ S := fun hmem =>
        hi1_not (mem_filter.mpr ⟨hi1_range, hmem⟩)
      have hφi1_eq : φ (i + 1) = φ i + d := by
        dsimp only [φ, s₀]
        rw [succ_nsmul]
        abel
      refine mem_sdiff.mpr ⟨?_, hφi1_notS⟩
      rw [hφi1_eq]
      exact mem_add.mpr ⟨φ i, hφi_S, d, mem_insert.mpr (Or.inr (mem_singleton_self d)), rfl⟩
    have hinj : Set.InjOn (fun i => φ (i + 1)) Exit := by
      intro i₁ hi₁ i₂ hi₂ heq
      rcases mem_filter.mp (mem_filter.mp hi₁).left with ⟨hr₁, _⟩
      rcases mem_filter.mp (mem_filter.mp hi₂).left with ⟨hr₂, _⟩
      rw [mem_range] at hr₁ hr₂
      have hne₁ : i₁ ≠ p - 1 := fun h => hpred_not_Idx (h ▸ (mem_filter.mp hi₁).left)
      have hne₂ : i₂ ≠ p - 1 := fun h => hpred_not_Idx (h ▸ (mem_filter.mp hi₂).left)
      have h12 : i₁ + 1 = i₂ + 1 :=
        hφ_inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq
      omega
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hmap).trans hsdiff_le
  have hsub_range : Finset.range #S ⊆ Idx := by
    by_contra hnot_sub
    have hne_diff : (Finset.range #S \ Idx).Nonempty := sdiff_nonempty.mpr hnot_sub
    set j := (Finset.range #S \ Idx).min' hne_diff
    have hj_mem : j ∈ Finset.range #S \ Idx := min'_mem _ hne_diff
    rcases mem_sdiff.mp hj_mem with ⟨hj_range, hj_notIdx⟩
    rw [mem_range] at hj_range
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      exact hj_notIdx (hjz ▸ h0_Idx)
    have hj1_Idx : j - 1 ∈ Idx := by
      by_contra hj1_not
      have hj1_diff : j - 1 ∈ Finset.range #S \ Idx :=
        mem_sdiff.mpr ⟨mem_range.mpr (by omega), hj1_not⟩
      have hle := min'_le _ (j - 1) hj1_diff
      omega
    have hj1_Exit : j - 1 ∈ Exit := by
      refine mem_filter.mpr ⟨hj1_Idx, ?_⟩
      have hadd_eq : j - 1 + 1 = j := by omega
      rw [hadd_eq]
      exact hj_notIdx
    set imax := Idx.max' ⟨0, h0_Idx⟩
    have himax_Idx : imax ∈ Idx := max'_mem Idx ⟨0, h0_Idx⟩
    have himax_Exit : imax ∈ Exit := by
      refine mem_filter.mpr ⟨himax_Idx, fun hsucc => ?_⟩
      have hle := le_max' Idx (imax + 1) hsucc
      omega
    have hne_exit : j - 1 ≠ imax := by
      intro heq_im
      have hIdx_sub : Idx ⊆ Finset.range j := by
        intro t ht
        have hle := le_max' Idx t ht
        exact mem_range.mpr (by omega)
      have hcard_le := card_le_card hIdx_sub
      rw [hIdx_card, card_range] at hcard_le
      omega
    have htwo : 2 ≤ #Exit := by
      have hpair : {j - 1, imax} ⊆ Exit := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht'
        · exact hj1_Exit
        · exact (mem_singleton.mp ht') ▸ himax_Exit
      have hc2 : #({j - 1, imax} : Finset ℕ) = 2 := card_pair hne_exit
      exact hc2 ▸ card_le_card hpair
    omega
  have hIdx_eq : Idx = Finset.range #S :=
    (eq_of_subset_of_card_le hsub_range (by rw [hIdx_card, card_range])).symm
  refine ⟨s₀, ?_⟩
  rw [IsFinsetAP, ← hIdx_eq, hIdx_img]

private theorem isFinsetAP_sdiff_univ_zmod {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {s₀ d : ZMod p} (hd : d ≠ 0) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (univ \ S) (s₀ + #S • d) d := by
  have hSle : #S ≤ p := by simpa only [ZMod.card p] using card_le_univ S
  have hsdiff_card : #(univ \ S) = p - #S := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, ZMod.card p]
  set T := (Finset.range (p - #S)).image fun j => (s₀ + #S • d) + j • d
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro x hxS hxT
    rw [hAp] at hxS
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hxS
    obtain ⟨j, hj, heq⟩ := mem_image.mp hxT
    rw [mem_range] at hi hj
    have heq' : s₀ + (#S + j) • d = s₀ + i • d := by
      rw [add_nsmul, ← add_assoc]
      exact heq
    have hinj := ap_injOn_zmod hd (le_refl p) s₀
      (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq'
    omega
  have hTcard : #T = p - #S := card_ap_image_zmod hd (by omega) _
  have hunion : S ∪ T = univ :=
    eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ, ZMod.card p, card_union_of_disjoint hdisj, hTcard]; omega)
  have hsdiff_eq : univ \ S = T := by
    ext x
    rw [← hunion, mem_sdiff, mem_union]
    exact ⟨fun ⟨hu, hnotS⟩ => hu.resolve_left hnotS,
      fun hxT => ⟨Or.inr hxT, disjoint_right.mp hdisj hxT⟩⟩
  rw [IsFinsetAP, hsdiff_card, hsdiff_eq]

private theorem isFinsetAP_image_neg {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (hS : S.Nonempty) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (S.image Neg.neg) (-(s₀ + (#S - 1) • d)) d := by
  have hkpos : 1 ≤ #S := Finset.card_pos.mpr hS
  have hcard : #(S.image Neg.neg) = #S := card_image_of_injective S neg_injective
  rw [IsFinsetAP, hcard]
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hAp] at hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi
    refine mem_image.mpr ⟨#S - 1 - i, mem_range.mpr (by omega), ?_⟩
    have hsplit : (#S - 1) • d = (#S - 1 - i) • d + i • d := by
      rw [← add_nsmul]
      congr 1
      omega
    rw [hsplit]
    abel
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hj
    set m := #S with hm
    have hj_lt : m - 1 - j < m := by omega
    have hyS : s₀ + (m - 1 - j) • d ∈ S := by
      rw [hAp, ← hm]
      exact mem_image.mpr ⟨m - 1 - j, mem_range.mpr hj_lt, rfl⟩
    refine mem_image.mpr ⟨s₀ + (m - 1 - j) • d, hyS, ?_⟩
    have hsplit : (m - 1) • d = (m - 1 - j) • d + j • d := by
      rw [← add_nsmul]
      congr 1
      omega
    rw [hsplit]
    abel

private theorem isFinsetAP_singleton_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (x : G) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP ({x} + S) (x + s₀) d := by
  rw [IsFinsetAP, card_singleton_add]
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hy
    rw [hAp] at hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨i, hi, by abel⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    refine mem_add.mpr ⟨x, mem_singleton_self x, s₀ + i • d, ?_, by abel⟩
    rw [hAp]
    exact mem_image.mpr ⟨i, hi, rfl⟩

private theorem isFinsetAP_of_add_isFinsetAP_eq_zmod {p : ℕ} [Fact p.Prime]
    {A C : Finset (ZMod p)} {c₀ d : ZMod p} (hA : A.Nonempty) (hC : 2 ≤ #C) (hd : d ≠ 0)
    (hApC : IsFinsetAP C c₀ d) (hAC_lt : #(A + C) < p) (hAC_eq : #(A + C) = #A + #C - 1) :
    ∃ a₀ : ZMod p, IsFinsetAP A a₀ d := by
  set C' := (Finset.range (#C - 1)).image fun j => c₀ + j • d
  have hpair_eq : ({0, d} : Finset (ZMod p)) =
      (Finset.range 2).image fun i => (0 : ZMod p) + i • d := by
    have hr2 : Finset.range 2 = {0, 1} := by decide
    rw [hr2, image_insert, image_singleton, zero_nsmul, one_nsmul, add_zero, zero_add]
  have hsumC : ({0, d} : Finset (ZMod p)) + C' = C := by
    rw [hpair_eq]
    have heq := ap_image_add_ap_image (r := 2) (s := #C - 1) (by omega) (by omega) (0 : ZMod p) c₀ d
    have hlen : 2 + (#C - 1) - 1 = #C := by omega
    rw [zero_add, hlen] at heq
    exact heq.trans hApC.symm
  have hC'_le_p : #C - 1 ≤ p := by
    have hCle : #C ≤ p := by simpa only [ZMod.card p] using card_le_univ C
    omega
  have hC'_card : #C' = #C - 1 := card_ap_image_zmod hd hC'_le_p c₀
  have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  have hpair_ne : ({0, d} : Finset (ZMod p)).Nonempty := ⟨0, mem_insert_self 0 {d}⟩
  have hassoc : (A + {0, d}) + C' = A + C := by rw [add_assoc, hsumC]
  have hcd := ZMod.cauchy_davenport Fact.out (hA.add hpair_ne) hC'_ne
  rw [hassoc, hC'_card] at hcd
  have hA_lt_p : #A < p := by omega
  have hadd_le : #(A + {0, d}) ≤ #A + 1 := by omega
  exact isFinsetAP_of_card_add_pair hA hA_lt_p hd hadd_le

private theorem vosper_of_sumset_isFinsetAP {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {s₀ d : ZMod p} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2)
    (heq : #(A + B) = #A + #B - 1) (hd : d ≠ 0) (hApS : IsFinsetAP (A + B) s₀ d) :
    (∃ a₀ : ZMod p, IsFinsetAP A a₀ d) ∧ (∃ b₀ : ZMod p, IsFinsetAP B b₀ d) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  set U := univ \ (A + B)
  have hU_card : #U = p - #(A + B) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p]
  have hU_ge2 : 2 ≤ #U := by omega
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hU_ap : IsFinsetAP U (s₀ + #(A + B) • d) d := isFinsetAP_sdiff_univ_zmod hd hApS
  set C := U.image Neg.neg
  have hC_card : #C = #U := card_image_of_injective U neg_injective
  have hC_ge2 : 2 ≤ #C := by omega
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hC_ap : IsFinsetAP C (-(s₀ + #(A + B) • d + (#U - 1) • d)) d :=
    isFinsetAP_image_neg hU_ne hU_ap
  have hhalf : ∀ {X Y : Finset (ZMod p)}, X.Nonempty → 2 ≤ #Y → X + Y = A + B →
      #X + #Y - 1 = #(A + B) → ∃ x₀ : ZMod p, IsFinsetAP X x₀ d := by
    intro X Y hXne hY2 hXY heqXY
    have hdisj : Disjoint (X + C) (Y.image Neg.neg) := by
      rw [disjoint_left]
      intro w hwXC hwY
      obtain ⟨x, hx, c, hc, rfl⟩ := mem_add.mp hwXC
      obtain ⟨u, huU, rfl⟩ := mem_image.mp hc
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hwY
      have hu_eq : u = x + y := by
        calc
          u = -(-y - x) := by
            have h1 : -u = -y - x := eq_sub_iff_add_eq'.mpr hxy.symm
            rw [← neg_neg u, h1]
          _ = x + y := by abel
      have huAB : u ∈ A + B := hXY ▸ hu_eq ▸ mem_add.mpr ⟨x, hx, y, hy, rfl⟩
      exact (mem_sdiff.mp huU).right huAB
    have hYneg_card : #(Y.image Neg.neg) = #Y := card_image_of_injective Y neg_injective
    have hXC_ub : #(X + C) + #Y ≤ p := by
      rw [← hYneg_card, ← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (ZMod.card p)
    have hXC_cd := ZMod.cauchy_davenport hp_prime hXne hC_ne
    have hXC_lt : #(X + C) < p := by omega
    have hXC_eq : #(X + C) = #X + #C - 1 := by omega
    exact isFinsetAP_of_add_isFinsetAP_eq_zmod hXne hC_ge2 hd hC_ap hXC_lt hXC_eq
  exact ⟨hhalf hAne hB rfl heq.symm, hhalf hBne hA (add_comm B A) (by omega)⟩

private theorem vosper_sumset_ap_aux {p : ℕ} [Fact p.Prime] :
    ∀ m : ℕ, ∀ {A B : Finset (ZMod p)}, 2 ≤ #A → #B = m → 2 ≤ m →
      #(A + B) ≤ p - 2 → #(A + B) = #A + #B - 1 →
      ∃ s₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP (A + B) s₀ d := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B hA hm hm2 hAB hcard_eq
    have hp_prime : p.Prime := Fact.out
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    rcases eq_or_lt_of_le hm2 with hm_eq2 | hm_gt2
    · obtain ⟨b₁, b₂, hbne, hBpair⟩ := Finset.card_eq_two.mp (hm.trans hm_eq2.symm)
      set d := b₂ - b₁
      have hd : d ≠ 0 := sub_ne_zero.mpr hbne.symm
      have hB_shift : B = {b₁} + {0, d} := by
        rw [hBpair]
        ext x
        rw [mem_insert, mem_singleton, mem_add]
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · rcases hx with hxb₁ | hxb₂
          · rw [hxb₁]
            exact ⟨b₁, mem_singleton_self b₁, 0, mem_insert_self 0 {d}, add_zero b₁⟩
          · rw [hxb₂]
            exact ⟨b₁, mem_singleton_self b₁, d,
              mem_insert.mpr (Or.inr (mem_singleton_self d)), add_sub_cancel b₁ b₂⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := hx
          rw [mem_singleton.mp hu]
          rcases mem_insert.mp hv with hv0 | hvd
          · rw [hv0, add_zero]
            exact Or.inl rfl
          · rw [mem_singleton.mp hvd, add_sub_cancel]
            exact Or.inr rfl
      have hAB_shift : A + B = {b₁} + (A + {0, d}) := by
        rw [hB_shift]
        abel
      have hadd_card : #(A + {0, d}) = #A + 1 := by
        have hc : #(A + B) = #(A + {0, d}) := by rw [hAB_shift, card_singleton_add]
        omega
      have hA_lt_p : #A < p := by omega
      obtain ⟨a₀, hApA⟩ := isFinsetAP_of_card_add_pair hAne hA_lt_p hd (by omega)
      have hB_img : B = (Finset.range 2).image fun j => b₁ + j • d := by
        rw [hBpair]
        have hr2 : Finset.range 2 = {0, 1} := by decide
        rw [hr2, image_insert, image_singleton, zero_nsmul, one_nsmul, add_zero,
          add_sub_cancel]
      refine ⟨a₀ + b₁, d, hd, ?_⟩
      rw [IsFinsetAP, hcard_eq, hm, ← hm_eq2]
      conv_lhs => rw [hApA, hB_img]
      exact ap_image_add_ap_image (r := #A) (s := 2) (by omega) (by decide) a₀ b₁ d
    · have ⟨b₀, hb₀⟩ := hBne
      set B₁ := {-b₀} + B
      have h0B₁ : (0 : ZMod p) ∈ B₁ :=
        mem_add.mpr ⟨-b₀, mem_singleton_self _, b₀, hb₀, neg_add_cancel b₀⟩
      have hB₁_card : #B₁ = m := (card_singleton_add (-b₀) B).trans hm
      have hAB₁_eq : A + B₁ = {-b₀} + (A + B) := by
        dsimp only [B₁]
        abel
      have hAB₁_card : #(A + B₁) = #(A + B) := by
        rw [hAB₁_eq, card_singleton_add]
      suffices hB₁_ap : ∃ s₁ d : ZMod p, d ≠ 0 ∧ IsFinsetAP (A + B₁) s₁ d by
        obtain ⟨s₁, d, hd, hAp₁⟩ := hB₁_ap
        refine ⟨b₀ + s₁, d, hd, ?_⟩
        have hback : A + B = {b₀} + (A + B₁) := by
          rw [hAB₁_eq]
          ext x
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · exact mem_add.mpr ⟨b₀, mem_singleton_self b₀, -b₀ + x,
              mem_add.mpr ⟨-b₀, mem_singleton_self (-b₀), x, hx, rfl⟩,
              add_neg_cancel_left b₀ x⟩
          · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
            obtain ⟨w, hw, z, hz, rfl⟩ := mem_add.mp hv
            rw [mem_singleton.mp hu, mem_singleton.mp hw, add_neg_cancel_left]
            exact hz
        rw [hback]
        exact isFinsetAP_singleton_add b₀ hAp₁
      let B' : ZMod p → Finset (ZMod p) := fun e => B₁ ∩ ({-e} + A)
      by_cases hmid : ∃ e ∈ A, 2 ≤ #(B' e) ∧ #(B' e) < m
      · obtain ⟨e, _, he2, helt⟩ := hmid
        set A_e := A ∪ ({e} + B₁)
        have hsum_e : #A_e + #(B' e) = #A + #B₁ := by
          simpa only [A_e, B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
            using Finset.addDysonETransform.card e (A, B₁)
        have hsub_e : A_e + B' e ⊆ A + B₁ := by
          simpa only [A_e, B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
            using Finset.addDysonETransform.subset e (A, B₁)
        have hAe2 : 2 ≤ #A_e := hA.trans (card_le_card subset_union_left)
        have hAe_ne : A_e.Nonempty := Finset.card_pos.mp (by omega)
        have hBe_ne : (B' e).Nonempty := Finset.card_pos.mp (by omega)
        have hle_e : #(A_e + B' e) ≤ #(A + B₁) := card_le_card hsub_e
        have hcd_e := ZMod.cauchy_davenport hp_prime hAe_ne hBe_ne
        have heq_card_e : #(A_e + B' e) = #(A + B₁) := by omega
        have heq_set_e : A_e + B' e = A + B₁ :=
          eq_of_subset_of_card_le hsub_e (by omega)
        obtain ⟨s₁, d, hd, hAp_e⟩ := ih #(B' e) helt hAe2 rfl he2 (by omega) (by omega)
        exact ⟨s₁, d, hd, heq_set_e ▸ hAp_e⟩
      · exfalso
        push Not at hmid
        set A₀ := A.filter fun e => {e} + B₁ ⊆ A
        have h0_Be : ∀ e ∈ A, (0 : ZMod p) ∈ B' e := fun e he =>
          mem_inter.mpr ⟨h0B₁, mem_add.mpr ⟨-e, mem_singleton_self (-e), e, he, neg_add_cancel e⟩⟩
        have hBe_dichot : ∀ e ∈ A \ A₀, B' e = {0} := by
          intro e he
          rcases mem_sdiff.mp he with ⟨heA, henotA₀⟩
          have hnot_sub : ¬ ({e} + B₁ ⊆ A) := fun hsub =>
            henotA₀ (mem_filter.mpr ⟨heA, hsub⟩)
          have hBe_lt : #(B' e) < m := by
            rw [← hB₁_card]
            refine card_lt_card ⟨inter_subset_left, fun hB₁_sub => hnot_sub ?_⟩
            intro x hx
            obtain ⟨b, hbB₁, rfl⟩ := by
              simpa only [mem_add, mem_singleton, exists_eq_left] using hx
            have hb_neg : b ∈ {-e} + A := (mem_inter.mp (hB₁_sub hbB₁)).right
            obtain ⟨a, haA, hnea⟩ := by
              simpa only [mem_add, mem_singleton, exists_eq_left] using hb_neg
            have heba : e + b = a := by
              calc
                e + b = e + (-e + a) := by rw [← hnea]
                _ = a := add_neg_cancel_left e a
            exact heba ▸ haA
          have hle1 : #(B' e) < 2 := by
            by_contra hge2
            exact not_lt.mpr (hmid e heA (by omega)) hBe_lt
          exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (h0_Be e heA))
            (by rw [card_singleton]; omega)).symm
        have hAsdiff_ne : (A \ A₀).Nonempty := by
          by_contra hemp
          have hAsubA₀ : A ⊆ A₀ := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hemp)
          have hAB₁_sub : A + B₁ ⊆ A := by
            intro x hx
            obtain ⟨a, haA, b, hbB₁, rfl⟩ := mem_add.mp hx
            exact (mem_filter.mp (hAsubA₀ haA)).right
              (mem_add.mpr ⟨a, mem_singleton_self a, b, hbB₁, rfl⟩)
          have hleA : #(A + B₁) ≤ #A := card_le_card hAB₁_sub
          omega
        set Bpos := B₁.erase 0
        have hBpos_card : #Bpos = m - 1 := by
          rw [card_erase_of_mem h0B₁, hB₁_card]
        have hA_sub_AB₁ : A ⊆ A + B₁ := subset_add_left A h0B₁
        have hAB₁_sdiff_card : #((A + B₁) \ A) = m - 1 := by
          rw [card_sdiff_of_subset hA_sub_AB₁, hAB₁_card, hcard_eq, hm]
          omega
        have hcoset_eq_sdiff : ∀ e ∈ A \ A₀, {e} + Bpos = (A + B₁) \ A := by
          intro e he
          have heA : e ∈ A := (mem_sdiff.mp he).left
          have hBe0 : B' e = {0} := hBe_dichot e he
          have hsub : {e} + Bpos ⊆ (A + B₁) \ A := by
            intro x hx
            obtain ⟨b, hb, rfl⟩ := by
              simpa only [mem_add, mem_singleton, exists_eq_left] using hx
            rcases mem_erase.mp hb with ⟨hb_ne0, hbB₁⟩
            refine mem_sdiff.mpr ⟨mem_add.mpr ⟨e, heA, b, hbB₁, rfl⟩, fun hebA => hb_ne0 ?_⟩
            have hb_in : b ∈ B' e := mem_inter.mpr ⟨hbB₁,
              mem_add.mpr ⟨-e, mem_singleton_self (-e), e + b, hebA, neg_add_cancel_left e b⟩⟩
            exact mem_singleton.mp (hBe0 ▸ hb_in)
          exact eq_of_subset_of_card_le hsub
            (by rw [card_singleton_add, hBpos_card, hAB₁_sdiff_card])
        have hBpos_ne : Bpos.Nonempty := Finset.card_pos.mp (by omega)
        have hBpos_lt_p : #Bpos < p := by omega
        have hBpos_stab : sumsetStabilizer Bpos = {0} :=
          sumsetStabilizer_eq_zero_zmod_of_lt hBpos_ne hBpos_lt_p
        obtain ⟨e_star, he_star⟩ := hAsdiff_ne
        have hAsdiff_sing : A \ A₀ = {e_star} := by
          ext e
          refine ⟨fun he => mem_singleton.mpr ?_, fun he => (mem_singleton.mp he) ▸ he_star⟩
          have heq_coset : {e} + Bpos = {e_star} + Bpos :=
            (hcoset_eq_sdiff e he).trans (hcoset_eq_sdiff e_star he_star).symm
          have hstab_mem : e - e_star ∈ sumsetStabilizer Bpos := by
            rw [mem_sumsetStabilizer_iff hBpos_ne]
            intro b hb
            have hmem : e + b ∈ {e_star} + Bpos :=
              heq_coset ▸ mem_add.mpr ⟨e, mem_singleton_self e, b, hb, rfl⟩
            obtain ⟨b', hb', hb'_eq⟩ := by
              simpa only [mem_add, mem_singleton, exists_eq_left] using hmem
            have hgb : (e - e_star) + b = b' :=
              add_left_cancel (a := e_star) (by rw [hb'_eq]; abel)
            exact hgb ▸ hb'
          rw [hBpos_stab, mem_singleton] at hstab_mem
          exact sub_eq_zero.mp hstab_mem
        have he_star_A : e_star ∈ A := (mem_sdiff.mp he_star).left
        have hA_decomp : A = insert e_star A₀ := by
          ext x
          rw [mem_insert]
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · by_cases hxA₀ : x ∈ A₀
            · exact Or.inr hxA₀
            · exact Or.inl (mem_singleton.mp (hAsdiff_sing ▸ mem_sdiff.mpr ⟨hx, hxA₀⟩))
          · rcases hx with rfl | hxA₀
            · exact he_star_A
            · exact (mem_filter.mp hxA₀).left
        have hBpos_ge2 : 2 ≤ #Bpos := by omega
        have ⟨b₁, hb₁⟩ := hBpos_ne
        have hb₁_erase_pos : 0 < #(Bpos.erase b₁) := by
          rw [card_erase_of_mem hb₁]
          omega
        obtain ⟨b₂, hb₂_er⟩ := Finset.card_pos.mp hb₁_erase_pos
        rcases mem_erase.mp hb₂_er with ⟨hb₂_ne_b₁, hb₂_Bpos⟩
        rcases mem_erase.mp hb₁ with ⟨hb₁_ne0, hb₁_B₁⟩
        rcases mem_erase.mp hb₂_Bpos with ⟨hb₂_ne0, hb₂_B₁⟩
        have hA_b₁_sub : A + {0, b₁} ⊆ insert (e_star + b₁) A := by
          intro x hx
          obtain ⟨a, haA, c, hc, rfl⟩ := mem_add.mp hx
          rcases mem_insert.mp hc with rfl | hcb₁
          · rw [add_zero]
            exact mem_insert_of_mem haA
          · rw [mem_singleton.mp hcb₁]
            rw [hA_decomp] at haA
            rcases mem_insert.mp haA with hae | haA₀
            · rw [hae]
              exact mem_insert_self (e_star + b₁) A
            · exact mem_insert_of_mem ((mem_filter.mp haA₀).right
                (mem_add.mpr ⟨a, mem_singleton_self a, b₁, hb₁_B₁, rfl⟩))
        have hA_b₁_card : #(A + {0, b₁}) ≤ #A + 1 :=
          (card_le_card hA_b₁_sub).trans (card_insert_le _ _)
        have hA_lt_p : #A < p := by omega
        obtain ⟨s₁, hApA⟩ := isFinsetAP_of_card_add_pair hAne hA_lt_p hb₁_ne0 hA_b₁_card
        set k := #A
        have hk_le_p4 : k + 2 ≤ p - 2 := by omega
        have hlast_notA : (s₁ + (k - 1) • b₁) + b₁ ∉ A := by
          intro hmem
          rw [hApA] at hmem
          obtain ⟨j, hj, heq⟩ := mem_image.mp hmem
          rw [mem_range] at hj
          have heq' : s₁ + k • b₁ = s₁ + j • b₁ := by
            have hk_eq : k = (k - 1) + 1 := by omega
            calc
              s₁ + k • b₁ = s₁ + ((k - 1) + 1) • b₁ := by rw [← hk_eq]
              _ = (s₁ + (k - 1) • b₁) + b₁ := by rw [succ_nsmul, add_assoc]
              _ = s₁ + j • b₁ := heq.symm
          have hinj := ap_injOn_zmod hb₁_ne0 (le_refl p) s₁
            (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq'
          omega
        have hinit_in_A₀ : ∀ i : ℕ, i < k - 1 → s₁ + i • b₁ ∈ A₀ := by
          intro i hi
          have hiA : s₁ + i • b₁ ∈ A := by
            rw [hApA]
            exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
          by_contra hnotA₀
          have heq_star : s₁ + i • b₁ = e_star :=
            mem_singleton.mp (hAsdiff_sing ▸ mem_sdiff.mpr ⟨hiA, hnotA₀⟩)
          have hlast_A : s₁ + (k - 1) • b₁ ∈ A := by
            rw [hApA]
            exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
          have hlast_notA₀ : s₁ + (k - 1) • b₁ ∉ A₀ := fun hlA₀ =>
            hlast_notA ((mem_filter.mp hlA₀).right
              (mem_add.mpr ⟨_, mem_singleton_self _, b₁, hb₁_B₁, rfl⟩))
          have hlast_star : s₁ + (k - 1) • b₁ = e_star :=
            mem_singleton.mp (hAsdiff_sing ▸ mem_sdiff.mpr ⟨hlast_A, hlast_notA₀⟩)
          have hinj := ap_injOn_zmod hb₁_ne0 (le_refl p) s₁
            (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
            (heq_star.trans hlast_star.symm)
          omega
        have : NeZero p := ⟨hp_prime.ne_zero⟩
        set r := (b₂ * b₁⁻¹).val
        have hr_lt_p : r < p := ZMod.val_lt _
        have hb₂_eq : b₂ = r • b₁ := by
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hb₁_ne0]
        have hr_ne0 : r ≠ 0 := by
          intro hr0
          rw [hr0, zero_nsmul] at hb₂_eq
          exact hb₂_ne0 hb₂_eq
        have hr_ne1 : r ≠ 1 := by
          intro hr1
          rw [hr1, one_nsmul] at hb₂_eq
          exact hb₂_ne_b₁ hb₂_eq
        have hr_ge2 : 2 ≤ r := by omega
        by_cases hkr : k ≤ r
        · have hs₁_A₀ : s₁ ∈ A₀ := by
            simpa only [zero_nsmul, add_zero] using hinit_in_A₀ 0 (by omega)
          have hmem : s₁ + b₂ ∈ A := (mem_filter.mp hs₁_A₀).right
            (mem_add.mpr ⟨s₁, mem_singleton_self s₁, b₂, hb₂_B₁, rfl⟩)
          rw [hb₂_eq, hApA] at hmem
          obtain ⟨j, hj, heq⟩ := mem_image.mp hmem
          rw [mem_range] at hj
          have hinj := ap_injOn_zmod hb₁_ne0 (le_refl p) s₁
            (mem_range.mpr (by omega)) (mem_range.mpr hr_lt_p) heq
          omega
        · have hsub_A₀ : s₁ + (k - r) • b₁ ∈ A₀ := hinit_in_A₀ (k - r) (by omega)
          have hmem : (s₁ + (k - r) • b₁) + b₂ ∈ A := (mem_filter.mp hsub_A₀).right
            (mem_add.mpr ⟨_, mem_singleton_self _, b₂, hb₂_B₁, rfl⟩)
          have hsum_eq : (s₁ + (k - r) • b₁) + b₂ = s₁ + k • b₁ := by
            rw [hb₂_eq, add_assoc, ← add_nsmul]
            congr 2
            omega
          rw [hsum_eq, hApA] at hmem
          obtain ⟨j, hj, heq⟩ := mem_image.mp hmem
          rw [mem_range] at hj
          have hinj := ap_injOn_zmod hb₁_ne0 (le_refl p) s₁
            (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq
          omega

/-- **Vosper's Inverse Cauchy–Davenport Theorem (1956):** for `A, B : Finset (ZMod p)` with
`2 ≤ #A`, `2 ≤ #B`, and `#(A + B) ≤ p - 2`, equality `#(A + B) = #A + #B - 1` holds if and only if
`A` and `B` are arithmetic progressions with a common nonzero step `d : ZMod p`. -/
theorem vosper_zmod_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2) :
    #(A + B) = #A + #B - 1 ↔
      ∃ a₀ b₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP A a₀ d ∧ IsFinsetAP B b₀ d := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  refine ⟨fun heq => ?_, fun ⟨a₀, b₀, d, hd, hApA, hApB⟩ => ?_⟩
  · obtain ⟨s₀, d, hd, hApS⟩ := vosper_sumset_ap_aux #B hA rfl hB hAB heq
    obtain ⟨⟨a₀, hApA⟩, ⟨b₀, hApB⟩⟩ := vosper_of_sumset_isFinsetAP hA hB hAB heq hd hApS
    exact ⟨a₀, b₀, d, hd, hApA, hApB⟩
  · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hc := card_add_of_isFinsetAP_zmod hAne hBne hd hApA hApB
    omega

/-- Unit-exact necessity of `#(A + B) ≤ p - 2` in Vosper's theorem: for every prime `p ≥ 7`,
`A = {0, 1, 3}` and `B = univ \ {0, -1, -3}` satisfy `2 ≤ #A`, `2 ≤ #B`, and
`#(A + B) = p - 1 = #A + #B - 1`, yet neither `A` nor `B` is an arithmetic progression. -/
theorem exists_vosper_pred_non_ap_zmod {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∃ A B : Finset (ZMod p),
      2 ≤ #A ∧ 2 ≤ #B ∧ #(A + B) = p - 1 ∧ #(A + B) = #A + #B - 1 ∧
      (∀ a₀ d : ZMod p, d ≠ 0 → ¬ IsFinsetAP A a₀ d) ∧
      (∀ b₀ d : ZMod p, d ≠ 0 → ¬ IsFinsetAP B b₀ d) := by
  have : NeZero p := ⟨by omega⟩
  set A : Finset (ZMod p) := {0, 1, 3}
  set B : Finset (ZMod p) := univ \ A.image (fun a => 0 - a)
  have hnat_ne : ∀ {u v : ℕ}, u < p → v < p → u ≠ v → ((u : ZMod p) ≠ (v : ZMod p)) := by
    intro u v hu hv huv heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
    exact huv hval
  have h01 : (0 : ZMod p) ≠ 1 := by
    simpa only [Nat.cast_zero, Nat.cast_one] using
      hnat_ne (by omega : 0 < p) (by omega : 1 < p) (by decide)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using
      hnat_ne (by omega : 0 < p) (by omega : 3 < p) (by decide)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      hnat_ne (by omega : 1 < p) (by omega : 3 < p) (by decide)
  have h0not : (0 : ZMod p) ∉ ({1, 3} : Finset (ZMod p)) := by
    rw [mem_insert, mem_singleton]
    exact fun h => h.elim h01 h03
  have hAcard : #A = 3 := by
    dsimp only [A]
    rw [card_insert_of_notMem h0not, card_pair h13]
  have himg_card : #(A.image fun a => (0 : ZMod p) - a) = 3 :=
    (card_image_of_injective A sub_right_injective).trans hAcard
  have hBcard : #B = p - 3 := by
    dsimp only [B]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p, himg_card]
  have hAne : A.Nonempty := ⟨0, mem_insert_self 0 _⟩
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hAB_pred : #(A + B) = p - 1 :=
    (vosper_card_add_eq_pred_iff hAne hBne (by omega)).mpr ⟨0, rfl⟩
  have hnot_ap_A : ∀ a₀ d : ZMod p, d ≠ 0 → ¬ IsFinsetAP A a₀ d := by
    intro a₀ d hd hAp
    rw [IsFinsetAP, hAcard] at hAp
    have hsumA : ∑ x ∈ A, x = (4 : ZMod p) := by
      dsimp only [A]
      rw [sum_insert h0not, sum_pair h13]
      ring
    have hsumR : (∑ x ∈ (Finset.range 3).image (fun i => a₀ + i • d), x) = 3 * (a₀ + d) := by
      rw [sum_image (ap_injOn_zmod hd (by omega) a₀)]
      have hr3 : Finset.range 3 = {0, 1, 2} := by decide
      rw [hr3, sum_insert (by decide), sum_pair (by decide),
        zero_nsmul, one_nsmul, two_nsmul]
      ring
    have hmid_eq : 3 * (a₀ + d) = (4 : ZMod p) := by
      calc
        3 * (a₀ + d) = ∑ x ∈ (Finset.range 3).image (fun i => a₀ + i • d), x := hsumR.symm
        _ = ∑ x ∈ A, x := by rw [← hAp]
        _ = 4 := hsumA
    have hmid_mem : a₀ + d ∈ A := by
      rw [hAp]
      exact mem_image.mpr ⟨1, mem_range.mpr (by decide), by rw [one_nsmul]⟩
    dsimp only [A] at hmid_mem
    rcases mem_insert.mp hmid_mem with hm0 | hm13
    · rw [hm0, mul_zero] at hmid_eq
      have h04 : (0 : ZMod p) ≠ 4 := by
        simpa only [Nat.cast_zero, Nat.cast_ofNat] using
          hnat_ne (by omega : 0 < p) (by omega : 4 < p) (by decide)
      exact h04 hmid_eq
    · rcases mem_insert.mp hm13 with hm1 | hm3
      · rw [hm1, mul_one] at hmid_eq
        have h34 : (3 : ZMod p) ≠ 4 := by
          simpa only [Nat.cast_ofNat] using
            hnat_ne (by omega : 3 < p) (by omega : 4 < p) (by decide)
        exact h34 hmid_eq
      · rw [mem_singleton.mp hm3] at hmid_eq
        have h5 : ((5 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
          simpa only [Nat.cast_ofNat, Nat.cast_zero] using
            (show (5 : ZMod p) = 0 by
              calc
                (5 : ZMod p) = (3 : ZMod p) * 3 - 4 := by ring
                _ = 4 - 4 := by rw [hmid_eq]
                _ = 0 := sub_self 4)
        exact hnat_ne (by omega : 5 < p) (by omega : 0 < p) (by decide) h5
  have hnot_ap_B : ∀ b₀ d : ZMod p, d ≠ 0 → ¬ IsFinsetAP B b₀ d := by
    intro b₀ d hd hBp
    have hcomp_eq : univ \ B = A.image Neg.neg := by
      ext x
      simp only [B, mem_sdiff, mem_univ, true_and, Classical.not_not, mem_image, zero_sub]
    have hcomp_ap := isFinsetAP_sdiff_univ_zmod hd hBp
    rw [hcomp_eq] at hcomp_ap
    have hAneg_ne : (A.image Neg.neg).Nonempty := hAne.image _
    have hneg_ap := isFinsetAP_image_neg hAneg_ne hcomp_ap
    have hneg_neg : (A.image Neg.neg).image Neg.neg = A := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        rw [neg_neg]
        exact ha
      · exact mem_image.mpr ⟨-x, mem_image.mpr ⟨x, hx, rfl⟩, neg_neg x⟩
    rw [hneg_neg] at hneg_ap
    exact hnot_ap_A _ d hd hneg_ap
  exact ⟨A, B, by omega, by omega, hAB_pred, by omega, hnot_ap_A, hnot_ap_B⟩

/-! ### Part 4. Scherk's (1955) Unique-Sum Theorem & Mann's (1942) Schnirelmann Density Theorem -/

private theorem scherk_zero_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ {A B : Finset G}, 0 ∈ A → 0 ∈ B → #B = m →
      (∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) →
      #A + #B ≤ #(A + B) + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B h0A h0B hm huniq
    by_cases hall : ∀ e ∈ A, {e} + B ⊆ A
    · have hBsub : B ⊆ {0} := by
        intro b hbB
        have hb_stab : b ∈ AddAction.stabilizer G A := by
          rw [AddAction.mem_stabilizer_finset']
          intro a haA
          change b + a ∈ A
          rw [add_comm b a]
          exact hall a haA (mem_add.mpr ⟨a, mem_singleton_self a, b, hbB, rfl⟩)
        have hnegb_stab : -b ∈ AddAction.stabilizer G A :=
          (AddAction.stabilizer G A).neg_mem hb_stab
        have hnegb_A : -b ∈ A := by
          simpa only [vadd_eq_add, add_zero] using
            (AddAction.mem_stabilizer_finset'.mp hnegb_stab) h0A
        exact mem_singleton.mpr (huniq (-b) hnegb_A b hbB (neg_add_cancel b)).right
      have hBeq0 : B = {0} :=
        Subset.antisymm hBsub (singleton_subset_iff.mpr h0B)
      have hAB_card : #(A + B) = #A := by
        rw [hBeq0, add_comm A {0}]
        exact card_singleton_add 0 A
      rw [hAB_card, hBeq0, card_singleton]
    · push Not at hall
      obtain ⟨e, heA, hnot_sub⟩ := hall
      set A' := A ∪ ({e} + B)
      set B' := B ∩ ({-e} + A)
      have hsum_eq : #A' + #B' = #A + #B := by
        simpa only [A', B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
          using Finset.addDysonETransform.card e (A, B)
      have hsub_AB : A' + B' ⊆ A + B := by
        simpa only [A', B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
          using Finset.addDysonETransform.subset e (A, B)
      have h0A' : 0 ∈ A' := subset_union_left h0A
      have h0B' : 0 ∈ B' :=
        mem_inter.mpr ⟨h0B, mem_add.mpr ⟨-e, mem_singleton_self (-e), e, heA, neg_add_cancel e⟩⟩
      have hB'lt : #B' < m := by
        rw [← hm]
        refine card_lt_card ⟨inter_subset_left, fun hBsub' => hnot_sub ?_⟩
        intro x hx
        obtain ⟨b, hbB, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hx
        have hbneg : b ∈ {-e} + A := (mem_inter.mp (hBsub' hbB)).right
        obtain ⟨a, haA, hnea⟩ := by
          simpa only [mem_add, mem_singleton, exists_eq_left] using hbneg
        have heba : e + b = a := by
          calc
            e + b = e + (-e + a) := by rw [← hnea]
            _ = a := add_neg_cancel_left e a
        exact heba ▸ haA
      have huniq' : ∀ u ∈ A', ∀ v ∈ B', u + v = 0 → u = 0 ∧ v = 0 := by
        intro u hu v hv huv
        rcases mem_inter.mp hv with ⟨hvB, hvnegA⟩
        obtain ⟨a₁, ha₁A, hnea₁⟩ := by
          simpa only [mem_add, mem_singleton, exists_eq_left] using hvnegA
        rcases mem_union.mp hu with huA | hueB
        · exact huniq u huA v hvB huv
        · obtain ⟨b₂, hb₂B, rfl⟩ := by
            simpa only [mem_add, mem_singleton, exists_eq_left] using hueB
          have ha₁b₂ : a₁ + b₂ = 0 := by
            calc
              a₁ + b₂ = e + (-e + a₁) + b₂ := by rw [add_neg_cancel_left]
              _ = (e + b₂) + v := by rw [hnea₁]; abel
              _ = 0 := huv
          rcases huniq a₁ ha₁A b₂ hb₂B ha₁b₂ with ⟨ha₁0, hb₂0⟩
          have hev : e + v = 0 := by
            calc
              e + v = e + (-e + a₁) := by rw [← hnea₁]
              _ = a₁ := add_neg_cancel_left e a₁
              _ = 0 := ha₁0
          rcases huniq e heA v hvB hev with ⟨he0, hv0⟩
          exact ⟨by rw [he0, hb₂0, add_zero], hv0⟩
      have hih := ih #B' hB'lt h0A' h0B' rfl huniq'
      have hAB'_le : #(A' + B') ≤ #(A + B) := card_le_card hsub_AB
      omega

/-- **Scherk's Theorem (1955):** in any abelian group `G`, if `a₀ + b₀` has the unique
representation `(a₀, b₀)` in `A ×ˢ B`, then `#A + #B ≤ #(A + B) + 1`. -/
theorem scherk_card_add_le_of_unique_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a + b = a₀ + b₀ → a = a₀ ∧ b = b₀) :
    #A + #B ≤ #(A + B) + 1 := by
  set A₁ := {-a₀} + A
  set B₁ := {-b₀} + B
  have h0A₁ : 0 ∈ A₁ := mem_add.mpr ⟨-a₀, mem_singleton_self _, a₀, ha₀, neg_add_cancel a₀⟩
  have h0B₁ : 0 ∈ B₁ := mem_add.mpr ⟨-b₀, mem_singleton_self _, b₀, hb₀, neg_add_cancel b₀⟩
  have hA₁_card : #A₁ = #A := card_singleton_add (-a₀) A
  have hB₁_card : #B₁ = #B := card_singleton_add (-b₀) B
  have hAB₁_eq : A₁ + B₁ = {-(a₀ + b₀)} + (A + B) := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
      obtain ⟨a, ha, rfl⟩ := by simpa only [A₁, mem_add, mem_singleton, exists_eq_left] using hu
      obtain ⟨b, hb, rfl⟩ := by simpa only [B₁, mem_add, mem_singleton, exists_eq_left] using hv
      exact mem_add.mpr ⟨-(a₀ + b₀), mem_singleton_self _, a + b,
        mem_add.mpr ⟨a, ha, b, hb, rfl⟩, by abel⟩
    · obtain ⟨w, hw, ab, hab, rfl⟩ := mem_add.mp hx
      rw [mem_singleton.mp hw]
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hab
      exact mem_add.mpr ⟨-a₀ + a, mem_add.mpr ⟨-a₀, mem_singleton_self _, a, ha, rfl⟩,
        -b₀ + b, mem_add.mpr ⟨-b₀, mem_singleton_self _, b, hb, rfl⟩, by abel⟩
  have hAB₁_card : #(A₁ + B₁) = #(A + B) := by rw [hAB₁_eq, card_singleton_add]
  have huniq₁ : ∀ u ∈ A₁, ∀ v ∈ B₁, u + v = 0 → u = 0 ∧ v = 0 := by
    intro u hu v hv huv
    obtain ⟨w₁, hw₁, a, ha, rfl⟩ := mem_add.mp hu
    obtain ⟨w₂, hw₂, b, hb, rfl⟩ := mem_add.mp hv
    rw [mem_singleton.mp hw₁] at huv ⊢
    rw [mem_singleton.mp hw₂] at huv ⊢
    have hab : a + b = a₀ + b₀ := by
      calc
        a + b = (a₀ + b₀) + ((-a₀ + a) + (-b₀ + b)) := by abel
        _ = a₀ + b₀ := by rw [huv, add_zero]
    rcases huniq a ha b hb hab with ⟨ha_eq, hb_eq⟩
    rw [ha_eq, hb_eq]
    exact ⟨neg_add_cancel a₀, neg_add_cancel b₀⟩
  have hres := scherk_zero_aux #B₁ h0A₁ h0B₁ rfl huniq₁
  omega

private theorem card_inter_Icc_split (S : Finset ℕ) {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) :
    #(S ∩ Icc 1 g₂) = #(S ∩ Icc 1 g₁) + #(S ∩ Icc (g₁ + 1) g₂) := by
  have hdisj : Disjoint (S ∩ Icc 1 g₁) (S ∩ Icc (g₁ + 1) g₂) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    have h₁ := mem_Icc.mp (mem_inter.mp hx₁).right
    have h₂ := mem_Icc.mp (mem_inter.mp hx₂).right
    omega
  have hunion : (S ∩ Icc 1 g₁) ∪ (S ∩ Icc (g₁ + 1) g₂) = S ∩ Icc 1 g₂ := by
    ext x
    simp only [mem_union, mem_inter, mem_Icc]
    exact ⟨fun h => by rcases h with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ <;> exact ⟨hx, by omega, by omega⟩,
      fun ⟨hx, h1, hg₂⟩ => by
        by_cases hle₁ : x ≤ g₁
        · exact Or.inl ⟨hx, h1, hle₁⟩
        · exact Or.inr ⟨hx, by omega, hg₂⟩⟩
  rw [← hunion, card_union_of_disjoint hdisj]

private theorem card_inter_Icc_zero_split {S : Finset ℕ} (h0 : 0 ∈ S) (m : ℕ) :
    #(S ∩ Icc 0 m) = 1 + #(S ∩ Icc 1 m) := by
  have h0not : 0 ∉ S ∩ Icc 1 m := by
    intro h
    have h1 := (mem_Icc.mp (mem_inter.mp h).right).left
    omega
  have hins : S ∩ Icc 0 m = insert 0 (S ∩ Icc 1 m) := by
    ext x
    simp only [mem_inter, mem_Icc, mem_insert, zero_le, true_and]
    exact ⟨fun ⟨hxS, hxm⟩ => by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨hxS, by omega, hxm⟩,
      fun h => by
        rcases h with rfl | ⟨hxS, _, hxm⟩
        · exact ⟨h0, Nat.zero_le m⟩
        · exact ⟨hxS, hxm⟩⟩
  rw [hins, card_insert_of_notMem h0not, Nat.add_comm]

private theorem add_mul_mem_of_closed {A : Finset ℕ} {b N : ℕ} (hb_pos : 1 ≤ b)
    (hclosed : ∀ a ∈ A, a + b ≤ N → a + b ∈ A) :
    ∀ k : ℕ, ∀ {a : ℕ}, a ∈ A → a + k * b ≤ N → a + k * b ∈ A
  | 0, a, ha, _ => by simpa only [zero_mul, add_zero] using ha
  | k + 1, a, ha, hle => by
    have hprev : a + k * b ∈ A :=
      add_mul_mem_of_closed hb_pos hclosed k ha
        (by have hmul : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k); omega)
    have heq : a + (k + 1) * b = (a + k * b) + b := by ring
    rw [heq] at hle ⊢
    exact hclosed (a + k * b) hprev hle

/-- **Unified Dyson–Mann Schnirelmann Theorem (1942/1945)** in exact division-free `ℕ`: if
`0 ∈ A`, `0 ∈ B`, `p ≤ q`, and `p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))` for all
`m ∈ Icc 1 n`, then `p * m ≤ q * #((A + B) ∩ Icc 1 m)` for all `m ∈ Icc 1 n`. -/
theorem dyson_mann_schnirelmann_unified {n p q : ℕ} (hpq : p ≤ q) {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hden : ∀ m ∈ Icc 1 n, p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))) :
    ∀ m ∈ Icc 1 n, p * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  suffices hmain : ∀ N : ℕ, ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B →
      (∀ m ∈ Icc 1 N, p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))) →
      ∀ m ∈ Icc 1 N, p * m ≤ q * #((A + B) ∩ Icc 1 m) from hmain n hA0 hB0 hden
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro A B hA0 hB0 hden m hmIcc
    rcases mem_Icc.mp hmIcc with ⟨hm1, hmN⟩
    rcases lt_or_eq_of_le hmN with hmlt | rfl
    · exact ihN m hmlt hA0 hB0
        (fun t ht => hden t (mem_Icc.mpr ⟨(mem_Icc.mp ht).left, (mem_Icc.mp ht).right.trans hmN⟩))
        m (mem_Icc.mpr ⟨hm1, le_rfl⟩)
    · clear hmIcc hmN
      suffices hinner : ∀ bn : ℕ, ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B →
          #(B ∩ Icc 1 m) = bn →
          (∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t))) →
          p * m ≤ q * #((A + B) ∩ Icc 1 m) from hinner #(B ∩ Icc 1 m) hA0 hB0 rfl hden
      clear hA0 hB0 hden A B
      intro bn
      induction bn using Nat.strong_induction_on with
      | ind bn ihB =>
        intro A B hA0 hB0 hbn hden
        have hA_sub_AB : A ⊆ A + B := subset_add_left A hB0
        have hA_le_AB : #(A ∩ Icc 1 m) ≤ #((A + B) ∩ Icc 1 m) :=
          card_le_card (inter_subset_inter hA_sub_AB Subset.rfl)
        set D := (A ∩ Icc 0 m).filter fun a =>
          ∃ b ∈ B ∩ Icc 1 m, a + b ≤ m ∧ a + b ∉ A
        rcases D.eq_empty_or_nonempty with hDemp | hDne
        · have hclosed : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A := by
            intro a ha b hb hb1 hab_le
            by_contra hab_not
            have haD : a ∈ D := mem_filter.mpr
              ⟨mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩⟩,
                b, mem_inter.mpr ⟨hb, mem_Icc.mpr ⟨hb1, by omega⟩⟩, hab_le, hab_not⟩
            rw [hDemp] at haD
            exact notMem_empty a haD
          suffices hpA : p * m ≤ q * #(A ∩ Icc 1 m) from
            hpA.trans (Nat.mul_le_mul_left q hA_le_AB)
          set Gaps := Icc 1 m \ A
          rcases Gaps.eq_empty_or_nonempty with hGemp | hGne
          · have hIcc_sub : Icc 1 m ⊆ A := sdiff_eq_empty_iff_subset.mp hGemp
            have hA_all : #(A ∩ Icc 1 m) = m := by
              rw [inter_eq_right.mpr hIcc_sub, Nat.card_Icc]
              omega
            rw [hA_all]
            exact Nat.mul_le_mul_right m hpq
          · set g := Gaps.max' hGne
            have hg_mem : g ∈ Gaps := max'_mem Gaps hGne
            rcases mem_sdiff.mp hg_mem with ⟨hgIcc, hg_notA⟩
            rcases mem_Icc.mp hgIcc with ⟨hg1, hgm⟩
            have htail_sub : Icc (g + 1) m ⊆ A := by
              intro x hx
              by_contra hx_notA
              rcases mem_Icc.mp hx with ⟨hxg1, hxm⟩
              have hxG : x ∈ Gaps := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hxm⟩, hx_notA⟩
              have hle := le_max' Gaps x hxG
              omega
            have htail_card : #(A ∩ Icc (g + 1) m) = m - g := by
              rw [inter_eq_right.mpr htail_sub, Nat.card_Icc]
              omega
            have hsplit_m := card_inter_Icc_split A hgm
            rw [htail_card] at hsplit_m
            have htail_ineq : p * (m - g) ≤ q * (m - g) := Nat.mul_le_mul_right (m - g) hpq
            suffices hpg : p * g ≤ q * #(A ∩ Icc 1 g) by
              have hpm : p * m = p * g + p * (m - g) := by
                have hmg : g + (m - g) = m := by omega
                calc
                  p * m = p * (g + (m - g)) := by rw [hmg]
                  _ = p * g + p * (m - g) := Nat.mul_add p g (m - g)
              have hqm : q * #(A ∩ Icc 1 m) = q * #(A ∩ Icc 1 g) + q * (m - g) := by
                rw [hsplit_m, Nat.mul_add]
              omega
            rcases (B ∩ Icc 1 g).eq_empty_or_nonempty with hBg_emp | hBg_ne
            · have hden_g := hden g (mem_Icc.mpr ⟨hg1, hgm⟩)
              rw [hBg_emp, card_empty, add_zero] at hden_g
              exact hden_g
            · set b := (B ∩ Icc 1 g).min' hBg_ne
              have hb_mem : b ∈ B ∩ Icc 1 g := min'_mem _ hBg_ne
              rcases mem_inter.mp hb_mem with ⟨hbB, hbIcc⟩
              rcases mem_Icc.mp hbIcc with ⟨hb1, hbg⟩
              have hb2 : 2 ≤ b := by
                by_contra hb_lt2
                have hb_eq1 : b = 1 := by omega
                rw [hb_eq1] at hbB
                have hg_inA : g ∈ A := by
                  have h := add_mul_mem_of_closed (le_refl 1)
                    (fun a ha hle => hclosed a ha 1 hbB (le_refl 1) hle) g hA0
                    (by simpa only [mul_one, zero_add] using hgm)
                  simpa only [mul_one, zero_add] using h
                exact hg_notA hg_inA
              have hBb1_zero : #(B ∩ Icc 1 (b - 1)) = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro x hx
                rcases mem_inter.mp hx with ⟨hxB, hxIcc⟩
                rcases mem_Icc.mp hxIcc with ⟨hx1, hxb1⟩
                have hxBg : x ∈ B ∩ Icc 1 g :=
                  mem_inter.mpr ⟨hxB, mem_Icc.mpr ⟨hx1, by omega⟩⟩
                have hle := min'_le _ x hxBg
                omega
              have hden_b1 : p * (b - 1) ≤ q * #(A ∩ Icc 1 (b - 1)) := by
                have hd := hden (b - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
                rwa [hBb1_zero, add_zero] at hd
              let ψ : ℕ → ℕ := fun a => a + ((g - a) / b) * b
              set S₀ := A ∩ Icc 0 (b - 1)
              have hψ_sub : S₀.image ψ ⊆ A ∩ Icc (g - b + 1) g := by
                intro y hy
                obtain ⟨a, haS₀, rfl⟩ := mem_image.mp hy
                rcases mem_inter.mp haS₀ with ⟨haA, haIcc⟩
                have ha_lt_b : a < b := by
                  have hle := (mem_Icc.mp haIcc).right
                  omega
                have hmul_le : ((g - a) / b) * b ≤ g - a := Nat.div_mul_le_self (g - a) b
                have hψ_le_g : ψ a ≤ g := by dsimp only [ψ]; omega
                have hlt_succ : g - a < ((g - a) / b + 1) * b := by
                  rw [Nat.mul_comm _ b]
                  exact Nat.lt_mul_div_succ (g - a) (by omega : 0 < b)
                have hψ_ge : g - b + 1 ≤ ψ a := by
                  have hexp : ((g - a) / b + 1) * b = ((g - a) / b) * b + b := Nat.succ_mul _ b
                  dsimp only [ψ]
                  omega
                have hψ_A : ψ a ∈ A :=
                  add_mul_mem_of_closed (by omega)
                    (fun u hu hle => hclosed u hu b hbB (by omega) hle)
                    ((g - a) / b) haA (hψ_le_g.trans hgm)
                exact mem_inter.mpr ⟨hψ_A, mem_Icc.mpr ⟨hψ_ge, hψ_le_g⟩⟩
              have hψ_inj : Set.InjOn ψ S₀ := by
                intro a₁ ha₁ a₂ ha₂ heq
                have hlt₁ : a₁ < b := by
                  have hle := (mem_Icc.mp (mem_inter.mp ha₁).right).right
                  omega
                have hlt₂ : a₂ < b := by
                  have hle := (mem_Icc.mp (mem_inter.mp ha₂).right).right
                  omega
                have hm := congrArg (· % b) heq
                dsimp only [ψ] at hm
                rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
              have hS₀_card : #S₀ = 1 + #(A ∩ Icc 1 (b - 1)) :=
                card_inter_Icc_zero_split hA0 (b - 1)
              have hblock_ge : 1 + #(A ∩ Icc 1 (b - 1)) ≤ #(A ∩ Icc (g - b + 1) g) := by
                rw [← hS₀_card, ← card_image_of_injOn hψ_inj]
                exact card_le_card hψ_sub
              have hpb : p * b ≤ q * #(A ∩ Icc (g - b + 1) g) := by
                have hpb_eq : p * b = p * (b - 1) + p := by
                  have hb_eq : b = (b - 1) + 1 := by omega
                  conv_lhs => rw [hb_eq, Nat.mul_succ]
                have hqb : q * (1 + #(A ∩ Icc 1 (b - 1))) ≤ q * #(A ∩ Icc (g - b + 1) g) :=
                  Nat.mul_le_mul_left q hblock_ge
                have hqb_exp : q * (1 + #(A ∩ Icc 1 (b - 1))) = q + q * #(A ∩ Icc 1 (b - 1)) := by
                  ring
                omega
              have hpgb : p * (g - b) ≤ q * #(A ∩ Icc 1 (g - b)) := by
                by_cases hgb0 : g - b = 0
                · rw [hgb0, mul_zero]
                  exact Nat.zero_le _
                · have hgb1 : 1 ≤ g - b := by omega
                  have hgb_lt_m : g - b < m := by omega
                  have hih_gb := ihN (g - b) hgb_lt_m hA0 hB0
                    (fun t ht => hden t (mem_Icc.mpr
                      ⟨(mem_Icc.mp ht).left, (mem_Icc.mp ht).right.trans (by omega)⟩))
                    (g - b) (mem_Icc.mpr ⟨hgb1, le_rfl⟩)
                  have hAB_eq_A : (A + B) ∩ Icc 1 (g - b) = A ∩ Icc 1 (g - b) := by
                    refine Subset.antisymm ?_ (inter_subset_inter hA_sub_AB Subset.rfl)
                    intro x hx
                    rcases mem_inter.mp hx with ⟨hxAB, hxIcc⟩
                    obtain ⟨u, huA, v, hvB, rfl⟩ := mem_add.mp hxAB
                    have huv_le : u + v ≤ m := (mem_Icc.mp hxIcc).right.trans (by omega)
                    by_cases hv0 : v = 0
                    · rw [hv0, add_zero] at hxIcc ⊢
                      exact mem_inter.mpr ⟨huA, hxIcc⟩
                    · exact mem_inter.mpr
                        ⟨hclosed u huA v hvB (by omega) huv_le, hxIcc⟩
                  rwa [hAB_eq_A] at hih_gb
              have hsplit_g := card_inter_Icc_split A (Nat.sub_le g b)
              have hpg_eq : p * g = p * (g - b) + p * b := by
                have hg_eq : g = (g - b) + b := by omega
                conv_lhs => rw [hg_eq, Nat.mul_add]
              have hqg_eq : q * #(A ∩ Icc 1 g) =
                  q * #(A ∩ Icc 1 (g - b)) + q * #(A ∩ Icc (g - b + 1) g) := by
                rw [hsplit_g, Nat.mul_add]
              omega
        · set e := D.min' hDne
          have he_mem : e ∈ D := min'_mem D hDne
          rcases mem_filter.mp he_mem with ⟨heAIcc, b₀, hb₀Icc, heb₀_le, heb₀_notA⟩
          have heA : e ∈ A := (mem_inter.mp heAIcc).left
          have hmin_e : ∀ a ∈ A, a < e → ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A := by
            intro a ha hale b hb hb1 hab_le
            by_contra hab_not
            have haD : a ∈ D := mem_filter.mpr
              ⟨mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩⟩,
                b, mem_inter.mpr ⟨hb, mem_Icc.mpr ⟨hb1, by omega⟩⟩, hab_le, hab_not⟩
            have hle := min'_le D a haD
            omega
          set A' := A ∪ B.image (fun b => b + e)
          set B' := B.filter fun b => b + e ∈ A
          have h0A' : 0 ∈ A' := subset_union_left hA0
          have h0B' : 0 ∈ B' := mem_filter.mpr ⟨hB0, by simpa only [zero_add] using heA⟩
          have hAB'_sub : A' + B' ⊆ A + B := by
            intro z hz
            obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
            rcases mem_filter.mp hv with ⟨hvB, hveA⟩
            rcases mem_union.mp hu with huA | huBe
            · exact mem_add.mpr ⟨u, huA, v, hvB, rfl⟩
            · obtain ⟨b, hbB, rfl⟩ := mem_image.mp huBe
              exact mem_add.mpr ⟨v + e, hveA, b, hbB, by omega⟩
          have hB'_lt_bn : #(B' ∩ Icc 1 m) < bn := by
            rw [← hbn]
            refine card_lt_card ⟨inter_subset_inter (filter_subset _ _) Subset.rfl, fun hsub => ?_⟩
            have hb₀_in := hsub hb₀Icc
            have hb₀_A : b₀ + e ∈ A := (mem_filter.mp (mem_inter.mp hb₀_in).left).right
            rw [Nat.add_comm] at hb₀_A
            exact heb₀_notA hb₀_A
          have hden' : ∀ t ∈ Icc 1 m, p * t ≤ q * (#(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t)) := by
            intro t htIcc
            rcases mem_Icc.mp htIcc with ⟨ht1, htm⟩
            have hB_split_For : ∀ u : ℕ,
                #(B ∩ Icc 1 u) = #(B' ∩ Icc 1 u) + #((B \ B') ∩ Icc 1 u) := by
              intro u
              have hdisj : Disjoint (B' ∩ Icc 1 u) ((B \ B') ∩ Icc 1 u) :=
                disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left
              have hunion : (B' ∩ Icc 1 u) ∪ ((B \ B') ∩ Icc 1 u) = B ∩ Icc 1 u := by
                rw [← union_inter_distrib_right,
                  union_sdiff_of_subset (filter_subset _ B)]
              rw [← hunion, card_union_of_disjoint hdisj]
            have hA_split_t : #(A' ∩ Icc 1 t) = #(A ∩ Icc 1 t) + #((A' \ A) ∩ Icc 1 t) := by
              have hdisj : Disjoint (A ∩ Icc 1 t) ((A' \ A) ∩ Icc 1 t) :=
                disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left
              have hunion : (A ∩ Icc 1 t) ∪ ((A' \ A) ∩ Icc 1 t) = A' ∩ Icc 1 t := by
                rw [← union_inter_distrib_right, union_sdiff_of_subset subset_union_left]
              rw [← hunion, card_union_of_disjoint hdisj]
            have hshift_le_of : ∀ u : ℕ,
                (∀ b ∈ (B \ B') ∩ Icc 1 u, b + e ≤ t) →
                #((B \ B') ∩ Icc 1 u) ≤ #((A' \ A) ∩ Icc 1 t) := by
              intro u hbound
              rw [← card_image_of_injective _ (add_left_injective e)]
              refine card_le_card fun y hy => ?_
              obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
              rcases mem_inter.mp hb with ⟨hb_sdiff, hbIcc⟩
              rcases mem_sdiff.mp hb_sdiff with ⟨hbB, hbnotB'⟩
              have hbe_notA : b + e ∉ A := fun hmem =>
                hbnotB' (mem_filter.mpr ⟨hbB, hmem⟩)
              have hb1 : 1 ≤ b := (mem_Icc.mp hbIcc).left
              exact mem_inter.mpr
                ⟨mem_sdiff.mpr ⟨subset_union_right (mem_image.mpr ⟨b, hbB, rfl⟩), hbe_notA⟩,
                  mem_Icc.mpr ⟨by omega, hbound b hb⟩⟩
            set T₂ := ((B \ B') ∩ Icc 1 t).filter fun b => t < b + e
            rcases T₂.eq_empty_or_nonempty with hT₂emp | hT₂ne
            · have hshift_le : #((B \ B') ∩ Icc 1 t) ≤ #((A' \ A) ∩ Icc 1 t) :=
                hshift_le_of t fun b hb => by
                  by_contra hgt
                  have hbT₂ : b ∈ T₂ := mem_filter.mpr ⟨hb, by omega⟩
                  rw [hT₂emp] at hbT₂
                  exact notMem_empty b hbT₂
              have hBt := hB_split_For t
              have hdent := hden t htIcc
              have hsum_ge : #(A ∩ Icc 1 t) + #(B ∩ Icc 1 t) ≤
                  #(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t) := by omega
              exact hdent.trans (Nat.mul_le_mul_left q hsum_ge)
            · set b_star := T₂.min' hT₂ne
              have hb_star_mem : b_star ∈ T₂ := min'_mem T₂ hT₂ne
              rcases mem_filter.mp hb_star_mem with ⟨hb_star_int, ht_lt_be⟩
              rcases mem_inter.mp hb_star_int with ⟨hb_star_sdiff, hb_star_Icc⟩
              have hb_starB : b_star ∈ B := (mem_sdiff.mp hb_star_sdiff).left
              rcases mem_Icc.mp hb_star_Icc with ⟨hb_star1, hb_star_le_t⟩
              set m₀ := b_star - 1
              set k := t - b_star
              have hm₀_le_t : m₀ ≤ t := by omega
              have hshift_m₀_le : #((B \ B') ∩ Icc 1 m₀) ≤ #((A' \ A) ∩ Icc 1 t) :=
                hshift_le_of m₀ fun b hb => by
                  rcases mem_inter.mp hb with ⟨hb_sdiff, hbIcc⟩
                  rcases mem_Icc.mp hbIcc with ⟨hb1, hbm₀⟩
                  by_contra hgt
                  have hbT₂ : b ∈ T₂ := mem_filter.mpr
                    ⟨mem_inter.mpr ⟨hb_sdiff, mem_Icc.mpr ⟨hb1, by omega⟩⟩, by omega⟩
                  have hle := min'_le T₂ b hbT₂
                  omega
              have hBm₀ := hB_split_For m₀
              have hB'_mono : #(B' ∩ Icc 1 m₀) ≤ #(B' ∩ Icc 1 t) :=
                card_le_card (inter_subset_inter Subset.rfl (Icc_subset_Icc_right hm₀_le_t))
              have hden_m₀ : p * m₀ ≤ q * (#(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀)) := by
                by_cases hm₀0 : m₀ = 0
                · rw [hm₀0, mul_zero]
                  exact Nat.zero_le _
                · exact hden m₀ (mem_Icc.mpr ⟨by omega, by omega⟩)
              have hk_lt_e : k < e := by omega
              have hk_lt_m : k < m := by omega
              have hAk_sub :
                  (A ∩ Icc 0 k).image (fun a => a + b_star) ⊆ A ∩ Icc (m₀ + 1) t := by
                intro y hy
                obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
                rcases mem_inter.mp ha with ⟨haA, haIcc⟩
                have ha_le_k : a ≤ k := (mem_Icc.mp haIcc).right
                have hab_A : a + b_star ∈ A :=
                  hmin_e a haA (by omega) b_star hb_starB hb_star1 (by omega)
                exact mem_inter.mpr ⟨hab_A, mem_Icc.mpr ⟨by omega, by omega⟩⟩
              have hAk_card : 1 + #(A ∩ Icc 1 k) ≤ #(A ∩ Icc (m₀ + 1) t) := by
                rw [← card_inter_Icc_zero_split hA0 k,
                  ← card_image_of_injective _ (add_left_injective b_star)]
                exact card_le_card hAk_sub
              have hsplit_At := card_inter_Icc_split A hm₀_le_t
              have hpk : p * k ≤ q * #(A ∩ Icc 1 k) := by
                by_cases hk0 : k = 0
                · rw [hk0, mul_zero]
                  exact Nat.zero_le _
                · have hih_k := ihN k hk_lt_m hA0 hB0
                    (fun u hu => hden u (mem_Icc.mpr
                      ⟨(mem_Icc.mp hu).left, (mem_Icc.mp hu).right.trans (by omega)⟩))
                    k (mem_Icc.mpr ⟨by omega, le_rfl⟩)
                  have hAB_eq_Ak : (A + B) ∩ Icc 1 k = A ∩ Icc 1 k := by
                    refine Subset.antisymm ?_ (inter_subset_inter hA_sub_AB Subset.rfl)
                    intro x hx
                    rcases mem_inter.mp hx with ⟨hxAB, hxIcc⟩
                    obtain ⟨u, huA, v, hvB, rfl⟩ := mem_add.mp hxAB
                    have huv_le_k : u + v ≤ k := (mem_Icc.mp hxIcc).right
                    by_cases hv0 : v = 0
                    · rw [hv0, add_zero] at hxIcc ⊢
                      exact mem_inter.mpr ⟨huA, hxIcc⟩
                    · exact mem_inter.mpr
                        ⟨hmin_e u huA (by omega) v hvB (by omega) (by omega), hxIcc⟩
                  rwa [hAB_eq_Ak] at hih_k
              have hpt_eq : p * t = p * m₀ + p * k + p := by
                have ht_eq : t = m₀ + k + 1 := by omega
                calc
                  p * t = p * (m₀ + k + 1) := by rw [← ht_eq]
                  _ = p * m₀ + p * k + p := by ring
              have hq_comb : q * (#(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀)) + q * #(A ∩ Icc 1 k) + q ≤
                  q * (#(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t)) := by
                have hsum_le :
                    #(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀) + #(A ∩ Icc 1 k) + 1 ≤
                      #(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t) := by omega
                have hmul := Nat.mul_le_mul_left q hsum_le
                have hexp :
                    q * (#(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀) + #(A ∩ Icc 1 k) + 1) =
                      q * (#(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀)) + q * #(A ∩ Icc 1 k) + q := by
                  ring
                rwa [hexp] at hmul
              omega
          have hihB_res := ihB #(B' ∩ Icc 1 m) hB'_lt_bn h0A' h0B' rfl hden'
          have hAB'_le : #((A' + B') ∩ Icc 1 m) ≤ #((A + B) ∩ Icc 1 m) :=
            card_le_card (inter_subset_inter hAB'_sub Subset.rfl)
          exact hihB_res.trans (Nat.mul_le_mul_left q hAB'_le)

/-- **Mann's Schnirelmann Density Theorem (1942)** (`σ(A + B) ≥ min(1, σ(A) + σ(B))`) in exact
division-free `ℕ`. -/
theorem mann_schnirelmann_density {n pA pB q : ℕ} {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hA : ∀ m ∈ Icc 1 n, pA * m ≤ q * #(A ∩ Icc 1 m))
    (hB : ∀ m ∈ Icc 1 n, pB * m ≤ q * #(B ∩ Icc 1 m)) :
    ∀ m ∈ Icc 1 n, min q (pA + pB) * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  refine dyson_mann_schnirelmann_unified (Nat.min_le_left q (pA + pB)) hA0 hB0 ?_
  intro m hm
  have hAm := hA m hm
  have hBm := hB m hm
  have hle : min q (pA + pB) * m ≤ pA * m + pB * m := by
    calc
      min q (pA + pB) * m ≤ (pA + pB) * m := Nat.mul_le_mul_right m (Nat.min_le_right q _)
      _ = pA * m + pB * m := Nat.add_mul pA pB m
  have hq_add : q * #(A ∩ Icc 1 m) + q * #(B ∩ Icc 1 m) =
      q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m)) := (Nat.mul_add q _ _).symm
  omega

private theorem zero_mem_sum_fin {G : Type u} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} (h0 : 0 ∈ A) : ∀ k : ℕ, 0 ∈ (∑ _ : Fin k, A)
  | 0 => by simp only [univ_eq_empty, sum_empty]; exact Finset.zero_mem_zero
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    exact mem_add.mpr ⟨0, zero_mem_sum_fin h0 k, 0, h0, zero_add 0⟩

/-- **`k`-fold Mann–Schnirelmann density & finite additive-basis theorem:** for the `k`-fold
Minkowski sumset `∑ _ : Fin k, A`, `σ(∑ _ : Fin k, A) ≥ min(1, k * σ(A))`, and
`Icc 0 n ⊆ ∑ _ : Fin k, A` whenever `1 ≤ q ≤ k * p`. -/
theorem mann_schnirelmann_kFold_and_cover {n k p q : ℕ} {A : Finset ℕ}
    (hA0 : 0 ∈ A) (hA : ∀ m ∈ Icc 1 n, p * m ≤ q * #(A ∩ Icc 1 m)) :
    (∀ m ∈ Icc 1 n, min q (k * p) * m ≤ q * #(((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 m)) ∧
      (1 ≤ q → q ≤ k * p → Icc 0 n ⊆ (∑ _ : Fin k, A)) := by
  have hden_k : ∀ j : ℕ, ∀ m ∈ Icc 1 n,
      min q (j * p) * m ≤ q * #(((∑ _ : Fin j, A) : Finset ℕ) ∩ Icc 1 m) := by
    intro j
    induction j with
    | zero =>
      intro m _
      simp only [zero_mul, Nat.min_zero]
      exact Nat.zero_le _
    | succ j ih =>
      intro m hm
      rw [Fin.sum_univ_castSucc]
      have hstep := mann_schnirelmann_density (zero_mem_sum_fin hA0 j) hA0 ih hA m hm
      have hmin_eq : min q (min q (j * p) + p) = min q ((j + 1) * p) := by
        rw [Nat.succ_mul]
        omega
      rwa [hmin_eq] at hstep
  refine ⟨hden_k k, fun hq1 hq_le x hx => ?_⟩
  rcases mem_Icc.mp hx with ⟨_, hxn⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem_sum_fin hA0 k
  · have hxIcc : x ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hxn⟩
    have hdx := hden_k k x hxIcc
    rw [Nat.min_eq_left hq_le] at hdx
    have hx_le : x ≤ #(((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 x) :=
      Nat.le_of_mul_le_mul_left hdx (by omega)
    have hIcc_card : #(Icc 1 x) = x := by
      rw [Nat.card_Icc]
      omega
    have heq : ((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 x = Icc 1 x :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hxx : x ∈ Icc 1 x := mem_Icc.mpr ⟨by omega, le_rfl⟩
    exact (mem_inter.mp (heq ▸ hxx)).left

private def periodicSet (d t k : ℕ) : Finset ℕ :=
  insert 0 ((Icc 1 (d * k)).filter fun x => 1 ≤ x % d ∧ x % d ≤ t)

private theorem periodicSet_density {d t k : ℕ} (ht1 : 1 ≤ t) (htd : t < d) :
    ∀ m ∈ Icc 1 (d * k), t * m ≤ d * #(periodicSet d t k ∩ Icc 1 m) := by
  intro m hmIcc
  rcases mem_Icc.mp hmIcc with ⟨hm1, hmdk⟩
  have hd_pos : 0 < d := by omega
  set qm := m / d
  set rem := m % d
  have hm_div : d * qm + rem = m := Nat.div_add_mod m d
  have hrem_lt : rem < d := Nat.mod_lt m hd_pos
  set L₁ := (Finset.range qm ×ˢ Icc 1 t).image fun p => p.fst * d + p.snd
  set L₂ := (Icc 1 (min t rem)).image fun j => qm * d + j
  have hL₁_card : #L₁ = qm * t := by
    rw [card_image_of_injOn, card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rcases mem_product.mp hp₁ with ⟨_, hj₁⟩
    rcases mem_product.mp hp₂ with ⟨_, hj₂⟩
    rcases mem_Icc.mp hj₁ with ⟨_, hj₁_le⟩
    rcases mem_Icc.mp hj₂ with ⟨_, hj₂_le⟩
    have hlt₁ : p₁.snd < d := by omega
    have hlt₂ : p₂.snd < d := by omega
    have hsnd : p₁.snd = p₂.snd := by
      have hmod := congrArg (· % d) heq
      rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
    have hfst : p₁.fst = p₂.fst := by
      rw [hsnd] at heq
      exact Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_right_cancel heq)
    exact Prod.ext hfst hsnd
  have hL₂_card : #L₂ = min t rem := by
    rw [card_image_of_injective _ (add_right_injective (qm * d)), Nat.card_Icc]
    omega
  have hdisj : Disjoint L₁ L₂ := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx₁
    obtain ⟨j, hj, heq⟩ := mem_image.mp hx₂
    rcases mem_product.mp hp with ⟨hi, hj₁⟩
    rw [mem_range] at hi
    rcases mem_Icc.mp hj₁ with ⟨_, hj₁_le⟩
    rcases mem_Icc.mp hj with ⟨hj1, _⟩
    have hle_qm : p.fst * d + p.snd ≤ qm * d :=
      (calc
        p.fst * d + p.snd < p.fst * d + d := by omega
        _ = (p.fst + 1) * d := by ring
        _ ≤ qm * d := Nat.mul_le_mul_right d hi).le
    omega
  have hunion_sub : L₁ ∪ L₂ ⊆ periodicSet d t k ∩ Icc 1 m := by
    intro x hx
    rcases mem_union.mp hx with hx₁ | hx₂
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx₁
      rcases mem_product.mp hp with ⟨hi, hj⟩
      rw [mem_range] at hi
      rcases mem_Icc.mp hj with ⟨hj1, hjt⟩
      have hle_m : p.fst * d + p.snd ≤ m := by
        have hle_qm : p.fst * d + p.snd ≤ qm * d :=
          (calc
            p.fst * d + p.snd < p.fst * d + d := by omega
            _ = (p.fst + 1) * d := by ring
            _ ≤ qm * d := Nat.mul_le_mul_right d hi).le
        have hqm_comm : qm * d = d * qm := Nat.mul_comm qm d
        omega
      have hmod : (p.fst * d + p.snd) % d = p.snd := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hle_m.trans hmdk⟩, by rw [hmod]; exact ⟨hj1, hjt⟩⟩),
        mem_Icc.mpr ⟨by omega, hle_m⟩⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx₂
      rcases mem_Icc.mp hj with ⟨hj1, hjmin⟩
      have hqm_comm : qm * d = d * qm := Nat.mul_comm qm d
      have hle_m : qm * d + j ≤ m := by omega
      have hmod : (qm * d + j) % d = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hle_m.trans hmdk⟩, by rw [hmod]; exact ⟨hj1, by omega⟩⟩),
        mem_Icc.mpr ⟨by omega, hle_m⟩⟩
  have hcard_ge : qm * t + min t rem ≤ #(periodicSet d t k ∩ Icc 1 m) := by
    rw [← hL₁_card, ← hL₂_card, ← card_union_of_disjoint hdisj]
    exact card_le_card hunion_sub
  have htm_eq : t * m = d * (qm * t) + t * rem := by
    calc
      t * m = t * (d * qm + rem) := by rw [hm_div]
      _ = d * (qm * t) + t * rem := by ring
  have hrem_ineq : t * rem ≤ d * min t rem := by
    by_cases htr : t ≤ rem
    · rw [Nat.min_eq_left htr, Nat.mul_comm d t]
      exact Nat.mul_le_mul_left t hrem_lt.le
    · rw [Nat.min_eq_right (by omega)]
      exact Nat.mul_le_mul_right rem htd.le
  have hd_ge := Nat.mul_le_mul_left d hcard_ge
  rw [Nat.mul_add] at hd_ge
  omega

/-- Unit-exact periodic attainment of Mann's Schnirelmann bound at arbitrarily large `N = d * k`
for every rational pair `(r / d, s / d)` with `1 ≤ r`, `1 ≤ s`, and `r + s < d`. -/
theorem exists_mann_schnirelmann_periodic_exact {d r s k : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s < d) (hk : 1 ≤ k) :
    ∃ A B : Finset ℕ,
      0 ∈ A ∧ 0 ∈ B ∧
      (∀ m ∈ Icc 1 (d * k), r * m ≤ d * #(A ∩ Icc 1 m)) ∧
      (∀ m ∈ Icc 1 (d * k), s * m ≤ d * #(B ∩ Icc 1 m)) ∧
      d * #((A + B) ∩ Icc 1 (d * k)) = min d (r + s) * (d * k) := by
  set A := periodicSet d r k
  set B := periodicSet d s k
  have h0A : 0 ∈ A := mem_insert_self 0 _
  have h0B : 0 ∈ B := mem_insert_self 0 _
  have hdenA := periodicSet_density hr (by omega : r < d) (k := k)
  have hdenB := periodicSet_density hs (by omega : s < d) (k := k)
  refine ⟨A, B, h0A, h0B, hdenA, hdenB, ?_⟩
  have hd_pos : 0 < d := by omega
  have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd_pos (by omega)
  have hlb := mann_schnirelmann_density h0A h0B hdenA hdenB (d * k) (mem_Icc.mpr ⟨hdk_pos, le_rfl⟩)
  have hmem_mod : ∀ {t x : ℕ}, x ∈ periodicSet d t k →
      (x = 0 ∧ x % d = 0) ∨ (1 ≤ x % d ∧ x % d ≤ t) := by
    intro t x hx
    rcases mem_insert.mp hx with rfl | hxf
    · exact Or.inl ⟨rfl, Nat.zero_mod d⟩
    · exact Or.inr (mem_filter.mp hxf).right
  have hub_sub : (A + B) ∩ Icc 1 (d * k) ⊆
      (Finset.range k ×ˢ Icc 1 (r + s)).image fun p => p.fst * d + p.snd := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hxAB, hxIcc⟩
    rcases mem_Icc.mp hxIcc with ⟨hx1, hxdk⟩
    obtain ⟨a, haA, b, hbB, rfl⟩ := mem_add.mp hxAB
    have ha_mod := hmem_mod haA
    have hb_mod := hmem_mod hbB
    have hab_mod_bounds : 1 ≤ (a + b) % d ∧ (a + b) % d ≤ r + s := by
      have hsum_lt : a % d + b % d < d := by
        rcases ha_mod with ⟨_, ha0⟩ | ⟨_, har⟩ <;>
          rcases hb_mod with ⟨_, hb0⟩ | ⟨_, hbs⟩ <;> omega
      have hmod_eq : (a + b) % d = a % d + b % d := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hsum_lt]
      rw [hmod_eq]
      rcases ha_mod with ⟨rfl, ha0⟩ | ⟨ha1, har⟩ <;>
        rcases hb_mod with ⟨rfl, hb0⟩ | ⟨hb1, hbs⟩ <;> omega
    have hdiv_lt : (a + b) / d < k := by
      by_contra hge
      have hk_le : k ≤ (a + b) / d := by omega
      have hmul_le : d * k ≤ d * ((a + b) / d) := Nat.mul_le_mul_left d hk_le
      have hdiv_mod := Nat.div_add_mod (a + b) d
      omega
    refine mem_image.mpr ⟨((a + b) / d, (a + b) % d),
      mem_product.mpr ⟨mem_range.mpr hdiv_lt, mem_Icc.mpr hab_mod_bounds⟩, ?_⟩
    dsimp only
    rw [Nat.mul_comm ((a + b) / d) d, Nat.div_add_mod]
  have hub_card : #((A + B) ∩ Icc 1 (d * k)) ≤ k * (r + s) := by
    have hc := card_le_card hub_sub
    have hprod_card :
        #((Finset.range k ×ˢ Icc 1 (r + s)).image fun p => p.fst * d + p.snd) ≤
          #(Finset.range k ×ˢ Icc 1 (r + s)) := card_image_le
    have hp : #(Finset.range k ×ˢ Icc 1 (r + s)) = k * (r + s) := by
      rw [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]
    omega
  have hub : d * #((A + B) ∩ Icc 1 (d * k)) ≤ min d (r + s) * (d * k) := by
    rw [Nat.min_eq_right hrs.le]
    calc
      d * #((A + B) ∩ Icc 1 (d * k)) ≤ d * (k * (r + s)) := Nat.mul_le_mul_left d hub_card
      _ = (r + s) * (d * k) := by ring
  omega

end Cslib.Combinatorics.Additive
