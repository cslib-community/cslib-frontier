/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite Group Composition Series, Jordan–Hölder, and Permutation Composition Factors

This module formalizes core finite-group structural results used in computational group theory:

1. Prime-power subgroup existence (`p ^ t ∣ |G| ↔ ∃ H ≤ G, |H| = p ^ t`) and solvability of finite
   `p`-groups.
2. Finite group composition series (`GroupCompositionSeries`), existence, order factorization
   `∏ i, |factor i| = |G|`, length bound `len ≤ log₂ |G|`, and the Jordan–Hölder uniqueness theorem.
3. Faithful permutation embeddings of composition factors of subgroups of `Equiv.Perm (Fin k)` back
   into `Equiv.Perm (Fin k)` (Holt's embedding), together with the canonical multiplication-table
   group presentation of size `|S|²`.

## Main definitions

* `Cslib.Group.CompositionSeries.GroupCompositionSeries`: finite normal chains with simple
  successive quotients.
* `Cslib.Group.CompositionSeries.mulTableRelators`: multiplication-table presentation relators.

## Main results

* `Cslib.Group.CompositionSeries.prime_pow_dvd_natCard_iff_exists_subgroup`: prime-power
  divisibility characterization via subgroups.
* `Cslib.Group.CompositionSeries.isSolvable_of_natCard_eq_prime_pow`: finite `p`-groups are
  solvable.
* `Cslib.Group.CompositionSeries.GroupCompositionSeries.exists_groupCompositionSeries`,
  `Cslib.Group.CompositionSeries.GroupCompositionSeries.jordan_holder_groupCompositionSeries`:
  existence and Jordan–Hölder uniqueness of composition series for finite groups.
* `Cslib.Group.CompositionSeries.exists_injective_perm_of_compositionFactor_perm`: every
  composition factor of a subgroup of `Sym(k)` embeds faithfully into `Sym(k)`.
* `Cslib.Group.CompositionSeries.mulTablePresentedGroupEquiv`,
  `Cslib.Group.CompositionSeries.ncard_mulTableRelators_le`: multiplication-table presentation
  isomorphism and relator count bound.
-/

public section

namespace Cslib.Group.CompositionSeries

open scoped BigOperators Pointwise
open Finset

/-! ### Prime-power subgroups and solvability of `p`-groups -/

section PrimePowerSubgroups

universe u

variable {G : Type u} [Group G] [Finite G]

/-- For any finite group `G` and any prime power
`p ^ t` (`p` prime), `p ^ t` divides `|G|` if and only if `G` has a subgroup of order `p ^ t`. -/
theorem prime_pow_dvd_natCard_iff_exists_subgroup {p : ℕ} (hp : p.Prime) (t : ℕ) :
    p ^ t ∣ Nat.card G ↔ ∃ H : Subgroup G, Nat.card H = p ^ t := by
  constructor
  · intro hdvd
    have : Fact p.Prime := ⟨hp⟩
    exact Sylow.exists_subgroup_card_pow_prime p hdvd
  · rintro ⟨H, hH⟩
    rw [← hH]
    exact Subgroup.card_subgroup_dvd_card H

/-- Every finite group of prime-power order `p ^ t` is solvable. -/
theorem isSolvable_of_natCard_eq_prime_pow {p t : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ t) :
    Group.IsSolvable G := by
  have hP : IsPGroup p G := by
    have : Fact p.Prime := ⟨hp⟩
    exact IsPGroup.of_card hcard
  have hrec : ∀ n : ℕ, ∀ (H : Type u) [Group H] [Finite H],
      IsPGroup p H → Nat.card H = n → Group.IsSolvable H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H _ _ hPH hH
      by_cases hsub : Subsingleton H
      · exact inferInstance
      · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
        have : Fact p.Prime := ⟨hp⟩
        have hbot : ⊥ < Subgroup.center H := hPH.bot_lt_center
        have hZ_gt : 1 < Nat.card (Subgroup.center H) := by
          have hnt : Nontrivial (Subgroup.center H) := by
            have hex : ∃ z ∈ Subgroup.center H, z ≠ 1 := by
              by_contra hall
              push Not at hall
              exact hbot.ne' (eq_bot_iff.mpr hall)
            obtain ⟨z, hz, hz1⟩ := hex
            exact ⟨⟨⟨z, hz⟩, 1, fun h ↦ hz1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card
        have hQ_lt : Nat.card (H ⧸ Subgroup.center H) < n := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
          have hQpos : 0 < Nat.card (H ⧸ Subgroup.center H) := Nat.card_pos
          rw [hH] at hmul
          nlinarith
        have hQ_solv : Group.IsSolvable (H ⧸ Subgroup.center H) :=
          ih _ hQ_lt (H ⧸ Subgroup.center H) (hPH.to_quotient _) rfl
        have hZ_comm : ∀ a b : Subgroup.center H, a * b = b * a := fun a b ↦ by
          ext
          exact (Subgroup.mem_center_iff.mp a.property b.val).symm
        have hZ_solv : Group.IsSolvable (Subgroup.center H) := Group.isSolvable_of_comm hZ_comm
        exact Group.isSolvable_of_subgroup_quotient (Subgroup.center H)
  exact hrec (Nat.card G) G hP rfl

end PrimePowerSubgroups

/-! ### Composition series and the Jordan–Hölder theorem -/

section CompositionSeries

/-- A composition series of a group `G` is a chain of subgroups
`⊥ = H₀ ⊴ H₁ ⊴ ⋯ ⊴ Hₛ = ⊤` whose successive quotients `Hᵢ / Hᵢ₋₁` are simple groups. -/
structure GroupCompositionSeries (G : Type*) [Group G] where
  /-- Length `s` of the composition series. -/
  len : ℕ
  /-- Chain of subgroups `H₀, …, Hₛ`. -/
  sub : Fin (len + 1) → Subgroup G
  /-- Initial subgroup `H₀ = ⊥`. -/
  head_eq_bot : sub 0 = ⊥
  /-- Final subgroup `Hₛ = ⊤`. -/
  last_eq_top : sub (Fin.last len) = ⊤
  /-- Monotonicity `Hᵢ₋₁ ≤ Hᵢ`. -/
  step_le : ∀ i : Fin len, sub i.castSucc ≤ sub i.succ
  /-- Each `Hᵢ₋₁` is normal in `Hᵢ`. -/
  step_normal : ∀ i : Fin len, ((sub i.castSucc).subgroupOf (sub i.succ)).Normal
  /-- Each quotient `Hᵢ / Hᵢ₋₁` is a simple group. -/
  step_simple : ∀ i : Fin len,
    let _ := step_normal i
    IsSimpleGroup (sub i.succ ⧸ (sub i.castSucc).subgroupOf (sub i.succ))

namespace GroupCompositionSeries

universe u

variable {G : Type u} [Group G]

/-- The `i`-th composition factor `H_{i+1} / H_i` of a composition series. -/
@[expose] def factor (s : GroupCompositionSeries G) (i : Fin s.len) : Type _ :=
  s.sub i.succ ⧸ (s.sub i.castSucc).subgroupOf (s.sub i.succ)

/-- Group instance on each composition factor. -/
instance instGroupFactor (s : GroupCompositionSeries G) (i : Fin s.len) :
    Group (s.factor i) :=
  let _ := s.step_normal i
  inferInstanceAs (Group (s.sub i.succ ⧸ (s.sub i.castSucc).subgroupOf (s.sub i.succ)))

/-- Simplicity instance on each composition factor. -/
instance instIsSimpleGroupFactor (s : GroupCompositionSeries G) (i : Fin s.len) :
    IsSimpleGroup (s.factor i) :=
  s.step_simple i

/-- Finiteness of each composition factor when `G` is finite. -/
instance instFiniteFactor [Finite G] (s : GroupCompositionSeries G) (i : Fin s.len) :
    Finite (s.factor i) :=
  let _ := s.step_normal i
  inferInstanceAs (Finite (s.sub i.succ ⧸ (s.sub i.castSucc).subgroupOf (s.sub i.succ)))

/-- Two composition series are Jordan–Hölder equivalent if they have the same length and their
composition factors are pairwise isomorphic up to permutation. -/
def Equivalent (s₁ s₂ : GroupCompositionSeries G) : Prop :=
  ∃ e : Fin s₁.len ≃ Fin s₂.len, ∀ i : Fin s₁.len, Nonempty (s₁.factor i ≃* s₂.factor (e i))

/-- Reflexivity of Jordan–Hölder equivalence. -/
theorem Equivalent.refl (s : GroupCompositionSeries G) : s.Equivalent s :=
  ⟨Equiv.refl _, fun _ ↦ ⟨MulEquiv.refl _⟩⟩

/-- Symmetry of Jordan–Hölder equivalence. -/
theorem Equivalent.symm {s₁ s₂ : GroupCompositionSeries G} (h : s₁.Equivalent s₂) :
    s₂.Equivalent s₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun j ↦ ?_⟩
  obtain ⟨φ⟩ := he (e.symm j)
  exact ⟨(e.apply_symm_apply j ▸ φ).symm⟩

/-- Transitivity of Jordan–Hölder equivalence. -/
theorem Equivalent.trans {s₁ s₂ s₃ : GroupCompositionSeries G}
    (h₁ : s₁.Equivalent s₂) (h₂ : s₂.Equivalent s₃) : s₁.Equivalent s₃ := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun i ↦ ?_⟩
  obtain ⟨φ₁⟩ := he₁ i
  obtain ⟨φ₂⟩ := he₂ (e₁ i)
  exact ⟨φ₁.trans φ₂⟩

/-- Transport a composition series along a group isomorphism `e : G ≃* H`. -/
@[expose] def mapEquiv {H : Type*} [Group H] (e : G ≃* H) (s : GroupCompositionSeries G) :
    GroupCompositionSeries H where
  len := s.len
  sub i := (s.sub i).map e.toMonoidHom
  head_eq_bot := by rw [s.head_eq_bot, Subgroup.map_bot]
  last_eq_top := by rw [s.last_eq_top]; exact Subgroup.map_top_of_surjective _ e.surjective
  step_le i := Subgroup.map_mono (s.step_le i)
  step_normal i := by
    have _ := s.step_normal i
    constructor
    rintro ⟨x, hx⟩ hmem ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hmem ⊢
    rcases hx with ⟨x', hx', rfl⟩
    rcases hg with ⟨g', hg', rfl⟩
    rcases hmem with ⟨y', hy', hy⟩
    have hxy : x' = y' := e.injective hy.symm
    subst hxy
    have hconj : ⟨g' * x' * g'⁻¹, (s.sub i.succ).mul_mem ((s.sub i.succ).mul_mem hg' hx')
        ((s.sub i.succ).inv_mem hg')⟩ ∈ (s.sub i.castSucc).subgroupOf (s.sub i.succ) :=
      (s.step_normal i).conj_mem ⟨x', hx'⟩ hy' ⟨g', hg'⟩
    refine ⟨g' * x' * g'⁻¹, hconj, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv]
    rfl
  step_simple i := by
    have _ := s.step_normal i
    have _ := s.step_simple i
    let e_sub : s.sub i.succ ≃* (s.sub i.succ).map e.toMonoidHom :=
      e.subgroupMap (s.sub i.succ)
    have hmap : ((s.sub i.castSucc).subgroupOf (s.sub i.succ)).map e_sub.toMonoidHom =
        ((s.sub i.castSucc).map e.toMonoidHom).subgroupOf ((s.sub i.succ).map e.toMonoidHom) := by
      ext ⟨y, hy⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨⟨x, hx⟩, hx', hEq⟩
        have hval : e x = y := congrArg Subtype.val hEq
        exact ⟨x, hx', hval⟩
      · rintro ⟨x, hx', rfl⟩
        exact ⟨⟨x, s.step_le i hx'⟩, hx', rfl⟩
    have hN' : (((s.sub i.castSucc).map e.toMonoidHom).subgroupOf
        ((s.sub i.succ).map e.toMonoidHom)).Normal := by
      constructor
      rintro ⟨x, hx⟩ hmem ⟨g, hg⟩
      rw [Subgroup.mem_subgroupOf] at hmem ⊢
      rcases hx with ⟨x', hx', rfl⟩
      rcases hg with ⟨g', hg', rfl⟩
      rcases hmem with ⟨y', hy', hy⟩
      have hxy : x' = y' := e.injective hy.symm
      subst hxy
      refine ⟨g' * x' * g'⁻¹, (s.step_normal i).conj_mem ⟨x', hx'⟩ hy' ⟨g', hg'⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv]
      rfl
    exact (QuotientGroup.congr _ _ e_sub hmap).symm.isSimpleGroup

/-- Extending a composition series of a maximal proper normal subgroup `N ⊴ G` by `⊤` yields a
composition series of `G` of length `s.len + 1`. -/
private def snocTop {N : Subgroup G} [N.Normal] [IsSimpleGroup (G ⧸ N)]
    (s : GroupCompositionSeries N) : GroupCompositionSeries G where
  len := s.len + 1
  sub i := Fin.lastCases ⊤ (fun j ↦ (s.sub j).map N.subtype) i
  head_eq_bot := by
    have h0 : (0 : Fin (s.len + 1 + 1)) = Fin.castSucc 0 := Fin.ext rfl
    rw [h0, Fin.lastCases_castSucc, s.head_eq_bot, Subgroup.map_bot]
  last_eq_top := by
    rw [Fin.lastCases_last]
  step_le i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.succ_last, Fin.lastCases_last]
      exact le_top
    · rw [Fin.lastCases_castSucc, Fin.succ_castSucc, Fin.lastCases_castSucc]
      exact Subgroup.map_mono (s.step_le j)
  step_normal i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, s.last_eq_top,
        Subgroup.map_top, Subgroup.range_subtype]
      constructor
      rintro ⟨x, _⟩ hx ⟨g, _⟩
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      exact ‹N.Normal›.conj_mem x hx g
    · rw [Fin.lastCases_castSucc, Fin.succ_castSucc, Fin.lastCases_castSucc]
      have _ := s.step_normal j
      constructor
      rintro ⟨x, hx⟩ hmem ⟨g, hg⟩
      rw [Subgroup.mem_subgroupOf] at hmem ⊢
      rcases hx with ⟨x', hx', rfl⟩
      rcases hg with ⟨g', hg', rfl⟩
      rcases hmem with ⟨y', hy', hy⟩
      have hxy : x' = y' := Subtype.ext hy.symm
      subst hxy
      exact ⟨g' * x' * g'⁻¹, (s.step_normal j).conj_mem ⟨x', hx'⟩ hy' ⟨g', hg'⟩, rfl⟩
  step_simple i := by
    let f : Fin (s.len + 1 + 1) → Subgroup G :=
      Fin.lastCases ⊤ fun k ↦ (s.sub k).map N.subtype
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only
      have hlast : f (Fin.last s.len).succ = ⊤ := by
        dsimp only [f]; rw [Fin.succ_last, Fin.lastCases_last]
      have hprev : f (Fin.last s.len).castSucc = N := by
        dsimp only [f]
        rw [Fin.lastCases_castSucc, s.last_eq_top, Subgroup.map_top, Subgroup.range_subtype]
      have hN1 : ((f (Fin.last s.len).castSucc).subgroupOf (f (Fin.last s.len).succ)).Normal := by
        rw [hlast, hprev]
        constructor
        rintro ⟨x, _⟩ hx ⟨g, _⟩
        exact ‹N.Normal›.conj_mem x hx g
      have hN2 : (N.subgroupOf (⊤ : Subgroup G)).Normal := by
        constructor
        rintro ⟨x, _⟩ hx ⟨g, _⟩
        exact ‹N.Normal›.conj_mem x hx g
      let eEq := QuotientGroup.equivQuotientSubgroupOfOfEq (hAN := hN1) (hBN := hN2) hprev hlast
      let eTop : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
      have hsub : (N.subgroupOf ⊤).map eTop.toMonoidHom = N := by
        ext x
        simp [Subgroup.mem_map, Subgroup.mem_subgroupOf, eTop]
      exact (eEq.trans (QuotientGroup.congr _ _ eTop hsub)).isSimpleGroup
    · dsimp only
      have _ := s.step_normal j
      have _ := s.step_simple j
      have hsucc : f j.castSucc.succ = (s.sub j.succ).map N.subtype := by
        dsimp only [f]; rw [Fin.succ_castSucc, Fin.lastCases_castSucc]
      have hprev : f j.castSucc.castSucc = (s.sub j.castSucc).map N.subtype := by
        dsimp only [f]; rw [Fin.lastCases_castSucc]
      let eSub : s.sub j.succ ≃* (s.sub j.succ).map N.subtype :=
        MulEquiv.ofBijective
          (MonoidHom.codRestrict (N.subtype.comp (s.sub j.succ).subtype)
            ((s.sub j.succ).map N.subtype) fun x ↦ ⟨x.val, x.property, rfl⟩)
          ⟨fun ⟨a, _⟩ ⟨b, _⟩ h ↦
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : (s.sub j.succ).map N.subtype → G) h)),
            fun ⟨y, ⟨x, hx, hxy⟩⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
      have hmap : ((s.sub j.castSucc).subgroupOf (s.sub j.succ)).map eSub.toMonoidHom =
          ((s.sub j.castSucc).map N.subtype).subgroupOf ((s.sub j.succ).map N.subtype) := by
        ext ⟨y, hy⟩
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨⟨x, hx⟩, hx', hEq⟩
          exact ⟨x, hx', congrArg Subtype.val hEq⟩
        · rintro ⟨x, hx', rfl⟩
          exact ⟨⟨x, s.step_le j hx'⟩, hx', rfl⟩
      have hN1 : (((s.sub j.castSucc).map N.subtype).subgroupOf
          ((s.sub j.succ).map N.subtype)).Normal := by
        constructor
        rintro ⟨x, hx⟩ hmem ⟨g, hg⟩
        rw [Subgroup.mem_subgroupOf] at hmem ⊢
        rcases hx with ⟨x', hx', rfl⟩
        rcases hg with ⟨g', hg', rfl⟩
        rcases hmem with ⟨y', hy', hy⟩
        have hxy : x' = y' := Subtype.ext hy.symm
        subst hxy
        exact ⟨g' * x' * g'⁻¹, (s.step_normal j).conj_mem ⟨x', hx'⟩ hy' ⟨g', hg'⟩, rfl⟩
      have hN2 : ((f j.castSucc.castSucc).subgroupOf (f j.castSucc.succ)).Normal := by
        rwa [hsucc, hprev]
      let eEq := QuotientGroup.equivQuotientSubgroupOfOfEq (hAN := hN2) (hBN := hN1) hprev hsucc
      exact (eEq.trans (QuotientGroup.congr _ _ eSub hmap).symm).isSimpleGroup

private theorem natCard_eq_mul_quotient_subgroupOf (H K : Subgroup G) (hHK : H ≤ K) :
    Nat.card K = Nat.card H * Nat.card (K ⧸ H.subgroupOf K) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf K)
  have h2 : Nat.card (H.subgroupOf K) = Nat.card H := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hHK x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h2, mul_comm] at h1
  exact h1

/-- The product of the orders of all composition factors equals `|G|`. -/
theorem prod_factor_natCard_eq (s : GroupCompositionSeries G) :
    ∏ i : Fin s.len, Nat.card (s.factor i) = Nat.card G := by
  have hpref : ∀ m (hm : m ≤ s.len),
      Nat.card (s.sub ⟨m, Nat.lt_succ_of_le hm⟩) =
        ∏ i : Fin m, Nat.card (s.factor ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Fin.prod_univ_zero]
      have h0 : s.sub ⟨0, Nat.succ_pos _⟩ = ⊥ := s.head_eq_bot
      rw [h0]
      exact Nat.card_unique
    | succ m ih =>
      intro hm
      have _ := s.step_normal ⟨m, hm⟩
      have hstep := natCard_eq_mul_quotient_subgroupOf
        (s.sub (Fin.castSucc ⟨m, hm⟩)) (s.sub (Fin.succ ⟨m, hm⟩))
        (s.step_le ⟨m, hm⟩)
      rw [Fin.prod_univ_castSucc]
      have hprev := ih (Nat.le_of_succ_le hm)
      have hcs : (⟨m, hm⟩ : Fin s.len).castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ :=
        Fin.ext rfl
      change Nat.card (s.sub (Fin.succ ⟨m, hm⟩)) = _
      rw [hstep, hcs, hprev]
      rfl
  have htop := hpref s.len le_rfl
  have hlast : s.sub ⟨s.len, Nat.lt_succ_self _⟩ = ⊤ := s.last_eq_top
  rw [hlast, Subgroup.card_top] at htop
  exact htop.symm

/-- Every composition factor has order at least `2`, so `2 ^ s.len ≤ |G|`. -/
theorem two_pow_len_le_natCard [Finite G] (s : GroupCompositionSeries G) :
    2 ^ s.len ≤ Nat.card G := by
  rw [← s.prod_factor_natCard_eq]
  calc 2 ^ s.len = ∏ _i : Fin s.len, 2 := by simp
    _ ≤ ∏ i : Fin s.len, Nat.card (s.factor i) := by
      refine Finset.prod_le_prod fun i _ ↦ ?_
      have _ := s.step_simple i
      exact Finite.one_lt_card

/-- The length of any composition series of a finite group `G` is at most `⌊log₂ |G|⌋`. -/
theorem len_le_log2_natCard [Finite G] (s : GroupCompositionSeries G) :
    s.len ≤ Nat.log 2 (Nat.card G) :=
  Nat.le_log_of_pow_le (by norm_num) s.two_pow_len_le_natCard

/-- A normal subgroup `N < ⊤` is maximal proper normal iff `G ⧸ N` is simple. -/
theorem isSimpleGroup_quotient_iff_maximal_normal {N : Subgroup G} [N.Normal] :
    IsSimpleGroup (G ⧸ N) ↔ N ≠ ⊤ ∧ ∀ K : Subgroup G, K.Normal → N ≤ K → K = N ∨ K = ⊤ := by
  constructor
  · intro hS
    refine ⟨?_, fun K hKN hNK ↦ ?_⟩
    · intro htop
      have hsub : Subsingleton (G ⧸ N) := by
        subst htop
        exact QuotientGroup.subsingleton_quotient_top
      exact false_of_nontrivial_of_subsingleton (G ⧸ N)
    · have hKm : (K.map (QuotientGroup.mk' N)).Normal := by
        constructor
        intro y hy g
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N g
        exact ⟨a * x * a⁻¹, hKN.conj_mem x hx a, by simp⟩
      rcases hS.eq_bot_or_eq_top_of_normal (K.map (QuotientGroup.mk' N)) with hbot | htop
      · left
        apply le_antisymm _ hNK
        intro x hx
        have hmem : QuotientGroup.mk' N x ∈ (⊥ : Subgroup (G ⧸ N)) :=
          hbot ▸ Subgroup.mem_map_of_mem _ hx
        rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
        exact hmem
      · right
        rw [eq_top_iff]
        intro x _
        have : QuotientGroup.mk' N x ∈ K.map (QuotientGroup.mk' N) := by
          rw [htop]; trivial
        rcases this with ⟨y, hyK, hyx⟩
        have hdiv : y⁻¹ * x ∈ N := by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' N (y⁻¹ * x) = 1
          rw [map_mul, map_inv, hyx, inv_mul_cancel]
        have := K.mul_mem hyK (hNK hdiv)
        simpa using this
  · rintro ⟨hNtop, hmax⟩
    have hnt : Nontrivial (G ⧸ N) := by
      have hex : ∃ g : G, g ∉ N := by
        by_contra hall
        push Not at hall
        exact hNtop (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨g, hg⟩ := hex
      exact ⟨⟨(g : G ⧸ N), 1, fun h ↦ hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
    refine ⟨fun Q hQ ↦ ?_⟩
    let K : Subgroup G := Q.comap (QuotientGroup.mk' N)
    have hKN : K.Normal := hQ.comap _
    have hNK : N ≤ K := fun x hx ↦ by
      change QuotientGroup.mk' N x ∈ Q
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact Q.one_mem
    rcases hmax K hKN hNK with hKN_eq | hKtop
    · left
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hx : x ∈ K := hq
      rw [hKN_eq] at hx
      rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hx
    · right
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hx : x ∈ K := by rw [hKtop]; trivial
      exact hx

/-- Every finite group admits a composition series. -/
theorem exists_groupCompositionSeries [Finite G] : Nonempty (GroupCompositionSeries G) := by
  have hrec : ∀ n : ℕ, ∀ (H : Type u) [Group H] [Finite H],
      Nat.card H = n → Nonempty (GroupCompositionSeries H) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H _ _ hH
      classical
      by_cases hsub : Subsingleton H
      · refine ⟨⟨0, fun _ ↦ ⊥, rfl, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i⟩⟩
        ext x
        simp only [Subgroup.mem_bot, Subgroup.mem_top, iff_true]
        exact Subsingleton.elim x 1
      · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
        let _ : Fintype H := Fintype.ofFinite H
        let props : Finset (Subgroup H) :=
          univ.filter fun K : Subgroup H ↦ K.Normal ∧ K ≠ ⊤
        have hne : props.Nonempty := ⟨⊥, mem_filter.mpr ⟨mem_univ _, inferInstance, bot_ne_top⟩⟩
        obtain ⟨N, hNmem, hNmax⟩ := props.exists_max_image (fun K ↦ Nat.card K) hne
        have hN_norm : N.Normal := (mem_filter.mp hNmem).2.1
        have hN_ne_top : N ≠ ⊤ := (mem_filter.mp hNmem).2.2
        have hN_simple : IsSimpleGroup (H ⧸ N) := by
          rw [isSimpleGroup_quotient_iff_maximal_normal]
          refine ⟨hN_ne_top, fun K hKN hNK ↦ ?_⟩
          by_cases hKtop : K = ⊤
          · exact Or.inr hKtop
          · left
            have hKmem : K ∈ props := mem_filter.mpr ⟨mem_univ _, hKN, hKtop⟩
            have hle_card : Nat.card K ≤ Nat.card N := hNmax K hKmem
            have hle_fin : (K : Set H).ncard ≤ (N : Set H).ncard := by
              rwa [← Nat.card_coe_set_eq (K : Set H), ← Nat.card_coe_set_eq (N : Set H)]
            exact SetLike.coe_injective
              (Set.eq_of_subset_of_ncard_le hNK hle_fin (Set.toFinite _)).symm
        have hN_lt : Nat.card N < n := by
          rw [← hH]
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          have hQ_gt : 1 < Nat.card (H ⧸ N) := Finite.one_lt_card
          have hNpos : 0 < Nat.card N := Nat.card_pos
          nlinarith
        obtain ⟨sN⟩ := ih _ hN_lt N rfl
        exact ⟨sN.snocTop⟩
  exact hrec (Nat.card G) G rfl

private theorem factor_snocTop_castSucc {N : Subgroup G} [N.Normal] [IsSimpleGroup (G ⧸ N)]
    (s : GroupCompositionSeries N) (j : Fin s.len) :
    Nonempty ((s.snocTop).factor (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin s.snocTop.len) ≃*
      s.factor j) := by
  let idx : Fin s.snocTop.len := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  have _ := s.step_normal j
  have _ : ((s.snocTop.sub idx.castSucc).subgroupOf (s.snocTop.sub idx.succ)).Normal :=
    s.snocTop.step_normal idx
  let eSub : s.sub j.succ ≃* (s.sub j.succ).map N.subtype :=
    MulEquiv.ofBijective
      (MonoidHom.codRestrict (N.subtype.comp (s.sub j.succ).subtype)
        ((s.sub j.succ).map N.subtype) fun x ↦ ⟨x.val, x.property, rfl⟩)
      ⟨fun ⟨a, _⟩ ⟨b, _⟩ h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : (s.sub j.succ).map N.subtype → G) h)),
        fun ⟨y, ⟨x, hx, hxy⟩⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hmap : ((s.sub j.castSucc).subgroupOf (s.sub j.succ)).map eSub.toMonoidHom =
      ((s.sub j.castSucc).map N.subtype).subgroupOf ((s.sub j.succ).map N.subtype) := by
    ext ⟨y, hy⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨⟨x, hx⟩, hx', hEq⟩
      exact ⟨x, hx', congrArg Subtype.val hEq⟩
    · rintro ⟨x, hx', rfl⟩
      exact ⟨⟨x, s.step_le j hx'⟩, hx', rfl⟩
  have hN1 : (((s.sub j.castSucc).map N.subtype).subgroupOf
      ((s.sub j.succ).map N.subtype)).Normal := by
    constructor
    rintro ⟨x, hx⟩ hmem ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hmem ⊢
    rcases hx with ⟨x', hx', rfl⟩
    rcases hg with ⟨g', hg', rfl⟩
    rcases hmem with ⟨y', hy', hy⟩
    have hxy : x' = y' := Subtype.ext hy.symm
    subst hxy
    exact ⟨g' * x' * g'⁻¹, (s.step_normal j).conj_mem ⟨x', hx'⟩ hy' ⟨g', hg'⟩, rfl⟩
  let f : Fin (s.len + 1 + 1) → Subgroup G :=
    Fin.lastCases ⊤ fun k ↦ (s.sub k).map N.subtype
  have heq_sub : (s.snocTop).sub idx.succ = (s.sub j.succ).map N.subtype := by
    change f j.castSucc.succ = _
    dsimp only [f]
    rw [Fin.succ_castSucc, Fin.lastCases_castSucc]
  have heq_prev : (s.snocTop).sub idx.castSucc = (s.sub j.castSucc).map N.subtype := by
    change f j.castSucc.castSucc = _
    dsimp only [f]
    rw [Fin.lastCases_castSucc]
  let eEq := QuotientGroup.equivQuotientSubgroupOfOfEq
    (hAN := s.snocTop.step_normal idx) (hBN := hN1) heq_prev heq_sub
  exact ⟨eEq.trans (QuotientGroup.congr _ _ eSub hmap).symm⟩

private theorem factor_snocTop_last {N : Subgroup G} [N.Normal] [IsSimpleGroup (G ⧸ N)]
    (s : GroupCompositionSeries N) :
    Nonempty ((s.snocTop).factor (⟨s.len, Nat.lt_succ_self _⟩ : Fin s.snocTop.len) ≃*
      (G ⧸ N)) := by
  let idx : Fin s.snocTop.len := ⟨s.len, Nat.lt_succ_self _⟩
  have _ : ((s.snocTop.sub idx.castSucc).subgroupOf (s.snocTop.sub idx.succ)).Normal :=
    s.snocTop.step_normal idx
  let eTop : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have hsub : (N.subgroupOf ⊤).map eTop.toMonoidHom = N := by
    ext x
    simp [Subgroup.mem_map, Subgroup.mem_subgroupOf, eTop]
  have hN2 : (N.subgroupOf (⊤ : Subgroup G)).Normal := by
    constructor
    rintro ⟨x, _⟩ hx ⟨g, _⟩
    exact ‹N.Normal›.conj_mem x hx g
  let f : Fin (s.len + 1 + 1) → Subgroup G :=
    Fin.lastCases ⊤ fun k ↦ (s.sub k).map N.subtype
  have heq_last : (s.snocTop).sub idx.succ = ⊤ := by
    change f (Fin.last s.len).succ = ⊤
    dsimp only [f]
    rw [Fin.succ_last, Fin.lastCases_last]
  have heq_prev : (s.snocTop).sub idx.castSucc = N := by
    change f (Fin.last s.len).castSucc = N
    dsimp only [f]
    rw [Fin.lastCases_castSucc, s.last_eq_top, Subgroup.map_top, Subgroup.range_subtype]
  let eEq := QuotientGroup.equivQuotientSubgroupOfOfEq
    (hAN := s.snocTop.step_normal idx) (hBN := hN2) heq_prev heq_last
  exact ⟨eEq.trans (QuotientGroup.congr _ _ eTop hsub)⟩

private def finExtendEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun := Fin.lastCases (Fin.last n) fun j ↦ (e j).castSucc
  invFun := Fin.lastCases (Fin.last m) fun j ↦ (e.symm j).castSucc
  left_inv i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp

private theorem equiv_snocTop_of_equiv {N : Subgroup G} [N.Normal] [IsSimpleGroup (G ⧸ N)]
    {s₁ s₂ : GroupCompositionSeries N} (h : s₁.Equivalent s₂) :
    s₁.snocTop.Equivalent s₂.snocTop := by
  obtain ⟨e, he⟩ := h
  have hl1 : s₁.snocTop.len = s₁.len + 1 := rfl
  have hl2 : s₂.snocTop.len = s₂.len + 1 := rfl
  let e' : Fin s₁.snocTop.len ≃ Fin s₂.snocTop.len :=
    (finCongr hl1).trans ((finExtendEquiv e).trans (finCongr hl2).symm)
  refine ⟨e', fun idx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (finCongr hl1).symm.surjective idx
  have hei : e' ((finCongr hl1).symm i) = (finCongr hl2).symm (finExtendEquiv e i) := by
    simp [e']
  rw [hei]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hL : (finCongr hl1).symm (Fin.last s₁.len) =
        (⟨s₁.len, Nat.lt_succ_self _⟩ : Fin s₁.snocTop.len) := Fin.ext rfl
    have hR : (finCongr hl2).symm (finExtendEquiv e (Fin.last s₁.len)) =
        (⟨s₂.len, Nat.lt_succ_self _⟩ : Fin s₂.snocTop.len) := Fin.ext (by simp [finExtendEquiv])
    rw [hL, hR]
    obtain ⟨φ₁⟩ := factor_snocTop_last s₁
    obtain ⟨φ₂⟩ := factor_snocTop_last s₂
    exact ⟨φ₁.trans φ₂.symm⟩
  · have hL : (finCongr hl1).symm j.castSucc =
        (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin s₁.snocTop.len) := Fin.ext rfl
    have hR : (finCongr hl2).symm (finExtendEquiv e j.castSucc) =
        (⟨(e j).val, Nat.lt_succ_of_lt (e j).isLt⟩ : Fin s₂.snocTop.len) :=
      Fin.ext (by simp [finExtendEquiv])
    rw [hL, hR]
    obtain ⟨φ₁⟩ := factor_snocTop_castSucc s₁ j
    obtain ⟨φ⟩ := he j
    obtain ⟨φ₂⟩ := factor_snocTop_castSucc s₂ (e j)
    exact ⟨(φ₁.trans φ).trans φ₂.symm⟩

/-- Truncating a nonempty composition series `s` of `G` produces a composition series of its
penultimate maximal normal subgroup `s.sub (Fin.castSucc (Fin.last m))`. -/
private def initSeries {m : ℕ} (s : GroupCompositionSeries G) (hlen : s.len = m + 1) :
    GroupCompositionSeries (s.sub ⟨m, by omega⟩) where
  len := m
  sub i := (s.sub ⟨i.val, by omega⟩).subgroupOf (s.sub ⟨m, by omega⟩)
  head_eq_bot := by
    have h0 : s.sub ⟨(0 : Fin (m + 1)).val, by omega⟩ = ⊥ := s.head_eq_bot
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, h0]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  last_eq_top := by
    ext ⟨x, hx⟩
    exact iff_of_true hx trivial
  step_le i := by
    intro ⟨x, hx⟩ hmem
    rw [Subgroup.mem_subgroupOf] at hmem ⊢
    exact s.step_le ⟨i.val, by omega⟩ hmem
  step_normal i := by
    have hle_m : s.sub ⟨i.val + 1, by omega⟩ ≤ s.sub ⟨m, by omega⟩ := by
      have hmono : ∀ a b (ha : a ≤ b) (hb : b ≤ s.len),
          s.sub ⟨a, by omega⟩ ≤ s.sub ⟨b, by omega⟩ := by
        intro a b hab
        induction b with
        | zero =>
          intro hb
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
          subst ha0; exact le_rfl
        | succ b ih =>
          intro hb
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)).trans
              (s.step_le ⟨b, hb⟩)
      exact hmono (i.val + 1) m i.isLt (by omega)
    have hN := s.step_normal ⟨i.val, by omega⟩
    constructor
    rintro ⟨⟨x, hxm⟩, hx⟩ hmem ⟨⟨g, hgm⟩, hg⟩
    rw [Subgroup.mem_subgroupOf] at hmem hx hg ⊢
    exact hN.conj_mem ⟨x, hx⟩ hmem ⟨g, hg⟩
  step_simple i := by
    have hle_m : s.sub ⟨i.val + 1, by omega⟩ ≤ s.sub ⟨m, by omega⟩ := by
      have hmono : ∀ a b (ha : a ≤ b) (hb : b ≤ s.len),
          s.sub ⟨a, by omega⟩ ≤ s.sub ⟨b, by omega⟩ := by
        intro a b hab
        induction b with
        | zero =>
          intro hb
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
          subst ha0; exact le_rfl
        | succ b ih =>
          intro hb
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)).trans
              (s.step_le ⟨b, hb⟩)
      exact hmono (i.val + 1) m i.isLt (by omega)
    let mFin : Fin (s.len + 1) := ⟨m, by omega⟩
    let iFin : Fin (s.len + 1) := ⟨i.val, by omega⟩
    let i1Fin : Fin (s.len + 1) := ⟨i.val + 1, by omega⟩
    have hNs : ((s.sub iFin).subgroupOf (s.sub i1Fin)).Normal := s.step_normal ⟨i.val, by omega⟩
    have hSs : IsSimpleGroup (s.sub i1Fin ⧸ (s.sub iFin).subgroupOf (s.sub i1Fin)) :=
      s.step_simple ⟨i.val, by omega⟩
    let eSub : ((s.sub i1Fin).subgroupOf (s.sub mFin)) ≃* s.sub i1Fin :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hle_m x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hmap : (((s.sub iFin).subgroupOf (s.sub mFin)).subgroupOf
        ((s.sub i1Fin).subgroupOf (s.sub mFin))).map eSub.toMonoidHom =
        (s.sub iFin).subgroupOf (s.sub i1Fin) := by
      ext ⟨y, hy⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨⟨⟨x, _⟩, _⟩, hx', hEq⟩
        have : x = y := congrArg Subtype.val hEq
        rwa [← this]
      · intro hy'
        exact ⟨⟨⟨y, hle_m hy⟩, hy⟩, hy', rfl⟩
    have hN_init : (((s.sub iFin).subgroupOf (s.sub mFin)).subgroupOf
        ((s.sub i1Fin).subgroupOf (s.sub mFin))).Normal := by
      constructor
      rintro ⟨⟨x, hxm⟩, hx⟩ hmem ⟨⟨g, hgm⟩, hg⟩
      rw [Subgroup.mem_subgroupOf] at hmem hx hg ⊢
      exact hNs.conj_mem ⟨x, hx⟩ hmem ⟨g, hg⟩
    exact (QuotientGroup.congr _ _ eSub hmap).isSimpleGroup

private theorem penultimate_normal {m : ℕ} (s : GroupCompositionSeries G) (hlen : s.len = m + 1) :
    (s.sub ⟨m, by omega⟩).Normal := by
  let mFin : Fin (s.len + 1) := ⟨m, by omega⟩
  let m1Fin : Fin (s.len + 1) := ⟨m + 1, by omega⟩
  have hN : ((s.sub mFin).subgroupOf (s.sub m1Fin)).Normal := s.step_normal ⟨m, by omega⟩
  have htop : s.sub m1Fin = ⊤ := by
    have : m1Fin = Fin.last s.len := Fin.ext (by simp [m1Fin, hlen])
    rw [this, s.last_eq_top]
  constructor
  intro x hx g
  have h1 : (⟨x, htop.symm ▸ Subgroup.mem_top x⟩ : s.sub m1Fin) ∈
      (s.sub mFin).subgroupOf (s.sub m1Fin) := hx
  exact hN.conj_mem _ h1 ⟨g, htop.symm ▸ Subgroup.mem_top g⟩

private theorem penultimate_quotient_simple {m : ℕ} (s : GroupCompositionSeries G)
    (hlen : s.len = m + 1) :
    let _ := penultimate_normal s hlen
    IsSimpleGroup (G ⧸ s.sub ⟨m, by omega⟩) := by
  let mFin : Fin (s.len + 1) := ⟨m, by omega⟩
  let m1Fin : Fin (s.len + 1) := ⟨m + 1, by omega⟩
  have _ := penultimate_normal s hlen
  have hNs : ((s.sub mFin).subgroupOf (s.sub m1Fin)).Normal := s.step_normal ⟨m, by omega⟩
  have hSs : IsSimpleGroup (s.sub m1Fin ⧸ (s.sub mFin).subgroupOf (s.sub m1Fin)) :=
    s.step_simple ⟨m, by omega⟩
  have htop : s.sub m1Fin = ⊤ := by
    have : m1Fin = Fin.last s.len := Fin.ext (by simp [m1Fin, hlen])
    rw [this, s.last_eq_top]
  let eTop : s.sub m1Fin ≃* G :=
    { toFun := Subtype.val
      invFun := fun g ↦ ⟨g, htop.symm ▸ Subgroup.mem_top g⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hmap : ((s.sub mFin).subgroupOf (s.sub m1Fin)).map eTop.toMonoidHom = s.sub mFin := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eTop]
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, htop.symm ▸ Subgroup.mem_top x⟩, hx, rfl⟩
  exact (QuotientGroup.congr _ _ eTop hmap).symm.isSimpleGroup

private theorem equivalent_initSeries_snocTop {m : ℕ} (s : GroupCompositionSeries G)
    (hlen : s.len = m + 1) :
    let _ := penultimate_normal s hlen
    let _ := penultimate_quotient_simple s hlen
    s.Equivalent (initSeries s hlen).snocTop := by
  have _ := penultimate_normal s hlen
  have _ := penultimate_quotient_simple s hlen
  have hlen' : s.len = (initSeries s hlen).snocTop.len := hlen
  refine ⟨finCongr hlen', fun i ↦ ?_⟩
  by_cases hi : i.val < m
  · let j : Fin (initSeries s hlen).len := ⟨i.val, hi⟩
    have hij : finCongr hlen' i =
        (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (initSeries s hlen).snocTop.len) := Fin.ext rfl
    rw [hij]
    obtain ⟨φ_snoc⟩ := factor_snocTop_castSucc (initSeries s hlen) j
    have hle_m : s.sub ⟨i.val + 1, by omega⟩ ≤ s.sub ⟨m, by omega⟩ := by
      have hmono : ∀ a b (ha : a ≤ b) (hb : b ≤ s.len),
          s.sub ⟨a, by omega⟩ ≤ s.sub ⟨b, by omega⟩ := by
        intro a b hab
        induction b with
        | zero =>
          intro hb; have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha0; exact le_rfl
        | succ b ih =>
          intro hb
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)).trans (s.step_le ⟨b, hb⟩)
      exact hmono (i.val + 1) m hi (by omega)
    let mFin : Fin (s.len + 1) := ⟨m, by omega⟩
    let iFin : Fin (s.len + 1) := ⟨i.val, by omega⟩
    let i1Fin : Fin (s.len + 1) := ⟨i.val + 1, by omega⟩
    have _ := s.step_normal i
    have _ : (((s.sub iFin).subgroupOf (s.sub mFin)).subgroupOf
        ((s.sub i1Fin).subgroupOf (s.sub mFin))).Normal :=
      (initSeries s hlen).step_normal j
    let eSub : ((s.sub ⟨i.val + 1, by omega⟩).subgroupOf (s.sub ⟨m, by omega⟩)) ≃* s.sub i.succ :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hle_m x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hmap : (((s.sub ⟨i.val, by omega⟩).subgroupOf (s.sub ⟨m, by omega⟩)).subgroupOf
        ((s.sub ⟨i.val + 1, by omega⟩).subgroupOf (s.sub ⟨m, by omega⟩))).map eSub.toMonoidHom =
        (s.sub i.castSucc).subgroupOf (s.sub i.succ) := by
      ext ⟨y, hy⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨⟨⟨x, _⟩, _⟩, hx', hEq⟩
        have : x = y := congrArg Subtype.val hEq
        rwa [← this]
      · intro hy'
        exact ⟨⟨⟨y, hle_m hy⟩, hy⟩, hy', rfl⟩
    exact ⟨(QuotientGroup.congr _ _ eSub hmap).symm.trans φ_snoc.symm⟩
  · have him : i.val = m := by omega
    have hij : finCongr hlen' i =
        (⟨(initSeries s hlen).len, Nat.lt_succ_self _⟩ : Fin (initSeries s hlen).snocTop.len) :=
      Fin.ext him
    rw [hij]
    obtain ⟨φ_last⟩ := factor_snocTop_last (initSeries s hlen)
    have htop : s.sub i.succ = ⊤ := by
      have : i.succ = Fin.last s.len := Fin.ext (by simp [him, hlen])
      rw [this, s.last_eq_top]
    have hprev : s.sub i.castSucc = s.sub ⟨m, by omega⟩ := by
      congr 1; exact Fin.ext him
    have _ := s.step_normal i
    let eTop : s.sub i.succ ≃* G :=
      { toFun := Subtype.val
        invFun := fun g ↦ ⟨g, htop.symm ▸ Subgroup.mem_top g⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hmap : ((s.sub i.castSucc).subgroupOf (s.sub i.succ)).map eTop.toMonoidHom =
        s.sub ⟨m, by omega⟩ := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eTop]
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; rwa [← hprev]
      · intro hx; exact ⟨⟨x, htop.symm ▸ Subgroup.mem_top x⟩, hprev.symm ▸ hx, rfl⟩
    exact ⟨(QuotientGroup.congr _ _ eTop hmap).trans φ_last.symm⟩

private theorem snocTop_snocTop_swap {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal]
    [IsSimpleGroup (G ⧸ N₁)] [IsSimpleGroup (G ⧸ N₂)]
    (hsup : N₁ ⊔ N₂ = ⊤) (t : GroupCompositionSeries (N₁ ⊓ N₂ : Subgroup G)) :
    let K₁ : Subgroup N₁ := (N₁ ⊓ N₂ : Subgroup G).subgroupOf N₁
    let K₂ : Subgroup N₂ := (N₁ ⊓ N₂ : Subgroup G).subgroupOf N₂
    have hK₁N : K₁.Normal := (inferInstance : (N₁ ⊓ N₂ : Subgroup G).Normal).subgroupOf N₁
    have hK₂N : K₂.Normal := (inferInstance : (N₁ ⊓ N₂ : Subgroup G).Normal).subgroupOf N₂
    have e₁ : (N₁ ⧸ K₁) ≃* (G ⧸ N₂) := by
      have h1 : ((N₁ ⊔ N₂ : Subgroup G) ⧸ N₂.subgroupOf (N₁ ⊔ N₂)) ≃* (G ⧸ N₂) := by
        let eT : (N₁ ⊔ N₂ : Subgroup G) ≃* G :=
          { toFun := Subtype.val
            invFun := fun g ↦ ⟨g, hsup.symm ▸ Subgroup.mem_top g⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        have hm : (N₂.subgroupOf (N₁ ⊔ N₂)).map eT.toMonoidHom = N₂ := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eT]
          exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hsup.symm ▸ Subgroup.mem_top x⟩, hx, rfl⟩⟩
        exact QuotientGroup.congr _ _ eT hm
      have h2 := QuotientGroup.quotientInfEquivProdNormalQuotient N₁ N₂
      have h3 : (N₁ ⧸ N₂.subgroupOf N₁) ≃* (N₁ ⧸ K₁) :=
        QuotientGroup.quotientMulEquivOfEq (by
          ext ⟨x, hx⟩; simp [K₁, Subgroup.mem_subgroupOf])
      exact h3.symm.trans (h2.trans h1)
    have e₂ : (N₂ ⧸ K₂) ≃* (G ⧸ N₁) := by
      have hsup' : N₂ ⊔ N₁ = ⊤ := (sup_comm (a := N₂) (b := N₁)).trans hsup
      have h1 : ((N₂ ⊔ N₁ : Subgroup G) ⧸ N₁.subgroupOf (N₂ ⊔ N₁)) ≃* (G ⧸ N₁) := by
        let eT : (N₂ ⊔ N₁ : Subgroup G) ≃* G :=
          { toFun := Subtype.val
            invFun := fun g ↦ ⟨g, hsup'.symm ▸ Subgroup.mem_top g⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        have hm : (N₁.subgroupOf (N₂ ⊔ N₁)).map eT.toMonoidHom = N₁ := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, eT]
          exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hsup'.symm ▸ Subgroup.mem_top x⟩, hx, rfl⟩⟩
        exact QuotientGroup.congr _ _ eT hm
      have h2 := QuotientGroup.quotientInfEquivProdNormalQuotient N₂ N₁
      have h3 : (N₂ ⧸ N₁.subgroupOf N₂) ≃* (N₂ ⧸ K₂) :=
        QuotientGroup.quotientMulEquivOfEq (by
          ext ⟨x, hx⟩; simp [K₂, Subgroup.mem_subgroupOf])
      exact h3.symm.trans (h2.trans h1)
    have _ : IsSimpleGroup (N₁ ⧸ K₁) := e₁.isSimpleGroup
    have _ : IsSimpleGroup (N₂ ⧸ K₂) := e₂.isSimpleGroup
    let i₁ : (N₁ ⊓ N₂ : Subgroup G) ≃* K₁ :=
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property⟩
        invFun := fun x ↦ ⟨x.val.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let i₂ : (N₁ ⊓ N₂ : Subgroup G) ≃* K₂ :=
      { toFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property⟩
        invFun := fun x ↦ ⟨x.val.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    ((t.mapEquiv i₁).snocTop).snocTop.Equivalent (((t.mapEquiv i₂).snocTop).snocTop) := by
  intro K₁ K₂ hK₁N hK₂N e₁ e₂ hS₁ hS₂ i₁ i₂
  let s1 := (t.mapEquiv i₁).snocTop.snocTop
  let s2 := (t.mapEquiv i₂).snocTop.snocTop
  have hl1 : s1.len = t.len + 1 + 1 := rfl
  have hl2 : s2.len = t.len + 1 + 1 := rfl
  let swap : Fin (t.len + 1 + 1) ≃ Fin (t.len + 1 + 1) :=
    Equiv.swap (Fin.last (t.len + 1)) (Fin.castSucc (Fin.last t.len))
  let e : Fin s1.len ≃ Fin s2.len := (finCongr hl1).trans (swap.trans (finCongr hl2).symm)
  refine ⟨e, fun idx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (finCongr hl1).symm.surjective idx
  have hek : e ((finCongr hl1).symm k) = (finCongr hl2).symm (swap k) := by
    simp [e]
  rw [hek]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · have hsw : swap (Fin.last (t.len + 1)) = (Fin.last t.len).castSucc :=
      Equiv.swap_apply_left _ _
    rw [hsw]
    let j2last : Fin (t.mapEquiv i₂).snocTop.len :=
      ⟨(t.mapEquiv i₂).len, Nat.lt_succ_self _⟩
    have hL : (finCongr hl1).symm (Fin.last (t.len + 1)) =
        (⟨(t.mapEquiv i₁).snocTop.len, Nat.lt_succ_self _⟩ : Fin s1.len) := Fin.ext rfl
    have hR : (finCongr hl2).symm (Fin.last t.len).castSucc =
        (⟨j2last.val, Nat.lt_succ_of_lt j2last.isLt⟩ : Fin s2.len) := Fin.ext rfl
    change Nonempty (s1.factor ((finCongr hl1).symm (Fin.last (t.len + 1))) ≃*
      s2.factor ((finCongr hl2).symm (Fin.last t.len).castSucc))
    rw [hL, hR]
    obtain ⟨φ₁⟩ := factor_snocTop_last (t.mapEquiv i₁).snocTop
    obtain ⟨φ₂⟩ := factor_snocTop_castSucc (t.mapEquiv i₂).snocTop j2last
    obtain ⟨φ₃⟩ := factor_snocTop_last (t.mapEquiv i₂)
    exact ⟨(φ₁.trans e₂.symm).trans (φ₃.symm.trans φ₂.symm)⟩
  · refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · have hsw : swap (Fin.last t.len).castSucc = Fin.last (t.len + 1) :=
        Equiv.swap_apply_right _ _
      rw [hsw]
      let j1last : Fin (t.mapEquiv i₁).snocTop.len :=
        ⟨(t.mapEquiv i₁).len, Nat.lt_succ_self _⟩
      have hL : (finCongr hl1).symm (Fin.last t.len).castSucc =
          (⟨j1last.val, Nat.lt_succ_of_lt j1last.isLt⟩ : Fin s1.len) := Fin.ext rfl
      have hR : (finCongr hl2).symm (Fin.last (t.len + 1)) =
          (⟨(t.mapEquiv i₂).snocTop.len, Nat.lt_succ_self _⟩ : Fin s2.len) := Fin.ext rfl
      change Nonempty (s1.factor ((finCongr hl1).symm (Fin.last t.len).castSucc) ≃*
        s2.factor ((finCongr hl2).symm (Fin.last (t.len + 1))))
      rw [hL, hR]
      obtain ⟨φ₁⟩ := factor_snocTop_castSucc (t.mapEquiv i₁).snocTop j1last
      obtain ⟨φ₂⟩ := factor_snocTop_last (t.mapEquiv i₁)
      obtain ⟨φ₃⟩ := factor_snocTop_last (t.mapEquiv i₂).snocTop
      exact ⟨(φ₁.trans (φ₂.trans e₁)).trans φ₃.symm⟩
    · have hne1 : r.castSucc.castSucc ≠ Fin.last (t.len + 1) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : r.castSucc.castSucc ≠ (Fin.last t.len).castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hsw : swap r.castSucc.castSucc = r.castSucc.castSucc :=
        Equiv.swap_apply_of_ne_of_ne hne1 hne2
      rw [hsw]
      let r1 : Fin (t.mapEquiv i₁).len := ⟨r.val, r.isLt⟩
      let r2 : Fin (t.mapEquiv i₂).len := ⟨r.val, r.isLt⟩
      let r1s : Fin (t.mapEquiv i₁).snocTop.len := ⟨r1.val, Nat.lt_succ_of_lt r1.isLt⟩
      let r2s : Fin (t.mapEquiv i₂).snocTop.len := ⟨r2.val, Nat.lt_succ_of_lt r2.isLt⟩
      have hL : (finCongr hl1).symm r.castSucc.castSucc =
          (⟨r1s.val, Nat.lt_succ_of_lt r1s.isLt⟩ : Fin s1.len) := Fin.ext rfl
      have hR : (finCongr hl2).symm r.castSucc.castSucc =
          (⟨r2s.val, Nat.lt_succ_of_lt r2s.isLt⟩ : Fin s2.len) := Fin.ext rfl
      change Nonempty (s1.factor ((finCongr hl1).symm r.castSucc.castSucc) ≃*
        s2.factor ((finCongr hl2).symm r.castSucc.castSucc))
      rw [hL, hR]
      obtain ⟨φ₁⟩ := factor_snocTop_castSucc (t.mapEquiv i₁).snocTop r1s
      obtain ⟨φ₂⟩ := factor_snocTop_castSucc (t.mapEquiv i₁) r1
      obtain ⟨φ₃⟩ := factor_snocTop_castSucc (t.mapEquiv i₂).snocTop r2s
      obtain ⟨φ₄⟩ := factor_snocTop_castSucc (t.mapEquiv i₂) r2
      have hmap_fac : ∀ {H : Type u} [Group H] (e : (N₁ ⊓ N₂ : Subgroup G) ≃* H),
          Nonempty ((t.mapEquiv e).factor ⟨r.val, r.isLt⟩ ≃* t.factor r) := fun {H} _ e ↦ by
        have _ := t.step_normal r
        have _ : (((t.sub r.castSucc).map e.toMonoidHom).subgroupOf
            ((t.sub r.succ).map e.toMonoidHom)).Normal :=
          (t.mapEquiv e).step_normal ⟨r.val, r.isLt⟩
        let eSub : t.sub r.succ ≃* (t.sub r.succ).map e.toMonoidHom := e.subgroupMap (t.sub r.succ)
        have hm : ((t.sub r.castSucc).subgroupOf (t.sub r.succ)).map eSub.toMonoidHom =
            ((t.sub r.castSucc).map e.toMonoidHom).subgroupOf
              ((t.sub r.succ).map e.toMonoidHom) := by
          ext ⟨y, hy⟩
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
          constructor
          · rintro ⟨⟨x, _⟩, hx', hEq⟩; exact ⟨x, hx', congrArg Subtype.val hEq⟩
          · rintro ⟨x, hx', rfl⟩; exact ⟨⟨x, t.step_le r hx'⟩, hx', rfl⟩
        exact ⟨(QuotientGroup.congr _ _ eSub hm).symm⟩
      obtain ⟨ψ₁⟩ := hmap_fac i₁
      obtain ⟨ψ₂⟩ := hmap_fac i₂
      exact ⟨((φ₁.trans (φ₂.trans ψ₁)).trans ψ₂.symm).trans (φ₄.symm.trans φ₃.symm)⟩

/-- **Jordan–Hölder Theorem**: any two composition series
of a finite group `G` have the same length and pairwise isomorphic composition factors up to
permutation. -/
theorem jordan_holder_groupCompositionSeries [Finite G] (s₁ s₂ : GroupCompositionSeries G) :
    s₁.Equivalent s₂ := by
  have hrec : ∀ n : ℕ, ∀ (H : Type u) [Group H] [Finite H],
      Nat.card H = n → ∀ t₁ t₂ : GroupCompositionSeries H, t₁.Equivalent t₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H _ _ hH t₁ t₂
      cases h1 : t₁.len with
      | zero =>
        cases h2 : t₂.len with
        | zero =>
          refine ⟨finCongr (by rw [h1, h2]), fun i ↦ ?_⟩
          exact absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
        | succ m₂ =>
          have hcard : Nat.card H = 1 := by
            have hp := t₁.prod_factor_natCard_eq
            have h1p : ∏ i : Fin t₁.len, Nat.card (t₁.factor i) = 1 :=
              Finset.prod_eq_one fun i _ ↦ absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
            omega
          have hpow := t₂.two_pow_len_le_natCard
          rw [h2, hcard] at hpow
          have : 2 ≤ 2 ^ (m₂ + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m₂ + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos m₂)
          omega
      | succ m₁ =>
        cases h2 : t₂.len with
        | zero =>
          have hcard : Nat.card H = 1 := by
            have hp := t₂.prod_factor_natCard_eq
            have h1p : ∏ i : Fin t₂.len, Nat.card (t₂.factor i) = 1 :=
              Finset.prod_eq_one fun i _ ↦ absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
            omega
          have hpow := t₁.two_pow_len_le_natCard
          rw [h1, hcard] at hpow
          have : 2 ≤ 2 ^ (m₁ + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m₁ + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos m₁)
          omega
        | succ m₂ =>
          let N₁ : Subgroup H := t₁.sub ⟨m₁, by omega⟩
          let N₂ : Subgroup H := t₂.sub ⟨m₂, by omega⟩
          have hN₁ : N₁.Normal := penultimate_normal t₁ h1
          have hN₂ : N₂.Normal := penultimate_normal t₂ h2
          have hS₁ : IsSimpleGroup (H ⧸ N₁) := penultimate_quotient_simple t₁ h1
          have hS₂ : IsSimpleGroup (H ⧸ N₂) := penultimate_quotient_simple t₂ h2
          have hlt₁ : Nat.card N₁ < n := by
            rw [← hH]
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N₁
            have hq : 1 < Nat.card (H ⧸ N₁) := Finite.one_lt_card
            have hp : 0 < Nat.card N₁ := Nat.card_pos
            nlinarith
          have hlt₂ : Nat.card N₂ < n := by
            rw [← hH]
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N₂
            have hq : 1 < Nat.card (H ⧸ N₂) := Finite.one_lt_card
            have hp : 0 < Nat.card N₂ := Nat.card_pos
            nlinarith
          have heq₁ : t₁.Equivalent (initSeries t₁ h1).snocTop :=
            equivalent_initSeries_snocTop t₁ h1
          have heq₂ : t₂.Equivalent (initSeries t₂ h2).snocTop :=
            equivalent_initSeries_snocTop t₂ h2
          by_cases hNN : N₁ = N₂
          · have hsame : ∀ {A B : Subgroup H} [A.Normal] [B.Normal]
                [IsSimpleGroup (H ⧸ A)] [IsSimpleGroup (H ⧸ B)],
                A = B → ∀ (a : GroupCompositionSeries A) (b : GroupCompositionSeries B),
                (∀ x y : GroupCompositionSeries A, x.Equivalent y) →
                a.snocTop.Equivalent b.snocTop := by
              rintro A _ _ _ _ _ rfl a b hall
              exact equiv_snocTop_of_equiv (hall a b)
            have hmid := hsame hNN (initSeries t₁ h1) (initSeries t₂ h2) (ih _ hlt₁ N₁ rfl)
            exact (heq₁.trans hmid).trans heq₂.symm
          · have hsup : N₁ ⊔ N₂ = ⊤ := by
              have hmax₁ := (isSimpleGroup_quotient_iff_maximal_normal (N := N₁)).mp hS₁
              have hmax₂ := (isSimpleGroup_quotient_iff_maximal_normal (N := N₂)).mp hS₂
              rcases hmax₁.2 (N₁ ⊔ N₂) (Subgroup.sup_normal N₁ N₂) le_sup_left with heq | htop
              · exfalso
                have h21 : N₂ ≤ N₁ := heq ▸ le_sup_right
                rcases hmax₂.2 N₁ hN₁ h21 with h12 | h1top
                · exact hNN h12
                · exact hmax₁.1 h1top
              · exact htop
            obtain ⟨tK⟩ := exists_groupCompositionSeries (G := (N₁ ⊓ N₂ : Subgroup H))
            let K₁ : Subgroup N₁ := (N₁ ⊓ N₂ : Subgroup H).subgroupOf N₁
            let K₂ : Subgroup N₂ := (N₁ ⊓ N₂ : Subgroup H).subgroupOf N₂
            have hK₁N : K₁.Normal := (inferInstance : (N₁ ⊓ N₂ : Subgroup H).Normal).subgroupOf N₁
            have hK₂N : K₂.Normal := (inferInstance : (N₁ ⊓ N₂ : Subgroup H).Normal).subgroupOf N₂
            have e₁ : (N₁ ⧸ K₁) ≃* (H ⧸ N₂) := by
              have h1' : ((N₁ ⊔ N₂ : Subgroup H) ⧸ N₂.subgroupOf (N₁ ⊔ N₂)) ≃* (H ⧸ N₂) := by
                let eT : (N₁ ⊔ N₂ : Subgroup H) ≃* H :=
                  { toFun := Subtype.val
                    invFun := fun g ↦ ⟨g, hsup.symm ▸ Subgroup.mem_top g⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl
                    map_mul' := fun _ _ ↦ rfl }
                have hm : (N₂.subgroupOf (N₁ ⊔ N₂)).map eT.toMonoidHom = N₂ := by
                  ext x
                  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
                    eT]
                  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy,
                    fun hx ↦ ⟨⟨x, hsup.symm ▸ Subgroup.mem_top x⟩, hx, rfl⟩⟩
                exact QuotientGroup.congr _ _ eT hm
              have h2' := QuotientGroup.quotientInfEquivProdNormalQuotient N₁ N₂
              have h3' : (N₁ ⧸ N₂.subgroupOf N₁) ≃* (N₁ ⧸ K₁) :=
                QuotientGroup.quotientMulEquivOfEq (by
                  ext ⟨x, hx⟩; simp [K₁, Subgroup.mem_subgroupOf])
              exact h3'.symm.trans (h2'.trans h1')
            have e₂ : (N₂ ⧸ K₂) ≃* (H ⧸ N₁) := by
              have hsup' : N₂ ⊔ N₁ = ⊤ := (sup_comm (a := N₂) (b := N₁)).trans hsup
              have h1' : ((N₂ ⊔ N₁ : Subgroup H) ⧸ N₁.subgroupOf (N₂ ⊔ N₁)) ≃* (H ⧸ N₁) := by
                let eT : (N₂ ⊔ N₁ : Subgroup H) ≃* H :=
                  { toFun := Subtype.val
                    invFun := fun g ↦ ⟨g, hsup'.symm ▸ Subgroup.mem_top g⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl
                    map_mul' := fun _ _ ↦ rfl }
                have hm : (N₁.subgroupOf (N₂ ⊔ N₁)).map eT.toMonoidHom = N₁ := by
                  ext x
                  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
                    eT]
                  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy,
                    fun hx ↦ ⟨⟨x, hsup'.symm ▸ Subgroup.mem_top x⟩, hx, rfl⟩⟩
                exact QuotientGroup.congr _ _ eT hm
              have h2' := QuotientGroup.quotientInfEquivProdNormalQuotient N₂ N₁
              have h3' : (N₂ ⧸ N₁.subgroupOf N₂) ≃* (N₂ ⧸ K₂) :=
                QuotientGroup.quotientMulEquivOfEq (by
                  ext ⟨x, hx⟩; simp [K₂, Subgroup.mem_subgroupOf])
              exact h3'.symm.trans (h2'.trans h1')
            have _ : IsSimpleGroup (N₁ ⧸ K₁) := e₁.isSimpleGroup
            have _ : IsSimpleGroup (N₂ ⧸ K₂) := e₂.isSimpleGroup
            let i₁ : (N₁ ⊓ N₂ : Subgroup H) ≃* K₁ :=
              { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property⟩
                invFun := fun x ↦ ⟨x.val.val, x.property⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_mul' := fun _ _ ↦ rfl }
            let i₂ : (N₁ ⊓ N₂ : Subgroup H) ≃* K₂ :=
              { toFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property⟩
                invFun := fun x ↦ ⟨x.val.val, x.property⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_mul' := fun _ _ ↦ rfl }
            have hmid₁ := ih _ hlt₁ N₁ rfl (initSeries t₁ h1) (tK.mapEquiv i₁).snocTop
            have hmid₂ := ih _ hlt₂ N₂ rfl (tK.mapEquiv i₂).snocTop (initSeries t₂ h2)
            have hswap := snocTop_snocTop_swap hsup tK
            exact (((heq₁.trans (equiv_snocTop_of_equiv hmid₁)).trans hswap).trans
              (equiv_snocTop_of_equiv hmid₂)).trans heq₂.symm
  exact hrec (Nat.card G) G rfl s₁ s₂

/-- Any two composition series of a finite group `G` have equal lengths. -/
theorem len_eq_of_finite [Finite G] (s₁ s₂ : GroupCompositionSeries G) :
    s₁.len = s₂.len := by
  obtain ⟨e, _⟩ := jordan_holder_groupCompositionSeries s₁ s₂
  simpa using Fintype.card_congr e

end GroupCompositionSeries

end CompositionSeries

/-! ### Permutation composition factors and multiplication-table presentations -/

section PermCompositionFactors

/-- Every composition factor `H₂ / H₁` of a
subgroup `G ≤ Equiv.Perm (Fin k)` admits an injective homomorphism into `Equiv.Perm (Fin k)`. -/
theorem exists_injective_perm_of_compositionFactor_perm {k : ℕ}
    (G : Subgroup (Equiv.Perm (Fin k))) {H₁ H₂ : Subgroup G}
    [hN : (H₁.subgroupOf H₂).Normal] [hS : IsSimpleGroup (H₂ ⧸ H₁.subgroupOf H₂)] :
    ∃ f : (H₂ ⧸ H₁.subgroupOf H₂) →* Equiv.Perm (Fin k), Function.Injective f := by
  classical
  let N : Subgroup H₂ := H₁.subgroupOf H₂
  let stab (j : ℕ) : Subgroup H₂ :=
    { carrier := {g : H₂ | ∀ i : Fin k, i.val < j → g.val.val i = i}
      mul_mem' := fun {a b} ha hb i hi ↦ by
        change (a.val.val * b.val.val) i = i
        rw [Equiv.Perm.mul_apply, hb i hi, ha i hi]
      one_mem' := fun i _ ↦ rfl
      inv_mem' := fun {a} ha i hi ↦ by
        change (a.val.val)⁻¹ i = i
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact (ha i hi).symm }
  let K (j : ℕ) : Subgroup H₂ := stab j ⊔ N
  have hK0 : K 0 = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact Subgroup.mem_sup_left (fun i hi ↦ absurd hi (Nat.not_lt_zero _))
  have hKk : K k = N := by
    have hsk : stab k = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply Subtype.ext
      ext i
      exact congrArg Fin.val (hg i i.isLt)
    simp [K, hsk]
  have hNtop : N ≠ ⊤ := (GroupCompositionSeries.isSimpleGroup_quotient_iff_maximal_normal.mp hS).1
  have hex : ∃ j < k, K j = ⊤ ∧ K (j + 1) ≠ ⊤ := by
    have hnotall : ¬∀ j ≤ k, K j = ⊤ := fun hall ↦ hNtop (hKk ▸ hall k le_rfl)
    push Not at hnotall
    let j0 := Nat.find hnotall
    have hj0_spec := Nat.find_spec hnotall
    have hj0_pos : 0 < j0 := by
      by_contra h0
      have hj00 : j0 = 0 := Nat.eq_zero_of_not_pos h0
      exact hj0_spec.2 (by rw [show Nat.find hnotall = 0 from hj00]; exact hK0)
    refine ⟨j0 - 1, by omega, ?_, ?_⟩
    · by_contra hne
      have := Nat.find_min hnotall (m := j0 - 1) (by omega)
      exact this ⟨by omega, hne⟩
    · rw [Nat.sub_add_cancel hj0_pos]
      exact hj0_spec.2
  obtain ⟨j, hjk, hKj, hKj1⟩ := hex
  let M : Subgroup H₂ := K (j + 1)
  let pt : Fin k := ⟨j, hjk⟩
  let qmap : {x : Fin k // j ≤ x.val} → Option (H₂ ⧸ M) := fun x ↦
    if h : ∃ a : stab j, a.val.val.val pt = x.val then
      some (QuotientGroup.mk h.choose.val)
    else none
  have hsurj : ∀ y : H₂ ⧸ M, ∃ x : {x : Fin k // j ≤ x.val}, qmap x = some y := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hg : g ∈ stab j ⊔ N := by
      have : g ∈ K j := by rw [hKj]; trivial
      exact this
    have hmul : ((stab j ⊔ N : Subgroup H₂) : Set H₂) = (stab j : Set H₂) * (N : Set H₂) :=
      Subgroup.mul_normal (stab j) N
    have hg' : g ∈ (stab j : Set H₂) * (N : Set H₂) := hmul ▸ hg
    rcases hg' with ⟨a, ha, n, hn, rfl⟩
    have hge : j ≤ (a.val.val pt).val := by
      by_contra hlt
      push Not at hlt
      have hfix := ha (a.val.val pt) hlt
      have hpt : pt = a.val.val pt := a.val.val.injective hfix.symm
      have : j = (a.val.val pt).val := congrArg Fin.val hpt
      omega
    refine ⟨⟨a.val.val pt, hge⟩, ?_⟩
    have hex_a : ∃ a' : stab j, a'.val.val.val pt = a.val.val pt := ⟨⟨a, ha⟩, rfl⟩
    simp only [qmap, dite_eq_left hex_a, Option.some.injEq]
    rw [QuotientGroup.eq]
    have hdiff : hex_a.choose.val⁻¹ * a ∈ stab (j + 1) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · change (hex_a.choose.val.val.val⁻¹ * a.val.val) i = i
        rw [Equiv.Perm.mul_apply, ha i hlt, Equiv.Perm.inv_eq_iff_eq]
        exact (hex_a.choose.property i hlt).symm
      · have hi_pt : i = pt := Fin.ext heq
        subst hi_pt
        change (hex_a.choose.val.val.val⁻¹ * a.val.val) pt = pt
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
        exact hex_a.choose_spec.symm
    have hM1 : hex_a.choose.val⁻¹ * a ∈ M := Subgroup.mem_sup_left hdiff
    have hM2 : n ∈ M := Subgroup.mem_sup_right hn
    simpa [mul_assoc] using M.mul_mem hM1 hM2
  have hcard_le : Fintype.card (H₂ ⧸ M) ≤ k := by
    let f : (H₂ ⧸ M) → {x : Fin k // j ≤ x.val} := fun y ↦ (hsurj y).choose
    have hf_inj : Function.Injective f := by
      intro y₁ y₂ hEq
      have h1 := (hsurj y₁).choose_spec
      have h2 := (hsurj y₂).choose_spec
      change qmap (f y₁) = some y₁ at h1
      change qmap (f y₂) = some y₂ at h2
      rw [hEq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    calc Fintype.card (H₂ ⧸ M)
        ≤ Fintype.card {x : Fin k // j ≤ x.val} := Fintype.card_le_of_injective f hf_inj
      _ ≤ Fintype.card (Fin k) := Fintype.card_subtype_le _
      _ = k := Fintype.card_fin k
  let act : H₂ →* Equiv.Perm (H₂ ⧸ M) := MulAction.toPermHom H₂ (H₂ ⧸ M)
  have hker : act.ker = N := by
    rw [← Subgroup.normalCore_eq_ker]
    have hle : N ≤ M.normalCore :=
      Subgroup.normalCore_eq_self N ▸ Subgroup.normalCore_mono le_sup_right
    have hmax := (GroupCompositionSeries.isSimpleGroup_quotient_iff_maximal_normal.mp hS).2
    rcases hmax M.normalCore M.normalCore_normal hle with heq | htop
    · exact heq
    · exfalso
      have : (⊤ : Subgroup H₂) ≤ M := htop ▸ M.normalCore_le
      exact hKj1 (top_le_iff.mp this)
  let emb : (H₂ ⧸ M) ↪ Fin k :=
    (Fintype.equivFin (H₂ ⧸ M)).toEmbedding.trans (Fin.castLEEmb hcard_le)
  let extPerm : Equiv.Perm (H₂ ⧸ M) →* Equiv.Perm (Fin k) :=
    Equiv.Perm.viaEmbeddingHom emb
  have hext_inj : Function.Injective extPerm := Equiv.Perm.viaEmbeddingHom_injective emb
  let liftHom : (H₂ ⧸ N) →* Equiv.Perm (H₂ ⧸ M) :=
    QuotientGroup.lift N act (fun x hx ↦ MonoidHom.mem_ker.mp (hker.symm ▸ hx))
  have hlift_inj : Function.Injective liftHom := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff, ← hker, MonoidHom.mem_ker]
    exact hq
  exact ⟨extPerm.comp liftHom, hext_inj.comp hlift_inj⟩

/-- The multiplication-table
relators `a * b * (a * b)⁻¹` over a group `S`. -/
def mulTableRelators (S : Type*) [Group S] : Set (FreeGroup S) :=
  {r | ∃ a b : S, r = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of (a * b))⁻¹}

/-- Every group `S` is isomorphic to the presented group with generator set `S` and
multiplication-table relators `mulTableRelators S`. -/
def mulTablePresentedGroupEquiv (S : Type*) [Group S] :
    PresentedGroup (mulTableRelators S) ≃* S := by
  have hrels : ∀ r ∈ mulTableRelators S, FreeGroup.lift (id : S → S) r = 1 := by
    rintro r ⟨a, b, rfl⟩
    simp [map_mul, map_inv]
  let toS : PresentedGroup (mulTableRelators S) →* S := PresentedGroup.toGroup hrels
  let fromS : S → PresentedGroup (mulTableRelators S) := PresentedGroup.of
  have hmul_of (a b : S) : fromS a * fromS b = fromS (a * b) := by
    have hmem : FreeGroup.of a * FreeGroup.of b * (FreeGroup.of (a * b))⁻¹ ∈
        mulTableRelators S := ⟨a, b, rfl⟩
    have h1 : PresentedGroup.mk (mulTableRelators S)
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of (a * b))⁻¹) = 1 :=
      PresentedGroup.one_of_mem hmem
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  have hone_of : fromS 1 = 1 := by
    have := hmul_of 1 1
    simpa using this
  have hinv_of (a : S) : fromS a⁻¹ = (fromS a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [hmul_of, inv_mul_cancel, hone_of]
  refine
    { toFun := toS
      invFun := fromS
      left_inv := fun x ↦ by
        obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (mulTableRelators S) x
        induction w using FreeGroup.induction_on with
        | one => simp [toS, hone_of]
        | of a =>
          change fromS (toS (PresentedGroup.of a)) = PresentedGroup.of a
          rw [PresentedGroup.toGroup.of]
          rfl
        | inv_of a =>
          change fromS (toS (PresentedGroup.of a)⁻¹) = (PresentedGroup.of a)⁻¹
          rw [map_inv, PresentedGroup.toGroup.of, hinv_of]
          rfl
        | mul w₁ w₂ ih₁ ih₂ =>
          simp only [map_mul, ← hmul_of] at ih₁ ih₂ ⊢
          rw [ih₁, ih₂]
      right_inv := fun a ↦ PresentedGroup.toGroup.of hrels
      map_mul' := toS.map_mul }

/-- The multiplication-table relator set of a finite group `S` has cardinality at most `|S|²`. -/
theorem ncard_mulTableRelators_le (S : Type*) [Group S] [Fintype S] :
    (mulTableRelators S).ncard ≤ (Fintype.card S) ^ 2 := by
  classical
  let f : S × S → FreeGroup S :=
    fun p ↦ FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹
  have hsub : mulTableRelators S = f '' Set.univ := by
    ext r
    simp only [mulTableRelators, Set.mem_image, Set.mem_univ, true_and, Prod.exists, f, eq_comm]
    rfl
  rw [hsub]
  calc (f '' Set.univ).ncard
      ≤ (Set.univ : Set (S × S)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card (S × S) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (Fintype.card S) ^ 2 := by rw [Fintype.card_prod, sq]

end PermCompositionFactors

end Cslib.Group.CompositionSeries

