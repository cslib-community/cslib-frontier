/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weyl's Complete Reducibility, Hard Lefschetz, and Classification of `sl_2(K)`-Representations

This module proves Weyl's complete reducibility theorem, integer weight-space decomposition, Hard
Lefschetz symmetry and unimodality, and the classification of finite-dimensional irreducible
`sl_2(K)`-representations over every characteristic-zero field `K`.

## Main results

* `Cslib.Algebra.LieAndSl2.sl2Rep_weyl_lefschetz_and_classification`: for any finite-dimensional
  `Sl2Rep K V` over `[CharZero K]`, establishes:
  1. Weyl's complete reducibility (every subrepresentation admits an invariant complement),
  2. full integer weight-space decomposition `⨆ w : ℤ, ρ.weightSpace w = ⊤`,
  3. Hard Lefschetz bijectivity of `E^w : V_{-w} → V_w` and weight symmetry,
  4. injectivity of `E` on weights `≤ -1` and surjectivity on weights `≥ -1` (unimodality),
  5. classification of every nontrivial irreducible representation as isomorphic to
     `sl2StdRep K (finrank K V - 1)`.
* `Cslib.Algebra.LieAndSl2.sl2Casimir_intertwine`: intertwining invariance of `sl2Casimir` under
  `sl_2`-equivariant linear maps, reused in Clebsch–Gordan decomposition.

## Implementation notes

* Weyl's theorem is proved in two stages: first for codimension-1 subrepresentations via the
  Casimir operator (`sl2_weyl_codim_one`), and then for general subrepresentations by passing to
  the `Hom(V, W)` representation `sl2HomRep` (`sl2_weyl_complete_reducibility`).
* Weight decomposition and Hard Lefschetz are proved first on `sl2StdRep K m`
  (`sl2StdRep_lefschetz`) and then lifted to arbitrary finite-dimensional representations by
  strong induction on `finrank K V` splitting off an irreducible summand.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

universe u v w

/-! ### Restriction, quotient, `Hom`, and Casimir intertwining helpers -/

section SubrepOps

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Restricted `sl_2`-representation on a subrepresentation `W`. -/
private def sl2Restrict (ρ : Sl2Rep K V) {W : Submodule K V} (hW : ρ.IsSubrep W) :
    Sl2Rep K W where
  E := ρ.E.restrict hW.map_E
  F := ρ.F.restrict hW.map_F
  H := ρ.H.restrict hW.map_H
  comm_H_E := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_H_E v
  comm_H_F := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_H_F v
  comm_E_F := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_E_F v

/-- Quotient `sl_2`-representation on `V ⧸ W` for a subrepresentation `W`. -/
private def sl2Quot (ρ : Sl2Rep K V) {W : Submodule K V} (hW : ρ.IsSubrep W) :
    Sl2Rep K (V ⧸ W) where
  E := Submodule.mapQ W W ρ.E (fun v hv => hW.map_E v hv)
  F := Submodule.mapQ W W ρ.F (fun v hv => hW.map_F v hv)
  H := Submodule.mapQ W W ρ.H (fun v hv => hW.map_H v hv)
  comm_H_E := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.H.comp ρ.E - ρ.E.comp ρ.H) v) =
      Submodule.Quotient.mk (((2 : K) • ρ.E) v)
    rw [ρ.comm_H_E]
  comm_H_F := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.H.comp ρ.F - ρ.F.comp ρ.H) v) =
      Submodule.Quotient.mk (((-2 : K) • ρ.F) v)
    rw [ρ.comm_H_F]
  comm_E_F := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.E.comp ρ.F - ρ.F.comp ρ.E) v) =
      Submodule.Quotient.mk (ρ.H v)
    rw [ρ.comm_E_F]

/-- Any `sl_2`-equivariant linear map intertwines the Casimir operators. -/
lemma sl2Casimir_intertwine {W : Type w} [AddCommGroup W] [Module K W]
    {ρ₁ : Sl2Rep K V} {ρ₂ : Sl2Rep K W} (f : V →ₗ[K] W)
    (hE : ∀ x, f (ρ₁.E x) = ρ₂.E (f x))
    (hF : ∀ x, f (ρ₁.F x) = ρ₂.F (f x))
    (hH : ∀ x, f (ρ₁.H x) = ρ₂.H (f x)) (x : V) :
    sl2Casimir ρ₂ (f x) = f (sl2Casimir ρ₁ x) := by
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_smul, hE, hF, hH]

private lemma sl2_isSubrep_map_subtype {ρ : Sl2Rep K V} {W : Submodule K V} (hW : ρ.IsSubrep W)
    {U : Submodule K W} (hU : (sl2Restrict ρ hW).IsSubrep U) :
    ρ.IsSubrep (U.map W.subtype) :=
  ⟨by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.E w.val, hW.map_E w.val w.property⟩, hU.map_E w hw, rfl⟩,
   by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.F w.val, hW.map_F w.val w.property⟩, hU.map_F w hw, rfl⟩,
   by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.H w.val, hW.map_H w.val w.property⟩, hU.map_H w hw, rfl⟩⟩

private def actHom {W : Type w} [AddCommGroup W] [Module K W]
    (X : Module.End K V) (XW : Module.End K W) : Module.End K (V →ₗ[K] W) where
  toFun f := XW.comp f - f.comp X
  map_add' f g := by
    ext v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' c f := by
    ext v
    simp [map_smul, smul_sub]

private lemma actHom_comm {W : Type w} [AddCommGroup W] [Module K W]
    (A₁ B₁ : Module.End K V) (A₂ B₂ : Module.End K W) :
    (actHom A₁ A₂).comp (actHom B₁ B₂) - (actHom B₁ B₂).comp (actHom A₁ A₂) =
      actHom (A₁.comp B₁ - B₁.comp A₁) (A₂.comp B₂ - B₂.comp A₂) := by
  ext f v
  simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub]
  abel

private lemma actHom_smul {W : Type w} [AddCommGroup W] [Module K W]
    (c : K) (A₁ : Module.End K V) (A₂ : Module.End K W) :
    actHom (c • A₁) (c • A₂) = c • actHom A₁ A₂ := by
  ext f v
  simp [actHom, map_smul, smul_sub]

/-- Natural `sl_2`-representation on `V →ₗ[K] W` via `(X · f)(v) = X_W(f v) - f(X_V v)`. -/
private def sl2HomRep {W : Type w} [AddCommGroup W] [Module K W]
    (ρ₁ : Sl2Rep K V) (ρ₂ : Sl2Rep K W) : Sl2Rep K (V →ₗ[K] W) where
  E := actHom ρ₁.E ρ₂.E
  F := actHom ρ₁.F ρ₂.F
  H := actHom ρ₁.H ρ₂.H
  comm_H_E := by rw [actHom_comm, ρ₁.comm_H_E, ρ₂.comm_H_E, actHom_smul]
  comm_H_F := by rw [actHom_comm, ρ₁.comm_H_F, ρ₂.comm_H_F, actHom_smul]
  comm_E_F := by rw [actHom_comm, ρ₁.comm_E_F, ρ₂.comm_E_F]

end SubrepOps

/-! ### Weyl's complete reducibility theorem -/

section Weyl

variable {K : Type u} [Field K] [CharZero K]

/-- Every `1`-dimensional `sl_2(K)`-representation over `[CharZero K]` is trivial
(`E = F = H = 0`). -/
private lemma sl2_trivial_of_finrank_eq_one {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Sl2Rep K V) (h1 : Module.finrank K V = 1) :
    ρ.E = 0 ∧ ρ.F = 0 ∧ ρ.H = 0 := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨m, W, φ, _, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
  have hWdim : Module.finrank K W = m + 1 := by
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle : Module.finrank K W ≤ 1 := h1 ▸ Submodule.finrank_le W
  have hm0 : m = 0 := by omega
  subst hm0
  have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hstd0 : (sl2StdRep K 0).E = 0 ∧ (sl2StdRep K 0).F = 0 ∧ (sl2StdRep K 0).H = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      ext j
      fin_cases j
      simp
    · apply LinearMap.ext
      intro x
      ext j
      fin_cases j
      simp
    · apply LinearMap.ext
      intro x
      ext j
      fin_cases j
      simp
  refine ⟨?_, ?_, ?_⟩
  · ext v
    obtain ⟨x, hx⟩ := φ.surjective ⟨v, hWtop ▸ Submodule.mem_top⟩
    have hv : (φ x).val = v := congrArg Subtype.val hx
    rw [← hv, ← hE x, hstd0.left, LinearMap.zero_apply, map_zero]
    rfl
  · ext v
    obtain ⟨x, hx⟩ := φ.surjective ⟨v, hWtop ▸ Submodule.mem_top⟩
    have hv : (φ x).val = v := congrArg Subtype.val hx
    rw [← hv, ← hF x, hstd0.right.left, LinearMap.zero_apply, map_zero]
    rfl
  · ext v
    obtain ⟨x, hx⟩ := φ.surjective ⟨v, hWtop ▸ Submodule.mem_top⟩
    have hv : (φ x).val = v := congrArg Subtype.val hx
    rw [← hv, ← hH x, hstd0.right.right, LinearMap.zero_apply, map_zero]
    rfl

/-- Base case of codimension-1 Weyl splitting when `W ≅ sl2StdRep K m` is irreducible. -/
private lemma sl2_weyl_codim_one_irred {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Sl2Rep K V) (W : Submodule K V) (hW : ρ.IsSubrep W)
    (him_E : ∀ v : V, ρ.E v ∈ W) (him_F : ∀ v : V, ρ.F v ∈ W) (him_H : ∀ v : V, ρ.H v ∈ W)
    {m : ℕ} (φ : (Fin (m + 1) → K) ≃ₗ[K] W)
    (hE : ∀ x, (φ ((sl2StdRep K m).E x)).val = ρ.E (φ x).val)
    (hF : ∀ x, (φ ((sl2StdRep K m).F x)).val = ρ.F (φ x).val)
    (hH : ∀ x, (φ ((sl2StdRep K m).H x)).val = ρ.H (φ x).val) :
    ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  have hW_dim : Module.finrank K W = m + 1 := by
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  by_cases hm0 : m = 0
  · -- `dim W = 1`: `W` and `V/W` are both trivial, so `E = F = H = 0` on all of `V`.
    have hW_triv := sl2_trivial_of_finrank_eq_one (sl2Restrict ρ hW) (by omega)
    have hEW : ∀ w ∈ W, ρ.E w = 0 := fun w hw =>
      congrArg Subtype.val (LinearMap.congr_fun hW_triv.left ⟨w, hw⟩)
    have hFW : ∀ w ∈ W, ρ.F w = 0 := fun w hw =>
      congrArg Subtype.val (LinearMap.congr_fun hW_triv.right.left ⟨w, hw⟩)
    have hHW : ∀ w ∈ W, ρ.H w = 0 := fun w hw =>
      congrArg Subtype.val (LinearMap.congr_fun hW_triv.right.right ⟨w, hw⟩)
    have hH0 : ∀ v : V, ρ.H v = 0 := fun v => by
      have h := LinearMap.congr_fun ρ.comm_E_F v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
      rw [hEW _ (him_F v), hFW _ (him_E v), sub_self] at h
      exact h.symm
    have hE0 : ∀ v : V, ρ.E v = 0 := fun v => by
      have h := LinearMap.congr_fun ρ.comm_H_E v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
      rw [hH0 (ρ.E v), hH0 v, map_zero, sub_self] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num : (2 : K) ≠ 0)
    have hF0 : ∀ v : V, ρ.F v = 0 := fun v => by
      have h := LinearMap.congr_fun ρ.comm_H_F v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
      rw [hH0 (ρ.F v), hH0 v, map_zero, sub_self] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num : (-2 : K) ≠ 0)
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    refine ⟨U, ⟨?_, ?_, ?_⟩, hU⟩
    · intro v _
      rw [hE0 v]
      exact zero_mem U
    · intro v _
      rw [hF0 v]
      exact zero_mem U
    · intro v _
      rw [hH0 v]
      exact zero_mem U
  · -- `m ≥ 1`: Casimir acts by `c = m(m + 2) ≠ 0` on `W` and maps `V → W`.
    let C := sl2Casimir ρ
    let emb : (Fin (m + 1) → K) →ₗ[K] V := W.subtype.comp φ.toLinearMap
    have hC_W : ∀ w ∈ W, C w = (((m * (m + 2) : ℕ) : K)) • w := by
      intro w hw
      obtain ⟨x, hx⟩ := φ.surjective ⟨w, hw⟩
      have hxw : emb x = w := congrArg Subtype.val hx
      rw [← hxw, sl2Casimir_intertwine emb hE hF hH x, sl2Casimir_stdRep, map_smul]
    have hC_im : ∀ v : V, C v ∈ W := fun v => by
      simp only [C, sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      exact add_mem (W.smul_mem _ (add_mem (him_E _) (him_F _))) (him_H _)
    have hc_ne : (((m * (m + 2) : ℕ) : K)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hm0 (by omega))
    let U := LinearMap.ker C
    have hU_sub : ρ.IsSubrep U := by
      refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
      · rw [LinearMap.mem_ker] at hv ⊢
        rw [sl2Casimir_comm_E, hv, map_zero]
      · rw [LinearMap.mem_ker] at hv ⊢
        rw [sl2Casimir_comm_F, hv, map_zero]
      · rw [LinearMap.mem_ker] at hv ⊢
        rw [sl2Casimir_comm_H, hv, map_zero]
    have hcompl : IsCompl W U := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro w hwW hwU
        rw [LinearMap.mem_ker, hC_W w hwW] at hwU
        exact (smul_eq_zero.mp hwU).resolve_left hc_ne
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        rw [Submodule.mem_sup]
        let c : K := ((m * (m + 2) : ℕ) : K)
        refine ⟨c⁻¹ • C v, W.smul_mem _ (hC_im v), v - c⁻¹ • C v, ?_, add_sub_cancel _ _⟩
        rw [LinearMap.mem_ker, map_sub, map_smul, hC_W (C v) (hC_im v), smul_smul,
          inv_mul_cancel₀ hc_ne, one_smul, sub_self]
    exact ⟨U, hU_sub, hcompl⟩

/-- Codimension-1 complement in Weyl's theorem for `sl_2(K)` via the Casimir operator. -/
private lemma sl2_weyl_codim_one :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Sl2Rep K V) (W : Submodule K V),
      ρ.IsSubrep W → Module.finrank K W = d → Module.finrank K (V ⧸ W) = 1 →
      ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ W hW hd hcodim
    have hq_triv := sl2_trivial_of_finrank_eq_one (sl2Quot ρ hW) hcodim
    have him_E : ∀ v : V, ρ.E v ∈ W := fun v =>
      (Submodule.Quotient.mk_eq_zero W).mp
        (LinearMap.congr_fun hq_triv.left (Submodule.Quotient.mk v))
    have him_F : ∀ v : V, ρ.F v ∈ W := fun v =>
      (Submodule.Quotient.mk_eq_zero W).mp
        (LinearMap.congr_fun hq_triv.right.left (Submodule.Quotient.mk v))
    have him_H : ∀ v : V, ρ.H v ∈ W := fun v =>
      (Submodule.Quotient.mk_eq_zero W).mp
        (LinearMap.congr_fun hq_triv.right.right (Submodule.Quotient.mk v))
    by_cases hd0 : d = 0
    · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (hd.trans hd0)
      subst hWbot
      exact ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, isCompl_bot_top⟩
    · have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨m, W₁', φ, hW₁'_sub, hE, hF, hH⟩ :=
        sl2_exists_highest_weight_subrep (sl2Restrict ρ hW) hW_nt
      let W₁ : Submodule K V := W₁'.map W.subtype
      have hW₁_le : W₁ ≤ W := Submodule.map_subtype_le W W₁'
      have hW₁_sub : ρ.IsSubrep W₁ := sl2_isSubrep_map_subtype hW hW₁'_sub
      by_cases hW₁_eq : W₁ = W
      · -- `W` itself is irreducible `≅ sl2StdRep K m`.
        have hW₁'_top : W₁' = ⊤ := by
          rw [eq_top_iff]
          intro w _
          have hw1 : w.val ∈ W₁ := hW₁_eq.symm ▸ w.property
          rcases hw1 with ⟨w', hw', hww'⟩
          exact (Subtype.ext hww') ▸ hw'
        let φW : (Fin (m + 1) → K) ≃ₗ[K] W :=
          φ.trans ((LinearEquiv.ofEq W₁' ⊤ hW₁'_top).trans Submodule.topEquiv)
        exact sl2_weyl_codim_one_irred ρ W hW him_E him_F him_H φW
          (fun x => congrArg Subtype.val (hE x))
          (fun x => congrArg Subtype.val (hF x))
          (fun x => congrArg Subtype.val (hH x))
      · -- `W₁ < W`: pass to `V ⧸ W₁`, lift its complement `U`, and split `W₁ ⊂ U`.
        have hW₁_pos : 0 < Module.finrank K W₁ := by
          have h1 : Module.finrank K W₁ = Module.finrank K W₁' :=
            Submodule.finrank_map_subtype_eq W W₁'
          rw [h1, ← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          exact Nat.succ_pos m
        have hW₁_lt : W₁ < W := lt_of_le_of_ne hW₁_le hW₁_eq
        have hW₁_fin_lt : Module.finrank K W₁ < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hW₁_lt
        let Wq : Submodule K (V ⧸ W₁) := W.map W₁.mkQ
        have hWq_sub : (sl2Quot ρ hW₁_sub).IsSubrep Wq := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨w, hw, rfl⟩
            exact ⟨ρ.E w, hW.map_E w hw, rfl⟩
          · rintro _ ⟨w, hw, rfl⟩
            exact ⟨ρ.F w, hW.map_F w hw, rfl⟩
          · rintro _ ⟨w, hw, rfl⟩
            exact ⟨ρ.H w, hW.map_H w hw, rfl⟩
        have hWq_dim_lt : Module.finrank K Wq < d := by
          have hker : LinearMap.ker (W₁.mkQ.domRestrict W) = W₁.comap W.subtype := by
            ext ⟨w, hw⟩
            simp [Submodule.Quotient.mk_eq_zero]
          have hker_dim : Module.finrank K (W₁.comap W.subtype) = Module.finrank K W₁ := by
            have heq : (W₁.comap W.subtype).map W.subtype = W₁ := by
              rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW₁_le]
            conv_rhs => rw [← heq]
            exact (Submodule.finrank_map_subtype_eq W (W₁.comap W.subtype)).symm
          have hrn := LinearMap.finrank_range_add_finrank_ker (W₁.mkQ.domRestrict W)
          have hrg : LinearMap.range (W₁.mkQ.domRestrict W) = Wq := by
            ext x
            simp [Wq]
          rw [hrg, hker, hker_dim, hd] at hrn
          omega
        have hWq_codim : Module.finrank K ((V ⧸ W₁) ⧸ Wq) = 1 := by
          let e : ((V ⧸ W₁) ⧸ Wq) ≃ₗ[K] (V ⧸ W) :=
            Submodule.quotientQuotientEquivQuotient W₁ W hW₁_le
          rw [e.finrank_eq, hcodim]
        obtain ⟨Uq, hUq_sub, hUq_compl⟩ :=
          ih (Module.finrank K Wq) hWq_dim_lt (sl2Quot ρ hW₁_sub) Wq hWq_sub rfl hWq_codim
        let U : Submodule K V := Uq.comap W₁.mkQ
        have hU_sub : ρ.IsSubrep U :=
          ⟨fun v hv => hUq_sub.map_E _ hv, fun v hv => hUq_sub.map_F _ hv,
            fun v hv => hUq_sub.map_H _ hv⟩
        have hW₁_le_U : W₁ ≤ U := fun v hv => by
          change Submodule.Quotient.mk v ∈ Uq
          rw [(Submodule.Quotient.mk_eq_zero W₁).mpr hv]
          exact zero_mem Uq
        have hWU_top : W ⊔ U = ⊤ := by
          rw [eq_top_iff]
          intro v _
          have hq : W₁.mkQ v ∈ Wq ⊔ Uq := hUq_compl.sup_eq_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hq with ⟨_, ⟨w, hw, rfl⟩, uq, huq, heq⟩
          obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective W₁ uq
          have hdiff : v - (w + u) ∈ W₁ :=
            (Submodule.Quotient.mk_eq_zero W₁).mp (by
              change W₁.mkQ (v - (w + u)) = 0
              rw [map_sub, map_add, ← heq]
              simp [Submodule.mkQ_apply])
          have hv_eq : v = w + ((v - (w + u)) + u) := by abel
          rw [hv_eq]
          exact Submodule.mem_sup.mpr ⟨w, hw, (v - (w + u)) + u,
            add_mem (hW₁_le_U hdiff) huq, rfl⟩
        have hWU_inf : W ⊓ U = W₁ := by
          refine le_antisymm ?_ (le_inf hW₁_le hW₁_le_U)
          intro v ⟨hvW, hvU⟩
          have hq : W₁.mkQ v ∈ Wq ⊓ Uq := ⟨⟨v, hvW, rfl⟩, hvU⟩
          rw [hUq_compl.disjoint.eq_bot, Submodule.mem_bot] at hq
          exact (Submodule.Quotient.mk_eq_zero W₁).mp hq
        let W₁U : Submodule K U := W₁.comap U.subtype
        have hW₁U_sub : (sl2Restrict ρ hU_sub).IsSubrep W₁U :=
          ⟨fun u hu => hW₁_sub.map_E u.val hu, fun u hu => hW₁_sub.map_F u.val hu,
            fun u hu => hW₁_sub.map_H u.val hu⟩
        have hW₁U_dim : Module.finrank K W₁U = Module.finrank K W₁ := by
          have heq : W₁U.map U.subtype = W₁ := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW₁_le_U]
          rw [← heq, Submodule.finrank_map_subtype_eq]
        have hW₁U_codim : Module.finrank K (U ⧸ W₁U) = 1 := by
          have hrn1 := Submodule.finrank_quotient_add_finrank W
          have hrn2 := Submodule.finrank_quotient_add_finrank W₁U
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq W U
          rw [hWU_top, hWU_inf, finrank_top] at hmod
          rw [hcodim] at hrn1
          rw [hW₁U_dim] at hrn2
          omega
        obtain ⟨LU, hLU_sub, hLU_compl⟩ :=
          ih (Module.finrank K W₁) hW₁_fin_lt (sl2Restrict ρ hU_sub) W₁U hW₁U_sub hW₁U_dim
            hW₁U_codim
        let Lsub : Submodule K V := LU.map U.subtype
        have hLsub_sub : ρ.IsSubrep Lsub := sl2_isSubrep_map_subtype hU_sub hLU_sub
        refine ⟨Lsub, hLsub_sub, ?_, ?_⟩
        · rw [Submodule.disjoint_def]
          rintro v hvW ⟨u, huL, rfl⟩
          have huW₁ : u ∈ W₁U := by
            change u.val ∈ W₁
            rw [← hWU_inf]
            exact ⟨hvW, u.property⟩
          have hu0 : u = 0 := Submodule.disjoint_def.mp hLU_compl.disjoint u huW₁ huL
          rw [hu0]
          rfl
        · rw [codisjoint_iff, eq_top_iff]
          intro v _
          have hv : v ∈ W ⊔ U := hWU_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hv with ⟨w, hw, u, hu, rfl⟩
          have hu' : (⟨u, hu⟩ : U) ∈ W₁U ⊔ LU := hLU_compl.sup_eq_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hu' with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
          have heq : u = u₁.val + u₂.val := (congrArg Subtype.val hsum).symm
          rw [heq, ← add_assoc]
          exact Submodule.mem_sup.mpr ⟨w + u₁.val, add_mem hw (hW₁_le hu₁), u₂.val, ⟨u₂, hu₂, rfl⟩,
            rfl⟩

/-- Given an `sl_2(K)`-representation on `E` and a codimension-1 subrepresentation `U₀ = ker f`
cut out by a surjective functional `f : E →ₗ[K] K`, Weyl's codimension-1 lemma produces an
`sl_2`-invariant vector `x ∈ E` with `f x ≠ 0`. -/
private lemma sl2_codim_one_exists_invariant {E : Type v} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (ρ : Sl2Rep K E) (U₀ : Submodule K E) (hU₀ : ρ.IsSubrep U₀)
    (evalScal : E →ₗ[K] K) (hker : LinearMap.ker evalScal = U₀)
    (hsurj : Function.Surjective evalScal) :
    ∃ x : E, evalScal x ≠ 0 ∧ ρ.E x = 0 ∧ ρ.F x = 0 ∧ ρ.H x = 0 := by
  have hcodim1 : Module.finrank K (E ⧸ U₀) = 1 := by
    rw [← hker]
    have e := LinearMap.quotKerEquivOfSurjective evalScal hsurj
    rw [e.finrank_eq, Module.finrank_self]
  obtain ⟨L_rep, hL_sub, hL_compl⟩ :=
    sl2_weyl_codim_one (Module.finrank K U₀) ρ U₀ hU₀ rfl hcodim1
  have hL_dim : Module.finrank K L_rep = 1 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hL_compl
    have h2 := Submodule.finrank_quotient_add_finrank U₀
    rw [hcodim1] at h2
    omega
  have hL_triv := sl2_trivial_of_finrank_eq_one (sl2Restrict ρ hL_sub) hL_dim
  have hL_nt : Nontrivial L_rep := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨⟨φ₀, hφ₀_L⟩, hφ₀_ne⟩ := exists_ne (0 : L_rep)
  have hφ₀_not_U₀ : φ₀ ∉ U₀ := fun hU₀_mem =>
    hφ₀_ne (Subtype.ext (Submodule.disjoint_def.mp hL_compl.disjoint φ₀ hU₀_mem hφ₀_L))
  have hc_ne : evalScal φ₀ ≠ 0 := fun h0 => hφ₀_not_U₀ (hker ▸ h0)
  refine ⟨φ₀, hc_ne, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.left ⟨φ₀, hφ₀_L⟩)
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.right.left ⟨φ₀, hφ₀_L⟩)
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.right.right ⟨φ₀, hφ₀_L⟩)

/-- **Weyl's complete reducibility theorem for `sl_2(K)`** over every `[Field K] [CharZero K]`. -/
private lemma sl2_weyl_complete_reducibility {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Sl2Rep K V) (W : Submodule K V) (hW : ρ.IsSubrep W) :
    ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  by_cases hWbot : W = ⊥
  · subst hWbot
    exact ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, isCompl_bot_top⟩
  -- Build the `Hom(V, W)` subrepresentations `U₀ ⊂ U₁` of maps restricting to `0` / scalars on `W`.
  set ρW := sl2Restrict ρ hW
  set ρHom : Sl2Rep K (V →ₗ[K] W) := sl2HomRep ρ ρW
  let U₁ : Submodule K (V →ₗ[K] W) :=
    { carrier := {f | ∃ c : K, ∀ w : W, f w.val = c • w}
      add_mem' := by
        rintro f g ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, fun w => by simp [ha w, hb w, add_smul]⟩
      zero_mem' := ⟨0, fun w => by simp⟩
      smul_mem' := by
        rintro c f ⟨a, ha⟩
        exact ⟨c * a, fun w => by simp [ha w, mul_smul]⟩ }
  let U₀ : Submodule K U₁ :=
    { carrier := {f | ∀ w : W, f.val w.val = 0}
      add_mem' := fun hf hg w => by simp [hf w, hg w]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ hf w => by simp [hf w] }
  have hU₁_sub : ρHom.IsSubrep U₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro f ⟨c, hc⟩
      refine ⟨0, fun w => ?_⟩
      simp only [ρHom, sl2HomRep, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, zero_smul]
      have h1 : f (ρ.E w.val) = c • ρW.E w := hc (ρW.E w)
      rw [hc w, map_smul, h1, sub_self]
    · rintro f ⟨c, hc⟩
      refine ⟨0, fun w => ?_⟩
      simp only [ρHom, sl2HomRep, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, zero_smul]
      have h1 : f (ρ.F w.val) = c • ρW.F w := hc (ρW.F w)
      rw [hc w, map_smul, h1, sub_self]
    · rintro f ⟨c, hc⟩
      refine ⟨0, fun w => ?_⟩
      simp only [ρHom, sl2HomRep, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, zero_smul]
      have h1 : f (ρ.H w.val) = c • ρW.H w := hc (ρW.H w)
      rw [hc w, map_smul, h1, sub_self]
  have hU₀_sub : (sl2Restrict ρHom hU₁_sub).IsSubrep U₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf w
      change (actHom ρ.E ρW.E f.val) w.val = 0
      simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply]
      have hEw : ρ.E w.val = (ρW.E w).val := rfl
      rw [hf w, map_zero, hEw, hf (ρW.E w), sub_self]
    · intro f hf w
      change (actHom ρ.F ρW.F f.val) w.val = 0
      simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply]
      have hFw : ρ.F w.val = (ρW.F w).val := rfl
      rw [hf w, map_zero, hFw, hf (ρW.F w), sub_self]
    · intro f hf w
      change (actHom ρ.H ρW.H f.val) w.val = 0
      simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply]
      have hHw : ρ.H w.val = (ρW.H w).val := rfl
      rw [hf w, map_zero, hHw, hf (ρW.H w), sub_self]
  -- Extract the scalar functional `evalScal : U₁ →ₗ[K] K` with kernel `U₀` and find an invariant.
  obtain ⟨W_lin, hW_lin⟩ := Submodule.exists_isCompl W
  let π₀ : V →ₗ[K] W := W.projectionOnto W_lin hW_lin
  have hπ₀_mem : π₀ ∈ U₁ := ⟨1, fun w => by simp [π₀]⟩
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hWbot (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (hnone x hx))
  have hscalar : ∀ f : U₁, ∃! c : K, ∀ w : W, f.val w.val = c • w := by
    intro f
    rcases f.property with ⟨c, hc⟩
    refine ⟨c, hc, fun c' hc' => ?_⟩
    have h1 := hc ⟨w₀, hw₀_mem⟩
    have h2 := hc' ⟨w₀, hw₀_mem⟩
    rw [h1] at h2
    have hsub : (c - c') • (⟨w₀, hw₀_mem⟩ : W) = 0 := by rw [sub_smul, h2, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (fun h => hw₀_ne (congrArg Subtype.val h)))).symm
  let evalScal : U₁ →ₗ[K] K :=
    { toFun := fun f => (hscalar f).choose
      map_add' := fun f g => by
        refine ((hscalar (f + g)).unique ?_ (hscalar (f + g)).choose_spec.left).symm
        intro w
        change f.val w.val + g.val w.val = _
        rw [(hscalar f).choose_spec.left w, (hscalar g).choose_spec.left w, add_smul]
      map_smul' := fun r f => by
        refine ((hscalar (r • f)).unique ?_ (hscalar (r • f)).choose_spec.left).symm
        intro w
        change r • f.val w.val = _
        rw [(hscalar f).choose_spec.left w, smul_smul]
        rfl }
  have heval_ker : LinearMap.ker evalScal = U₀ := by
    ext f
    simp only [LinearMap.mem_ker]
    constructor
    · intro h w
      have hch : (hscalar f).choose = 0 := h
      rw [(hscalar f).choose_spec.left w, hch, zero_smul]
    · intro hf
      exact ((hscalar f).unique (fun w => by rw [hf w, zero_smul])
        (hscalar f).choose_spec.left).symm
  have heval_surj : Function.Surjective evalScal := by
    intro c
    refine ⟨c • ⟨π₀, hπ₀_mem⟩, ?_⟩
    exact ((hscalar _).unique (fun w => by simp [π₀]) (hscalar _).choose_spec.left).symm
  obtain ⟨φ₀, hc_ne, hφ₀_E0, hφ₀_F0, hφ₀_H0⟩ :=
    sl2_codim_one_exists_invariant (sl2Restrict ρHom hU₁_sub) U₀ hU₀_sub
      evalScal heval_ker heval_surj
  -- The kernel of the invariant retraction `φ₀` is the desired `sl_2`-invariant complement `U`.
  have hcomm_of_actHom : ∀ (X : Module.End K V) (XW : Module.End K W),
      actHom X XW φ₀.val = 0 → ∀ v : V, φ₀.val (X v) = XW (φ₀.val v) := fun X XW h0 v =>
    (sub_eq_zero.mp (LinearMap.congr_fun h0 v)).symm
  have hφ₀_E := hcomm_of_actHom ρ.E ρW.E (congrArg Subtype.val hφ₀_E0)
  have hφ₀_F := hcomm_of_actHom ρ.F ρW.F (congrArg Subtype.val hφ₀_F0)
  have hφ₀_H := hcomm_of_actHom ρ.H ρW.H (congrArg Subtype.val hφ₀_H0)
  let U : Submodule K V := LinearMap.ker φ₀.val
  refine ⟨U, ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [LinearMap.mem_ker] at hv ⊢
      rw [hφ₀_E, hv, map_zero]
    · rw [LinearMap.mem_ker] at hv ⊢
      rw [hφ₀_F, hv, map_zero]
    · rw [LinearMap.mem_ker] at hv ⊢
      rw [hφ₀_H, hv, map_zero]
  · rw [Submodule.disjoint_def]
    intro w hwW hwU
    rw [LinearMap.mem_ker] at hwU
    have h1 := (hscalar φ₀).choose_spec.left ⟨w, hwW⟩
    rw [hwU] at h1
    have hw0 := (smul_eq_zero.mp h1.symm).resolve_left hc_ne
    exact congrArg Subtype.val hw0
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    let c := evalScal φ₀
    refine ⟨c⁻¹ • (φ₀.val v).val, W.smul_mem _ (φ₀.val v).property, v - c⁻¹ • (φ₀.val v).val,
      ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul]
    have h1 : φ₀.val (φ₀.val v).val = c • φ₀.val v := (hscalar φ₀).choose_spec.left (φ₀.val v)
    rw [h1, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, sub_self]

/-! ### Hard Lefschetz, weight symmetry, unimodality, and classification -/

/-- Hard Lefschetz and weight-space decomposition on the standard irreducible `sl2StdRep K m`. -/
private lemma sl2StdRep_lefschetz (K : Type u) [Field K] [CharZero K] (m : ℕ) :
    (⨆ w : ℤ, (sl2StdRep K m).weightSpace w) = ⊤ ∧
    (∀ w : ℕ,
      (∀ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)),
        ((sl2StdRep K m).E ^ w) v ∈ (sl2StdRep K m).weightSpace (w : ℤ)) ∧
      (∀ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)), ((sl2StdRep K m).E ^ w) v = 0 → v = 0) ∧
      (∀ u ∈ (sl2StdRep K m).weightSpace (w : ℤ),
        ∃ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)), ((sl2StdRep K m).E ^ w) v = u)) ∧
    (∀ k : ℤ, k ≤ -1 →
      ∀ v ∈ (sl2StdRep K m).weightSpace k, (sl2StdRep K m).E v = 0 → v = 0) ∧
    (∀ k : ℤ, -1 ≤ k →
      ∀ u ∈ (sl2StdRep K m).weightSpace (k + 2),
        ∃ v ∈ (sl2StdRep K m).weightSpace k, (sl2StdRep K m).E v = u) := by
  have hsingle_wt : ∀ j : Fin (m + 1),
      Pi.single j (1 : K) ∈ (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) := by
    intro j
    rw [Sl2Rep.mem_weightSpace_iff]
    ext r
    rw [sl2StdRep_H_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r = j
    · subst hr
      simp
    · simp [hr]
  have hE_single : ∀ j : Fin (m + 1), (hj : 0 < j.val) →
      (sl2StdRep K m).E (Pi.single j (1 : K)) =
        (((j.val * (m + 1 - j.val) : ℕ) : K)) • Pi.single ⟨j.val - 1, by omega⟩ (1 : K) := by
    intro j hj
    ext r
    simp only [sl2StdRep_E_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hr : r = ⟨j.val - 1, by omega⟩
    · subst hr
      have hlt : j.val - 1 + 1 < m + 1 := by omega
      have hidx : (⟨j.val - 1 + 1, hlt⟩ : Fin (m + 1)) = j := Fin.ext (Nat.sub_add_cancel hj)
      have h1 : j.val - 1 + 1 = j.val := by omega
      have h2 : m - (j.val - 1) = m + 1 - j.val := by omega
      rw [dite_eq_left hlt, hidx, h1, h2]
      simp
    · rw [ite_eq_right hr, mul_zero]
      by_cases hlt : r.val + 1 < m + 1
      · rw [dite_eq_left hlt]
        have hne : (⟨r.val + 1, hlt⟩ : Fin (m + 1)) ≠ j := fun h =>
          hr (Fin.ext (by
            have hval := congrArg Fin.val h
            dsimp only at hval ⊢
            omega))
        rw [ite_eq_right hne, mul_zero]
      · rw [dite_eq_right hlt]
  have hE_pow_single : ∀ (a : ℕ) (j : Fin (m + 1)), (ha : a ≤ j.val) →
      ∃ c : K, c ≠ 0 ∧
        ((sl2StdRep K m).E ^ a) (Pi.single j (1 : K)) =
          c • Pi.single ⟨j.val - a, by omega⟩ (1 : K) := by
    intro a
    induction a with
    | zero =>
      intro j _
      refine ⟨1, one_ne_zero, ?_⟩
      simp
    | succ a ih =>
      intro j ha
      obtain ⟨c, hc, hstep⟩ := ih j (by omega)
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, hstep, map_smul]
      have hpos : 0 < (⟨j.val - a, by omega⟩ : Fin (m + 1)).val := by
        dsimp only
        omega
      rw [hE_single ⟨j.val - a, by omega⟩ hpos, smul_smul]
      have hpos_coef : 0 < (j.val - a) * (m + 1 - (j.val - a)) :=
        Nat.mul_pos (by omega) (by omega)
      refine ⟨c * (((j.val - a) * (m + 1 - (j.val - a)) : ℕ) : K),
        mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_coef)), ?_⟩
      congr 1
  have hwt_eq_span : ∀ j : Fin (m + 1),
      (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) = K ∙ Pi.single j (1 : K) := by
    intro j
    have hle : K ∙ Pi.single j (1 : K) ≤ (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) :=
      Submodule.span_singleton_le_iff_mem _ _ |>.mpr (hsingle_wt j)
    have hne : (Pi.single j (1 : K) : Fin (m + 1) → K) ≠ 0 := fun h =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h j)
    have hfin1 : Module.finrank K (K ∙ (Pi.single j (1 : K) : Fin (m + 1) → K)) = 1 :=
      finrank_span_singleton hne
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (hfin1.trans ((sl2StdRep_irred_and_weights K m).right.left j).symm)).symm
  -- Assemble span of weight spaces, `E^w` bijectivity, and unimodality on `sl2StdRep K m`.
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin (m + 1), x j • Pi.single j (1 : K) := by
      ext r
      simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem ((m : ℤ) - 2 * (j.val : ℤ)) (hsingle_wt j)
  · intro w
    have hmap : ∀ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)),
        ((sl2StdRep K m).E ^ w) v ∈ (sl2StdRep K m).weightSpace (w : ℤ) := by
      intro v hv
      rw [Sl2Rep.mem_weightSpace_iff] at hv ⊢
      rw [sl2_H_pow_E (sl2StdRep K m) hv w]
      congr 1
      push_cast
      ring
    refine ⟨hmap, ?_, ?_⟩
    · intro v hv hEv0
      by_cases hex : ∃ j : Fin (m + 1), -(w : ℤ) = (m : ℤ) - 2 * (j.val : ℤ)
      · rcases hex with ⟨j, hj⟩
        rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hv
        rcases hv with ⟨a, rfl⟩
        have hwj : w ≤ j.val := by omega
        obtain ⟨c, hc, hpow⟩ := hE_pow_single w j hwj
        rw [map_smul, hpow, smul_smul] at hEv0
        have ha0 : a * c = 0 := (smul_eq_zero.mp hEv0).resolve_right
          (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h ⟨j.val - w, by omega⟩))
        rw [(mul_eq_zero.mp ha0).resolve_right hc, zero_smul]
      · rw [(sl2StdRep_irred_and_weights K m).right.right (-(w : ℤ)) hex, Submodule.mem_bot] at hv
        exact hv
    · intro u hu
      by_cases hex : ∃ j : Fin (m + 1), (w : ℤ) = (m : ℤ) - 2 * (j.val : ℤ)
      · rcases hex with ⟨j, hj⟩
        rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hu
        rcases hu with ⟨a, rfl⟩
        have hjw : j.val + w < m + 1 := by omega
        let j' : Fin (m + 1) := ⟨j.val + w, hjw⟩
        have hj'_eq : -(w : ℤ) = (m : ℤ) - 2 * (j'.val : ℤ) := by
          dsimp only [j']
          omega
        obtain ⟨c, hc, hpow⟩ := hE_pow_single w j' (Nat.le_add_left w j.val)
        have hidx : (⟨j'.val - w, by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext (Nat.add_sub_cancel j.val w)
        rw [hidx] at hpow
        refine ⟨(a * c⁻¹) • Pi.single j' (1 : K),
          Submodule.smul_mem _ _ (hj'_eq ▸ hsingle_wt j'), ?_⟩
        rw [map_smul, hpow, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      · rw [(sl2StdRep_irred_and_weights K m).right.right (w : ℤ) hex, Submodule.mem_bot] at hu
        exact ⟨0, zero_mem _, by rw [map_zero, hu]⟩
  · intro k hk v hv hEv0
    by_cases hex : ∃ j : Fin (m + 1), k = (m : ℤ) - 2 * (j.val : ℤ)
    · rcases hex with ⟨j, hj⟩
      rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨a, rfl⟩
      have hj_pos : 0 < j.val := by omega
      rw [map_smul, hE_single j hj_pos, smul_smul] at hEv0
      have hpos : 0 < j.val * (m + 1 - j.val) := Nat.mul_pos hj_pos (by omega)
      have hcne : (((j.val * (m + 1 - j.val) : ℕ) : K)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      have ha0 : a * (((j.val * (m + 1 - j.val) : ℕ) : K)) = 0 :=
        (smul_eq_zero.mp hEv0).resolve_right
          (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h ⟨j.val - 1, by omega⟩))
      rw [(mul_eq_zero.mp ha0).resolve_right hcne, zero_smul]
    · rw [(sl2StdRep_irred_and_weights K m).right.right k hex, Submodule.mem_bot] at hv
      exact hv
  · intro k hk u hu
    by_cases hex : ∃ j : Fin (m + 1), k + 2 = (m : ℤ) - 2 * (j.val : ℤ)
    · rcases hex with ⟨j, hj⟩
      rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨a, rfl⟩
      have hj1 : j.val + 1 < m + 1 := by omega
      let j' : Fin (m + 1) := ⟨j.val + 1, hj1⟩
      have hj'_eq : k = (m : ℤ) - 2 * (j'.val : ℤ) := by
        dsimp only [j']
        omega
      have hpos : 0 < j'.val * (m + 1 - j'.val) :=
        Nat.mul_pos (Nat.succ_pos j.val) (Nat.sub_pos_of_lt hj1)
      have hcne : (((j'.val * (m + 1 - j'.val) : ℕ) : K)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      refine ⟨(a * (((j'.val * (m + 1 - j'.val) : ℕ) : K))⁻¹) • Pi.single j' (1 : K),
        Submodule.smul_mem _ _ (hj'_eq ▸ hsingle_wt j'), ?_⟩
      rw [map_smul, hE_single j' (Nat.succ_pos j.val), smul_smul, mul_assoc,
        inv_mul_cancel₀ hcne, mul_one]
      have hidx : (⟨j'.val - 1, by omega⟩ : Fin (m + 1)) = j :=
        Fin.ext (Nat.add_sub_cancel j.val 1)
      rw [hidx]
    · rw [(sl2StdRep_irred_and_weights K m).right.right (k + 2) hex, Submodule.mem_bot] at hu
      exact ⟨0, zero_mem _, by rw [map_zero, hu]⟩

/-- Inductive proof of weight decomposition and Hard Lefschetz by splitting off an irreducible
summand via Weyl complete reducibility. -/
private lemma sl2Rep_weight_and_lefschetz :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Sl2Rep K V), Module.finrank K V = d →
      (⨆ w : ℤ, ρ.weightSpace w) = ⊤ ∧
      (∀ w : ℕ,
        (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v ∈ ρ.weightSpace (w : ℤ)) ∧
        (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = 0 → v = 0) ∧
        (∀ u ∈ ρ.weightSpace (w : ℤ), ∃ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = u)) ∧
      (∀ k : ℤ, k ≤ -1 → ∀ v ∈ ρ.weightSpace k, ρ.E v = 0 → v = 0) ∧
      (∀ k : ℤ, -1 ≤ k →
        ∀ u ∈ ρ.weightSpace (k + 2), ∃ v ∈ ρ.weightSpace k, ρ.E v = u) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ hd
    by_cases hd0 : d = 0
    · have hsub : Subsingleton V := Module.finrank_zero_iff.mp (hd.trans hd0)
      refine ⟨Subsingleton.elim _ _, fun _ => ⟨fun _ _ => Subsingleton.elim _ _,
        fun _ _ _ => Subsingleton.elim _ _, fun u _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩,
        fun _ _ _ _ _ => Subsingleton.elim _ _,
        fun _ _ u _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩
    · -- Split `V = W ⊕ U` with `W ≅ sl2StdRep K m` via Weyl complete reducibility.
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨m, W, φ, hW_sub, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
      obtain ⟨U, hU_sub, hcompl⟩ := sl2_weyl_complete_reducibility ρ W hW_sub
      have hW_dim : Module.finrank K W = m + 1 := by
        rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hU_lt : Module.finrank K U < d := by
        have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
        omega
      obtain ⟨hU_top, hU_lef, hU_inj, hU_surj⟩ :=
        ih (Module.finrank K U) hU_lt (sl2Restrict ρ hU_sub) rfl
      obtain ⟨hS_top, hS_lef, hS_inj, hS_surj⟩ := sl2StdRep_lefschetz K m
      have hE_pow_φ : ∀ (r : ℕ) (x : Fin (m + 1) → K),
          (ρ.E ^ r) (φ x).val = (φ (((sl2StdRep K m).E ^ r) x)).val := by
        intro r
        induction r with
        | zero =>
          intro x
          simp
        | succ r ihr =>
          intro x
          rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_apply, LinearMap.comp_apply, ihr, ← hE]
      have hE_pow_U : ∀ (r : ℕ) (u : U),
          (ρ.E ^ r) u.val = (((sl2Restrict ρ hU_sub).E ^ r) u).val := by
        intro r
        induction r with
        | zero =>
          intro u
          simp
        | succ r ihr =>
          intro u
          rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_apply, LinearMap.comp_apply, ihr]
          rfl
      -- Decompose weight vectors cleanly across the direct sum `W ⊕ U`.
      have hwt_split : ∀ (w : ℤ) (v : V), v ∈ ρ.weightSpace w →
          ∃ (x : Fin (m + 1) → K) (u : U),
            v = (φ x).val + u.val ∧
            x ∈ (sl2StdRep K m).weightSpace w ∧
            u ∈ (sl2Restrict ρ hU_sub).weightSpace w := by
        intro w v hv
        have hsup : v ∈ W ⊔ U := hcompl.sup_eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hsup with ⟨w0, hw0, u0, hu0, rfl⟩
        obtain ⟨x, hx⟩ := φ.surjective ⟨w0, hw0⟩
        have hxw0 : (φ x).val = w0 := congrArg Subtype.val hx
        subst hxw0
        let u : U := ⟨u0, hu0⟩
        have hker : ρ.H ((φ x).val + u.val) = (w : K) • ((φ x).val + u.val) := by
          rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply] at hv
          exact sub_eq_zero.mp hv
        rw [map_add, smul_add] at hker
        have hdiff : ρ.H (φ x).val - (w : K) • (φ x).val = -((ρ.H u.val) - (w : K) • u.val) := by
          exact eq_neg_of_add_eq_zero_left (by
            calc (ρ.H (φ x).val - (w : K) • (φ x).val) + (ρ.H u.val - (w : K) • u.val)
                = (ρ.H (φ x).val + ρ.H u.val) - ((w : K) • (φ x).val + (w : K) • u.val) := by abel
              _ = 0 := sub_eq_zero.mpr hker)
        have hmW : ρ.H (φ x).val - (w : K) • (φ x).val ∈ W :=
          sub_mem (hW_sub.map_H _ (φ x).property) (W.smul_mem _ (φ x).property)
        have hmU : -((ρ.H u.val) - (w : K) • u.val) ∈ U :=
          U.neg_mem (sub_mem (hU_sub.map_H _ u.property) (U.smul_mem _ u.property))
        have hW0 : ρ.H (φ x).val - (w : K) • (φ x).val = 0 :=
          (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot ⟨hmW, hdiff ▸ hmU⟩)
        have hU0 : ρ.H u.val - (w : K) • u.val = 0 := by
          rw [hW0] at hdiff
          exact neg_eq_zero.mp hdiff.symm
        refine ⟨x, u, rfl, ?_, ?_⟩
        · rw [Sl2Rep.weightSpace, LinearMap.mem_ker]
          apply φ.injective
          apply Subtype.ext
          rw [map_zero, ZeroMemClass.coe_zero, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, map_sub, map_smul, Submodule.coe_sub, SetLike.val_smul, hH x]
          exact hW0
        · rw [Sl2Rep.weightSpace, LinearMap.mem_ker]
          exact Subtype.ext hU0
      have hwt_join : ∀ (w : ℤ) (x : Fin (m + 1) → K) (u : U),
          x ∈ (sl2StdRep K m).weightSpace w → u ∈ (sl2Restrict ρ hU_sub).weightSpace w →
          (φ x).val + u.val ∈ ρ.weightSpace w := by
        intro w x u hx hu
        rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply] at hx hu ⊢
        have hx' : ρ.H (φ x).val - (w : K) • (φ x).val = 0 := by
          have := congrArg (fun a => (φ a).val) hx
          rw [map_sub, map_smul, map_zero, Submodule.coe_sub, SetLike.val_smul, hH x] at this
          exact this
        have hu' : ρ.H u.val - (w : K) • u.val = 0 := congrArg Subtype.val hu
        rw [map_add, smul_add]
        calc ρ.H (φ x).val + ρ.H u.val - ((w : K) • (φ x).val + (w : K) • u.val)
            = (ρ.H (φ x).val - (w : K) • (φ x).val) + (ρ.H u.val - (w : K) • u.val) := by abel
          _ = 0 := by rw [hx', hu', add_zero]
      -- Combine the properties on `W ≅ sl2StdRep K m` and on `U`.
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eq_top_iff]
        intro v _
        rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ U) with
          ⟨w0, hw0, u0, hu0, rfl⟩
        obtain ⟨x, hx⟩ := φ.surjective ⟨w0, hw0⟩
        have hxw0 : (φ x).val = w0 := congrArg Subtype.val hx
        subst hxw0
        have hx_sup : (φ x).val ∈ ⨆ w : ℤ, ρ.weightSpace w := by
          have hx' : x ∈ ⨆ w : ℤ, (sl2StdRep K m).weightSpace w := hS_top ▸ Submodule.mem_top
          let fφ : (Fin (m + 1) → K) →ₗ[K] V := W.subtype.comp φ.toLinearMap
          have hmem : fφ x ∈ (⨆ w : ℤ, (sl2StdRep K m).weightSpace w).map fφ := ⟨x, hx', rfl⟩
          rw [Submodule.map_iSup] at hmem
          have hle : (⨆ w : ℤ, ((sl2StdRep K m).weightSpace w).map fφ) ≤
              ⨆ w : ℤ, ρ.weightSpace w := iSup_mono fun w => by
            rintro _ ⟨y, hy, rfl⟩
            simpa only [fφ, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearEquiv.coe_toLinearMap,
              ZeroMemClass.coe_zero, add_zero] using hwt_join w y 0 hy (zero_mem _)
          exact hle hmem
        have hu_sup : u0 ∈ ⨆ w : ℤ, ρ.weightSpace w := by
          have hu' : (⟨u0, hu0⟩ : U) ∈ ⨆ w : ℤ, (sl2Restrict ρ hU_sub).weightSpace w :=
            hU_top ▸ Submodule.mem_top
          have hmem : U.subtype ⟨u0, hu0⟩ ∈
              (⨆ w : ℤ, (sl2Restrict ρ hU_sub).weightSpace w).map U.subtype := ⟨⟨u0, hu0⟩, hu', rfl⟩
          rw [Submodule.map_iSup] at hmem
          have hle : (⨆ w : ℤ, ((sl2Restrict ρ hU_sub).weightSpace w).map U.subtype) ≤
              ⨆ w : ℤ, ρ.weightSpace w := iSup_mono fun w => by
            rintro _ ⟨y, hy, rfl⟩
            simpa only [Submodule.coe_subtype, map_zero, ZeroMemClass.coe_zero, zero_add] using
              hwt_join w 0 y (zero_mem _) hy
          exact hle hmem
        exact add_mem hx_sup hu_sup
      · intro w
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          rcases hwt_split (-(w : ℤ)) v hv with ⟨x, u, rfl, hx, hu⟩
          rw [map_add, hE_pow_φ, hE_pow_U]
          exact hwt_join w _ _ ((hS_lef w).left x hx) ((hU_lef w).left u hu)
        · intro v hv hEv0
          rcases hwt_split (-(w : ℤ)) v hv with ⟨x, u, rfl, hx, hu⟩
          rw [map_add, hE_pow_φ, hE_pow_U] at hEv0
          have hW0 : (φ (((sl2StdRep K m).E ^ w) x)).val = 0 := by
            have hneg : (φ (((sl2StdRep K m).E ^ w) x)).val =
                -(((sl2Restrict ρ hU_sub).E ^ w) u).val := eq_neg_of_add_eq_zero_left hEv0
            exact (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot
              ⟨(φ _).property, hneg ▸ U.neg_mem (((sl2Restrict ρ hU_sub).E ^ w) u).property⟩)
          have hU0 : (((sl2Restrict ρ hU_sub).E ^ w) u).val = 0 := by
            rw [hW0, zero_add] at hEv0
            exact hEv0
          have hx0 : x = 0 := (hS_lef w).right.left x hx
            (φ.injective (Subtype.ext (hW0.trans (congrArg Subtype.val (map_zero φ)).symm)))
          have hu0 : u = 0 := (hU_lef w).right.left u hu (Subtype.ext hU0)
          rw [hx0, hu0, map_zero]
          simp
        · intro v hv
          rcases hwt_split (w : ℤ) v hv with ⟨x, u, rfl, hx, hu⟩
          obtain ⟨x', hx', hEx'⟩ := (hS_lef w).right.right x hx
          obtain ⟨u', hu', hEu'⟩ := (hU_lef w).right.right u hu
          refine ⟨(φ x').val + u'.val, hwt_join (-(w : ℤ)) x' u' hx' hu', ?_⟩
          rw [map_add, hE_pow_φ, hE_pow_U, hEx', hEu']
      · intro k hk v hv hEv0
        rcases hwt_split k v hv with ⟨x, u, rfl, hx, hu⟩
        rw [map_add, ← hE x] at hEv0
        have hW0 : (φ ((sl2StdRep K m).E x)).val = 0 := by
          have hneg : (φ ((sl2StdRep K m).E x)).val = -(ρ.E u.val) :=
            eq_neg_of_add_eq_zero_left hEv0
          exact (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot
            ⟨(φ _).property, hneg ▸ U.neg_mem (hU_sub.map_E u.val u.property)⟩)
        have hU0 : ρ.E u.val = 0 := by
          rw [hW0, zero_add] at hEv0
          exact hEv0
        have hx0 : x = 0 := hS_inj k hk x hx
          (φ.injective (Subtype.ext (hW0.trans (congrArg Subtype.val (map_zero φ)).symm)))
        have hu0 : u = 0 := hU_inj k hk u hu (Subtype.ext hU0)
        rw [hx0, hu0, map_zero]
        simp
      · intro k hk v hv
        rcases hwt_split (k + 2) v hv with ⟨x, u, rfl, hx, hu⟩
        obtain ⟨x', hx', hEx'⟩ := hS_surj k hk x hx
        obtain ⟨u', hu', hEu'⟩ := hU_surj k hk u hu
        refine ⟨(φ x').val + u'.val, hwt_join k x' u' hx' hu', ?_⟩
        rw [map_add, ← hE x', hEx']
        congr 1
        exact congrArg Subtype.val hEu'

/-- **Complete `sl_2(K)` representation theory over every `[Field K] [CharZero K]`:** Weyl's
complete reducibility, integer weight-space decomposition, Hard Lefschetz symmetry and
unimodality, and classification of finite-dimensional irreducible representations. -/
theorem sl2Rep_weyl_lefschetz_and_classification {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Sl2Rep K V) :
    (∀ W : Submodule K V, ρ.IsSubrep W → ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U) ∧
    (⨆ w : ℤ, ρ.weightSpace w) = ⊤ ∧
    (∀ w : ℕ,
      (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v ∈ ρ.weightSpace (w : ℤ)) ∧
      (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = 0 → v = 0) ∧
      (∀ u ∈ ρ.weightSpace (w : ℤ), ∃ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = u) ∧
      Module.finrank K (ρ.weightSpace (-(w : ℤ))) = Module.finrank K (ρ.weightSpace (w : ℤ))) ∧
    (∀ k : ℤ, k ≤ -1 →
      (∀ v ∈ ρ.weightSpace k, ρ.E v = 0 → v = 0) ∧
      Module.finrank K (ρ.weightSpace k) ≤ Module.finrank K (ρ.weightSpace (k + 2))) ∧
    (∀ k : ℤ, -1 ≤ k →
      (∀ u ∈ ρ.weightSpace (k + 2), ∃ v ∈ ρ.weightSpace k, ρ.E v = u) ∧
      Module.finrank K (ρ.weightSpace (k + 2)) ≤ Module.finrank K (ρ.weightSpace k)) ∧
    ((1 ≤ Module.finrank K V ∧ ∀ W : Submodule K V, ρ.IsSubrep W → W = ⊥ ∨ W = ⊤) →
      ∃ φ : (Fin (Module.finrank K V - 1 + 1) → K) ≃ₗ[K] V,
        (∀ x, φ ((sl2StdRep K (Module.finrank K V - 1)).E x) = ρ.E (φ x)) ∧
        (∀ x, φ ((sl2StdRep K (Module.finrank K V - 1)).F x) = ρ.F (φ x)) ∧
        ∀ x, φ ((sl2StdRep K (Module.finrank K V - 1)).H x) = ρ.H (φ x)) := by
  obtain ⟨htop, hlef, hinj, hsurj⟩ :=
    sl2Rep_weight_and_lefschetz (Module.finrank K V) ρ rfl
  refine ⟨sl2_weyl_complete_reducibility ρ, htop, ?_, ?_, ?_, ?_⟩
  · -- Hard Lefschetz bijectivity and weight-space dimension symmetry.
    intro w
    rcases hlef w with ⟨hmap, hinj_w, hsurj_w⟩
    refine ⟨hmap, hinj_w, hsurj_w, ?_⟩
    let f : ρ.weightSpace (-(w : ℤ)) →ₗ[K] ρ.weightSpace (w : ℤ) :=
      { toFun := fun v => ⟨(ρ.E ^ w) v.val, hmap v.val v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hbij : Function.Bijective f := by
      refine ⟨fun a b h => Subtype.ext ?_, fun u => ?_⟩
      · have h0 : (ρ.E ^ w) (a.val - b.val) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr (congrArg Subtype.val h)
        exact sub_eq_zero.mp (hinj_w _ (sub_mem a.property b.property) h0)
      · obtain ⟨v, hv, hEv⟩ := hsurj_w u.val u.property
        exact ⟨⟨v, hv⟩, Subtype.ext hEv⟩
    exact (LinearEquiv.ofBijective f hbij).finrank_eq
  · -- Unimodality (increasing leg): `E : V_k → V_{k + 2}` is injective for `k ≤ -1`.
    intro k hk
    refine ⟨hinj k hk, ?_⟩
    let f : ρ.weightSpace k →ₗ[K] ρ.weightSpace (k + 2) :=
      { toFun := fun v => ⟨ρ.E v.val, ρ.E_mem_weightSpace v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (by
      have h0 : ρ.E (a.val - b.val) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val h)
      exact sub_eq_zero.mp (hinj k hk _ (sub_mem a.property b.property) h0))
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  · -- Unimodality (decreasing leg): `E : V_k → V_{k + 2}` is surjective for `-1 ≤ k`.
    intro k hk
    refine ⟨hsurj k hk, ?_⟩
    let f : ρ.weightSpace k →ₗ[K] ρ.weightSpace (k + 2) :=
      { toFun := fun v => ⟨ρ.E v.val, ρ.E_mem_weightSpace v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hf_surj : Function.Surjective f := fun u => by
      obtain ⟨v, hv, hEv⟩ := hsurj k hk u.val u.property
      exact ⟨⟨v, hv⟩, Subtype.ext hEv⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top] at hrn
    omega
  · -- Classification of nontrivial irreducible representations.
    rintro ⟨hdim_pos, hirred⟩
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
    obtain ⟨m, W, φ, hW_sub, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have hdim : Module.finrank K W = 0 := by rw [hbot, finrank_bot]
      have hdim' : Module.finrank K W = m + 1 := by
        rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    have hW_top : W = ⊤ := (hirred W hW_sub).resolve_left hW_ne
    have hdim_V : Module.finrank K V = m + 1 := by
      rw [← finrank_top K V, ← hW_top, ← φ.finrank_eq, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hm_eq : Module.finrank K V - 1 = m := by omega
    rw [hm_eq]
    let eTop : W ≃ₗ[K] V :=
      (LinearEquiv.ofEq W ⊤ hW_top).trans Submodule.topEquiv
    refine ⟨φ.trans eTop, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · exact hE x
    · exact hF x
    · exact hH x

end Weyl

end Cslib.Algebra.LieAndSl2
