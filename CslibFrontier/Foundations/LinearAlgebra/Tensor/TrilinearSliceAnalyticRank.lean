/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-free Schur rank division and trilinear slice-vs-analytic rank over finite fields

This module defines the codimension-sum slice rank `trilinearSliceRank` and mode-1 analytic rank
`trilinearAnalyticRank` of a trilinear form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` over a finite field `F`,
and proves two coordinate-free results:

1. **Schur-complement pencil rank division (`card_mul_finrank_quotient_le_of_pencil_rank_le`)**:
   for any finite field `F`, finite-dimensional `F`-vector space `V`, `F`-vector space `W`, and
   linear maps `A, B : V →ₗ[F] W` satisfying
   `∀ t : F, finrank F (range (t • A + B)) ≤ finrank F (range A)`,
   the induced quotient map `B̃ = (Submodule.mkQ (range A)).comp (B.domRestrict (ker A))` satisfies
   `Fintype.card F * finrank F (range B̃) ≤ finrank F (range A)`. For alternating bilinear maps
   `A, B : V →ₗ[F] V →ₗ[F] F`, the restricted form on `ker A` has even rank
   (`even_finrank_range_of_alternating`), yielding the sharper division bound
   `finrank F (range B|_{ker A}) ≤ 2 * (finrank F (range A) / (2 * Fintype.card F))`
   (`finrank_restrict_ker_le_of_alternating_pencil`).
2. **All-finite-field trilinear slice-vs-analytic rank (`trilinearSliceRank_le_of_analyticRank`)**:
   combining kernel averaging over mode 2 with `L` rounds of dense-subset pencil rank division
   yields the discrete bound
   `trilinearSliceRank T ≤ ⌈a⌉₊ + 2 * ∑ j ∈ Finset.range L, ρ₀ / q ^ j`
   (`trilinearSliceRank_le_ceil_add_two_mul_sum_div`), and hence for every finite field `F` of
   cardinality `q = Fintype.card F` and `a = trilinearAnalyticRank T`,
   `(trilinearSliceRank T : ℝ) ≤ (4 + 2 / (q - 1)) * a + (2 + 2 / (q - 1)) * log_q(a + 1) + C_q`
   with `C₂ = 19`, `C₃ = 9`, and `C_q = 8` for `q ≥ 4`. (This upper bound is a clean-room proof
   inspired by [Lampert2025]; exact external locators are not verified offline.)

## Main definitions

* `Cslib.Tensor.trilinearSliceRank`: minimum sum of subspace codimensions on whose product a
  trilinear form vanishes.
* `Cslib.Tensor.trilinearAnalyticRank`: mode-1 analytic rank
  `-Real.logb |F| (|U|⁻¹ * ∑ u : U, |F| ^ (-rank (T u)))`.

## Main results

* `Cslib.Tensor.even_finrank_range_of_alternating`: every alternating bilinear map on a
  finite-dimensional vector space has even rank.
* `Cslib.Tensor.card_mul_finrank_quotient_le_of_pencil_rank_le`: coordinate-free Schur-complement
  pencil rank division `|F| * rk(B̃) ≤ rk(A)` over every finite field `F`.
* `Cslib.Tensor.finrank_restrict_ker_le_of_alternating_pencil`: even-rank pencil division
  `rk(B|_{ker A}) ≤ 2 * (rk(A) / (2 * |F|))` for alternating bilinear maps.
* `Cslib.Tensor.trilinearSliceRank_le_ceil_add_two_mul_sum_div`: parametric discrete slice-rank
  upper bound from analytic rank via `L` rounds of dense-subset pencil rank division.
* `Cslib.Tensor.trilinearSliceRank_le_of_analyticRank`: all-finite-field continuous bound
  `srk(T) ≤ (4 + 2 / (q - 1)) * a + (2 + 2 / (q - 1)) * log_q(a + 1) + C_q` with `C₂ = 19`,
  `C₃ = 9`, `C_{q ≥ 4} = 8`.

## References

* [A. Lampert, *Slice rank and analytic rank for trilinear forms*][Lampert2025]
-/

public section

namespace Cslib.Tensor

open Finset

/-! ### Section 1: Trilinear slice rank and analytic rank -/

/-- Slice rank of a trilinear form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` on finite-dimensional
vector spaces: minimum codimension sum
`(finrank F U - finrank F U') + (finrank F V - finrank F V') + (finrank F W - finrank F W')`
over subspaces `U' ≤ U`, `V' ≤ V`, `W' ≤ W` on whose product `T` vanishes identically. -/
-- Finite-dimensionality restricts the public domain so `Module.finrank` cannot return its
-- infinite-dimensional `0` junk value.
@[expose, nolint unusedArguments] noncomputable def trilinearSliceRank {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) : ℕ :=
  sInf {r : ℕ | ∃ (U' : Submodule F U) (V' : Submodule F V) (W' : Submodule F W),
    (Module.finrank F U - Module.finrank F U') +
      (Module.finrank F V - Module.finrank F V') +
      (Module.finrank F W - Module.finrank F W') ≤ r ∧
    ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0}

/-- Mode-1 analytic rank `-Real.logb |F| ((∑ u : U, |F| ^ (-rank (T u))) / |U|)` of a trilinear
form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` over a finite field `F` and finite-dimensional spaces
`V, W` (finiteness of `U` implies finite-dimensionality of `U`). -/
-- Finite-dimensionality restricts the public domain so `Module.finrank (range (T u))` cannot
-- collapse to its infinite-dimensional `0` junk value.
@[expose, nolint unusedArguments] noncomputable def trilinearAnalyticRank {F U V W : Type*}
    [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) : ℝ :=
  -Real.logb (Fintype.card F)
    ((∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
      (Fintype.card U : ℝ))

/-- Upper-bound witness criterion for `trilinearSliceRank`. -/
theorem trilinearSliceRank_le {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F} {r : ℕ}
    (U' : Submodule F U) (V' : Submodule F V) (W' : Submodule F W)
    (hcod : (Module.finrank F U - Module.finrank F U') +
      (Module.finrank F V - Module.finrank F V') +
      (Module.finrank F W - Module.finrank F W') ≤ r)
    (hzero : ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0) :
    trilinearSliceRank T ≤ r :=
  Nat.sInf_le ⟨U', V', W', hcod, hzero⟩

/-- Every trilinear form on finite-dimensional spaces admits vanishing subspaces witnessing
`trilinearSliceRank T`. -/
theorem exists_submodules_trilinearSliceRank {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    ∃ (U' : Submodule F U) (V' : Submodule F V) (W' : Submodule F W),
      (Module.finrank F U - Module.finrank F U') +
        (Module.finrank F V - Module.finrank F V') +
        (Module.finrank F W - Module.finrank F W') ≤ trilinearSliceRank T ∧
      ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0 := by
  refine Nat.sInf_mem (s := {r : ℕ | ∃ (U' : Submodule F U) (V' : Submodule F V)
    (W' : Submodule F W),
      (Module.finrank F U - Module.finrank F U') +
        (Module.finrank F V - Module.finrank F V') +
        (Module.finrank F W - Module.finrank F W') ≤ r ∧
      ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W', T u v w = 0}) ?_
  refine ⟨Module.finrank F U + Module.finrank F V + Module.finrank F W, ⊥, ⊥, ⊥, ?_, ?_⟩
  · simp only [finrank_bot, Nat.sub_zero, le_refl]
  · intro u hu _ _ _ _
    rw [Submodule.mem_bot] at hu
    rw [hu]
    simp only [map_zero, LinearMap.zero_apply]

/-- The zero trilinear form has slice rank `0`. -/
@[simp]
theorem trilinearSliceRank_zero {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    trilinearSliceRank (0 : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) = 0 := by
  refine Nat.eq_zero_of_le_zero (trilinearSliceRank_le ⊤ ⊤ ⊤ ?_ ?_)
  · simp only [finrank_top, Nat.sub_self, add_zero, le_refl]
  · intro _ _ _ _ _ _
    simp only [LinearMap.zero_apply]

private theorem one_lt_card_field (F : Type*) [Field F] [Fintype F] :
    (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

private theorem analyticAvg_pos {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    0 < (∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
      (Fintype.card U : ℝ) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith [one_lt_card_field F]
  have hUpos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : U)⟩
  refine div_pos ?_ hUpos
  refine Finset.sum_pos (fun u _ => zpow_pos hqpos _) Finset.univ_nonempty

private theorem analyticAvg_le_one {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    (∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
      (Fintype.card U : ℝ) ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := (one_lt_card_field F).le
  have hUpos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : U)⟩
  rw [div_le_one hUpos]
  calc ∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))
      ≤ ∑ _u : U, (1 : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
    _ = (Fintype.card U : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Exponential identity `|F| ^ (-trilinearAnalyticRank T) = |U|⁻¹ * ∑ u, |F| ^ (-rank (T u))`. -/
theorem rpow_neg_trilinearAnalyticRank {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    (Fintype.card F : ℝ) ^ (-trilinearAnalyticRank T) =
      (∑ u : U, (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ))) /
        (Fintype.card U : ℝ) := by
  unfold trilinearAnalyticRank
  rw [neg_neg]
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := one_lt_card_field F
  exact Real.rpow_logb (by linarith) (by linarith) (analyticAvg_pos T)

/-- Mode-1 analytic rank is nonnegative. -/
theorem trilinearAnalyticRank_nonneg {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    0 ≤ trilinearAnalyticRank T := by
  unfold trilinearAnalyticRank
  rw [neg_nonneg]
  exact Real.logb_nonpos (one_lt_card_field F) (analyticAvg_pos T).le (analyticAvg_le_one T)

/-- The zero trilinear form has analytic rank `0`. -/
@[simp]
theorem trilinearAnalyticRank_zero {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    trilinearAnalyticRank (0 : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) = 0 := by
  unfold trilinearAnalyticRank
  have hU : (Fintype.card U : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : U)⟩).ne'
  have h0 : ∀ u : U,
      Module.finrank F (LinearMap.range ((0 : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) u)) = 0 := fun u => by
    rw [LinearMap.zero_apply, LinearMap.range_zero, finrank_bot]
  simp only [h0, Nat.cast_zero, neg_zero, zpow_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, div_self hU, Real.logb_one]

/-! ### Section 2: Coordinate-free Schur-complement pencil rank division -/

private theorem sum_finrank_le_of_iSupIndep {F V ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {p : ι → Submodule F V} (hind : iSupIndep p) (s : Finset ι) :
    ∑ i ∈ s, Module.finrank F (p i) ≤ Module.finrank F V := by
  classical
  suffices h : ∑ i ∈ s, Module.finrank F (p i) = Module.finrank F (⨆ i ∈ s, p i : Submodule F V) by
    rw [h]
    exact Submodule.finrank_le _
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), p i : Submodule F V) = ⊥ := by
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    rw [Finset.sum_empty, hbot, finrank_bot]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, ih, Finset.iSup_insert]
    have hdisj : Disjoint (p a) (⨆ i ∈ t, p i) :=
      Disjoint.mono_right
        (iSup₂_le fun i hi =>
          le_iSup_of_le i (le_iSup_of_le (fun (h : i = a) => hat (h ▸ hi)) le_rfl))
        (hind a)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ t, p i)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    exact hadd.symm

/-- Coordinate-free eigenvalue Schur-complement rank division over every finite field `F`:
if `∀ t : F, finrank F (range (t • A + B)) ≤ finrank F (range A)`, then the induced map
`B̃ = (Submodule.mkQ (range A)).comp (B.domRestrict (ker A))` satisfies
`Fintype.card F * finrank F (range B̃) ≤ finrank F (range A)`. -/
theorem card_mul_finrank_quotient_le_of_pencil_rank_le {F V W : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    (A B : V →ₗ[F] W)
    (hpencil : ∀ t : F, Module.finrank F (LinearMap.range (t • A + B)) ≤
      Module.finrank F (LinearMap.range A)) :
    Fintype.card F * Module.finrank F
      (LinearMap.range
        ((Submodule.mkQ (LinearMap.range A)).comp (B.domRestrict (LinearMap.ker A)))) ≤
      Module.finrank F (LinearMap.range A) := by
  classical
  let qA : W →ₗ[F] W ⧸ LinearMap.range A := Submodule.mkQ (LinearMap.range A)
  let P : V →ₗ[F] W ⧸ LinearMap.range A := qA.comp B
  let U : Submodule F V := LinearMap.ker P
  let Btilde : LinearMap.ker A →ₗ[F] W ⧸ LinearMap.range A :=
    qA.comp (B.domRestrict (LinearMap.ker A))
  let s : ℕ := Module.finrank F (LinearMap.range Btilde)
  let r₀ : ℕ := Module.finrank F (LinearMap.range A)
  let Au : U →ₗ[F] W := A.domRestrict U
  let AU : Submodule F W := U.map A
  have hAU_eq : AU = LinearMap.range Au := by
    ext w
    exact ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, h⟩, fun ⟨⟨u, hu⟩, h⟩ => ⟨u, hu, h⟩⟩
  have hdimAU : Module.finrank F AU + Module.finrank F (LinearMap.range P) = r₀ + s := by
    have hrnAu := LinearMap.finrank_range_add_finrank_ker Au
    have hrnP := LinearMap.finrank_range_add_finrank_ker P
    have hrnA := LinearMap.finrank_range_add_finrank_ker A
    have hrnB := LinearMap.finrank_range_add_finrank_ker Btilde
    have hkerEq : Module.finrank F (LinearMap.ker Au) = Module.finrank F (LinearMap.ker Btilde) :=
      LinearEquiv.finrank_eq
        { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
          invFun := fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hAU_eq]
    dsimp only [r₀, s, U] at *
    omega
  have hslice_le : ∀ t : F,
      Module.finrank F (U.map (t • A + B)) + s ≤ Module.finrank F AU := by
    intro t
    let Lt : V →ₗ[F] W := t • A + B
    have hqLt : qA.comp Lt = P := by
      ext v
      simp only [qA, Lt, P, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self A v), smul_zero, zero_add]
    let f : LinearMap.range Lt →ₗ[F] W ⧸ LinearMap.range A := qA.domRestrict (LinearMap.range Lt)
    have hrange_f : LinearMap.range f = LinearMap.range P := by
      ext z
      simp only [f, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
      exact ⟨fun ⟨_, ⟨v, rfl⟩, hz⟩ => ⟨v, hz ▸ (LinearMap.congr_fun hqLt v).symm⟩,
        fun ⟨v, hz⟩ => ⟨Lt v, ⟨v, rfl⟩, hz ▸ LinearMap.congr_fun hqLt v⟩⟩
    have hker_f : Module.finrank F (LinearMap.ker f) = Module.finrank F (U.map Lt) :=
      LinearEquiv.finrank_eq
        { toFun := fun x => ⟨x.val.val, by
            obtain ⟨v, hv⟩ := x.val.property
            refine ⟨v, ?_, hv⟩
            have hPv : P v = 0 := by
              rw [← hqLt]
              change qA (Lt v) = 0
              rw [hv]
              exact x.property
            exact hPv⟩
          invFun := fun y => ⟨⟨y.val, by
            obtain ⟨v, _, hv⟩ := y.property
            exact ⟨v, hv⟩⟩, by
            obtain ⟨v, hvU, hv⟩ := y.property
            change qA y.val = 0
            rw [← hv, ← LinearMap.comp_apply, hqLt]
            exact hvU⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hrnf := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_f, hker_f] at hrnf
    have hpen : Module.finrank F (LinearMap.range Lt) ≤ r₀ := hpencil t
    have hlt_eq : Module.finrank F (U.map (t • A + B)) = Module.finrank F (U.map Lt) := rfl
    omega
  obtain ⟨V', hV'compl⟩ := Submodule.exists_isCompl (LinearMap.ker Au)
  let AUinR : Submodule F (LinearMap.range A) := AU.comap (LinearMap.range A).subtype
  obtain ⟨C, hCcompl⟩ := Submodule.exists_isCompl AUinR
  let proj : LinearMap.range A →ₗ[F] AUinR := Submodule.projectionOnto AUinR C hCcompl
  have hAU_le_R : AU ≤ LinearMap.range A := fun _ ⟨u, _, h⟩ => ⟨u, h⟩
  have hAUinR_finrank : Module.finrank F AUinR = Module.finrank F AU :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun y => ⟨⟨y.val, hAU_le_R y.property⟩, y.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let fV' : V' →ₗ[F] AUinR :=
    { toFun := fun v => ⟨⟨A v.val.val, LinearMap.mem_range_self A v.val.val⟩, ⟨v.val.val,
        v.val.property, rfl⟩⟩
      map_add' := fun x y => by ext; exact map_add A x.val.val y.val.val
      map_smul' := fun c x => by ext; exact map_smul A c x.val.val }
  let eA : V' ≃ₗ[F] AUinR := LinearEquiv.ofBijective fV'
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hvker : v.val ∈ LinearMap.ker Au := by
        have h0 : A v.val.val = 0 := congrArg (fun z => z.val.val) hv
        exact h0
      have hbot : v.val ∈ V' ⊓ LinearMap.ker Au := ⟨v.property, hvker⟩
      rw [hV'compl.symm.inf_eq_bot, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot,
     by
      rintro ⟨⟨w, _⟩, ⟨u, huU, hwu⟩⟩
      have hsup : (⟨u, huU⟩ : U) ∈ LinearMap.ker Au ⊔ V' :=
        hV'compl.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨k, hk, v, hv, hkv⟩ := Submodule.mem_sup.mp hsup
      refine ⟨⟨v, hv⟩, Subtype.ext (Subtype.ext ?_)⟩
      have hu_eq : u = k.val + v.val := (congrArg Subtype.val hkv).symm
      have hwu' : A u = w := hwu
      change A v.val = w
      rw [← hwu', hu_eq, map_add, show A k.val = 0 from hk, zero_add]⟩
  have hBU_mem : ∀ u : U, B u.val ∈ LinearMap.range A :=
    fun u => (Submodule.Quotient.mk_eq_zero _).mp u.property
  let BU : U →ₗ[F] LinearMap.range A :=
    { toFun := fun u => ⟨B u.val, hBU_mem u⟩
      map_add' := fun x y => by ext; exact map_add B x.val y.val
      map_smul' := fun c x => by ext; exact map_smul B c x.val }
  let T : Module.End F V' := eA.symm.toLinearMap.comp (proj.comp (BU.comp V'.subtype))
  have heigen_ge : ∀ t : F, s ≤ Module.finrank F (T.eigenspace (-t)) := by
    intro t
    let M : V' →ₗ[F] V' := T - (-t) • (1 : Module.End F V')
    have heig_eq : T.eigenspace (-t) = LinearMap.ker M := Module.End.eigenspace_def
    rw [heig_eq]
    have hfactor : ∀ v : V',
        eA (M v) = proj ⟨(t • A + B) v.val.val,
          Submodule.add_mem _ (Submodule.smul_mem _ t (LinearMap.mem_range_self A v.val.val))
            (hBU_mem v.val)⟩ := by
      intro v
      have hM : M v = T v + t • v := by
        simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, neg_smul, sub_neg_eq_add]
        rfl
      have h1 : eA (T v) = proj (BU v.val) := eA.apply_symm_apply (proj (BU v.val))
      rw [hM, map_add, map_smul, h1, ← Submodule.projectionOnto_apply_left hCcompl (eA v),
        ← map_smul, ← map_add]
      congr 1
      apply Subtype.ext
      simp only [BU, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul,
        LinearMap.add_apply, LinearMap.smul_apply, add_comm]
      rfl
    let incl : U.map (t • A + B) →ₗ[F] LinearMap.range A :=
      { toFun := fun w => ⟨w.val, by
          obtain ⟨u, huU, hwu⟩ := w.property
          rw [← hwu]
          exact Submodule.add_mem _ (Submodule.smul_mem _ t (LinearMap.mem_range_self A u))
            (hBU_mem ⟨u, huU⟩)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsub : (LinearMap.range M).map eA.toLinearMap ≤ LinearMap.range (proj.comp incl) := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨(t • A + B) v.val.val, ⟨v.val.val, v.val.property, rfl⟩⟩, (hfactor v).symm⟩
    have hrkM : Module.finrank F (LinearMap.range M) ≤ Module.finrank F (U.map (t • A + B)) := by
      rw [← LinearEquiv.finrank_map_eq eA (LinearMap.range M)]
      exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le (proj.comp incl))
    have hrnM := LinearMap.finrank_range_add_finrank_ker M
    have hV'dim : Module.finrank F V' = Module.finrank F AU := eA.finrank_eq.trans hAUinR_finrank
    have hsl := hslice_le t
    omega
  have hsum : Fintype.card F * s ≤ Module.finrank F V' := by
    rw [show Fintype.card F * s = ∑ _t : F, s by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]]
    exact (Finset.sum_le_sum fun t _ => heigen_ge t).trans
      (sum_finrank_le_of_iSupIndep (T.eigenspaces_iSupIndep.comp neg_injective) Finset.univ)
  have hV'le : Module.finrank F V' ≤ r₀ :=
    (eA.finrank_eq.trans hAUinR_finrank).le.trans (Submodule.finrank_mono hAU_le_R)
  exact hsum.trans hV'le

/-! ### Section 3: Even alternating rank and alternating pencil division -/

private theorem even_finrank_range_of_alternating_aux {F : Type*} [Field F] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V ≤ n → ∀ (A : V →ₗ[F] V →ₗ[F] F), (∀ v, A v v = 0) →
      Even (Module.finrank F (LinearMap.range A)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hle A _
    have h0 : Module.finrank F (LinearMap.range A) = 0 := by
      have := LinearMap.finrank_range_le A
      omega
    rw [h0]
    exact Even.zero
  | succ n ih =>
    intro V _ _ _ hle A halt
    by_cases hA0 : A = 0
    · rw [hA0, LinearMap.range_zero, finrank_bot]
      exact Even.zero
    · -- Pick `u, v : V` with `A u v ≠ 0`, rescale `v` so `A u v = 1`.
      have hskew : ∀ x y : V, A y x = -A x y := by
        intro x y
        have h0 := halt (x + y)
        simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hex : ∃ u v : V, A u v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hA0
        ext u v
        exact hall u v
      obtain ⟨u, v₀, huv₀⟩ := hex
      obtain ⟨v, huv, hvu⟩ : ∃ v : V, A u v = 1 ∧ A v u = -1 :=
        ⟨(A u v₀)⁻¹ • v₀,
          by simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ huv₀],
          by rw [hskew u _, map_smul, smul_eq_mul, inv_mul_cancel₀ huv₀]⟩
      let H : Submodule F V := LinearMap.ker (A u) ⊓ LinearMap.ker (A v)
      let AH : H →ₗ[F] H →ₗ[F] F := H.subtype.dualMap.comp (A.domRestrict H)
      have hAH_alt : ∀ x : H, AH x x = 0 := fun x => halt x.val
      -- `V` splits as `span {u, v} ⊕ H`, so `finrank H + 2 = finrank V`.
      have hdecomp : ∀ x : V, ∃ (a b : F) (y : H), x = a • u + b • v + y.val := by
        intro x
        refine ⟨-A v x, A u x, ⟨x + (A v x) • u - (A u x) • v, ?_, ?_⟩, ?_⟩
        · change A u (x + (A v x) • u - (A u x) • v) = 0
          rw [map_sub, map_add, map_smul, map_smul, halt u, huv, smul_eq_mul, smul_eq_mul,
            mul_zero, mul_one, add_zero, sub_self]
        · change A v (x + (A v x) • u - (A u x) • v) = 0
          rw [map_sub, map_add, map_smul, map_smul, halt v, hvu, smul_eq_mul, smul_eq_mul,
            mul_neg, mul_one, mul_zero, sub_zero, add_neg_cancel]
        · simp only [neg_smul]
          abel
      have huniq : ∀ (a b : F) (y : H), a • u + b • v + y.val = 0 → a = 0 ∧ b = 0 ∧ y = 0 := by
        intro a b y h0
        have hu0 : A u (a • u + b • v + y.val) = 0 := by rw [h0, map_zero]
        have hv0 : A v (a • u + b • v + y.val) = 0 := by rw [h0, map_zero]
        have hyu : A u y.val = 0 := y.property.1
        have hyv : A v y.val = 0 := y.property.2
        simp only [map_add, map_smul, halt u, huv, hyu, smul_eq_mul, mul_zero, mul_one,
          zero_add, add_zero] at hu0
        simp only [map_add, map_smul, halt v, hvu, hyv, smul_eq_mul, mul_neg, mul_one,
          mul_zero, add_zero, neg_eq_zero] at hv0
        refine ⟨hv0, hu0, ?_⟩
        rw [hv0, hu0, zero_smul, zero_smul, zero_add, zero_add] at h0
        exact Subtype.ext h0
      -- Linear equivalence `V ≃ₗ[F] (F × F) × H`.
      let eV : ((F × F) × H) ≃ₗ[F] V :=
        LinearEquiv.ofBijective
          { toFun := fun ⟨⟨a, b⟩, y⟩ => a • u + b • v + y.val
            map_add' := fun ⟨⟨a₁, b₁⟩, y₁⟩ ⟨⟨a₂, b₂⟩, y₂⟩ => by
              simp only [Submodule.coe_add, add_smul]
              abel
            map_smul' := fun c ⟨⟨a, b⟩, y⟩ => by
              simp only [Prod.smul_mk, Submodule.coe_smul, smul_add, smul_smul,
                smul_eq_mul, RingHom.id_apply] }
          ⟨by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            rintro ⟨⟨a, b⟩, y⟩ h0
            obtain ⟨ha, hb, hy⟩ := huniq a b y h0
            simp only [ha, hb, hy, Prod.mk_zero_zero],
           by
            intro x
            obtain ⟨a, b, y, rfl⟩ := hdecomp x
            exact ⟨((a, b), y), rfl⟩⟩
      have hdimV : Module.finrank F V = 2 + Module.finrank F H := by
        rw [← eV.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
      -- `ker A ≃ₗ[F] ker AH`.
      have hker_eq : Module.finrank F (LinearMap.ker A) = Module.finrank F (LinearMap.ker AH) := by
        let eK : LinearMap.ker AH ≃ₗ[F] LinearMap.ker A :=
          { toFun := fun y => ⟨y.val.val, by
              rw [LinearMap.mem_ker]
              ext x
              obtain ⟨a, b, z, rfl⟩ := hdecomp x
              have hyu : A y.val.val u = 0 := by rw [hskew u y.val.val, y.val.property.1, neg_zero]
              have hyv : A y.val.val v = 0 := by rw [hskew v y.val.val, y.val.property.2, neg_zero]
              have hyz : A y.val.val z.val = 0 := LinearMap.congr_fun y.property z
              simp only [map_add, map_smul, hyu, hyv, hyz, smul_zero, add_zero,
                LinearMap.zero_apply]⟩
            invFun := fun x => ⟨⟨x.val, by
              have hx0 : A x.val = 0 := x.property
              refine ⟨?_, ?_⟩
              · change A u x.val = 0
                rw [hskew x.val u, hx0, LinearMap.zero_apply, neg_zero]
              · change A v x.val = 0
                rw [hskew x.val v, hx0, LinearMap.zero_apply, neg_zero]⟩, by
              rw [LinearMap.mem_ker]
              ext z
              change A x.val z.val = 0
              rw [x.property, LinearMap.zero_apply]⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact eK.finrank_eq.symm
      have hrnA := LinearMap.finrank_range_add_finrank_ker A
      have hrnAH := LinearMap.finrank_range_add_finrank_ker AH
      have hrk_eq : Module.finrank F (LinearMap.range A) =
          Module.finrank F (LinearMap.range AH) + 2 := by
        omega
      rw [hrk_eq]
      exact (ih (V := H) (by omega) AH hAH_alt).add ⟨1, rfl⟩

/-- Every alternating bilinear map `A : V →ₗ[F] V →ₗ[F] F` (`∀ v, A v v = 0`) on a
finite-dimensional vector space has even rank (over any field `F`, including characteristic `2`). -/
theorem even_finrank_range_of_alternating {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : V →ₗ[F] V →ₗ[F] F) (halt : ∀ v : V, A v v = 0) :
    Even (Module.finrank F (LinearMap.range A)) :=
  even_finrank_range_of_alternating_aux (Module.finrank F V) le_rfl A halt

private theorem finrank_range_dualMap_comp_domRestrict_le {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    (A B : V →ₗ[F] W →ₗ[F] F) (W' : Submodule F W)
    (hle : LinearMap.range A ≤ LinearMap.ker W'.subtype.dualMap) :
    Module.finrank F (LinearMap.range
      (W'.subtype.dualMap.comp (B.domRestrict (LinearMap.ker A)))) ≤
      Module.finrank F (LinearMap.range
        ((Submodule.mkQ (LinearMap.range A)).comp (B.domRestrict (LinearMap.ker A)))) := by
  let liftRes : (W →ₗ[F] F) ⧸ LinearMap.range A →ₗ[F] (W' →ₗ[F] F) :=
    Submodule.liftQ (LinearMap.range A) W'.subtype.dualMap hle
  have hcomp : W'.subtype.dualMap.comp (B.domRestrict (LinearMap.ker A)) =
      liftRes.comp
        ((Submodule.mkQ (LinearMap.range A)).comp (B.domRestrict (LinearMap.ker A))) := by
    ext x y
    rfl
  rw [hcomp, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- Alternating bilinear pencil rank division over every finite field `F`:
if `A, B : V →ₗ[F] V →ₗ[F] F` are alternating and
`∀ t : F, finrank F (range (t • A + B)) ≤ finrank F (range A)`, then the restriction of `B` to
`ker A × ker A` has rank at most `2 * (finrank F (range A) / (2 * Fintype.card F))`.
Over `ZMod 2`, this specializes to `2 * (finrank (ZMod 2) (range A) / 4)`. -/
theorem finrank_restrict_ker_le_of_alternating_pencil {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A B : V →ₗ[F] V →ₗ[F] F)
    (hAalt : ∀ v : V, A v v = 0) (hBalt : ∀ v : V, B v v = 0)
    (hpencil : ∀ t : F, Module.finrank F (LinearMap.range (t • A + B)) ≤
      Module.finrank F (LinearMap.range A)) :
    Module.finrank F (LinearMap.range
      ((LinearMap.ker A).subtype.dualMap.comp (B.domRestrict (LinearMap.ker A)))) ≤
      2 * (Module.finrank F (LinearMap.range A) / (2 * Fintype.card F)) := by
  let Bker : LinearMap.ker A →ₗ[F] LinearMap.ker A →ₗ[F] F :=
    (LinearMap.ker A).subtype.dualMap.comp (B.domRestrict (LinearMap.ker A))
  have hBker_alt : ∀ x : LinearMap.ker A, Bker x x = 0 := fun x => hBalt x.val
  have heven : Even (Module.finrank F (LinearMap.range Bker)) :=
    even_finrank_range_of_alternating Bker hBker_alt
  -- `(ker A).subtype.dualMap` annihilates `range A` because `A` is skew-symmetric.
  have hle : LinearMap.range A ≤ LinearMap.ker (LinearMap.ker A).subtype.dualMap := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    ext x
    change A u x.val = 0
    have h0 := hAalt (u + x.val)
    simp only [map_add, LinearMap.add_apply, hAalt u, hAalt x.val, zero_add, add_zero] at h0
    have hxu : A x.val u = 0 := LinearMap.congr_fun x.property u
    rw [hxu, zero_add] at h0
    exact h0
  have hrk_le : Module.finrank F (LinearMap.range Bker) ≤
      Module.finrank F (LinearMap.range ((Submodule.mkQ (LinearMap.range A)).comp
        (B.domRestrict (LinearMap.ker A)))) :=
    finrank_range_dualMap_comp_domRestrict_le A B (LinearMap.ker A) hle
  have hdiv : Fintype.card F * Module.finrank F (LinearMap.range Bker) ≤
      Module.finrank F (LinearMap.range A) :=
    (Nat.mul_le_mul_left _ hrk_le).trans
      (card_mul_finrank_quotient_le_of_pencil_rank_le A B hpencil)
  obtain ⟨k, hk⟩ := heven
  have h2q : 2 * Fintype.card F * k ≤ Module.finrank F (LinearMap.range A) := by
    have : Fintype.card F * (k + k) ≤ Module.finrank F (LinearMap.range A) := hk ▸ hdiv
    linarith
  have hqpos : 0 < 2 * Fintype.card F := Nat.mul_pos (by decide) Fintype.card_pos
  have hk_le : k ≤ Module.finrank F (LinearMap.range A) / (2 * Fintype.card F) :=
    (Nat.le_div_iff_mul_le hqpos).mpr (by linarith)
  have hrk_eq : Module.finrank F (LinearMap.range Bker) = 2 * k := by omega
  change Module.finrank F (LinearMap.range Bker) ≤
    2 * (Module.finrank F (LinearMap.range A) / (2 * Fintype.card F))
  omega

/-! ### Section 4: Trilinear slice-vs-analytic rank over every finite field -/

private theorem card_submodule_eq_pow {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V]
    (S : Submodule F V) [Fintype S] :
    Fintype.card S = Fintype.card F ^ Module.finrank F S :=
  Module.card_eq_pow_finrank (K := F) (V := S)

private theorem card_ker_eq_mul_zpow_neg_finrank {F V W : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) [Fintype (LinearMap.ker f)] :
    (Fintype.card (LinearMap.ker f) : ℝ) =
      (Fintype.card V : ℝ) *
        (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range f) : ℤ)) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith [one_lt_card_field F]
  have hrn : Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) =
      Module.finrank F V := LinearMap.finrank_range_add_finrank_ker f
  have hV : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
    Module.card_eq_pow_finrank (K := F) (V := V)
  have hK : Fintype.card (LinearMap.ker f) = Fintype.card F ^ Module.finrank F (LinearMap.ker f) :=
    card_submodule_eq_pow (LinearMap.ker f)
  rw [hV, hK, Nat.cast_pow, Nat.cast_pow, zpow_neg, zpow_natCast, ← hrn, pow_add,
    mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), one_mul]

/-- One round of dense-subset pencil rank division: given `S ⊆ U₁` where every `u ∈ S` has
`rank (T u) ≤ m`, picking `u₀ ∈ S` of maximal rank restricts `V, W` by at most `m` each and
produces `S' ⊆ U₁` with `|U₁ \ S'| ≤ |F| * |U₁ \ S|` on which every slice has rank `≤ m / |F|`. -/
private theorem dense_rank_division_step {F U₁ V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U₁] [Module F U₁] [Fintype U₁] [DecidableEq U₁]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F) (S : Finset U₁) (hS : S.Nonempty) (m : ℕ)
    (hm : ∀ u ∈ S, Module.finrank F (LinearMap.range (T u)) ≤ m) :
    ∃ (V' : Submodule F V) (W' : Submodule F W) (S' : Finset U₁),
      Module.finrank F V - Module.finrank F V' ≤ m ∧
      Module.finrank F W - Module.finrank F W' ≤ m ∧
      (Finset.univ \ S').card ≤ Fintype.card F * (Finset.univ \ S).card ∧
      ∀ u ∈ S',
        Module.finrank F (LinearMap.range (W'.subtype.dualMap.comp ((T u).domRestrict V'))) ≤
          m / Fintype.card F := by
  classical
  obtain ⟨u₀, hu₀S, hmax⟩ := Finset.exists_max_image S
    (fun u => Module.finrank F (LinearMap.range (T u))) hS
  let A : V →ₗ[F] W →ₗ[F] F := T u₀
  let V' : Submodule F V := LinearMap.ker A
  let W' : Submodule F W := (LinearMap.range A).dualCoannihilator
  let S' : Finset U₁ := Finset.univ.filter fun u => ∀ t : F, t • u₀ + u ∈ S
  have hr₀ : Module.finrank F (LinearMap.range A) ≤ m := hm u₀ hu₀S
  have hV'cod : Module.finrank F V - Module.finrank F V' ≤ m := by
    have hrn : Module.finrank F (LinearMap.range A) + Module.finrank F V' = Module.finrank F V :=
      LinearMap.finrank_range_add_finrank_ker A
    omega
  have hW'cod : Module.finrank F W - Module.finrank F W' ≤ m := by
    have hco : Module.finrank F (LinearMap.range A) + Module.finrank F W' = Module.finrank F W :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range A)
    omega
  have hbad : (Finset.univ \ S').card ≤ Fintype.card F * (Finset.univ \ S).card := by
    let bad : Finset U₁ := Finset.univ \ S
    have hsub : Finset.univ \ S' ⊆
        Finset.univ.biUnion fun t : F => bad.image (fun x => x - t • u₀) := by
      intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S', Finset.mem_filter,
        not_forall] at hu
      obtain ⟨t, ht⟩ := hu
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, bad,
        Finset.mem_sdiff]
      exact ⟨t, t • u₀ + u, ht, add_sub_cancel_left _ _⟩
    calc (Finset.univ \ S').card
        ≤ (Finset.univ.biUnion fun t : F => bad.image (fun x => x - t • u₀)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t : F, (bad.image (fun x => x - t • u₀)).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : F, bad.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = Fintype.card F * bad.card := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnewrk : ∀ u ∈ S',
      Module.finrank F (LinearMap.range (W'.subtype.dualMap.comp ((T u).domRestrict V'))) ≤
        m / Fintype.card F := by
    intro u hu
    have hmem : ∀ t : F, t • u₀ + u ∈ S := (Finset.mem_filter.mp hu).2
    have hpen : ∀ t : F, Module.finrank F (LinearMap.range (t • A + T u)) ≤
        Module.finrank F (LinearMap.range A) := by
      intro t
      have heq : t • A + T u = T (t • u₀ + u) := by
        rw [map_add, map_smul]
      rw [heq]
      exact hmax (t • u₀ + u) (hmem t)
    have hdiv := card_mul_finrank_quotient_le_of_pencil_rank_le A (T u) hpen
    -- `W'.subtype.dualMap` annihilates `range A`, so it factors through `mkQ (range A)`.
    have hle : LinearMap.range A ≤ LinearMap.ker W'.subtype.dualMap := by
      intro φ hφ
      rw [LinearMap.mem_ker]
      ext w
      exact (Submodule.mem_dualCoannihilator w.val).mp w.property φ hφ
    have hfac := finrank_range_dualMap_comp_domRestrict_le A (T u) W' hle
    have hmul : Fintype.card F *
        Module.finrank F (LinearMap.range (W'.subtype.dualMap.comp ((T u).domRestrict V'))) ≤ m :=
      ((Nat.mul_le_mul_left _ hfac).trans hdiv).trans hr₀
    exact (Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by rwa [mul_comm])
  exact ⟨V', W', S', hV'cod, hW'cod, hbad, hnewrk⟩

private def restrictTrilinear {F U₁ V W : Type*} [Field F]
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F) (V' : Submodule F V) (W' : Submodule F W) :
    U₁ →ₗ[F] V' →ₗ[F] W' →ₗ[F] F where
  toFun u := W'.subtype.dualMap.comp ((T u).domRestrict V')
  map_add' u₁ u₂ := by
    ext v w
    exact LinearMap.congr_fun (LinearMap.congr_fun (map_add T u₁ u₂) v.val) w.val
  map_smul' c u := by
    ext v w
    exact LinearMap.congr_fun (LinearMap.congr_fun (map_smul T c u) v.val) w.val

/-- Iterated `L`-round dense-subset pencil rank division. -/
private theorem dense_rank_division_iter {F U₁ V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U₁] [Module F U₁] [Fintype U₁] [DecidableEq U₁]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F) (S₀ : Finset U₁) (ρ₀ L : ℕ)
    (hρ₀ : ∀ u ∈ S₀, Module.finrank F (LinearMap.range (T u)) ≤ ρ₀)
    (hbad0 : Fintype.card F ^ L * (Finset.univ \ S₀).card < Fintype.card U₁) :
    ∃ (VL : Submodule F V) (WL : Submodule F W) (SL : Finset U₁),
      Module.finrank F V - Module.finrank F VL ≤ ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j ∧
      Module.finrank F W - Module.finrank F WL ≤ ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j ∧
      (Finset.univ \ SL).card ≤ Fintype.card F ^ L * (Finset.univ \ S₀).card ∧
      ∀ u ∈ SL,
        Module.finrank F (LinearMap.range (WL.subtype.dualMap.comp ((T u).domRestrict VL))) ≤
          ρ₀ / Fintype.card F ^ L := by
  classical
  induction L with
  | zero =>
    refine ⟨⊤, ⊤, S₀, by simp only [finrank_top, Nat.sub_self, Finset.range_zero,
      Finset.sum_empty, le_refl],
      by simp only [finrank_top, Nat.sub_self, Finset.range_zero, Finset.sum_empty, le_refl],
      by simp only [pow_zero, one_mul, le_refl], ?_⟩
    intro u hu
    simp only [pow_zero, Nat.div_one]
    have hle : Module.finrank F (LinearMap.range ((⊤ : Submodule F W).subtype.dualMap.comp
        ((T u).domRestrict (⊤ : Submodule F V)))) ≤
        Module.finrank F (LinearMap.range (T u)) := by
      have h1 : Module.finrank F (LinearMap.range ((⊤ : Submodule F W).subtype.dualMap.comp
          ((T u).domRestrict (⊤ : Submodule F V)))) ≤
          Module.finrank F (LinearMap.range ((T u).domRestrict (⊤ : Submodule F V))) := by
        rw [LinearMap.range_comp]
        exact Submodule.finrank_map_le _ _
      have h2 :
          LinearMap.range ((T u).domRestrict (⊤ : Submodule F V)) ≤ LinearMap.range (T u) := by
        rintro _ ⟨v, rfl⟩
        exact LinearMap.mem_range_self (T u) v.val
      exact h1.trans (Submodule.finrank_mono h2)
    exact hle.trans (hρ₀ u hu)
  | succ L ih =>
    have hqge1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hbadL : Fintype.card F ^ L * (Finset.univ \ S₀).card < Fintype.card U₁ := by
      calc Fintype.card F ^ L * (Finset.univ \ S₀).card
          ≤ Fintype.card F ^ (L + 1) * (Finset.univ \ S₀).card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hqge1 (Nat.le_succ L))
        _ < Fintype.card U₁ := hbad0
    obtain ⟨VL, WL, SL, hVcod, hWcod, hSLbad, hSLrk⟩ := ih hbadL
    have hSL_nonempty : SL.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sdiff_empty, Finset.card_univ] at hSLbad
      omega
    let TL : U₁ →ₗ[F] VL →ₗ[F] WL →ₗ[F] F := restrictTrilinear T VL WL
    obtain ⟨V', W', SL', hV'cod, hW'cod, hSL'bad, hSL'rk⟩ :=
      dense_rank_division_step TL SL hSL_nonempty (ρ₀ / Fintype.card F ^ L) hSLrk
    let Vnext : Submodule F V := V'.map VL.subtype
    let Wnext : Submodule F W := W'.map WL.subtype
    have hVnext_dim : Module.finrank F Vnext = Module.finrank F V' :=
      Submodule.finrank_map_subtype_eq VL V'
    have hWnext_dim : Module.finrank F Wnext = Module.finrank F W' :=
      Submodule.finrank_map_subtype_eq WL W'
    have hVL_le : Module.finrank F VL ≤ Module.finrank F V := Submodule.finrank_le VL
    have hWL_le : Module.finrank F WL ≤ Module.finrank F W := Submodule.finrank_le WL
    have hV'_le : Module.finrank F V' ≤ Module.finrank F VL := Submodule.finrank_le V'
    have hW'_le : Module.finrank F W' ≤ Module.finrank F WL := Submodule.finrank_le W'
    refine ⟨Vnext, Wnext, SL', ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, hVnext_dim]; omega
    · rw [Finset.sum_range_succ, hWnext_dim]; omega
    · calc (Finset.univ \ SL').card
          ≤ Fintype.card F * (Finset.univ \ SL).card := hSL'bad
        _ ≤ Fintype.card F * (Fintype.card F ^ L * (Finset.univ \ S₀).card) :=
            Nat.mul_le_mul_left _ hSLbad
        _ = Fintype.card F ^ (L + 1) * (Finset.univ \ S₀).card := by
            rw [pow_succ', mul_assoc]
    · intro u hu
      have h1 := hSL'rk u hu
      rw [Nat.div_div_eq_div_mul, ← pow_succ] at h1
      let eV : V' ≃ₗ[F] Vnext := Submodule.equivMapOfInjective VL.subtype VL.injective_subtype V'
      let eW : W' ≃ₗ[F] Wnext := Submodule.equivMapOfInjective WL.subtype WL.injective_subtype W'
      have heq_map : eW.toLinearMap.dualMap.comp
          ((Wnext.subtype.dualMap.comp ((T u).domRestrict Vnext)).comp eV.toLinearMap) =
          W'.subtype.dualMap.comp ((TL u).domRestrict V') := by
        ext v w
        rfl
      have hrk_eq : Module.finrank F (LinearMap.range
          (Wnext.subtype.dualMap.comp ((T u).domRestrict Vnext))) =
          Module.finrank F (LinearMap.range
            (W'.subtype.dualMap.comp ((TL u).domRestrict V'))) := by
        conv_rhs =>
          rw [← heq_map, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
            Submodule.map_top]
        exact (Submodule.equivMapOfInjective _
          (LinearMap.dualMap_injective_of_surjective eW.surjective) _).finrank_eq
      rw [hrk_eq]
      exact h1

/-- Parametric discrete slice-rank upper bound from analytic rank over any finite field `F` and
finite-dimensional `F`-vector spaces `V, W` (with `[Fintype U]`): for any `L, ρ₀ : ℕ` with
`ρ₀ < |F| ^ L` and
`|F| ^ (-(ρ₀ + 1 : ℤ)) < (1 - |F|⁻¹) ^ 2 * |F| ^ (-(trilinearAnalyticRank T + L))`,
`trilinearSliceRank T ≤ ⌈trilinearAnalyticRank T⌉₊ + 2 * ∑ j ∈ Finset.range L, ρ₀ / |F| ^ j`. -/
theorem trilinearSliceRank_le_ceil_add_two_mul_sum_div
    {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) {L ρ₀ : ℕ}
    (hρL : ρ₀ < Fintype.card F ^ L)
    (htail : (Fintype.card F : ℝ) ^ (-(ρ₀ + 1 : ℤ)) <
      (1 - (Fintype.card F : ℝ)⁻¹) ^ 2 *
        (Fintype.card F : ℝ) ^ (-(trilinearAnalyticRank T + (L : ℝ)))) :
    trilinearSliceRank T ≤
      ⌈trilinearAnalyticRank T⌉₊ + 2 * ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j := by
  classical
  have : FiniteDimensional F U := Module.Finite.of_finite
  have : Finite V := Finite.of_surjective _ (Module.finBasis F V).equivFun.symm.surjective
  have : Fintype V := Fintype.ofFinite V
  let q : ℕ := Fintype.card F
  let qR : ℝ := (q : ℝ)
  let a : ℝ := trilinearAnalyticRank T
  let k : ℕ := ⌈a⌉₊
  have hq1 : (1 : ℝ) < qR := one_lt_card_field F
  have hqpos : (0 : ℝ) < qR := by linarith
  have hUpos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : U)⟩
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : V)⟩
  let M : V →ₗ[F] U →ₗ[F] W →ₗ[F] F := T.flip
  let G : Finset V := Finset.univ.filter fun v =>
    Module.finrank F U - Module.finrank F (LinearMap.ker (M v)) ≤ k
  let B : Finset U := Finset.univ.filter fun u => ρ₀ < Module.finrank F (LinearMap.range (T u))
  have hdouble : (∑ v : V, (Fintype.card (LinearMap.ker (M v)) : ℝ)) =
      (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) := by
    have hcount : ∑ v : V, (Finset.univ.filter fun u : U => T u v = 0).card =
        ∑ u : U, (Finset.univ.filter fun v : V => T u v = 0).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    calc (∑ v : V, (Fintype.card (LinearMap.ker (M v)) : ℝ))
        = ∑ v : V, ((Finset.univ.filter fun u : U => T u v = 0).card : ℝ) :=
          Finset.sum_congr rfl fun v _ => by exact_mod_cast Fintype.card_subtype _
      _ = ∑ u : U, ((Finset.univ.filter fun v : V => T u v = 0).card : ℝ) := by
          exact_mod_cast hcount
      _ = ∑ u : U, (Fintype.card (LinearMap.ker (T u)) : ℝ) :=
          Finset.sum_congr rfl fun u _ => by exact_mod_cast (Fintype.card_subtype _).symm
      _ = (Fintype.card V : ℝ) *
            ∑ u : U, qR ^ (-(Module.finrank F (LinearMap.range (T u)) : ℤ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => card_ker_eq_mul_zpow_neg_finrank (T u)
      _ = (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) := by
          dsimp only [qR, q, a]
          rw [rpow_neg_trilinearAnalyticRank T]
          field_simp [hUpos.ne']
  have hGsum : (1 - qR⁻¹) * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) ≤
      ∑ v ∈ G, (Fintype.card (LinearMap.ker (M v)) : ℝ) := by
    have hterm : ∀ v ∈ Finset.univ \ G, (Fintype.card (LinearMap.ker (M v)) : ℝ) ≤
        (Fintype.card U : ℝ) * (qR⁻¹ * qR ^ (-a)) := by
      intro v hv
      have hgt : k < Module.finrank F (LinearMap.range (M v)) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (M v)
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, G, Finset.mem_filter, not_le] at hv
        omega
      rw [card_ker_eq_mul_zpow_neg_finrank (M v), ← Real.rpow_intCast]
      refine mul_le_mul_of_nonneg_left ?_ hUpos.le
      rw [← Real.rpow_neg_one, ← Real.rpow_add hqpos]
      refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
      have hkge : a ≤ (k : ℝ) := Nat.le_ceil a
      cast_linarith [hkge, hgt]
    have hnotG : ∑ v ∈ Finset.univ \ G, (Fintype.card (LinearMap.ker (M v)) : ℝ) ≤
        qR⁻¹ * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a) :=
      (Finset.sum_le_sum hterm).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hle : ((Finset.univ \ G).card : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_le_univ (Finset.univ \ G)
        have hnn : 0 ≤ (Fintype.card U : ℝ) * (qR⁻¹ * qR ^ (-a)) := by positivity
        linarith [mul_le_mul_of_nonneg_right hle hnn]
    have hsplit : (∑ v ∈ G, (Fintype.card (LinearMap.ker (M v)) : ℝ)) +
        (∑ v ∈ Finset.univ \ G, (Fintype.card (LinearMap.ker (M v)) : ℝ)) =
        ∑ v : V, (Fintype.card (LinearMap.ker (M v)) : ℝ) :=
      Finset.sum_add_sum_compl G _
    linarith
  have hBsum : ∑ v ∈ G, ((Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ B).card : ℝ) ≤
      (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) := by
    have hswap : ∑ v : V, (Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ B).card =
        ∑ u ∈ B, (Finset.univ.filter fun v : V => T u v = 0).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ u : U, (∑ v : V, if T u v = 0 ∧ u ∈ B then (1 : ℕ) else 0) =
          if u ∈ B then ∑ v : V, if T u v = 0 then 1 else 0 else 0 := fun u => by
        by_cases hu : u ∈ B <;>
          simp only [hu, and_true, and_false, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    calc ∑ v ∈ G, ((Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ B).card : ℝ)
        ≤ ∑ v : V, ((Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ B).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = ∑ u ∈ B, (Fintype.card (LinearMap.ker (T u)) : ℝ) := by
          rw [show (∑ v : V, ((Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ B).card : ℝ)) =
            ∑ u ∈ B, ((Finset.univ.filter fun v : V => T u v = 0).card : ℝ) by exact_mod_cast hswap]
          exact Finset.sum_congr rfl fun u _ => by exact_mod_cast (Fintype.card_subtype _).symm
      _ ≤ ∑ _u ∈ B, (Fintype.card V : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) :=
          Finset.sum_le_sum fun u hu => by
            rw [card_ker_eq_mul_zpow_neg_finrank (T u)]
            have hgt : ρ₀ + 1 ≤ Module.finrank F (LinearMap.range (T u)) :=
              (Finset.mem_filter.mp hu).2
            exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq1.le (by omega)) hVpos.le
      _ ≤ (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hBcard : (B.card : ℝ) ≤ (Fintype.card U : ℝ) := by
            exact_mod_cast Finset.card_le_univ B
          have hnn : 0 ≤ (Fintype.card V : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) := by positivity
          linarith [mul_le_mul_of_nonneg_right hBcard hnn]
  let α : ℝ := (1 - qR⁻¹) * qR ^ (-(L : ℝ))
  have hstrict :
      ∑ v ∈ G, ((Finset.univ.filter fun u : U => T u v = 0 ∧ u ∈ B).card : ℝ) <
        α * ∑ v ∈ G, (Fintype.card (LinearMap.ker (M v)) : ℝ) := by
    have hαpos : 0 < α :=
      mul_pos (sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr hq1))) (Real.rpow_pos_of_pos hqpos _)
    have htail' : (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-(ρ₀ + 1 : ℤ)) <
        α * ((1 - qR⁻¹) * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a)) := by
      have hrhs : α * ((1 - qR⁻¹) * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * qR ^ (-a)) =
          (Fintype.card V : ℝ) * (Fintype.card U : ℝ) *
            ((1 - qR⁻¹) ^ 2 * qR ^ (-(a + (L : ℝ)))) := by
        have hpow : qR ^ (-(L : ℝ)) * qR ^ (-a) = qR ^ (-(a + (L : ℝ))) := by
          rw [← Real.rpow_add hqpos]
          congr 1
          ring
        dsimp only [α]
        linear_combination
          (1 - qR⁻¹) ^ 2 * (Fintype.card V : ℝ) * (Fintype.card U : ℝ) * hpow
      rw [hrhs]
      exact mul_lt_mul_of_pos_left htail (mul_pos hVpos hUpos)
    exact (hBsum.trans_lt htail').trans_le (mul_le_mul_of_nonneg_left hGsum hαpos.le)
  have hex_v : ∃ v₀ ∈ G,
      ((Finset.univ.filter fun u : U => T u v₀ = 0 ∧ u ∈ B).card : ℝ) <
        α * (Fintype.card (LinearMap.ker (M v₀)) : ℝ) := by
    by_contra hall
    push Not at hall
    linarith [Finset.mul_sum G (fun v : V => (Fintype.card (LinearMap.ker (M v)) : ℝ)) α,
      Finset.sum_le_sum hall]
  obtain ⟨v₀, hv₀G, hv₀bad⟩ := hex_v
  let U₁ : Submodule F U := LinearMap.ker (M v₀)
  have hU₁cod : Module.finrank F U - Module.finrank F U₁ ≤ k := (Finset.mem_filter.mp hv₀G).2
  let T₁ : U₁ →ₗ[F] V →ₗ[F] W →ₗ[F] F := T.domRestrict U₁
  let S₀ : Finset U₁ := Finset.univ.filter fun u => Module.finrank F (LinearMap.range (T₁ u)) ≤ ρ₀
  have hbad_eq : (Finset.univ \ S₀).card =
      (Finset.univ.filter fun u : U => T u v₀ = 0 ∧ u ∈ B).card := by
    refine Finset.card_bij (fun (u : U₁) _ => u.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₀, Finset.mem_filter, not_le] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    · intro u hu
      obtain ⟨_, hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, hu1⟩, by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₀, Finset.mem_filter, not_le]
        exact (Finset.mem_filter.mp hu2).2, rfl⟩
  have hbad_lt_real : (q ^ L : ℝ) * ((Finset.univ \ S₀).card : ℝ) <
      (1 - qR⁻¹) * (Fintype.card U₁ : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hv₀bad (Real.rpow_pos_of_pos hqpos (L : ℝ))
    have hcancel : qR ^ (L : ℝ) * α = 1 - qR⁻¹ := by
      dsimp only [α]
      rw [mul_left_comm, ← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [← mul_assoc, hcancel, ← hbad_eq] at h1
    simpa only [Real.rpow_natCast, Nat.cast_pow] using h1
  have hbad0 : q ^ L * (Finset.univ \ S₀).card < Fintype.card U₁ := by
    have hU₁pos : (0 : ℝ) < (Fintype.card U₁ : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : U₁)⟩
    have h1 : (q ^ L : ℝ) * ((Finset.univ \ S₀).card : ℝ) < (Fintype.card U₁ : ℝ) :=
      hbad_lt_real.trans (by nlinarith [inv_pos.mpr hqpos])
    exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_pow] using h1 :
      ((q ^ L * (Finset.univ \ S₀).card : ℕ) : ℝ) < (Fintype.card U₁ : ℝ))
  obtain ⟨VL, WL, SL, hVLcod, hWLcod, hSLbad, hSLrk⟩ :=
    dense_rank_division_iter T₁ S₀ ρ₀ L (fun _ hu => (Finset.mem_filter.mp hu).2) hbad0
  let TL : U₁ →ₗ[F] VL →ₗ[F] WL →ₗ[F] F := restrictTrilinear T₁ VL WL
  have hSL_ker : ∀ u ∈ SL, u ∈ LinearMap.ker TL := fun u hu => by
    have hbot : LinearMap.range (TL u) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (Nat.div_eq_of_lt hρL ▸ hSLrk u hu))
    rw [LinearMap.mem_ker]
    ext v w
    have hmem : TL u v ∈ (⊥ : Submodule F (WL →ₗ[F] F)) := hbot ▸ LinearMap.mem_range_self (TL u) v
    exact LinearMap.congr_fun ((Submodule.mem_bot F).mp hmem) w
  have hker_top : LinearMap.ker TL = ⊤ := by
    by_contra hne
    have hker_card : q * Fintype.card (LinearMap.ker TL) ≤ Fintype.card U₁ := by
      rw [card_submodule_eq_pow (LinearMap.ker TL), card_submodule_eq_pow U₁, ← pow_succ']
      exact Nat.pow_le_pow_right Fintype.card_pos (Submodule.finrank_lt hne)
    have hSL_le_ker : SL.card ≤ Fintype.card (LinearMap.ker TL) := by
      rw [Fintype.card_subtype]
      exact Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hSL_ker u hu⟩
    have hSL_compl : SL.card + (Finset.univ \ SL).card = Fintype.card U₁ := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Nat.add_sub_of_le (Finset.card_le_univ SL)]
    have hSLbad_real : ((Finset.univ \ SL).card : ℝ) < (1 - qR⁻¹) * (Fintype.card U₁ : ℝ) :=
      (by exact_mod_cast hSLbad : ((Finset.univ \ SL).card : ℝ) ≤
        (q ^ L : ℝ) * ((Finset.univ \ S₀).card : ℝ)).trans_lt hbad_lt_real
    have hmul : qR * (SL.card : ℝ) ≤ (Fintype.card U₁ : ℝ) := by
      have hnat : q * SL.card ≤ Fintype.card U₁ :=
        (Nat.mul_le_mul_left q hSL_le_ker).trans hker_card
      dsimp only [qR]
      exact_mod_cast hnat
    have hSL_le_real : (SL.card : ℝ) ≤ qR⁻¹ * (Fintype.card U₁ : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀' hqpos]
      exact hmul
    cast_linarith [hSL_compl, hSLbad_real, hSL_le_real]
  refine trilinearSliceRank_le U₁ VL WL ?_ fun u hu v hv w hw => ?_
  · change (Module.finrank F U - Module.finrank F U₁) +
        (Module.finrank F V - Module.finrank F VL) +
        (Module.finrank F W - Module.finrank F WL) ≤
        k + 2 * ∑ j ∈ Finset.range L, ρ₀ / Fintype.card F ^ j
    omega
  have hmem : (⟨u, hu⟩ : U₁) ∈ LinearMap.ker TL := hker_top.symm ▸ Submodule.mem_top
  exact LinearMap.congr_fun (LinearMap.congr_fun hmem ⟨v, hv⟩) ⟨w, hw⟩

/-- Elementary digit-tail upper bound: for `q ≥ 2`, `1 ≤ r`, and `r < q ^ L`,
`(q - 1) * ∑ j ∈ Finset.range L, r / q ^ j ≤ q * r - 1`. -/
private theorem mul_sum_div_pow_le {q r L : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hrL : r < q ^ L) :
    (q - 1) * ∑ j ∈ Finset.range L, r / q ^ j ≤ q * r - 1 := by
  induction L generalizing r with
  | zero =>
    simp only [pow_zero] at hrL
    omega
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hdiv : ∀ j : ℕ, r / q ^ (j + 1) = (r / q) / q ^ j := fun j => by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hdiv]
    by_cases h0 : r / q = 0
    · simp only [h0, Nat.zero_div, Finset.sum_const_zero, zero_add]
      have hrle : r ≤ q * r := Nat.le_mul_of_pos_left r (by omega)
      have hsub : (q - 1) * r = q * r - r := by rw [Nat.sub_mul, one_mul]
      omega
    · have hr' : 1 ≤ r / q := Nat.pos_of_ne_zero h0
      have hr'L : r / q < q ^ L := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hrL
      have hih := ih hr' hr'L
      have hqr : q * (r / q) ≤ r := Nat.mul_div_le r q
      have hstep : (q - 1) * ∑ j ∈ Finset.range L, (r / q) / q ^ j ≤ r - 1 := by omega
      rw [mul_add]
      have hrle : r ≤ q * r := Nat.le_mul_of_pos_left r (by omega)
      have hmul : (q - 1) * r = q * r - r := by rw [Nat.sub_mul, one_mul]
      omega

private theorem add_two_lt_pow_two_succ (m : ℕ) (hm : 1 ≤ m) : m + 2 < 2 ^ (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      have h : k + 1 + 2 < 2 ^ (k + 1 + 1) := ih (by omega)
      have hpow : 2 ^ (k + 1 + 1 + 1) = 2 ^ (k + 1 + 1) * 2 := pow_succ 2 (k + 1 + 1)
      omega

private theorem add_one_lt_mul_pow {q : ℕ} (hq : 3 ≤ q) (m : ℕ) :
    m + 1 < q * (q - 1) * q ^ m := by
  have h1 : m + 1 ≤ q ^ m := by
    induction m with
    | zero => simp only [zero_add, pow_zero, le_refl]
    | succ m ih =>
      rw [pow_succ]
      have : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
      nlinarith
  have hqm1 : 2 ≤ q - 1 := by omega
  have h2 : 2 ≤ q * (q - 1) := by nlinarith
  nlinarith

private theorem tail_bound_of_rpow_le {q ρ₀ L δ : ℕ} {a : ℝ} (hq : 2 ≤ q)
    (hsq : (q : ℝ) ^ (-(δ : ℝ)) ≤ (1 - (q : ℝ)⁻¹) ^ 2) (hexp : a + (L : ℝ) + (δ : ℝ) < ρ₀ + 1) :
    (q : ℝ) ^ (-(ρ₀ + 1 : ℤ)) < (1 - (q : ℝ)⁻¹) ^ 2 * (q : ℝ) ^ (-(a + (L : ℝ))) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlt : (q : ℝ) ^ (-(ρ₀ + 1 : ℤ)) < (q : ℝ) ^ (-(δ : ℝ)) * (q : ℝ) ^ (-(a + (L : ℝ))) := by
    rw [← Real.rpow_add hqpos, ← Real.rpow_intCast]
    refine Real.rpow_lt_rpow_of_exponent_lt hq1 ?_
    cast_linarith [hexp]
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hsq (Real.rpow_pos_of_pos hqpos _).le)

/-- All-finite-field trilinear slice-vs-analytic rank bound: over every finite field `F` of size
`q = Fintype.card F` and finite-dimensional `F`-vector spaces `V, W` (with `[Fintype U]`), every
trilinear form `T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F` of analytic rank `a = trilinearAnalyticRank T`
satisfies
`(trilinearSliceRank T : ℝ) ≤ (4 + 2 / (q - 1)) * a + (2 + 2 / (q - 1)) * Real.logb q (a + 1) + Cq`
with `Cq = 19` for `q = 2`, `Cq = 9` for `q = 3`, and `Cq = 8` for `q ≥ 4`. -/
theorem trilinearSliceRank_le_of_analyticRank {F U V W : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    let q := Fintype.card F
    let a := trilinearAnalyticRank T
    let Cq : ℝ := if q = 2 then 19 else if q = 3 then 9 else 8
    (trilinearSliceRank T : ℝ) ≤
      (4 + 2 / ((q : ℝ) - 1)) * a + (2 + 2 / ((q : ℝ) - 1)) * Real.logb q (a + 1) + Cq := by
  have : FiniteDimensional F U := Module.Finite.of_finite
  intro q a Cq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := one_lt_card_field F
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have ha : 0 ≤ a := trilinearAnalyticRank_nonneg T
  have hlog_nonneg : 0 ≤ Real.logb (q : ℝ) (a + 1) := Real.logb_nonneg hq1 (by linarith)
  let δ : ℕ := if q = 2 then 2 else 1
  have hsq : (q : ℝ) ^ (-(δ : ℝ)) ≤ (1 - (q : ℝ)⁻¹) ^ 2 := by
    by_cases hqeq2 : q = 2
    · have hqR : (q : ℝ) = 2 := by exact_mod_cast hqeq2
      have hδ : (δ : ℝ) = 2 := by simp only [δ, hqeq2, ↓reduceIte, Nat.cast_ofNat]
      rw [hqR, hδ]
      norm_num
    · have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
      have hδ : (δ : ℝ) = 1 := by simp only [δ, hqeq2, ↓reduceIte, Nat.cast_one]
      rw [hδ, Real.rpow_neg_one]
      have hdiff : (1 - (q : ℝ)⁻¹) ^ 2 - (q : ℝ)⁻¹ =
          ((q : ℝ) ^ 2 - 3 * (q : ℝ) + 1) / (q : ℝ) ^ 2 := by
        field_simp [hqpos.ne']
        ring
      have hnum : 0 < (q : ℝ) ^ 2 - 3 * (q : ℝ) + 1 := by nlinarith
      linarith [div_pos hnum (sq_pos_of_pos hqpos)]
  by_cases ha1 : a < 1
  · have hceil : ⌈a⌉₊ ≤ 1 := Nat.ceil_le.mpr (by cast_linarith [ha1])
    have hca : 0 ≤ (4 + 2 / ((q : ℝ) - 1)) * a := mul_nonneg (by positivity) ha
    have hcl : 0 ≤ (2 + 2 / ((q : ℝ) - 1)) * Real.logb (q : ℝ) (a + 1) :=
      mul_nonneg (by positivity) hlog_nonneg
    by_cases hqeq2 : q = 2
    · have hdisc := trilinearSliceRank_le_ceil_add_two_mul_sum_div T (L := 3) (ρ₀ := 5)
        (by rw [show Fintype.card F = 2 from hqeq2]; decide)
        (tail_bound_of_rpow_le hq2 hsq (by simp only [δ, hqeq2, ↓reduceIte]; cast_linarith [ha1]))
      have hsum : ∑ j ∈ Finset.range 3, 5 / Fintype.card F ^ j = 8 := by
        rw [show Fintype.card F = 2 from hqeq2]
        decide
      have hd : trilinearSliceRank T ≤ ⌈a⌉₊ + 2 * ∑ j ∈ Finset.range 3, 5 / Fintype.card F ^ j :=
        hdisc
      have hsrk : trilinearSliceRank T ≤ 17 := by omega
      have hCq : Cq = 19 := by simp only [Cq, hqeq2, ↓reduceIte]
      rw [hCq]
      cast_linarith [hsrk, hca, hcl]
    · have hdisc := trilinearSliceRank_le_ceil_add_two_mul_sum_div T (L := 1) (ρ₀ := 2)
        (by simp only [pow_one]; change 2 < q; omega)
        (tail_bound_of_rpow_le hq2 hsq (by simp only [δ, hqeq2, ↓reduceIte]; cast_linarith [ha1]))
      have hsum : ∑ j ∈ Finset.range 1, 2 / Fintype.card F ^ j = 2 := by
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
      have hd : trilinearSliceRank T ≤ ⌈a⌉₊ + 2 * ∑ j ∈ Finset.range 1, 2 / Fintype.card F ^ j :=
        hdisc
      have hsrk : trilinearSliceRank T ≤ 5 := by omega
      have hCq : (8 : ℝ) ≤ Cq := by
        simp only [Cq, hqeq2, ↓reduceIte]
        split_ifs <;> norm_num
      cast_linarith [hsrk, hca, hcl, hCq]
  · push Not at ha1
    let n : ℕ := ⌊a⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ha1)
    have hn_le : (n : ℝ) ≤ a := Nat.floor_le ha
    have ha_lt : a < (n : ℝ) + 1 := Nat.lt_floor_add_one a
    let m : ℕ := Nat.log q (n + 1)
    have hm_pow : q ^ m ≤ n + 1 := Nat.pow_log_le_self q (by omega)
    have hn_lt : n + 1 < q ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
    let L : ℕ := m + 2
    let ρ₀ : ℕ := n + m + δ + 2
    have hρL : ρ₀ < q ^ L := by
      by_cases hqeq2 : q = 2
      · have hm1 : 1 ≤ m :=
          Nat.le_log_of_pow_le (by omega) (by rw [hqeq2]; omega : q ^ 1 ≤ n + 1)
        have hstep := add_two_lt_pow_two_succ m hm1
        have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ, mul_two]
        simp only [ρ₀, L, δ, hqeq2, ↓reduceIte] at hn_lt ⊢
        omega
      · have hq3 : 3 ≤ q := by omega
        have hstep := add_one_lt_mul_pow hq3 m
        have hpow : q ^ (m + 2) = q ^ (m + 1) + q * (q - 1) * q ^ m := by
          have h1 : q ^ (m + 2) = q * q * q ^ m := by
            rw [pow_add, pow_two]
            ring
          have hsub : q * (q - 1) = q * q - q := by rw [Nat.mul_sub, mul_one]
          rw [h1, pow_succ', hsub, Nat.sub_mul,
            Nat.add_sub_cancel' (Nat.mul_le_mul_right _ (Nat.le_mul_self q))]
        simp only [ρ₀, L, δ, hqeq2, ↓reduceIte]
        omega
    have hdisc := trilinearSliceRank_le_ceil_add_two_mul_sum_div T (L := L) (ρ₀ := ρ₀) hρL
      (tail_bound_of_rpow_le hq2 hsq (by dsimp only [ρ₀, L]; cast_linarith [ha_lt]))
    have hsum_mul := mul_sum_div_pow_le (q := q) (r := ρ₀) (L := L) hq2 (by omega) hρL
    have hsum_real : ((∑ j ∈ Finset.range L, ρ₀ / q ^ j : ℕ) : ℝ) ≤
        ((q : ℝ) * (ρ₀ : ℝ) - 1) / ((q : ℝ) - 1) := by
      rw [le_div_iff₀' hqm1]
      have h1 : 1 ≤ q * ρ₀ := Nat.mul_pos (by omega) (by omega)
      have hc : (((q - 1) * ∑ j ∈ Finset.range L, ρ₀ / q ^ j : ℕ) : ℝ) ≤
          ((q * ρ₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_mul
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub h1, Nat.cast_mul,
        Nat.cast_one] at hc
      exact hc
    have hsrk_real : (trilinearSliceRank T : ℝ) ≤
        (⌈a⌉₊ : ℝ) + 2 * (((q : ℝ) * (ρ₀ : ℝ) - 1) / ((q : ℝ) - 1)) := by
      cast_linarith [hdisc, hsum_real]
    have hceil_le : (⌈a⌉₊ : ℝ) ≤ a + 1 := (Nat.ceil_lt_add_one ha).le
    have hm_le : (m : ℝ) ≤ Real.logb (q : ℝ) (a + 1) := by
      rw [Real.le_logb_iff_rpow_le hq1 (by linarith), Real.rpow_natCast]
      cast_linarith [hm_pow, hn_le]
    have hρR : (ρ₀ : ℝ) ≤ a + Real.logb (q : ℝ) (a + 1) + (δ : ℝ) + 2 := by
      dsimp only [ρ₀]
      cast_linarith [hn_le, hm_le]
    have hcoeff : (2 * (q : ℝ)) / ((q : ℝ) - 1) = 2 + 2 / ((q : ℝ) - 1) := by
      field_simp [hqm1.ne']
      ring
    have hbound1 : (trilinearSliceRank T : ℝ) ≤
        (3 + 2 / ((q : ℝ) - 1)) * a + (2 + 2 / ((q : ℝ) - 1)) * Real.logb (q : ℝ) (a + 1) +
          (5 + 2 * (δ : ℝ) + (2 + 2 * (δ : ℝ)) / ((q : ℝ) - 1)) := by
      have h2q : 0 ≤ (2 * (q : ℝ)) / ((q : ℝ) - 1) := by positivity
      have hstep : 2 * (((q : ℝ) * (ρ₀ : ℝ) - 1) / ((q : ℝ) - 1)) ≤
          (2 + 2 / ((q : ℝ) - 1)) * (a + Real.logb (q : ℝ) (a + 1) + (δ : ℝ) + 2) -
            2 / ((q : ℝ) - 1) := by
        rw [← hcoeff]
        have heq : 2 * (((q : ℝ) * (ρ₀ : ℝ) - 1) / ((q : ℝ) - 1)) =
            (2 * (q : ℝ)) / ((q : ℝ) - 1) * (ρ₀ : ℝ) - 2 / ((q : ℝ) - 1) := by ring
        rw [heq]
        linarith [mul_le_mul_of_nonneg_left hρR h2q]
      linarith [show (a + 1) + ((2 + 2 / ((q : ℝ) - 1)) *
          (a + Real.logb (q : ℝ) (a + 1) + (δ : ℝ) + 2) - 2 / ((q : ℝ) - 1)) =
        (3 + 2 / ((q : ℝ) - 1)) * a + (2 + 2 / ((q : ℝ) - 1)) * Real.logb (q : ℝ) (a + 1) +
          (5 + 2 * (δ : ℝ) + (2 + 2 * (δ : ℝ)) / ((q : ℝ) - 1)) by ring]
    have hmargin : 5 + 2 * (δ : ℝ) + (2 + 2 * (δ : ℝ)) / ((q : ℝ) - 1) ≤ a + Cq := by
      by_cases hqeq2 : q = 2
      · have hqR : (q : ℝ) = 2 := by exact_mod_cast hqeq2
        have hCq2 : Cq = 19 := by simp only [Cq, hqeq2, ↓reduceIte]
        have hδ2 : (δ : ℝ) = 2 := by simp only [δ, hqeq2, ↓reduceIte, Nat.cast_ofNat]
        rw [hCq2, hδ2, hqR]
        linarith
      · have hδ : (δ : ℝ) = 1 := by simp only [δ, hqeq2, ↓reduceIte, Nat.cast_one]
        rw [hδ]
        by_cases hqeq3 : q = 3
        · have hqR : (q : ℝ) = 3 := by exact_mod_cast hqeq3
          have hCq3 : Cq = 9 := by simp only [Cq, hqeq3]; norm_num
          rw [hCq3, hqR]
          linarith
        · have hCq8 : Cq = 8 := by simp only [Cq, hqeq2, hqeq3, ↓reduceIte]
          have h4div : (2 + 2 * (1 : ℝ)) / ((q : ℝ) - 1) ≤ 4 / 3 := by
            rw [div_le_div_iff₀ hqm1 (by norm_num)]
            have hq4 : 4 ≤ q := by omega
            cast_linarith
          rw [hCq8]
          linarith
    linarith

end Cslib.Tensor

end
