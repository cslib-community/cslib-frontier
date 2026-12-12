/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Defs.LinearOrder

import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.LeftShifting
import CslibFrontier.Foundations.LinearAlgebra.FinSpan
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Alon–Füredi Weighted `t`-Threshold Skew Bollobás Theorem and Strict Separations

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proof of the unified weighted
`t`-threshold skew Bollobás theorem combining Frankl (1982), Füredi (1984), and Alon (1985) via
Vandermonde-kernel subspace reduction, Kronecker generic rational projection, and exterior-power
linear independence over `ℚ`, together with sharp extremal witnesses and strict separations from
the symmetric Bollobás LYM inequality.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.sum_choose_le_of_skew_card_inter_gt`: unified weighted
  `t`-threshold skew Bollobás inequality
  `∑ i, ((a - max (A i).card t) + (b - max (B i).card t)).choose (a - max (A i).card t) ≤
  (a + b - 2 * t).choose (a - t)`.
* `Cslib.Combinatorics.ExtremalSetFamily.skew_bollobas_alon_furedi_corollaries`: weighted `t = 0`
  Alon–Frankl specialization and Füredi's unweighted `t`-threshold bound with matching extremal
  families for all `t ≤ a, t ≤ b`.
* `Cslib.Combinatorics.ExtremalSetFamily.exists_skew_not_symm_extremal_and_lym_violation`: strict
  separations between skew and symmetric Bollobás hypotheses, including a `2`-pair skew family
  with symmetric LYM sum `2 > 1`.

## Implementation notes

The core proof separates cleanly into three reusable linear-algebraic steps over `ℚ`:
1. `vandermonde_ker_finrank`: intersecting the coordinate subspace `coordSubspace S` with the
   kernel of the `t`-moment Vandermonde map yields dimension `S.card - t`.
2. `exists_rat_proj_det_ne_zero`: Kronecker polynomial specialization finds a single `m × K`
   rational projection keeping every full-column-rank `K × m` matrix nonsingular.
3. `exterior_skew_bound_of_subspaces`: exterior-power wedges of projected bases form an
   upper-triangular pairing over `⋀[ℚ]^b' (Fin m → ℚ)`, bounding the replicated index set by
   `(a' + b').choose a'`.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open LeftShifting
open scoped BigOperators Matrix

universe u v

section SkewBollobasHelpers

/-- Base-`M` positional encoding `f ↦ ∑ r : Fin m, (f r).val * M ^ r.val` is injective whenever
every digit `(f r).val < M`. -/
private lemma base_digits_injective {m K M : ℕ} (hKM : K ≤ M) :
    Function.Injective fun f : Fin m → Fin K => ∑ r : Fin m, (f r).val * M ^ r.val := by
  induction m with
  | zero =>
    intro f g _
    ext r
    exact r.elim0
  | succ m ih =>
    intro f g heq
    have hMpos : 0 < M := by
      rcases eq_or_ne K 0 with rfl | hK
      · exact False.elim ((f 0).elim0)
      · omega
    have hsplit : ∀ h : Fin (m + 1) → Fin K,
        ∑ r : Fin (m + 1), (h r).val * M ^ r.val =
          (h 0).val + M * ∑ r : Fin m, (h r.succ).val * M ^ r.val := fun h => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.val_succ, pow_succ']
      ring
    dsimp only at heq
    rw [hsplit f, hsplit g] at heq
    have hf0 : (f 0).val < M := lt_of_lt_of_le (f 0).isLt hKM
    have hg0 : (g 0).val < M := lt_of_lt_of_le (g 0).isLt hKM
    have hmod := congrArg (· % M) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hmod
    have hdiv := congrArg (· / M) heq
    rw [Nat.add_mul_div_left _ _ hMpos, Nat.add_mul_div_left _ _ hMpos,
      Nat.div_eq_of_lt hf0, Nat.div_eq_of_lt hg0, zero_add, zero_add] at hdiv
    have htail := ih hdiv
    ext r
    refine Fin.cases ?_ (fun i => ?_) r
    · exact hmod
    · exact congrArg (fun h => (h i).val) htail

/-- Given a `K × m` rational matrix `B` whose `m` columns are linearly independent, there exists a
row selection `f₀ : Fin m → Fin K` such that the `m × m` submatrix `B.submatrix f₀ id` has
nonzero determinant. -/
private lemma exists_row_submatrix_det_ne_zero {K m : ℕ} (B : Matrix (Fin K) (Fin m) ℚ)
    (hcol : LinearIndependent ℚ fun j : Fin m => fun i : Fin K => B i j) :
    ∃ f₀ : Fin m → Fin K, (B.submatrix f₀ id).det ≠ 0 := by
  have hcol' : LinearIndependent ℚ B.col := hcol
  have hspan : Submodule.span ℚ (Set.range B.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [B.finrank_span_range_row, ← B.finrank_span_range_col,
        finrank_span_eq_card hcol', Module.finrank_pi, Fintype.card_fin]
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent ℚ (Set.range B.row)
  rw [hspan] at hs_sp
  let _ : Fintype s := ((Set.finite_range _).subset hs_sub).fintype
  let b := Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_sp])
  have hcard_s : Fintype.card s = m := by
    simpa [Module.finrank_pi] using (Module.finrank_eq_card_basis b).symm
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  choose f₀ hf₀ using fun r : Fin m => hs_sub (e r).property
  refine ⟨f₀, fun hdet0 => ?_⟩
  have hli_rows : LinearIndependent ℚ (B.submatrix f₀ id).row := by
    convert hs_li.comp e e.injective using 1
    exact funext hf₀
  obtain ⟨w, hw_ne, hw0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := (B.submatrix f₀ id)ᵀ)).mpr
    (by rwa [Matrix.det_transpose])
  exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli_rows w (by
    ext j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw0 j)))

/-- **Kronecker Generic Rational Projection:** given a finite family of full-column-rank
`K × m` rational matrices `B p`, there exists an `m × K` rational matrix `π` such that
`(π * B p).det ≠ 0` for every `p`. -/
private lemma exists_rat_proj_det_ne_zero {J : Type*} [Finite J] {K m : ℕ}
    (B : J → Matrix (Fin K) (Fin m) ℚ)
    (hcol : ∀ p : J, LinearIndependent ℚ fun j : Fin m => fun i : Fin K => B p i j) :
    ∃ π : Matrix (Fin m) (Fin K) ℚ, ∀ p : J, (π * B p).det ≠ 0 := by
  let _ : Fintype J := Fintype.ofFinite J
  set M₀ : ℕ := max 2 K
  let MX : Matrix (Fin m) (Fin K) (Polynomial ℚ) :=
    Matrix.of fun r c => Polynomial.X ^ (c.val * M₀ ^ r.val)
  let polyDet (p : J) : Polynomial ℚ := (MX * (B p).map Polynomial.C).det
  -- Phase 1: Each determinant polynomial `polyDet p` is nonzero by Kronecker monomial separation.
  have hpoly_ne : ∀ p : J, polyDet p ≠ 0 := by
    intro p
    obtain ⟨f₀, hf₀⟩ := exists_row_submatrix_det_ne_zero (B p) (hcol p)
    have hexpand : polyDet p = ∑ f : Fin m → Fin K,
        Polynomial.C ((B p).submatrix f id).det *
          Polynomial.X ^ (∑ r : Fin m, (f r).val * M₀ ^ r.val) := by
      let rowVec (r : Fin m) (c : Fin K) : Fin m → Polynomial ℚ :=
        ((Polynomial.X (R := ℚ)) ^ (c.val * M₀ ^ r.val)) • fun j => Polynomial.C (B p c j)
      have hrows : (MX * (B p).map Polynomial.C) = fun r => ∑ c : Fin K, rowVec r c := by
        ext r j
        simp only [Matrix.mul_apply, MX, Matrix.of_apply, Matrix.map_apply, Finset.sum_apply,
          rowVec, Pi.smul_apply, smul_eq_mul]
      dsimp only [polyDet]
      change Matrix.detRowAlternating (MX * (B p).map Polynomial.C) = _
      rw [hrows]
      change Matrix.detRowAlternating.toMultilinearMap (fun r => ∑ c : Fin K, rowVec r c) = _
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun f _ => ?_
      change Matrix.detRowAlternating
        (fun r => ((Polynomial.X (R := ℚ)) ^ ((f r).val * M₀ ^ r.val)) •
          fun j => Polynomial.C (B p (f r) j)) = _
      rw [AlternatingMap.map_smul_univ]
      change (∏ r : Fin m, (Polynomial.X (R := ℚ)) ^ ((f r).val * M₀ ^ r.val)) *
          (Polynomial.C.mapMatrix ((B p).submatrix f id)).det = _
      rw [← RingHom.map_det Polynomial.C, ← Finset.prod_pow_eq_pow_sum, mul_comm]
    let E₀ : ℕ := ∑ r : Fin m, (f₀ r).val * M₀ ^ r.val
    have hcoeff : (polyDet p).coeff E₀ = ((B p).submatrix f₀ id).det := by
      change Polynomial.lcoeff ℚ E₀ (polyDet p) = _
      rw [hexpand, map_sum, Finset.sum_eq_single f₀]
      · simp [E₀, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro f _ hne
        have hExpNe : ∑ r : Fin m, (f r).val * M₀ ^ r.val ≠ E₀ := fun h =>
          hne (base_digits_injective (le_max_right 2 K) h)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hExpNe.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hf₀ hcoeff.symm
  -- Phase 2: Specialize `X` to a rational `q₀` avoiding all roots of `∏ p, polyDet p`.
  let P_all : Polynomial ℚ := ∏ p : J, polyDet p
  have hPall_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hpoly_ne p
  obtain ⟨q₀, hq₀⟩ := Infinite.exists_notMem_finset P_all.roots.toFinset
  have hPall_eval : P_all.eval q₀ ≠ 0 := by
    intro h0
    apply hq₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPall_ne]
    exact h0
  let π : Matrix (Fin m) (Fin K) ℚ := MX.map (Polynomial.eval q₀)
  refine ⟨π, fun p => ?_⟩
  have heval_det : (π * B p).det = (polyDet p).eval q₀ := by
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom q₀
    have hmat : π * B p = ev.mapMatrix (MX * (B p).map Polynomial.C) := by
      ext r j
      simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, π]
      change _ = ev (∑ c : Fin K, MX r c * Polynomial.C (B p c j))
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul]
      simp [ev, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hmat, ← RingHom.map_det ev]
    rfl
  rw [heval_det]
  intro h0
  apply hPall_eval
  dsimp only [P_all]
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ p) h0

/-- Coordinate-support subspace `{w : Fin N → ℚ | ∀ x ∉ S, w x = 0}`. -/
private def coordSubspace {N : ℕ} (S : Finset (Fin N)) : Submodule ℚ (Fin N → ℚ) where
  carrier := {w : Fin N → ℚ | ∀ x ∉ S, w x = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv x hx := by simp [hu x hx, hv x hx]
  smul_mem' c u hu x hx := by simp [hu x hx]

private lemma mem_coordSubspace {N : ℕ} {S : Finset (Fin N)} {w : Fin N → ℚ} :
    w ∈ coordSubspace S ↔ ∀ x ∉ S, w x = 0 :=
  Iff.rfl

private lemma finrank_coordSubspace {N : ℕ} (S : Finset (Fin N)) :
    Module.finrank ℚ (coordSubspace S) = S.card := by
  let eW : coordSubspace S ≃ₗ[ℚ] (S → ℚ) :=
    { toFun := fun w x => w.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨fun x => if hx : x ∈ S then u ⟨x, hx⟩ else 0, fun x hx => by simp [hx]⟩
      left_inv := fun w => Subtype.ext (funext fun x => by
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, w.property x hx])
      right_inv := fun u => funext fun x => by simp [x.property] }
  rw [eW.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma coordSubspace_inf {N : ℕ} (S₁ S₂ : Finset (Fin N)) :
    coordSubspace S₁ ⊓ coordSubspace S₂ = coordSubspace (S₁ ∩ S₂) := by
  ext w
  rw [Submodule.mem_inf, mem_coordSubspace, mem_coordSubspace, mem_coordSubspace]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    rw [Finset.mem_inter, not_and_or] at hx
    exact hx.elim (h1 x) (h2 x)
  · intro h
    exact ⟨fun x hx => h x (by simp [hx]), fun x hx => h x (by simp [hx])⟩

/-- Vandermonde moment map `(Fin N → ℚ) →ₗ[ℚ] (Fin t → ℚ)`. -/
private def vandermondeMomentMap (N t : ℕ) : (Fin N → ℚ) →ₗ[ℚ] (Fin t → ℚ) where
  toFun w r := ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x
  map_add' u v := by
    ext r
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring

/-- When `S.card ≤ t`, the Vandermonde moment map is injective on `coordSubspace S`. -/
private lemma vandermonde_ker_eq_bot_of_card_le {N : ℕ} (t : ℕ) {S : Finset (Fin N)}
    (hSt : S.card ≤ t) :
    coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t) = ⊥ := by
  rw [eq_bot_iff]
  intro w ⟨hwS, hwH⟩
  simp only [Submodule.mem_bot]
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let v : Fin S.card → ℚ := fun j => ((eS j).val.val : ℚ)
  have hv_inj : Function.Injective v := fun j₁ j₂ h =>
    eS.injective (Subtype.ext (Fin.ext (Nat.cast_injective h)))
  let u : Fin S.card → ℚ := fun j => w (eS j).val
  have hVmul : (Matrix.vandermonde v).transpose *ᵥ u = 0 := by
    ext r
    have hr_lt : r.val < t := lt_of_lt_of_le r.isLt hSt
    have hΦ0 : ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x = 0 := by
      simpa [vandermondeMomentMap] using congrFun hwH ⟨r.val, hr_lt⟩
    have hsum_eq : ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x =
        ∑ j : Fin S.card, (v j ^ r.val) * u j := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hwS x hx])]
      rw [← Finset.sum_coe_sort S (fun x => ((x.val : ℚ) ^ r.val) * w x)]
      exact (Equiv.sum_comp eS (fun x : S => ((x.val.val : ℚ) ^ r.val) * w x.val)).symm
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      hsum_eq] using hΦ0
  have hdet_ne : (Matrix.vandermonde v).transpose.det ≠ 0 :=
    (Matrix.det_transpose (Matrix.vandermonde v)).symm ▸
      Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hu0 : u = 0 := by
    by_contra hne
    exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hne, hVmul⟩)
  ext x
  by_cases hxS : x ∈ S
  · have h0 := congrFun hu0 (eS.symm ⟨x, hxS⟩)
    simpa [u] using h0
  · exact hwS x hxS

/-- When `t ≤ S.card`, the restriction of `vandermondeMomentMap N t` to `coordSubspace S` is
surjective onto `Fin t → ℚ`. -/
private lemma vandermonde_range_eq_top_of_le_card {N : ℕ} (t : ℕ) {S : Finset (Fin N)}
    (htS : t ≤ S.card) :
    LinearMap.range ((vandermondeMomentMap N t).comp (coordSubspace S).subtype) = ⊤ := by
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq htS
  rw [eq_top_iff]
  intro y _
  let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])).symm
  let v : Fin t → ℚ := fun j => ((eT j).val.val : ℚ)
  have hv_inj : Function.Injective v := fun j₁ j₂ h =>
    eT.injective (Subtype.ext (Fin.ext (Nat.cast_injective h)))
  let M : Matrix (Fin t) (Fin t) ℚ := (Matrix.vandermonde v).transpose
  have hdet_ne : M.det ≠ 0 := by
    dsimp only [M]
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hv_inj
  have hM_inj : Function.Injective (Matrix.mulVecLin M) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hne, hu⟩)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hM_inj) y
  let w : Fin N → ℚ := fun x => if hx : x ∈ T then u (eT.symm ⟨x, hx⟩) else 0
  have hwS : w ∈ coordSubspace S := fun x hx => by
    have hxT : x ∉ T := fun h => hx (hTS h)
    simp [w, hxT]
  refine ⟨⟨w, hwS⟩, ?_⟩
  ext r
  have hsum_eq : ∑ x : Fin N, ((x.val : ℚ) ^ r.val) * w x = (M *ᵥ u) r := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => by simp [w, hx])]
    rw [← Finset.sum_coe_sort T (fun x => ((x.val : ℚ) ^ r.val) * w x), ← Equiv.sum_comp eT]
    dsimp only [M, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (⟨(eT j).val, (eT j).property⟩ : T) = eT j := rfl
    simp [Matrix.transpose_apply, Matrix.vandermonde_apply, v, w, (eT j).property, hsub]
  simpa [vandermondeMomentMap, hsum_eq] using congrFun hu r

/-- Key Vandermonde-kernel dimension formula: `finrank (coordSubspace S ⊓ ker Φ) = S.card - t`. -/
private lemma vandermonde_ker_finrank (N t : ℕ) (S : Finset (Fin N)) :
    Module.finrank ℚ ↥(coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t)) =
      S.card - t := by
  have hker : LinearMap.ker ((vandermondeMomentMap N t).comp (coordSubspace S).subtype) =
      (coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t)).comap
        (coordSubspace S).subtype := by
    ext ⟨w, hw⟩
    simp
  have hker_fr :
      Module.finrank ℚ
        (LinearMap.ker ((vandermondeMomentMap N t).comp (coordSubspace S).subtype)) =
        Module.finrank ℚ ↥(coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t)) := by
    rw [hker]
    have hmap : ((coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t)).comap
        (coordSubspace S).subtype).map (coordSubspace S).subtype =
        coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t) :=
      Submodule.map_comap_eq_self (by simp)
    have heq := (Submodule.equivMapOfInjective (coordSubspace S).subtype Subtype.val_injective
      ((coordSubspace S ⊓ LinearMap.ker (vandermondeMomentMap N t)).comap
        (coordSubspace S).subtype)).finrank_eq
    rwa [hmap] at heq
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker ((vandermondeMomentMap N t).comp
      (coordSubspace S).subtype)
  rw [finrank_coordSubspace S, hker_fr] at hrn
  by_cases hSt : S.card ≤ t
  · rw [vandermonde_ker_eq_bot_of_card_le t hSt, finrank_bot]
    omega
  · rw [vandermonde_range_eq_top_of_le_card t (by omega), finrank_top, Module.finrank_pi,
      Fintype.card_fin] at hrn
    omega

/-- Exterior-power skew Bollobás bound for linearly ordered families of subspaces `Utilde p`
(dimension `a'`) and `Vtilde p` (dimension `b'`) in a finite-dimensional `ℚ`-vector space `W`
satisfying `Utilde p ⊓ Vtilde p = ⊥` and `p < q → Utilde p ⊓ Vtilde q ≠ ⊥`. -/
private lemma exterior_skew_bound_of_subspaces {J : Type u} [Fintype J] [LinearOrder J]
    {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    {a' b' : ℕ} (Utilde Vtilde : J → Submodule ℚ W)
    (hUt_fr : ∀ p : J, Module.finrank ℚ (Utilde p) = a')
    (hVt_fr : ∀ p : J, Module.finrank ℚ (Vtilde p) = b')
    (hUVt_diag : ∀ p : J, Utilde p ⊓ Vtilde p = ⊥)
    (hUVt_skew : ∀ {p q : J}, p < q → Utilde p ⊓ Vtilde q ≠ ⊥) :
    Fintype.card J ≤ (a' + b').choose a' := by
  classical
  set m : ℕ := a' + b'
  -- Phase 1: Choose bases for every `Utilde p` and `Vtilde p` and project generically to
  -- `Fin m → ℚ`.
  let mkBasis (S : Submodule ℚ W) {d : ℕ} (hd : Module.finrank ℚ S = d) :
      Module.Basis (Fin d) ℚ S :=
    (Module.Basis.ofVectorSpace ℚ S).reindex
      (Fintype.equivFinOfCardEq
        ((hd ▸ Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ S)).symm))
  let bU (p : J) : Module.Basis (Fin a') ℚ (Utilde p) := mkBasis (Utilde p) (hUt_fr p)
  let bV (p : J) : Module.Basis (Fin b') ℚ (Vtilde p) := mkBasis (Vtilde p) (hVt_fr p)
  let cols (p : J) : Fin m → W := Fin.append (fun r => (bU p r).val) (fun s => (bV p s).val)
  have hcols_li (p : J) : LinearIndependent ℚ (cols p) :=
    Fintype.linearIndependent_iff.mpr fun c hc => by
      dsimp only [cols, m] at hc
      rw [Fin.sum_univ_add] at hc
      simp only [Fin.append_left, Fin.append_right] at hc
      have hxU : ∑ r : Fin a', c (Fin.castAdd b' r) • (bU p r).val = 0 := by
        have hm : ∑ r : Fin a', c (Fin.castAdd b' r) • (bU p r).val ∈ Utilde p ⊓ Vtilde p :=
          ⟨Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (bU p r).property,
           eq_neg_of_add_eq_zero_left hc ▸ Submodule.neg_mem _
             (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (bV p s).property)⟩
        rwa [hUVt_diag p, Submodule.mem_bot] at hm
      have hxV : ∑ s : Fin b', c (Fin.natAdd a' s) • (bV p s).val = 0 := by
        rwa [hxU, zero_add] at hc
      exact Fin.addCases
        (Fintype.linearIndependent_iff.mp (bU p).linearIndependent _
          (Subtype.ext (by
            simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hxU)))
        (Fintype.linearIndependent_iff.mp (bV p).linearIndependent _
          (Subtype.ext (by
            simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hxV)))
  let bW := Module.finBasis ℚ W
  let Bp (p : J) : Matrix (Fin (Module.finrank ℚ W)) (Fin m) ℚ :=
    Matrix.of fun i j => bW.equivFun (cols p j) i
  obtain ⟨π, hπ_det⟩ := exists_rat_proj_det_ne_zero Bp fun p =>
    (hcols_li p).map' bW.equivFun.toLinearMap bW.equivFun.ker
  -- Phase 2: Build the wedge functionals `φ p` and exterior vectors `w q` in `⋀[ℚ]^b' (Fin m → ℚ)`.
  let πLin : W →ₗ[ℚ] (Fin m → ℚ) := (Matrix.mulVecLin π).comp bW.equivFun.toLinearMap
  let aVec (p : J) : Fin a' → (Fin m → ℚ) := fun r => πLin (bU p r).val
  let bVec (q : J) : Fin b' → (Fin m → ℚ) := fun s => πLin (bV q s).val
  let detForm : ExteriorAlgebra ℚ (Fin m → ℚ) →ₗ[ℚ] ℚ :=
    ExteriorAlgebra.liftAlternating fun k =>
      if hk : k = m then
        (Matrix.detRowAlternating (R := ℚ) (n := Fin m)).domDomCongr (finCongr hk.symm)
      else 0
  let aExt (p : J) : ExteriorAlgebra ℚ (Fin m → ℚ) := ExteriorAlgebra.ιMulti ℚ a' (aVec p)
  let w (q : J) : ⋀[ℚ]^b' (Fin m → ℚ) := exteriorPower.ιMulti ℚ b' (bVec q)
  let φ (p : J) : (⋀[ℚ]^b' (Fin m → ℚ)) →ₗ[ℚ] ℚ :=
    detForm.comp ((LinearMap.mulLeft ℚ (aExt p)).comp (⋀[ℚ]^b' (Fin m → ℚ)).subtype)
  have hφ_eval (p q : J) : φ p (w q) = (Matrix.of (Fin.append (aVec p) (bVec q))).det := by
    simp only [φ, detForm, w, aExt, LinearMap.comp_apply, Submodule.coe_subtype,
      exteriorPower.ιMulti_apply_coe, LinearMap.mulLeft_apply, ExteriorAlgebra.ιMulti_mul_ιMulti,
      ExteriorAlgebra.liftAlternating_apply_ιMulti, dite_true, AlternatingMap.domDomCongr_apply, m]
    have hrow : Fin.append (aVec p) (bVec q) ∘ ⇑(finCongr (rfl : a' + b' = a' + b')) =
        Fin.append (aVec p) (bVec q) := funext fun x => by simp [finCongr]
    rw [hrow]
    rfl
  have hφ_diag (p : J) : φ p (w p) ≠ 0 := by
    rw [hφ_eval]
    have hmat : Matrix.of (Fin.append (aVec p) (bVec p)) = (π * Bp p).transpose := by
      ext j k
      refine Fin.addCases (fun r => ?_) (fun s => ?_) j <;>
        simp only [aVec, bVec, πLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Bp, cols, Matrix.mul_apply,
          Matrix.of_apply, Matrix.transpose_apply, Fin.append_left, Fin.append_right]
    rw [hmat, Matrix.det_transpose]
    exact hπ_det p
  have hφ_upper {p q : J} (hpq : p < q) : φ p (w q) = 0 := by
    rw [hφ_eval, ← Matrix.det_transpose]
    obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hUVt_skew hpq)
    have hbasis_val {S : Submodule ℚ W} {d : ℕ} (bS : Module.Basis (Fin d) ℚ S)
        (u : W) (hu : u ∈ S) : u = ∑ r : Fin d, bS.repr ⟨u, hu⟩ r • (bS r).val := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (bS.sum_repr ⟨u, hu⟩).symm
    have hproj_sum {S : Submodule ℚ W} {d : ℕ} (bS : Module.Basis (Fin d) ℚ S)
        (hxS : x ∈ S) (k : Fin m) :
        ∑ r : Fin d, πLin (bS r).val k * bS.repr ⟨x, hxS⟩ r = (πLin x) k := by
      conv_rhs => rw [hbasis_val bS x hxS, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun r _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    let cU : Fin a' → ℚ := (bU p).repr ⟨x, hx_mem.left⟩
    let cV : Fin b' → ℚ := (bV q).repr ⟨x, hx_mem.right⟩
    let coeff : Fin m → ℚ := Fin.append cU (-cV)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨coeff, fun h0 => hx0 ?_, ?_⟩
    · rw [hbasis_val (bU p) x hx_mem.left]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr0 : (bU p).repr ⟨x, hx_mem.left⟩ r = 0 := by
        simpa [coeff, cU] using congrFun h0 (Fin.castAdd b' r)
      rw [hr0, zero_smul]
    · ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, coeff, m,
        aVec, bVec, cU, cV, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply,
        mul_neg, Finset.sum_neg_distrib, Pi.zero_apply]
      rw [hproj_sum (bU p) hx_mem.left k, hproj_sum (bV q) hx_mem.right k, add_neg_cancel]
  -- Phase 3: Upper-triangular linear independence bounds `|J|` by `finrank (⋀^b' (Fin m → ℚ))`.
  have hlin : LinearIndependent ℚ w :=
    Cslib.LinearAlgebra.linearIndependent_of_upperTriangular w φ hφ_diag (fun _ _ => hφ_upper)
  calc Fintype.card J
      ≤ Module.finrank ℚ (⋀[ℚ]^b' (Fin m → ℚ)) := hlin.fintype_card_le_finrank
    _ = (Module.finrank ℚ (Fin m → ℚ)).choose b' :=
        exteriorPower.finrank_eq ℚ (Fin m → ℚ) (n := b')
    _ = m.choose b' := by simp
    _ = m.choose a' := Nat.choose_symm_add.symm

end SkewBollobasHelpers

/-- **Unified Weighted `t`-Threshold Skew Bollobás Theorem (`0 Real`, after Frankl 1982, Füredi
1984, and Alon 1985):** combines Füredi's (1984) `t`-threshold subspace-projection bound with
replication weighting in the Lovász (1977) / Frankl (1982) / Alon (1985) exterior-algebra
framework. If `(A i).card ≤ a`, `(B i).card ≤ b`, `(A i ∩ B i).card ≤ t` (`t ≤ a`, `t ≤ b`), and
`i < j → t < (A i ∩ B j).card`, then
`∑ i, ((a - max (A i).card t) + (b - max (B i).card t)).choose (a - max (A i).card t)` is at most
`(a + b - 2 * t).choose (a - t)`. -/
theorem sum_choose_le_of_skew_card_inter_gt {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder ι]
    [DecidableEq α] {A B : ι → Finset α} {a b t : ℕ} (hta : t ≤ a) (htb : t ≤ b)
    (hA : ∀ i : ι, (A i).card ≤ a) (hB : ∀ i : ι, (B i).card ≤ b)
    (hdiag : ∀ i : ι, (A i ∩ B i).card ≤ t)
    (hskew : ∀ {i j : ι}, i < j → t < (A i ∩ B j).card) :
    ∑ i : ι, ((a - max (A i).card t) + (b - max (B i).card t)).choose (a - max (A i).card t) ≤
      (a + b - 2 * t).choose (a - t) := by
  classical
  -- Phase 1: Enumerate ground set `S_univ = ⋃ i, A i ∪ B i ≃ Fin N` and build Vandermonde
  -- subspaces.
  let S_univ : Finset α := univ.biUnion fun i => A i ∪ B i
  set N : ℕ := S_univ.card
  let eU : {x : α // x ∈ S_univ} ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe S_univ)
  let pack (S : Finset α) : Finset (Fin N) := (S.subtype (· ∈ S_univ)).map eU.toEmbedding
  have hpack_card (S : Finset α) (hS : S ⊆ S_univ) : (pack S).card = S.card := by
    rw [Finset.card_map, Finset.card_subtype, Finset.filter_eq_self.mpr hS]
  have hpack_inter (S₁ S₂ : Finset α) : pack (S₁ ∩ S₂) = pack S₁ ∩ pack S₂ := by
    ext x
    simp [pack]
  have hA_sub (i : ι) : A i ⊆ S_univ := fun x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hx⟩
  have hB_sub (i : ι) : B i ⊆ S_univ := fun x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hx⟩
  let H : Submodule ℚ (Fin N → ℚ) := LinearMap.ker (vandermondeMomentMap N t)
  set a' : ℕ := a - t
  set b' : ℕ := b - t
  set m : ℕ := a' + b'
  let U (i : ι) : Submodule ℚ (Fin N → ℚ) := coordSubspace (pack (A i)) ⊓ H
  let V (i : ι) : Submodule ℚ (Fin N → ℚ) := coordSubspace (pack (B i)) ⊓ H
  have hU_fr (i : ι) : Module.finrank ℚ (U i) = (A i).card - t := by
    rw [vandermonde_ker_finrank, hpack_card _ (hA_sub i)]
  have hV_fr (i : ι) : Module.finrank ℚ (V i) = (B i).card - t := by
    rw [vandermonde_ker_finrank, hpack_card _ (hB_sub i)]
  have hUV_fr (i j : ι) : Module.finrank ℚ ↥(U i ⊓ V j) = (A i ∩ B j).card - t := by
    have heq : U i ⊓ V j = coordSubspace (pack (A i) ∩ pack (B j)) ⊓ H := by
      dsimp only [U, V]
      rw [← coordSubspace_inf]
      ac_rfl
    rw [heq, vandermonde_ker_finrank, ← hpack_inter,
      hpack_card _ (Finset.inter_subset_left.trans (hA_sub i))]
  have hUV_diag (i : ι) : U i ⊓ V i = ⊥ := Submodule.finrank_eq_zero.mp <| by
    rw [hUV_fr]
    have := hdiag i
    omega
  have hUV_skew {i j : ι} (hij : i < j) : U i ⊓ V j ≠ ⊥ := fun hbot => by
    have hfr := hUV_fr i j
    rw [hbot, finrank_bot] at hfr
    have := hskew hij
    omega
  -- Phase 2: Alon replication in `(Fin N → ℚ) × (Fin m → ℚ)` padding `(U i, V i)` to `(a', b')`.
  let da (i : ι) : ℕ := a - max (A i).card t
  let db (i : ι) : ℕ := b - max (B i).card t
  have hda_eq (i : ι) : da i + Module.finrank ℚ (U i) = a' := by
    rw [hU_fr]
    have := hA i
    dsimp only [da, a']
    omega
  have hdb_eq (i : ι) : db i + Module.finrank ℚ (V i) = b' := by
    rw [hV_fr]
    have := hB i
    dsimp only [db, b']
    omega
  let D (i : ι) : ℕ := da i + db i
  have hD_le (i : ι) : D i ≤ m := by
    have := hda_eq i
    have := hdb_eq i
    dsimp only [D, m]
    omega
  let Fiber (i : ι) : Type := ↥((univ : Finset (Fin (D i))).powersetCard (da i))
  let J : Type u := Σ i : ι, ULift.{u} (Fiber i)
  have hcard_J : Fintype.card J = ∑ i : ι, (D i).choose (da i) := by
    simp [J, Fiber, Fintype.card_sigma]
  let eF (i : ι) : Fiber i ≃ Fin (Fintype.card (Fiber i)) := Fintype.equivFin (Fiber i)
  let keyJ (p : J) : ι ×ₗ ℕ := toLex (p.fst, (eF p.fst p.snd.down).val)
  have hkeyJ_inj : Function.Injective keyJ := fun ⟨i₁, ⟨P₁⟩⟩ ⟨i₂, ⟨P₂⟩⟩ h => by
    obtain rfl : i₁ = i₂ := congrArg (fun x => (ofLex x).fst) h
    have hP : P₁ = P₂ := (eF i₁).injective (Fin.ext (congrArg (fun x => (ofLex x).snd) h))
    subst hP
    rfl
  let _ : LinearOrder J := LinearOrder.lift' keyJ hkeyJ_inj
  let castD (i : ι) : Fin (D i) ↪ Fin m := Fin.castLEEmb (hD_le i)
  let Utilde (p : J) : Submodule ℚ ((Fin N → ℚ) × (Fin m → ℚ)) :=
    (U p.fst).prod (coordSubspace (p.snd.down.val.map (castD p.fst)))
  let Vtilde (p : J) : Submodule ℚ ((Fin N → ℚ) × (Fin m → ℚ)) :=
    (V p.fst).prod (coordSubspace ((univ \ p.snd.down.val).map (castD p.fst)))
  have hfinrank_prod (A₁ : Submodule ℚ (Fin N → ℚ)) (S : Finset (Fin m)) :
      Module.finrank ℚ ↥(A₁.prod (coordSubspace S)) = Module.finrank ℚ A₁ + S.card := by
    let e : ↥(A₁.prod (coordSubspace S)) ≃ₗ[ℚ] ↥A₁ × ↥(coordSubspace S) :=
      { toFun := fun x => (⟨x.val.fst, x.property.left⟩, ⟨x.val.snd, x.property.right⟩)
        invFun := fun p => ⟨(p.fst.val, p.snd.val), p.fst.property, p.snd.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod, finrank_coordSubspace]
  have hUt_fr (p : J) : Module.finrank ℚ (Utilde p) = a' := by
    rw [hfinrank_prod, Finset.card_map, (Finset.mem_powersetCard.mp p.snd.down.property).right]
    have := hda_eq p.fst
    omega
  have hVt_fr (p : J) : Module.finrank ℚ (Vtilde p) = b' := by
    rw [hfinrank_prod, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, (Finset.mem_powersetCard.mp p.snd.down.property).right]
    have := hdb_eq p.fst
    change Module.finrank ℚ (V p.fst) + (da p.fst + db p.fst - da p.fst) = b'
    omega
  have hUVt_diag (p : J) : Utilde p ⊓ Vtilde p = ⊥ := by
    rw [Submodule.prod_inf_prod, hUV_diag, coordSubspace_inf, Submodule.prod_eq_bot_iff]
    refine ⟨rfl, eq_bot_iff.mpr fun w hw => funext fun x => hw x ?_⟩
    simp only [Finset.mem_inter, Finset.mem_map, not_and]
    rintro ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    exact (Finset.mem_sdiff.mp hz).right ((castD p.fst).injective heq ▸ hy)
  have hUVt_skew {p q : J} (hpq : p < q) : Utilde p ⊓ Vtilde q ≠ ⊥ := by
    rcases Prod.Lex.lt_iff.mp hpq with hlt | ⟨hfst, hsnd⟩
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hUV_skew hlt)
      intro hbot
      have h0 : ((u, (0 : Fin m → ℚ)) : (Fin N → ℚ) × (Fin m → ℚ)) = 0 :=
        (Submodule.mem_bot ℚ).mp <| hbot ▸
          ⟨⟨hu.left, Submodule.zero_mem _⟩, ⟨hu.right, Submodule.zero_mem _⟩⟩
      exact hu0 (congrArg Prod.fst h0)
    · rcases p with ⟨i₁, ⟨P₁⟩⟩
      rcases q with ⟨i₂, ⟨P₂⟩⟩
      obtain rfl : i₁ = i₂ := hfst
      have hPne : P₁.val ≠ P₂.val := fun h => by
        rw [Subtype.ext h] at hsnd
        exact lt_irrefl _ hsnd
      obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp fun hsub => hPne <|
        Finset.eq_of_subset_of_card_le hsub <| by
          rw [(Finset.mem_powersetCard.mp P₁.property).right,
            (Finset.mem_powersetCard.mp P₂.property).right]
      let e : Fin m → ℚ := Pi.single (castD i₁ x) 1
      intro hbot
      have h0 : (((0 : Fin N → ℚ), e) : (Fin N → ℚ) × (Fin m → ℚ)) = 0 :=
        (Submodule.mem_bot ℚ).mp <| hbot ▸
          ⟨⟨Submodule.zero_mem _, fun y hy => Pi.single_eq_of_ne
              (fun (h : y = castD i₁ x) => hy (h ▸ Finset.mem_map_of_mem _ hx1)) _⟩,
           ⟨Submodule.zero_mem _, fun y hy => Pi.single_eq_of_ne
              (fun (h : y = castD i₁ x) =>
                hy (h ▸ Finset.mem_map_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩)))
              _⟩⟩
      exact one_ne_zero
        (by simpa [e] using congrFun (congrArg Prod.snd h0) (castD i₁ x) : (1 : ℚ) = 0)
  -- Phase 3: Conclude via the exterior-power skew bound.
  have hfinal := exterior_skew_bound_of_subspaces Utilde Vtilde hUt_fr hVt_fr hUVt_diag hUVt_skew
  have hm_eq : a' + b' = a + b - 2 * t := by
    dsimp only [a', b']
    omega
  rwa [hcard_J, hm_eq] at hfinal

/-- **Weighted `t = 0` (Frankl 1982, Alon 1985) & Unweighted `t`-Threshold (Füredi 1984) Skew
Bollobás Corollaries**, with matching extremal families for all `t ≤ a, t ≤ b`. -/
theorem skew_bollobas_alon_furedi_corollaries :
    (∀ {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder ι] [DecidableEq α]
      {A B : ι → Finset α} {a b : ℕ},
      (∀ i, (A i).card ≤ a) → (∀ i, (B i).card ≤ b) →
      (∀ i, Disjoint (A i) (B i)) → (∀ {i j}, i < j → (A i ∩ B j).Nonempty) →
      ∑ i : ι, ((a - (A i).card) + (b - (B i).card)).choose (a - (A i).card) ≤
        (a + b).choose a) ∧
    (∀ {a b t : ℕ}, t ≤ a → t ≤ b →
      (∀ {m : ℕ} {α : Type v} [DecidableEq α] (A B : Fin m → Finset α),
        (∀ i, (A i).card ≤ a) → (∀ i, (B i).card ≤ b) →
        (∀ i, (A i ∩ B i).card ≤ t) → (∀ i j, i < j → t < (A i ∩ B j).card) →
        m ≤ (a + b - 2 * t).choose (a - t)) ∧
      ∃ A B : Fin ((a + b - 2 * t).choose (a - t)) → Finset (Fin (a + b - t)),
        (∀ i, (A i).card = a ∧ (B i).card = b ∧ (A i ∩ B i).card = t) ∧
        (∀ i j, i < j → t < (A i ∩ B j).card)) := by
  constructor
  · intro ι α _ _ _ A B a b hA hB hdisj hskew
    have hdiag0 : ∀ i, (A i ∩ B i).card ≤ 0 := fun i => by
      rw [Finset.disjoint_iff_inter_eq_empty.mp (hdisj i)]
      simp
    have h := sum_choose_le_of_skew_card_inter_gt (t := 0) (Nat.zero_le a) (Nat.zero_le b)
      hA hB hdiag0 (fun {i j} hij => Finset.card_pos.mpr (hskew hij))
    simpa using h
  · intro a b t hta htb
    constructor
    · intro m α _ A B hA hB hdiag hskew
      have h := sum_choose_le_of_skew_card_inter_gt hta htb hA hB hdiag (fun {i j} => hskew i j)
      have hge : m ≤ ∑ i : Fin m,
          ((a - max (A i).card t) + (b - max (B i).card t)).choose (a - max (A i).card t) := by
        calc m = ∑ _i : Fin m, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.choose_pos (Nat.le_add_right _ _)
      exact hge.trans h
    · -- Extremal family on `Fin (a + b - t)`: fix core `T = {0..t-1}`, pair `(a - t)`-subsets of
      -- `R = {t..a+b-t-1}` with their complements in `R`.
      let T : Finset (Fin (a + b - t)) := univ.filter fun x => x.val < t
      let R : Finset (Fin (a + b - t)) := univ \ T
      have hT_card : T.card = t := by
        simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
          card_filter_fin_val_Ico (n := a + b - t) (a := 0) (b := t) (by omega)
      have hR_card : R.card = a + b - 2 * t := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT_card]
        omega
      let Ps := R.powersetCard (a - t)
      have hPs_card : Ps.card = (a + b - 2 * t).choose (a - t) := by
        rw [Finset.card_powersetCard, hR_card]
      let ePs : Fin ((a + b - 2 * t).choose (a - t)) ≃ Ps :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPs_card])).symm
      let A : Fin ((a + b - 2 * t).choose (a - t)) → Finset (Fin (a + b - t)) :=
        fun i => T ∪ (ePs i).val
      let B : Fin ((a + b - 2 * t).choose (a - t)) → Finset (Fin (a + b - t)) :=
        fun i => T ∪ (R \ (ePs i).val)
      have hTR_disj : Disjoint T R := disjoint_sdiff_self_right
      refine ⟨A, B, fun i => ?_, fun i j hij => ?_⟩
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (ePs i).property
        have hdisjA : Disjoint T (ePs i).val := hTR_disj.mono_right hsub
        have hdisjB : Disjoint T (R \ (ePs i).val) := hTR_disj.mono_right Finset.sdiff_subset
        have hcap : A i ∩ B i = T := by
          ext x
          simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          tauto
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [A]
          finset_card [hT_card, hcard]
        · dsimp only [B]
          finset_card [hT_card, hR_card, hcard]
        · rw [hcap, hT_card]
      · obtain ⟨hsub_i, hcard_i⟩ := Finset.mem_powersetCard.mp (ePs i).property
        obtain ⟨hsub_j, hcard_j⟩ := Finset.mem_powersetCard.mp (ePs j).property
        have hne : (ePs i).val ≠ (ePs j).val := fun h =>
          (ne_of_lt hij) (ePs.injective (Subtype.ext h))
        have hex : ∃ x ∈ (ePs i).val, x ∉ (ePs j).val := by
          by_contra hall
          push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall (by rw [hcard_i, hcard_j]))
        obtain ⟨x, hxi, hxj⟩ := hex
        have hxT : x ∉ T := Finset.disjoint_right.mp hTR_disj (hsub_i hxi)
        have hsub : insert x T ⊆ A i ∩ B j := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxi,
              Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsub_i hxi, hxj⟩)⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hyT, Finset.mem_union_left _ hyT⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hxT, hT_card] at hle
        omega

/-- **Strict Skew-vs-Symmetric Bollobás Separations:** for all `1 ≤ a, 1 ≤ b`:
(1) a uniform `(a, b)`-family of maximum size `(a + b).choose a` satisfies the skew hypothesis
`i < j → (A i ∩ B j).Nonempty` while strictly violating symmetry; and
(2) a `2`-pair skew family has symmetric Bollobás LYM sum equal to `2 > 1`. -/
theorem exists_skew_not_symm_extremal_and_lym_violation {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∃ A B : Fin ((a + b).choose a) → Finset (Fin (a + b + 1)),
      (∀ i, (A i).card = a ∧ (B i).card = b ∧ Disjoint (A i) (B i)) ∧
      (∀ i j, i < j → (A i ∩ B j).Nonempty) ∧
      (∃ i j, i < j ∧ Disjoint (A j) (B i))) ∧
    (∃ A B : Fin 2 → Finset (Fin (max a b)),
      (∀ i, (A i).card ≤ a ∧ (B i).card ≤ b ∧ Disjoint (A i) (B i)) ∧
      (∀ i j, i < j → (A i ∩ B j).Nonempty) ∧
      (∑ i : Fin 2, (((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ))⁻¹ = 2)) := by
  constructor
  · -- Part 1: Embed all `a`-subsets of `Fin (a + b)` into `Fin (a + b + 1)`, swapping one element
    -- of `B 0` with `Fin.last (a + b)`.
    let M := (a + b).choose a
    have hM_ge2 : 2 ≤ M := by
      have hP := choose_pascal_pred (a := a + b) (b := a) (by omega) ha
      have h1 := Nat.choose_pos (n := a + b - 1) (k := a - 1) (by omega)
      have h2 := Nat.choose_pos (n := a + b - 1) (k := a) (by omega)
      omega
    let Ps := (univ : Finset (Fin (a + b))).powersetCard a
    let ePs : Fin M ≃ Ps := (Fintype.equivFinOfCardEq (by simp [Ps, M])).symm
    let i0 : Fin M := ⟨0, by omega⟩
    let S0 : Finset (Fin (a + b)) := (ePs i0).val
    have hS_card (i : Fin M) : (ePs i).val.card = a :=
      (Finset.mem_powersetCard.mp (ePs i).property).right
    have hS0c_card : (univ \ S0).card = b := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card i0]
      omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by
      rw [hS_card i0]
      omega)
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (univ \ S0).card)
    have hy₀_not : y₀ ∉ S0 := (Finset.mem_sdiff.mp hy₀).right
    let emb : Fin (a + b) ↪ Fin (a + b + 1) := Fin.castSuccEmb
    let A : Fin M → Finset (Fin (a + b + 1)) := fun i => (ePs i).val.map emb
    let B : Fin M → Finset (Fin (a + b + 1)) := fun i =>
      if i = i0 then insert (Fin.last (a + b)) (((univ \ S0).erase y₀).map emb)
      else (univ \ (ePs i).val).map emb
    refine ⟨A, B, fun i => ?_, fun i j hij => ?_, ?_⟩
    · refine ⟨by rw [Finset.card_map, hS_card i], ?_, ?_⟩
      · dsimp only [B]
        split_ifs with h0
        · have hnot : Fin.last (a + b) ∉ ((univ \ S0).erase y₀).map emb := by
            simp [emb, Fin.castSucc_ne_last]
          finset_card [hS0c_card]
        · finset_card [hS_card i]
      · dsimp only [A, B]
        split_ifs with h0
        · subst h0
          rw [Finset.disjoint_insert_right]
          refine ⟨by simp [emb, Fin.castSucc_ne_last],
            Finset.disjoint_left.mpr fun _ h1 h2 => ?_⟩
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2
          exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).right (emb.injective heq ▸ hu)
        · refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2
          exact (Finset.mem_sdiff.mp hv).right (emb.injective heq ▸ hu)
    · have hj_ne0 : j ≠ i0 := fun h => by
        have hlt := Fin.lt_def.mp hij
        subst h
        exact absurd hlt (Nat.not_lt_zero _)
      have hne : (ePs i).val ≠ (ePs j).val := fun h =>
        (ne_of_lt hij) (ePs.injective (Subtype.ext h))
      obtain ⟨u, hui, huj⟩ := Finset.not_subset.mp fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card i, hS_card j]))
      refine ⟨emb u, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem emb hui, ?_⟩⟩
      simp only [B, hj_ne0, ↓reduceIte]
      exact Finset.mem_map_of_mem emb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huj⟩)
    · -- Witness `j1 > i0` with `(ePs j1).val = insert y₀ (S0.erase x₀)` disjoint from `B i0`.
      let S1 : Finset (Fin (a + b)) := insert y₀ (S0.erase x₀)
      have hS1_card : S1.card = a := by
        have hny : y₀ ∉ S0.erase x₀ := fun h => hy₀_not (Finset.mem_of_mem_erase h)
        finset_card [hS_card i0]
      let j1 : Fin M := ePs.symm ⟨S1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS1_card⟩⟩
      have hi0_lt : i0 < j1 := Fin.lt_def.mpr <| Nat.pos_of_ne_zero fun h => by
        have hj1_eq : j1 = i0 := Fin.ext h
        have hS1_eq : S1 = S0 := by simpa [j1, S0] using congrArg (fun k => (ePs k).val) hj1_eq
        exact hy₀_not (hS1_eq ▸ Finset.mem_insert_self y₀ _)
      refine ⟨i0, j1, hi0_lt, ?_⟩
      simp only [A, B, j1, Equiv.apply_symm_apply, ↓reduceIte, Finset.disjoint_insert_right]
      refine ⟨by simp [emb, Fin.castSucc_ne_last],
        Finset.disjoint_left.mpr fun _ h1 h2 => ?_⟩
      obtain ⟨u, huA, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨v, hvB, heq⟩ := Finset.mem_map.mp h2
      have huB := emb.injective heq ▸ hvB
      rcases Finset.mem_insert.mp huA with rfl | huS0
      · exact (Finset.mem_erase.mp huB).left rfl
      · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase huB)).right
          (Finset.mem_of_mem_erase huS0)
  · -- Part 2: `A 0 = {0}, B 0 = ∅, A 1 = ∅, B 1 = {0}` in `Fin (max a b)` gives LYM sum `= 2`.
    let z0 : Fin (max a b) := ⟨0, by omega⟩
    let A : Fin 2 → Finset (Fin (max a b)) := fun i => if i = 0 then {z0} else ∅
    let B : Fin 2 → Finset (Fin (max a b)) := fun i => if i = 0 then ∅ else {z0}
    refine ⟨A, B, fun i => ?_, fun i j hij => ?_, ?_⟩
    · fin_cases i <;> simp [A, B, ha, hb]
    · fin_cases i <;> fin_cases j <;> simp at hij
      exact ⟨z0, by simp [A, B]⟩
    · rw [Fin.sum_univ_two]
      simp [A, B]
      norm_num

end Cslib.Combinatorics.ExtremalSetFamily
