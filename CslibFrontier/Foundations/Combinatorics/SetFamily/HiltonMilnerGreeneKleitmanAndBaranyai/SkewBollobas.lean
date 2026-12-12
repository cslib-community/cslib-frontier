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
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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
  -- Phase 1: Column independence implies `Bᵀ` is surjective onto `Fin m → ℚ`.
  have hsurj : Function.Surjective (Matrix.mulVecLin B.transpose) := by
    have hinj : Function.Injective (Matrix.mulVecLin B) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hlin : ∑ j : Fin m, y j • (fun i : Fin K => B i j) = 0 := by
        ext i
        have hi := congrFun hy i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
      ext j
      exact Fintype.linearIndependent_iff.mp hcol y hlin j
    have hrange_top : LinearMap.range (Matrix.mulVecLin B.transpose) = ⊤ := by
      by_contra hne
      have hlt : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin B.transpose)) <
          Module.finrank ℚ (Fin m → ℚ) := by
        have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        rwa [finrank_top] at h1
      have hquot_pos : 0 < Module.finrank ℚ
          ((Fin m → ℚ) ⧸ LinearMap.range (Matrix.mulVecLin B.transpose)) := by
        have h := Submodule.finrank_quotient_add_finrank
          (LinearMap.range (Matrix.mulVecLin B.transpose))
        omega
      obtain ⟨q, hq⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hquot_pos
      let bQ := Module.Basis.ofVectorSpace ℚ
        ((Fin m → ℚ) ⧸ LinearMap.range (Matrix.mulVecLin B.transpose))
      have hex_i : ∃ i, bQ.repr q i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hq
        rw [← bQ.repr.map_eq_zero_iff]
        ext i
        exact hall i
      obtain ⟨i₀, hi₀⟩ := hex_i
      let φ : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
        (bQ.coord i₀).comp (LinearMap.range (Matrix.mulVecLin B.transpose)).mkQ
      let y : Fin m → ℚ := fun j => φ (Pi.single j 1)
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hφ0 : φ = 0 := by
          apply LinearMap.ext
          intro v
          have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℚ) := by
            ext k
            simp [Finset.sum_apply, Pi.single_apply]
          rw [hv, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul]
          change v j • y j = 0
          rw [hy0, Pi.zero_apply, smul_zero]
        have hq0 : bQ.coord i₀ q = 0 := by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change φ v = 0
          rw [hφ0]
          rfl
        exact hi₀ hq0
      have hBy0 : Matrix.mulVecLin B y = 0 := by
        ext i
        have hrow : φ (Matrix.mulVecLin B.transpose (Pi.single i 1)) = 0 := by
          dsimp only [φ, LinearMap.comp_apply]
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
            (LinearMap.mem_range_self _ _), map_zero]
        have heval : φ (Matrix.mulVecLin B.transpose (Pi.single i 1)) =
            (Matrix.mulVecLin B y) i := by
          have hvec : Matrix.mulVecLin B.transpose (Pi.single i 1) =
              ∑ j : Fin m, B i j • Pi.single j (1 : ℚ) := by
            ext j
            simp [Pi.single_apply, Finset.sum_apply]
          rw [hvec, map_sum]
          simp only [map_smul, smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, y]
        rw [← heval]
        exact hrow
      exact hy_ne (hinj (hBy0.trans (map_zero _).symm))
    exact LinearMap.range_eq_top.mp hrange_top
  -- Phase 2: Extract a row basis of size `m` from the spanning row set `{B i | i : Fin K}`.
  have hspan : Submodule.span ℚ (Set.range fun i : Fin K => fun j : Fin m => B i j) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, rfl⟩ := hsurj v
    have hx : Matrix.mulVecLin B.transpose x =
        ∑ i : Fin K, x i • (fun j : Fin m => B i j) := by
      ext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent ℚ
    (Set.range fun i : Fin K => fun j : Fin m => B i j)
  rw [hspan] at hs_sp
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hfin_s.fintype
  let b := Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_sp])
  have hcard_s : Fintype.card s = m := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    simpa [Fintype.card_fin] using h1.symm
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hpick : ∀ r : Fin m, ∃ c : Fin K, (fun j : Fin m => B c j) = (e r).val := fun r =>
    hs_sub (e r).property
  choose f₀ hf₀ using hpick
  refine ⟨f₀, ?_⟩
  have hli_rows : LinearIndependent ℚ fun r : Fin m => (B.submatrix f₀ id) r := by
    have heq : (fun r : Fin m => (B.submatrix f₀ id) r) = (fun r : Fin m => (e r).val) :=
      funext fun r => hf₀ r
    rw [heq]
    exact hs_li.comp e e.injective
  intro hdet0
  have hdetT : (B.submatrix f₀ id).transpose.det = 0 := by
    rw [Matrix.det_transpose]
    exact hdet0
  obtain ⟨w, hw_ne, hw0⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := (B.submatrix f₀ id).transpose)).mpr hdetT
  have hlin : ∑ r : Fin m, w r • (B.submatrix f₀ id) r = 0 := by
    ext j
    have hj := congrFun hw0 j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm] using hj
  apply hw_ne
  ext r
  exact Fintype.linearIndependent_iff.mp hli_rows w hlin r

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
(dimension `a'`) and `Vtilde p` (dimension `b'`) in `Fin K → ℚ` satisfying `Utilde p ⊓ Vtilde p = ⊥`
and `p < q → Utilde p ⊓ Vtilde q ≠ ⊥`. -/
private lemma exterior_skew_bound_of_subspaces {J : Type u} [Fintype J] [LinearOrder J]
    {K a' b' : ℕ} (Utilde Vtilde : J → Submodule ℚ (Fin K → ℚ))
    (hUt_fr : ∀ p : J, Module.finrank ℚ (Utilde p) = a')
    (hVt_fr : ∀ p : J, Module.finrank ℚ (Vtilde p) = b')
    (hUVt_diag : ∀ p : J, Utilde p ⊓ Vtilde p = ⊥)
    (hUVt_skew : ∀ {p q : J}, p < q → Utilde p ⊓ Vtilde q ≠ ⊥) :
    Fintype.card J ≤ (a' + b').choose a' := by
  classical
  set m : ℕ := a' + b'
  -- Phase 1: Choose bases for every `Utilde p` and `Vtilde p` and project generically to
  -- `Fin m → ℚ`.
  let mkBasis (W : Submodule ℚ (Fin K → ℚ)) {d : ℕ} (hd : Module.finrank ℚ W = d) :
      Module.Basis (Fin d) ℚ W :=
    (Module.Basis.ofVectorSpace ℚ W).reindex
      (Fintype.equivFinOfCardEq
        ((hd ▸ Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ W)).symm))
  let bU (p : J) : Module.Basis (Fin a') ℚ (Utilde p) := mkBasis (Utilde p) (hUt_fr p)
  let bV (p : J) : Module.Basis (Fin b') ℚ (Vtilde p) := mkBasis (Vtilde p) (hVt_fr p)
  let cols (p : J) : Fin m → (Fin K → ℚ) :=
    Fin.append (fun r => (bU p r).val) (fun s => (bV p s).val)
  have hcols_li : ∀ p : J, LinearIndependent ℚ (cols p) := fun p => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ j : Fin m, c j • cols p j =
        (∑ r : Fin a', c (Fin.castAdd b' r) • (bU p r).val) +
        (∑ s : Fin b', c (Fin.natAdd a' s) • (bV p s).val) := by
      dsimp only [cols, m]
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    rw [hsplit] at hc
    set xU : Fin K → ℚ := ∑ r : Fin a', c (Fin.castAdd b' r) • (bU p r).val
    set xV : Fin K → ℚ := ∑ s : Fin b', c (Fin.natAdd a' s) • (bV p s).val
    have hxU_0 : xU = 0 := by
      have hm : xU ∈ Utilde p ⊓ Vtilde p :=
        ⟨Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (bU p r).property,
         eq_neg_of_add_eq_zero_left hc ▸ Submodule.neg_mem _
           (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (bV p s).property)⟩
      rwa [hUVt_diag p, Submodule.mem_bot] at hm
    have hxV_0 : xV = 0 := by
      rw [hxU_0] at hc
      simpa using hc
    have hcU : ∀ r : Fin a', c (Fin.castAdd b' r) = 0 :=
      Fintype.linearIndependent_iff.mp (bU p).linearIndependent _
        (Subtype.ext (by simpa [xU] using hxU_0))
    have hcV : ∀ s : Fin b', c (Fin.natAdd a' s) = 0 :=
      Fintype.linearIndependent_iff.mp (bV p).linearIndependent _
        (Subtype.ext (by simpa [xV] using hxV_0))
    exact Fin.addCases hcU hcV
  let Bp (p : J) : Matrix (Fin K) (Fin m) ℚ := Matrix.of fun i j => cols p j i
  obtain ⟨π, hπ_det⟩ := exists_rat_proj_det_ne_zero Bp hcols_li
  -- Phase 2: Build the wedge functionals `φ p` and exterior vectors `w q` in `⋀[ℚ]^b' (Fin m → ℚ)`.
  let πLin : (Fin K → ℚ) →ₗ[ℚ] (Fin m → ℚ) := Matrix.mulVecLin π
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
  have hφ_eval : ∀ p q : J, φ p (w q) = (Matrix.of (Fin.append (aVec p) (bVec q))).det := by
    intro p q
    have hm_eq : a' + b' = m := rfl
    dsimp only [φ, detForm, w, aExt]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      exteriorPower.ιMulti_apply_coe, LinearMap.mulLeft_apply, ExteriorAlgebra.ιMulti_mul_ιMulti,
      ExteriorAlgebra.liftAlternating_apply_ιMulti]
    simp only [hm_eq, ↓reduceDIte, AlternatingMap.domDomCongr_apply]
    have hrow : Fin.append (aVec p) (bVec q) ∘ ⇑(finCongr hm_eq.symm) =
        Fin.append (aVec p) (bVec q) :=
      funext fun x => by simp [finCongr]
    rw [hrow]
    rfl
  have hφ_diag : ∀ p : J, φ p (w p) ≠ 0 := fun p => by
    rw [hφ_eval]
    have hmat : Matrix.of (Fin.append (aVec p) (bVec p)) = (π * Bp p).transpose := by
      ext j k
      refine Fin.addCases (fun r => ?_) (fun s => ?_) j
      · simp [aVec, πLin, Matrix.mulVec, dotProduct, Bp, cols,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.append_left]
      · simp [bVec, πLin, Matrix.mulVec, dotProduct, Bp, cols,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.append_right]
    rw [hmat, Matrix.det_transpose]
    exact hπ_det p
  have hφ_upper : ∀ {p q : J}, p < q → φ p (w q) = 0 := by
    intro p q hpq
    rw [hφ_eval]
    obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hUVt_skew hpq)
    have hbasis_val : ∀ {W : Submodule ℚ (Fin K → ℚ)} {d : ℕ} (bW : Module.Basis (Fin d) ℚ W)
        (u : Fin K → ℚ) (hu : u ∈ W), u = ∑ r : Fin d, bW.repr ⟨u, hu⟩ r • (bW r).val :=
      fun bW u hu => by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (bW.sum_repr ⟨u, hu⟩).symm
    have hπ_inj_U : ∀ u ∈ Utilde p, πLin u = 0 → u = 0 := fun u hu h0 => by
      let cU : Fin a' → ℚ := (bU p).repr ⟨u, hu⟩
      have hu_eq : u = ∑ r : Fin a', cU r • (bU p r).val := hbasis_val (bU p) u hu
      let c : Fin m → ℚ := Fin.append cU (fun _ => 0)
      have hmul0 : (π * Bp p) *ᵥ c = 0 := by
        ext k
        have h1 : (Bp p *ᵥ c) = u := by
          ext i
          rw [hu_eq]
          simp only [Matrix.mulVec, dotProduct, Bp, Matrix.of_apply, c, cols, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, m]
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero]
          exact Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [← Matrix.mulVec_mulVec, h1]
        exact congrFun h0 k
      have hc0 : c = 0 := by
        by_contra hne
        exact hπ_det p (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul0⟩)
      rw [hu_eq]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr0 : cU r = 0 := by simpa [c, Fin.append_left] using congrFun hc0 (Fin.castAdd b' r)
      rw [hr0, zero_smul]
    have hπx_ne : πLin x ≠ 0 := fun h0 => hx0 (hπ_inj_U x hx_mem.left h0)
    let cU : Fin a' → ℚ := (bU p).repr ⟨x, hx_mem.left⟩
    let cV : Fin b' → ℚ := (bV q).repr ⟨x, hx_mem.right⟩
    have hxU : x = ∑ r : Fin a', cU r • (bU p r).val := hbasis_val (bU p) x hx_mem.left
    have hxV : x = ∑ s : Fin b', cV s • (bV q s).val := hbasis_val (bV q) x hx_mem.right
    let coeff : Fin m → ℚ := Fin.append cU (fun s => -cV s)
    have hcoeff_ne : coeff ≠ 0 := fun h0 => hπx_ne <| by
      rw [hxU, map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr0 : cU r = 0 := by simpa [coeff, Fin.append_left] using congrFun h0 (Fin.castAdd b' r)
      rw [hr0, zero_smul, map_zero]
    have hdep : (Matrix.of (Fin.append (aVec p) (bVec q))).transpose *ᵥ coeff = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, coeff, m]
      rw [Fin.sum_univ_add]
      have hL : ∑ r : Fin a', aVec p r k * cU r = (πLin x) k := by
        conv_rhs => rw [hxU, map_sum]
        simp only [aVec, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      have hR : ∑ s : Fin b', bVec q s k * (-cV s) = -(πLin x) k := by
        conv_rhs => rw [hxV, map_sum]
        simp only [bVec, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg]
        rw [Finset.sum_neg_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun s _ => mul_comm _ _)
      simp only [Fin.append_left, Fin.append_right]
      rw [hL, hR, add_neg_cancel]
      rfl
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨coeff, hcoeff_ne, hdep⟩
  -- Phase 3: Upper-triangular linear independence bounds `|J|` by `finrank (⋀^b' (Fin m → ℚ))`.
  have hlin : LinearIndependent ℚ w := Fintype.linearIndependent_iff.mpr fun c hc i => by
    by_contra hci
    let S : Finset J := univ.filter fun j => c j ≠ 0
    have hS_ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
    let i₀ : J := S.min' hS_ne
    have hzero : ∑ j : J, c j * φ i₀ (w j) = 0 := by
      simpa [map_sum, smul_eq_mul] using congrArg (φ i₀) hc
    rw [Finset.sum_eq_single i₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)] at hzero
    · exact (mul_eq_zero.mp hzero).elim
        (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).right (hφ_diag i₀)
    · rcases lt_trichotomy j i₀ with hlt | rfl | hgt
      · exact mul_eq_zero_of_left (by_contra fun hcj => not_lt_of_ge
          (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩)) hlt) _
      · exact absurd rfl hj
      · exact mul_eq_zero_of_right _ (hφ_upper hgt)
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
  let pack (S : Finset α) : Finset (Fin N) := univ.filter fun x => (eU.symm x).val ∈ S
  have hpack_card : ∀ S : Finset α, S ⊆ S_univ → (pack S).card = S.card := fun S hS => by
    refine Finset.card_bij (fun x _ => (eU.symm x).val) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).right
    · intro x₁ _ x₂ _ h
      exact eU.symm.injective (Subtype.ext h)
    · intro y hy
      exact ⟨eU ⟨y, hS hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩
  have hpack_inter : ∀ S₁ S₂ : Finset α, pack (S₁ ∩ S₂) = pack S₁ ∩ pack S₂ := fun S₁ S₂ => by
    ext x
    simp [pack]
  have hA_sub : ∀ i, A i ⊆ S_univ := fun i x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hx⟩
  have hB_sub : ∀ i, B i ⊆ S_univ := fun i x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hx⟩
  let A' : ι → Finset (Fin N) := fun i => pack (A i)
  let B' : ι → Finset (Fin N) := fun i => pack (B i)
  let H : Submodule ℚ (Fin N → ℚ) := LinearMap.ker (vandermondeMomentMap N t)
  set a' : ℕ := a - t
  set b' : ℕ := b - t
  set m : ℕ := a' + b'
  set K : ℕ := N + m
  let U : ι → Submodule ℚ (Fin N → ℚ) := fun i => coordSubspace (A' i) ⊓ H
  let V : ι → Submodule ℚ (Fin N → ℚ) := fun i => coordSubspace (B' i) ⊓ H
  have hU_fr : ∀ i, Module.finrank ℚ (U i) = (A i).card - t := fun i => by
    rw [vandermonde_ker_finrank, hpack_card _ (hA_sub i)]
  have hV_fr : ∀ i, Module.finrank ℚ (V i) = (B i).card - t := fun i => by
    rw [vandermonde_ker_finrank, hpack_card _ (hB_sub i)]
  have hUV_fr : ∀ i j, Module.finrank ℚ ↥(U i ⊓ V j) = (A i ∩ B j).card - t := fun i j => by
    have heq : U i ⊓ V j = coordSubspace (A' i ∩ B' j) ⊓ H := by
      dsimp only [U, V]
      rw [← coordSubspace_inf]
      ac_rfl
    rw [heq, vandermonde_ker_finrank, ← hpack_inter,
      hpack_card _ (Finset.inter_subset_left.trans (hA_sub i))]
  have hUV_diag : ∀ i, U i ⊓ V i = ⊥ := fun i => by
    apply Submodule.finrank_eq_zero.mp
    rw [hUV_fr i i]
    have h := hdiag i
    omega
  have hUV_skew : ∀ {i j : ι}, i < j → U i ⊓ V j ≠ ⊥ := fun {i j} hij hbot => by
    have hfr := hUV_fr i j
    rw [hbot, finrank_bot] at hfr
    have h := hskew hij
    omega
  -- Phase 2: Alon replication padding each `(U i, V i)` to uniform dimensions `(a', b')`.
  let da (i : ι) : ℕ := a - max (A i).card t
  let db (i : ι) : ℕ := b - max (B i).card t
  have hda_eq : ∀ i, da i + Module.finrank ℚ (U i) = a' := fun i => by
    rw [hU_fr i]
    have h := hA i
    dsimp only [da, a']
    omega
  have hdb_eq : ∀ i, db i + Module.finrank ℚ (V i) = b' := fun i => by
    rw [hV_fr i]
    have h := hB i
    dsimp only [db, b']
    omega
  let D (i : ι) : ℕ := da i + db i
  have hD_le : ∀ i, D i ≤ m := fun i => by
    have h1 := hda_eq i
    have h2 := hdb_eq i
    dsimp only [D, m]
    omega
  let Fiber (i : ι) : Type := {P : Finset (Fin (D i)) // P.card = da i}
  let J : Type u := Σ i : ι, ULift.{u} (Fiber i)
  have hcard_J : Fintype.card J = ∑ i : ι, (D i).choose (da i) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_ulift]
    have heq : Fintype.card (Fiber i) = ((univ : Finset (Fin (D i))).powersetCard (da i)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨P, hP⟩ => ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP⟩⟩
          invFun := fun ⟨P, hP⟩ => ⟨P, (Finset.mem_powersetCard.mp hP).right⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let eF (i : ι) : Fiber i ≃ Fin (Fintype.card (Fiber i)) := Fintype.equivFin (Fiber i)
  let keyJ (p : J) : ι ×ₗ ℕ := toLex (p.fst, (eF p.fst p.snd.down).val)
  have hkeyJ_inj : Function.Injective keyJ := fun p₁ p₂ h => by
    have h1 : p₁.fst = p₂.fst := congrArg (fun x => (ofLex x).fst) h
    rcases p₁ with ⟨i₁, ⟨P₁⟩⟩
    rcases p₂ with ⟨i₂, ⟨P₂⟩⟩
    dsimp only at h1
    subst h1
    have hP : P₁ = P₂ := (eF i₁).injective (Fin.ext (congrArg (fun x => (ofLex x).snd) h))
    subst hP
    rfl
  let _ : LinearOrder J := LinearOrder.lift' keyJ hkeyJ_inj
  -- Phase 3: Embed `(Fin N → ℚ) ⊕ (Fin m → ℚ)` into `Fin K → ℚ` and verify replicated subspaces.
  let embL : (Fin N → ℚ) →ₗ[ℚ] (Fin K → ℚ) :=
    { toFun := fun u x => if hx : x.val < N then u ⟨x.val, hx⟩ else 0
      map_add' := fun u v => funext fun x => by by_cases hx : x.val < N <;> simp [hx]
      map_smul' := fun c u => funext fun x => by by_cases hx : x.val < N <;> simp [hx] }
  let embR : (Fin m → ℚ) →ₗ[ℚ] (Fin K → ℚ) :=
    { toFun := fun u x => if hx : N ≤ x.val then u ⟨x.val - N, Nat.sub_lt_left_of_lt_add hx x.isLt⟩
        else 0
      map_add' := fun u v => funext fun x => by by_cases hx : N ≤ x.val <;> simp [hx]
      map_smul' := fun c u => funext fun x => by by_cases hx : N ≤ x.val <;> simp [hx] }
  have hembL_inj : Function.Injective embL := fun u v h => by
    ext j
    simpa [embL, j.isLt] using congrFun h ⟨j.val, Nat.lt_add_right m j.isLt⟩
  have hembR_inj : Function.Injective embR := fun u v h => by
    ext j
    have hsub : (⟨N + j.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_add_right N j.val)
        (Nat.add_lt_add_left j.isLt N)⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left N j.val)
    simpa [embR, Nat.le_add_right N j.val, hsub] using
      congrFun h ⟨N + j.val, Nat.add_lt_add_left j.isLt N⟩
  have hLR_disj : LinearMap.range embL ⊓ LinearMap.range embR = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    simp only [Submodule.mem_bot]
    ext x
    by_cases hx : x.val < N
    · have h0 := congrFun hv x
      have hnge : ¬ N ≤ x.val := by omega
      simp only [embL, embR, LinearMap.coe_mk, AddHom.coe_mk, hx, hnge, ↓reduceDIte,
        Pi.zero_apply] at h0 ⊢
      exact h0.symm
    · simp [embL, hx]
  let castD (i : ι) : Fin (D i) ↪ Fin m := Fin.castLEEmb (hD_le i)
  let Utilde (p : J) : Submodule ℚ (Fin K → ℚ) :=
    (U p.fst).map embL ⊔ (coordSubspace (p.snd.down.val.map (castD p.fst))).map embR
  let Vtilde (p : J) : Submodule ℚ (Fin K → ℚ) :=
    (V p.fst).map embL ⊔ (coordSubspace ((univ \ p.snd.down.val).map (castD p.fst))).map embR
  have hfinrank_LR : ∀ (A₁ : Submodule ℚ (Fin N → ℚ)) (S : Finset (Fin m)),
      Module.finrank ℚ ↥(A₁.map embL ⊔ (coordSubspace S).map embR) =
        Module.finrank ℚ A₁ + S.card := fun A₁ S => by
    have hdisj : A₁.map embL ⊓ (coordSubspace S).map embR = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨⟨u, _, rfl⟩, ⟨v, _, hv⟩⟩
      have hm : embL u ∈ LinearMap.range embL ⊓ LinearMap.range embR :=
        ⟨LinearMap.mem_range_self _ _, hv ▸ LinearMap.mem_range_self _ _⟩
      rwa [hLR_disj] at hm
    have h := Submodule.finrank_sup_add_finrank_inf_eq (A₁.map embL) ((coordSubspace S).map embR)
    rw [hdisj, finrank_bot, add_zero,
      (Submodule.equivMapOfInjective embL hembL_inj A₁).finrank_eq.symm,
      (Submodule.equivMapOfInjective embR hembR_inj _).finrank_eq.symm, finrank_coordSubspace] at h
    exact h
  have hUt_fr : ∀ p : J, Module.finrank ℚ (Utilde p) = a' := fun p => by
    rw [hfinrank_LR, Finset.card_map, p.snd.down.property]
    have h := hda_eq p.fst
    omega
  have hVt_fr : ∀ p : J, Module.finrank ℚ (Vtilde p) = b' := fun p => by
    rw [hfinrank_LR, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, p.snd.down.property]
    have hdb := hdb_eq p.fst
    have hD_def : D p.fst = da p.fst + db p.fst := rfl
    omega
  have hUVt_diag : ∀ p : J, Utilde p ⊓ Vtilde p = ⊥ := fun p => by
    rw [eq_bot_iff]
    intro w ⟨hwU, hwV⟩
    simp only [Submodule.mem_bot]
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hwU
    obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := Submodule.mem_map.mp hw₂
    obtain ⟨w₃, hw₃, w₄, hw₄, hEq⟩ := Submodule.mem_sup.mp hwV
    obtain ⟨v₁, hv₁, rfl⟩ := Submodule.mem_map.mp hw₃
    obtain ⟨v₂, hv₂, rfl⟩ := Submodule.mem_map.mp hw₄
    have hL_eq : embL (u₁ - v₁) = embR (v₂ - u₂) := by
      ext x
      have h := congrFun hEq x
      simp only [map_sub, Pi.sub_apply, Pi.add_apply] at h ⊢
      linarith
    have hL0 : embL (u₁ - v₁) = 0 := by
      have hm : embL (u₁ - v₁) ∈ LinearMap.range embL ⊓ LinearMap.range embR :=
        ⟨LinearMap.mem_range_self _ _, hL_eq ▸ LinearMap.mem_range_self _ _⟩
      rwa [hLR_disj, Submodule.mem_bot] at hm
    have hu1_eq : u₁ = v₁ := sub_eq_zero.mp (hembL_inj (hL0.trans (map_zero _).symm))
    have hu2_eq : u₂ = v₂ := (sub_eq_zero.mp (hembR_inj
      ((hL_eq.symm.trans hL0).trans (map_zero _).symm))).symm
    have hu1_0 : u₁ = 0 := by
      have hm : u₁ ∈ U p.fst ⊓ V p.fst := ⟨hu₁, hu1_eq ▸ hv₁⟩
      rwa [hUV_diag p.fst, Submodule.mem_bot] at hm
    have hu2_0 : u₂ = 0 := by
      ext x
      by_cases hx : x ∈ p.snd.down.val.map (castD p.fst)
      · have hxnot : x ∉ (univ \ p.snd.down.val).map (castD p.fst) := by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          simp [hy]
        rw [hu2_eq]
        exact hv₂ x hxnot
      · exact hu₂ x hx
    rw [hu1_0, hu2_0, map_zero, map_zero, add_zero]
  have hUVt_skew : ∀ {p q : J}, p < q → Utilde p ⊓ Vtilde q ≠ ⊥ := by
    intro p q hpq
    have hlex : keyJ p < keyJ q := hpq
    rw [Prod.Lex.lt_iff] at hlex
    rcases hlex with hlt | ⟨hfst, hsnd⟩
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hUV_skew hlt)
      intro hbot
      have hmem : embL u ∈ Utilde p ⊓ Vtilde q :=
        ⟨Submodule.mem_sup_left (Submodule.mem_map_of_mem hu.left),
         Submodule.mem_sup_left (Submodule.mem_map_of_mem hu.right)⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hu0 (hembL_inj (hmem.trans (map_zero _).symm))
    · rcases p with ⟨i₁, ⟨P₁⟩⟩
      rcases q with ⟨i₂, ⟨P₂⟩⟩
      change i₁ = i₂ at hfst
      subst hfst
      change (eF i₁ P₁).val < (eF i₁ P₂).val at hsnd
      have hPne : P₁.val ≠ P₂.val := fun h => by
        have hEq : P₁ = P₂ := Subtype.ext h
        rw [hEq] at hsnd
        omega
      have hex : ∃ x ∈ P₁.val, x ∉ P₂.val := by
        by_contra hall
        push Not at hall
        have hc1 : P₁.val.card = da i₁ := P₁.property
        have hc2 : P₂.val.card = da i₁ := P₂.property
        exact hPne (Finset.eq_of_subset_of_card_le hall (by omega))
      obtain ⟨x, hx1, hx2⟩ := hex
      let e : Fin m → ℚ := Pi.single (castD i₁ x) 1
      have heU : e ∈ coordSubspace (P₁.val.map (castD i₁)) := fun y hy => by
        have hne : y ≠ castD i₁ x := fun h => hy (h ▸ Finset.mem_map_of_mem _ hx1)
        simp [e, Pi.single_eq_of_ne hne]
      have heV : e ∈ coordSubspace ((univ \ P₂.val).map (castD i₁)) := fun y hy => by
        have hne : y ≠ castD i₁ x := fun h =>
          hy (h ▸ Finset.mem_map_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩))
        simp [e, Pi.single_eq_of_ne hne]
      intro hbot
      have hmem : embR e ∈ Utilde ⟨i₁, ⟨P₁⟩⟩ ⊓ Vtilde ⟨i₁, ⟨P₂⟩⟩ :=
        ⟨Submodule.mem_sup_right (Submodule.mem_map_of_mem heU),
         Submodule.mem_sup_right (Submodule.mem_map_of_mem heV)⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have he0 : e = 0 := hembR_inj (hmem.trans (map_zero _).symm)
      exact one_ne_zero (by simpa [e] using congrFun he0 (castD i₁ x) : (1 : ℚ) = 0)
  -- Phase 4: Conclude via the exterior-power skew bound.
  have hfinal := exterior_skew_bound_of_subspaces Utilde Vtilde hUt_fr hVt_fr hUVt_diag hUVt_skew
  have hm_eq : a' + b' = a + b - 2 * t := by
    dsimp only [a', b']
    omega
  rw [hcard_J, hm_eq] at hfinal
  exact hfinal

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
  · -- Part 1: Take all `a`-subsets of `Fin (a + b)` embedded into `Fin (a + b + 1)`, with `S_0`
    -- paired with `(Fin (a + b) \ S_0)` except replacing one `y₀ ∈ B 0` by `Fin.last (a + b)`.
    let M := (a + b).choose a
    have hM_ge2 : 2 ≤ M := by
      have hP : (a + b).choose a = (a + b - 1).choose (a - 1) + (a + b - 1).choose a :=
        choose_pascal_pred (by omega) ha
      have h1 : 1 ≤ (a + b - 1).choose (a - 1) := Nat.choose_pos (by omega)
      have h2 : 1 ≤ (a + b - 1).choose a := Nat.choose_pos (by omega)
      omega
    let Ps := (univ : Finset (Fin (a + b))).powersetCard a
    have hPs_card : Ps.card = M := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let ePs : Fin M ≃ Ps := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPs_card])).symm
    let i0 : Fin M := ⟨0, by omega⟩
    let S0 : Finset (Fin (a + b)) := (ePs i0).val
    have hS0_card : S0.card = a := (Finset.mem_powersetCard.mp (ePs i0).property).right
    have hS0c_card : (univ \ S0).card = b := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS0_card]
      omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (univ \ S0).card)
    have hy₀_not : y₀ ∉ S0 := (Finset.mem_sdiff.mp hy₀).right
    let emb : Fin (a + b) ↪ Fin (a + b + 1) := Fin.castSuccEmb
    let A : Fin M → Finset (Fin (a + b + 1)) := fun i => (ePs i).val.map emb
    let B : Fin M → Finset (Fin (a + b + 1)) := fun i =>
      if i = i0 then insert (Fin.last (a + b)) (((univ \ S0).erase y₀).map emb)
      else (univ \ (ePs i).val).map emb
    refine ⟨A, B, fun i => ?_, fun i j hij => ?_, ?_⟩
    · have hSi_card : (ePs i).val.card = a := (Finset.mem_powersetCard.mp (ePs i).property).right
      refine ⟨by rw [Finset.card_map, hSi_card], ?_, ?_⟩
      · dsimp only [B]
        split_ifs with h0
        · have hnot : Fin.last (a + b) ∉ ((univ \ S0).erase y₀).map emb := by
            simp [emb, Fin.castSucc_ne_last]
          finset_card [hS0c_card]
        · finset_card [hSi_card]
      · dsimp only [A, B]
        split_ifs with h0
        · subst h0
          refine Finset.disjoint_right.mpr fun z hzB hzA => ?_
          rcases Finset.mem_insert.mp hzB with rfl | hzmap
          · simp [emb, Fin.castSucc_ne_last] at hzA
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hzmap
            obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp hzA
            have huv : u = v := emb.injective hvEq.symm
            exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).right (huv ▸ hv)
        · refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp h2
          exact (Finset.mem_sdiff.mp (emb.injective hvEq ▸ hv)).right hu
    · have hj_ne0 : j ≠ i0 := fun h => by
        have hlt := Fin.lt_def.mp hij
        rw [h] at hlt
        dsimp [i0] at hlt
        omega
      have hne : (ePs i).val ≠ (ePs j).val := fun h =>
        (ne_of_lt hij) (ePs.injective (Subtype.ext h))
      have hci : (ePs i).val.card = a := (Finset.mem_powersetCard.mp (ePs i).property).right
      have hcj : (ePs j).val.card = a := (Finset.mem_powersetCard.mp (ePs j).property).right
      have hex : ∃ u ∈ (ePs i).val, u ∉ (ePs j).val := by
        by_contra hall
        push Not at hall
        exact hne (Finset.eq_of_subset_of_card_le hall (by rw [hci, hcj]))
      obtain ⟨u, hui, huj⟩ := hex
      refine ⟨emb u, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem emb hui, ?_⟩⟩
      simp only [B, hj_ne0, ↓reduceIte]
      exact Finset.mem_map_of_mem emb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huj⟩)
    · -- Witness `j > i0` with `(ePs j).val = insert y₀ (S0.erase x₀)` disjoint from `B i0`.
      let S1 : Finset (Fin (a + b)) := insert y₀ (S0.erase x₀)
      have hS1_card : S1.card = a := by
        have hny : y₀ ∉ S0.erase x₀ := fun h => hy₀_not (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hny, Finset.card_erase_of_mem hx₀, hS0_card]
        omega
      let j1 : Fin M := ePs.symm ⟨S1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS1_card⟩⟩
      have hj1_ne : j1 ≠ i0 := fun h => by
        have hS1_eq : S1 = S0 := by
          have hval := congrArg (fun k => (ePs k).val) h
          simpa [j1, S0] using hval
        exact hy₀_not (hS1_eq ▸ Finset.mem_insert_self y₀ _)
      have hi0_lt : i0 < j1 := Fin.lt_def.mpr (by
        have hne : j1.val ≠ 0 := fun h => hj1_ne (Fin.ext h)
        dsimp [i0]
        omega)
      refine ⟨i0, j1, hi0_lt, ?_⟩
      refine Finset.disjoint_right.mpr fun z hzB hzA => ?_
      simp only [B, ↓reduceIte] at hzB
      rcases Finset.mem_insert.mp hzB with rfl | hzmap
      · simp [A, emb, Fin.castSucc_ne_last] at hzA
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hzmap
        have hu_in : u ∈ S1 := by
          have hmem : emb u ∈ S1.map emb := by simpa [A, j1] using hzA
          obtain ⟨v, hv, hvEq⟩ := Finset.mem_map.mp hmem
          exact emb.injective hvEq ▸ hv
        rcases Finset.mem_insert.mp hu_in with rfl | huS0
        · exact (Finset.mem_erase.mp hu).left rfl
        · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).right
            (Finset.mem_of_mem_erase huS0)
  · -- Part 2: `A 0 = {0}, B 0 = ∅, A 1 = ∅, B 1 = {0}` in `Fin (max a b)` gives LYM sum `= 2`.
    let z0 : Fin (max a b) := ⟨0, by omega⟩
    let A : Fin 2 → Finset (Fin (max a b)) := fun i => if i = 0 then {z0} else ∅
    let B : Fin 2 → Finset (Fin (max a b)) := fun i => if i = 0 then ∅ else {z0}
    refine ⟨A, B, fun i => ?_, fun i j hij => ?_, ?_⟩
    · fin_cases i
      · simp [A, B, ha]
      · simp [A, B, hb]
    · fin_cases i <;> fin_cases j <;> simp at hij
      exact ⟨z0, by simp [A, B]⟩
    · rw [Fin.sum_univ_two]
      simp [A, B]
      norm_num

end Cslib.Combinatorics.ExtremalSetFamily
