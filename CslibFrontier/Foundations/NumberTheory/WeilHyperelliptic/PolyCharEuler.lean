/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.FiniteField.MonicPolynomials
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Quadratic Character and Vanishing of High-Degree Monic Sums

For a squarefree polynomial `f : F[X]` over a finite field `F`, this module constructs the
multiplicative quadratic character `polyChar f` on nonzero polynomials via the Sylvester resultant
(`polyChar_one`, `polyChar_mul`), identifies it on minimal polynomials with the finite-field
norm character (`polyChar_minpoly_pow_eq_quadraticChar_field`), and proves that its degree-`n`
sum over monic polynomials vanishes for all `n ≥ f.natDegree` when `ringChar F ≠ 2`
(`sum_polyChar_monic_eq_zero_of_ge_field`).

## Main definitions

* `Cslib.NumberTheory.WeilHyperelliptic.polyChar`: multiplicative quadratic character
  `ψ_f(g) = χ(-1)^(deg f * deg g) * χ(Res(f, g, deg f, deg g))`.

## Main results

* `Cslib.NumberTheory.WeilHyperelliptic.polyChar_one`, `polyChar_mul`: complete multiplicativity
  of `polyChar f` on nonzero polynomials.
* `Cslib.NumberTheory.WeilHyperelliptic.polyChar_minpoly_pow_eq_quadraticChar_field`: for any
  finite extension `E / F` and `x : E`,
  `(polyChar f (minpoly F x)) ^ ([E : F] / deg (minpoly F x)) = quadraticChar E (f.aeval x)`.
* `Cslib.NumberTheory.WeilHyperelliptic.sum_polyChar_monic_eq_zero_of_ge_field`: vanishing of
  degree-`n` character sums over `monicDegFinset F n` for all monic squarefree `f` and
  `n ≥ deg f`.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], Ch. 5, §4 (`L`-function of
  quadratic characters).
-/

public section

namespace Cslib.NumberTheory.WeilHyperelliptic

open Polynomial BigOperators Finset Cslib.NumberTheory

/-- Multiplicative quadratic character on `F[X]` associated to `f`:
`polyChar f g = (quadraticChar F (-1)) ^ (f.natDegree * g.natDegree) *
  quadraticChar F (Polynomial.resultant f g f.natDegree g.natDegree)`. -/
noncomputable def polyChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f g : F[X]) : ℤ :=
  (quadraticChar F (-1)) ^ (f.natDegree * g.natDegree) *
    quadraticChar F (Polynomial.resultant f g f.natDegree g.natDegree)

/-- `polyChar f 1 = 1`. -/
theorem polyChar_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : F[X]) :
    polyChar f 1 = 1 := by
  unfold polyChar
  rw [Polynomial.natDegree_one, mul_zero, pow_zero, one_mul,
    Polynomial.resultant_one_right, pow_zero, map_one]

/-- Complete multiplicativity of `polyChar f` on nonzero polynomials. -/
theorem polyChar_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] {f g₁ g₂ : F[X]}
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    polyChar f (g₁ * g₂) = polyChar f g₁ * polyChar f g₂ := by
  unfold polyChar
  rw [Polynomial.natDegree_mul hg₁ hg₂, Polynomial.resultant_mul_right f g₁ g₂ f.natDegree le_rfl,
    map_mul, mul_add, pow_add]
  ring

private lemma polyChar_eq_norm_of_irred {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {P g : F[X]}
    (hP : P.Monic) (hPirr : Irreducible P) {β : E} (hβ : P.aeval β = 0)
    (hdim : Module.finrank F E = P.natDegree) :
    Polynomial.resultant P g P.natDegree g.natDegree = Algebra.norm F (g.aeval β) := by
  classical
  let K := AlgebraicClosure F
  apply (algebraMap F K).injective
  have hP_K : (P.map (algebraMap F K)).Monic := hP.map _
  have hres_prod : algebraMap F K (Polynomial.resultant P g P.natDegree g.natDegree) =
      ((P.map (algebraMap F K)).roots.map (g.map (algebraMap F K)).eval).prod := by
    rw [← Polynomial.resultant_map_map (φ := algebraMap F K),
      ← hP.natDegree_map (algebraMap F K),
      ← Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective g,
      Polynomial.resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
      hP_K.leadingCoeff, one_pow, one_mul]
  rw [hres_prod, Algebra.norm_eq_prod_embeddings F K (g.aeval β)]
  have hmin : minpoly F β = P := (minpoly.eq_of_irreducible_of_monic hPirr hβ hP).symm
  have hnd : (P.map (algebraMap F K)).roots.Nodup :=
    Polynomial.nodup_roots ((PerfectField.separable_of_irreducible hPirr).map)
  rw [show ((P.map (algebraMap F K)).roots.map (g.map (algebraMap F K)).eval).prod =
      ∏ α ∈ (P.map (algebraMap F K)).roots.toFinset, (g.map (algebraMap F K)).eval α by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]]
  symm
  refine Finset.prod_bij (fun σ _ => σ β) (fun σ _ => Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP_K.ne_zero).mpr (by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
          Polynomial.aeval_algHom_apply σ β P, hβ, map_zero])))
    (fun σ₁ _ σ₂ _ hσeq => ?_) (fun α hα => ?_)
    (fun σ _ => by rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply])
  · have hgen : Algebra.adjoin F ({β} : Set E) = ⊤ := by
      apply Subalgebra.toSubmodule_injective
      apply Submodule.eq_top_of_finrank_eq
      have hsub : (IntermediateField.adjoin F ({β} : Set E)).toSubalgebra =
          Algebra.adjoin F ({β} : Set E) :=
        IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx =>
          Set.mem_singleton_iff.mp hx ▸ IsAlgebraic.of_finite F β
      change Module.finrank F (Algebra.adjoin F ({β} : Set E)) = Module.finrank F E
      rw [← hsub, show Module.finrank F (IntermediateField.adjoin F ({β} : Set E)).toSubalgebra =
          Module.finrank F (IntermediateField.adjoin F ({β} : Set E)) from rfl,
        IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) β), hmin, hdim]
    exact AlgHom.ext_of_adjoin_eq_top hgen fun x hx => by rw [Set.mem_singleton_iff.mp hx, hσeq]
  · have hα_root : P.aeval α = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hP_K.ne_zero).mp (Multiset.mem_toFinset.mp hα)
    have : Fact (Irreducible P) := ⟨hPirr⟩
    have : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
    let φ : AdjoinRoot P →ₐ[F] K := AdjoinRoot.liftAlgHom P (Algebra.ofId F K) α hα_root
    let ψ : AdjoinRoot P →ₐ[F] E := AdjoinRoot.liftAlgHom P (Algebra.ofId F E) β hβ
    let ψeq : AdjoinRoot P ≃ₐ[F] E := AlgEquiv.ofBijective ψ
      ⟨RingHom.injective ψ.toRingHom,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap) (by
          rw [hdim, (AdjoinRoot.powerBasis hP.ne_zero).finrank,
            AdjoinRoot.powerBasis_dim])).mp (RingHom.injective ψ.toRingHom)⟩
    refine ⟨φ.comp ψeq.symm.toAlgHom, Finset.mem_univ _, ?_⟩
    have hψr : ψeq (AdjoinRoot.root P) = β := AdjoinRoot.liftAlgHom_root P (Algebra.ofId F E) β hβ
    rw [← hψr]
    change φ (ψeq.symm (ψeq (AdjoinRoot.root P))) = α
    rw [AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root P (Algebra.ofId F K) α hα_root

private theorem quadraticChar_norm_eq_field {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (u : E) :
    quadraticChar F (Algebra.norm F u) = quadraticChar E u := by
  by_cases hu0 : u = 0
  · subst hu0; simp [Algebra.norm_zero]
  have hnorm0 : Algebra.norm F u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu0
  by_cases hF : ringChar F = 2
  · rw [quadraticChar_eq_one_of_char_two hF hnorm0,
      quadraticChar_eq_one_of_char_two (Algebra.ringChar_eq F E ▸ hF) hu0]
  have hchar_E : ringChar E ≠ 2 := Algebra.ringChar_eq F E ▸ hF
  set Q := Nat.card F
  set k := Module.finrank F E
  have hcard_F : Fintype.card F = Q := (Nat.card_eq_fintype_card (α := F)).symm
  have hQ_gt1 : 1 < Q := hcard_F ▸ Fintype.one_lt_card
  have hQ_odd : Q % 2 = 1 := hcard_F ▸ FiniteField.odd_card_of_char_ne_two hF
  have hcard_E_nat : Nat.card E = Q ^ k := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hcard_E : Fintype.card E = Q ^ k := by rw [← Nat.card_eq_fintype_card, hcard_E_nat]
  have hnorm_pow := FiniteField.algebraMap_norm_eq_pow (K := F) (K' := E) (x := u)
  rw [show Nat.card F = Q from rfl, hcard_E_nat] at hnorm_pow
  have hraise : algebraMap F E (Algebra.norm F u ^ ((Q - 1) / 2)) = u ^ ((Q ^ k - 1) / 2) := by
    rw [map_pow, hnorm_pow, ← pow_mul]
    congr 1
    obtain ⟨t, ht⟩ : Q - 1 ∣ Q ^ k - 1 := by simpa using Nat.sub_dvd_pow_sub_pow Q 1 k
    rw [ht, Nat.mul_div_cancel_left t (by omega)]
    rw [show (Q - 1) * t = 2 * (t * ((Q - 1) / 2)) from
      calc (Q - 1) * t = 2 * ((Q - 1) / 2) * t := congrArg (· * t) (by omega)
        _ = 2 * (t * ((Q - 1) / 2)) := by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hQk_odd : Q ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp [hQ_odd]
  have hL : algebraMap F E (quadraticChar F (Algebra.norm F u) : F) =
      algebraMap F E (Algebra.norm F u ^ ((Q - 1) / 2)) := by
    congr 1
    simpa [hcard_F, show Q / 2 = (Q - 1) / 2 by omega] using
      quadraticChar_eq_pow_of_char_ne_two' hF (Algebra.norm F u)
  have hR : (quadraticChar E u : E) = u ^ ((Q ^ k - 1) / 2) := by
    simpa [hcard_E, show Q ^ k / 2 = (Q ^ k - 1) / 2 by omega] using
      quadraticChar_eq_pow_of_char_ne_two' hchar_E u
  have heq_cast : ((quadraticChar F (Algebra.norm F u) : ℤ) : E) =
      ((quadraticChar E u : ℤ) : E) := by
    rw [show ((quadraticChar F (Algebra.norm F u) : ℤ) : E) =
      algebraMap F E (quadraticChar F (Algebra.norm F u) : F) by simp, hL, hraise, ← hR]
  have hneg := Ring.neg_one_ne_one_of_char_ne_two hchar_E
  rcases quadraticChar_dichotomy hnorm0 with h1 | hm1 <;>
  rcases quadraticChar_dichotomy hu0 with h2 | hm2 <;> simp_all

private theorem polyChar_irred_eq_quadraticChar_field {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    {f P : F[X]} (hP : P.Monic) (hPirr : Irreducible P) {β : E} (hβ : P.aeval β = 0)
    (hdim : Module.finrank F E = P.natDegree) :
    polyChar f P = quadraticChar E (f.aeval β) := by
  have hres := polyChar_eq_norm_of_irred (g := f) hP hPirr hβ hdim
  unfold polyChar
  rw [Polynomial.resultant_comm f P f.natDegree P.natDegree, map_mul, map_pow, ← mul_assoc,
    ← pow_add, show f.natDegree * P.natDegree + f.natDegree * P.natDegree =
      2 * (f.natDegree * P.natDegree) by ring, pow_mul,
    quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)),
    one_pow, one_mul, hres]
  exact quadraticChar_norm_eq_field (f.aeval β)

/-- For any finite field extension `E / F`, `f : F[X]`, and `x : E`,
`(polyChar f (minpoly F x)) ^ (Module.finrank F E / (minpoly F x).natDegree) =
  quadraticChar E (f.aeval x)`. -/
theorem polyChar_minpoly_pow_eq_quadraticChar_field {F E : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] (f : F[X]) (x : E) :
    (polyChar f (minpoly F x)) ^ (Module.finrank F E / (minpoly F x).natDegree) =
      quadraticChar E (f.aeval x) := by
  classical
  let K := IntermediateField.adjoin F ({x} : Set E)
  let : Fintype K := Fintype.ofFinite K
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hdim_K : Module.finrank F K = (minpoly F x).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hdim_EK : Module.finrank K E = Module.finrank F E / (minpoly F x).natDegree := by
    have hmul := Module.finrank_mul_finrank F K E
    rw [hdim_K] at hmul
    exact Nat.eq_div_of_mul_eq_right (minpoly.irreducible hint).natDegree_pos.ne' hmul
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  have hxK_root : (minpoly F x).aeval xK = 0 :=
    (algebraMap K E).injective (by
      rw [map_zero]
      change (IsScalarTower.toAlgHom F K E) ((minpoly F x).aeval xK) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval F x)
  have hpc := polyChar_irred_eq_quadraticChar_field (f := f) (minpoly.monic hint)
    (minpoly.irreducible hint) hxK_root hdim_K
  have hfx : algebraMap K E (f.aeval xK) = f.aeval x := by
    change (IsScalarTower.toAlgHom F K E) (f.aeval xK) = f.aeval x
    rw [← Polynomial.aeval_algHom_apply]; rfl
  rw [hpc, ← map_pow, ← hdim_EK, ← Algebra.norm_algebraMap, quadraticChar_norm_eq_field, hfx]

/-! ### Vanishing of degree-`n` character sums for `n ≥ deg f` -/

private lemma modByMonic_eq_of_dvd_sub {F : Type*} [Field F] {p a b : F[X]}
    (hp : p.Monic) (hdvd : p ∣ a - b) : a %ₘ p = b %ₘ p :=
  sub_eq_zero.mp ((Polynomial.sub_modByMonic a b p).symm.trans
    ((Polynomial.modByMonic_eq_zero_iff_dvd hp).mpr hdvd))

private lemma resultant_pad_right {F : Type*} [Field F] {p g : F[X]} {n₁ n₂ : ℕ}
    (hp : p.Monic) (hg : g.natDegree ≤ n₁) (hle : n₁ ≤ n₂) :
    Polynomial.resultant p g p.natDegree n₂ = Polynomial.resultant p g p.natDegree n₁ := by
  have hpad := Polynomial.resultant_add_right_deg (f := p) (g := g)
    (m := p.natDegree) (n := n₁) (n₂ - n₁) hg
  rw [show n₁ + (n₂ - n₁) = n₂ by omega, show p.coeff p.natDegree = p.leadingCoeff from rfl,
    hp.leadingCoeff, one_pow, one_mul] at hpad
  exact hpad

private lemma resultant_modByMonic_eq {F : Type*} [Field F] {p g : F[X]} {n : ℕ}
    (hp : p.Monic) (hg : g.natDegree ≤ n) (hpn : p.natDegree ≤ n) :
    Polynomial.resultant p g p.natDegree n =
      Polynomial.resultant p (g %ₘ p) p.natDegree p.natDegree := by
  have hstep1 : Polynomial.resultant p g p.natDegree n =
      Polynomial.resultant p (g %ₘ p) p.natDegree n := by
    have hqdeg : (g /ₘ p).natDegree + p.natDegree ≤ n := by
      rw [Polynomial.natDegree_divByMonic g hp]; omega
    conv_lhs => rw [(Polynomial.modByMonic_add_div g p).symm]
    exact Polynomial.resultant_add_mul_right (f := p) (g := g %ₘ p) (p := g /ₘ p)
      (m := p.natDegree) (n := n) hqdeg le_rfl
  exact hstep1.trans (resultant_pad_right hp (Polynomial.natDegree_modByMonic_le g hp) hpn)

private lemma resultant_mul_modByMonic_eq {F : Type*} [Field F] {f g₁ g₂ : F[X]}
    (hf : f.Monic) (h1 : g₁.natDegree ≤ f.natDegree) (h2 : g₂.natDegree ≤ f.natDegree) :
    Polynomial.resultant f ((g₁ * g₂) %ₘ f) f.natDegree f.natDegree =
      Polynomial.resultant f g₁ f.natDegree f.natDegree *
        Polynomial.resultant f g₂ f.natDegree f.natDegree := by
  rw [← resultant_modByMonic_eq hf (natDegree_mul_le.trans (Nat.add_le_add h1 h2)) (by omega),
    resultant_pad_right hf natDegree_mul_le (Nat.add_le_add h1 h2),
    Polynomial.resultant_mul_right f g₁ g₂ f.natDegree le_rfl,
    resultant_pad_right hf le_rfl h1, resultant_pad_right hf le_rfl h2]

private noncomputable def modQuot {F : Type*} [Field F] {f : F[X]} (hf : f.Monic) :
    F[X] ⧸ Ideal.span {f} → F[X] :=
  Quotient.lift (· %ₘ f) fun _ _ h => modByMonic_eq_of_dvd_sub hf
    (Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq (I := Ideal.span {f})).mp (Quotient.sound h)))

private noncomputable def resMulChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    MulChar (F[X] ⧸ Ideal.span {f}) ℤ where
  toFun a := quadraticChar F (Polynomial.resultant f (modQuot hf a) f.natDegree f.natDegree)
  map_one' := by
    change quadraticChar F (Polynomial.resultant f ((1 : F[X]) %ₘ f) f.natDegree f.natDegree) = 1
    have h1 : (1 : F[X]) %ₘ f = 1 := (Polynomial.modByMonic_eq_self_iff hf).mpr (by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hf.ne_zero]; exact_mod_cast hd)
    rw [h1, resultant_pad_right hf (by simp) (Nat.zero_le _), Polynomial.resultant_one_right,
      pow_zero, map_one]
  map_mul' := Quotient.ind₂ fun g₁ g₂ => by
    change quadraticChar F (Polynomial.resultant f ((g₁ * g₂) %ₘ f) f.natDegree f.natDegree) = _
    have hmod : (g₁ * g₂) %ₘ f = ((g₁ %ₘ f) * (g₂ %ₘ f)) %ₘ f :=
      modByMonic_eq_of_dvd_sub hf ⟨g₁ /ₘ f * g₂ + (g₁ %ₘ f) * (g₂ /ₘ f), by
        linear_combination -g₂ * Polynomial.modByMonic_add_div g₁ f -
          (g₁ %ₘ f) * Polynomial.modByMonic_add_div g₂ f⟩
    rw [hmod, resultant_mul_modByMonic_eq hf (Polynomial.natDegree_modByMonic_le g₁ hf)
      (Polynomial.natDegree_modByMonic_le g₂ hf), map_mul]
    rfl
  map_nonunit' := Quotient.ind fun g hnu => by
    change quadraticChar F (Polynomial.resultant f (g %ₘ f) f.natDegree f.natDegree) = 0
    suffices h0 : Polynomial.resultant f (g %ₘ f) f.natDegree f.natDegree = 0 by
      rw [h0, quadraticChar_zero]
    by_contra hne
    obtain ⟨u, v, huv⟩ := (Polynomial.isUnit_resultant_iff_isCoprime hf).mp
      (isUnit_iff_ne_zero.mpr (by
        change Polynomial.resultant f (g %ₘ f) f.natDegree (g %ₘ f).natDegree ≠ 0
        rwa [← resultant_pad_right hf le_rfl (Polynomial.natDegree_modByMonic_le g hf)]))
    apply hnu
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {f}) v, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {f}) g * Ideal.Quotient.mk (Ideal.span {f}) v = 1
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨g /ₘ f * v - u, by
      linear_combination -v * Polynomial.modByMonic_add_div g f + huv⟩

private lemma resMulChar_ne_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    resMulChar hf hd ≠ 1 := by
  classical
  obtain ⟨f₁m, hf₁m_monic, hf₁m_irr, ⟨f₂, hf_eq⟩⟩ :=
    Polynomial.exists_monic_irreducible_factor f (Polynomial.not_isUnit_of_natDegree_pos f hd)
  have hf₂_monic : f₂.Monic := hf₁m_monic.of_mul_monic_left (hf_eq ▸ hf)
  have hcop : IsCoprime f₁m f₂ := hf₁m_irr.prime.coprime_iff_not_dvd.mpr fun ⟨c, hc⟩ => by
    have := Polynomial.natDegree_eq_zero_of_isUnit (hsf f₁m ⟨c, by rw [hf_eq, hc]; ring⟩)
    have := hf₁m_irr.natDegree_pos; omega
  have : Fact (Irreducible f₁m) := ⟨hf₁m_irr⟩
  let E := AdjoinRoot f₁m
  have : Finite E :=
    letI := (AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finite; Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  obtain ⟨u, hu_neg⟩ := quadraticChar_exists_neg_one (Algebra.ringChar_eq F E ▸ hF)
  obtain ⟨r₁, hr₁⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨a_b, b_b, hbez⟩ := hcop
  let w : F[X] := r₁ * (b_b * f₂) + a_b * f₁m
  set N := max w.natDegree f.natDegree
  have hdeg_sum : f₁m.natDegree + f₂.natDegree = f.natDegree := by
    rw [← hf₁m_monic.natDegree_mul hf₂_monic, ← hf_eq]
  have hres_f1 : Polynomial.resultant f₁m w f₁m.natDegree N = Algebra.norm F u := by
    have hmod1 : w %ₘ f₁m = r₁ %ₘ f₁m := modByMonic_eq_of_dvd_sub hf₁m_monic
      ⟨a_b - a_b * r₁, by dsimp only [w]; linear_combination r₁ * hbez⟩
    rw [resultant_modByMonic_eq hf₁m_monic (le_max_left _ _) (by omega), hmod1,
      ← resultant_modByMonic_eq hf₁m_monic (le_max_left _ _) (le_max_right _ _),
      resultant_pad_right hf₁m_monic le_rfl (le_max_left _ _),
      ← show r₁.aeval (AdjoinRoot.root f₁m) = u from (AdjoinRoot.aeval_eq r₁).trans hr₁]
    exact polyChar_eq_norm_of_irred hf₁m_monic hf₁m_irr
      ((AdjoinRoot.aeval_eq f₁m).trans AdjoinRoot.mk_self)
      ((AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finrank.trans
        (AdjoinRoot.powerBasis_dim hf₁m_monic.ne_zero))
  have hres_f2 : Polynomial.resultant f₂ w f₂.natDegree N = 1 := by
    have hmod2 : w %ₘ f₂ = (1 : F[X]) %ₘ f₂ := modByMonic_eq_of_dvd_sub hf₂_monic
      ⟨r₁ * b_b - b_b, by dsimp only [w]; linear_combination hbez⟩
    rw [resultant_modByMonic_eq hf₂_monic (le_max_left _ _) (by omega), hmod2,
      ← resultant_modByMonic_eq (n := f₂.natDegree) hf₂_monic (by simp) le_rfl,
      resultant_pad_right (n₁ := 0) hf₂_monic (by simp) (Nat.zero_le _),
      Polynomial.resultant_one_right, pow_zero]
  have hw_val : resMulChar hf hd (Ideal.Quotient.mk (Ideal.span {f}) w) = -1 := by
    change quadraticChar F (Polynomial.resultant f (w %ₘ f) f.natDegree f.natDegree) = -1
    rw [← resultant_modByMonic_eq hf (le_max_left _ _) (le_max_right _ _),
      show f.resultant w f.natDegree N = _ from
        hf_eq.symm ▸ hdeg_sum ▸ Polynomial.resultant_mul_left f₁m f₂ w N (le_max_left _ _),
      hres_f1, hres_f2, mul_one, quadraticChar_norm_eq_field u, hu_neg]
  intro h1
  have hu_w : IsUnit (Ideal.Quotient.mk (Ideal.span {f}) w) := by_contra fun hnu => by
    rw [MulChar.map_nonunit _ hnu] at hw_val
    norm_num at hw_val
  rw [h1, MulChar.one_apply hu_w] at hw_val
  norm_num at hw_val

/-- **Vanishing of degree-`n` character sums**: for any odd-characteristic finite field `F`,
monic squarefree `f : F[X]` of degree `d ≥ 1`, and every `n ≥ d`,
`∑ g ∈ monicDegFinset F n, polyChar f g = 0`. -/
theorem sum_polyChar_monic_eq_zero_of_ge_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree)
    {n : ℕ} (hn : f.natDegree ≤ n) :
    ∑ g ∈ monicDegFinset F n, polyChar f g = 0 := by
  classical
  set d := f.natDegree
  let R := F[X] ⧸ Ideal.span {f}
  have hmod_lt : ∀ a : R, (modQuot hf a).degree < f.degree :=
    Quotient.ind fun g => Polynomial.degree_modByMonic_lt g hf
  have hmod_inj : Function.Injective (modQuot hf) := Quotient.ind₂ fun g₁ g₂ h =>
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨g₁ /ₘ f - g₂ /ₘ f, by
      have h' : g₁ %ₘ f = g₂ %ₘ f := h
      linear_combination Polynomial.modByMonic_add_div g₂ f -
        Polynomial.modByMonic_add_div g₁ f + h'⟩)
  let eR : R ≃ (Fin d → F) := ((AdjoinRoot.powerBasis hf.ne_zero).basis.equivFun.toEquiv).trans
    (Equiv.arrowCongr (finCongr (AdjoinRoot.powerBasis_dim hf.ne_zero)) (Equiv.refl F))
  let : Fintype R := Fintype.ofEquiv (Fin d → F) eR.symm
  let polyOf (ca : (Fin (n - d) → F) × R) : F[X] := monicOfTuple (n - d) ca.1 * f + modQuot hf ca.2
  have hpolyOf (ca : (Fin (n - d) → F) × R) : (polyOf ca).Monic ∧ (polyOf ca).natDegree = n := by
    have hqm := monicOfTuple_monic (n - d) ca.1
    have hqf : (monicOfTuple (n - d) ca.1 * f).natDegree = n :=
      ((hqm.natDegree_mul hf).trans (congrArg (· + d) (monicOfTuple_natDegree _ _))).trans
        (Nat.sub_add_cancel hn)
    have hlt : (modQuot hf ca.2).degree < (monicOfTuple (n - d) ca.1 * f).degree :=
      (hmod_lt ca.2).trans_le (by
        rw [Polynomial.degree_eq_natDegree hf.ne_zero,
          Polynomial.degree_eq_natDegree (hqm.mul hf).ne_zero, hqf]
        exact_mod_cast hn)
    exact ⟨(hqm.mul hf).add_of_left hlt,
      (Polynomial.natDegree_add_eq_left_of_degree_lt hlt).trans hqf⟩
  let φ : (Fin (n - d) → F) × R → (Fin n → F) := fun ca i => (polyOf ca).coeff i.val
  have hφ_rec (ca) : monicOfTuple n (φ ca) = polyOf ca :=
    (eq_monicOfTuple_of_monic_deg (hpolyOf ca).1 (hpolyOf ca).2).symm
  have hdivmod (ca) : polyOf ca /ₘ f = monicOfTuple (n - d) ca.1 ∧
      polyOf ca %ₘ f = modQuot hf ca.2 :=
    Polynomial.div_modByMonic_unique _ _ hf ⟨by dsimp only [polyOf]; ring, hmod_lt ca.2⟩
  have hφ_inj : Function.Injective φ := fun ca₁ ca₂ heq => by
    have hpeq : polyOf ca₁ = polyOf ca₂ := (hφ_rec ca₁).symm.trans (heq ▸ hφ_rec ca₂)
    exact Prod.ext
      (monicOfTuple_injective _ ((hdivmod ca₁).1.symm.trans (hpeq ▸ (hdivmod ca₂).1)))
      (hmod_inj ((hdivmod ca₁).2.symm.trans (hpeq ▸ (hdivmod ca₂).2)))
  let eDiv : ((Fin (n - d) → F) × R) ≃ (Fin n → F) := Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      simp only [Fintype.card_prod, Fintype.card_congr eR, Fintype.card_fun, Fintype.card_fin,
        ← pow_add, Nat.sub_add_cancel hn]⟩)
  rw [monicDegFinset, Finset.sum_map, ← Fintype.sum_equiv eDiv
    (fun ca => (quadraticChar F (-1)) ^ (d * n) * resMulChar hf hd ca.2) _ fun ca => by
      change _ = polyChar f (monicOfTuple n (φ ca))
      rw [hφ_rec ca, polyChar, (hpolyOf ca).2,
        resultant_modByMonic_eq hf (hpolyOf ca).2.le hn, (hdivmod ca).2]
      rfl,
    Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun _ _ => by
    rw [← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one (resMulChar_ne_one hF hf hsf hd), mul_zero]

end Cslib.NumberTheory.WeilHyperelliptic
