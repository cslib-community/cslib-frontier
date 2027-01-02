/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.KaehlerForms.Basic
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.CompositeValuation
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.Logarithmic
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.LogPoles
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.PoincareResidue
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AsSubring

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Algebraic Hartogs, Smooth Projective Models, and Global Nonzero Logarithmic Residues

Connects Algebraic Hartogs for Noetherian normal domains and its derived differential-form
regularity extensions to global logarithmic residues on scheme-free smooth projective models,
Euclidean `GL_{d+1}(ℤ)` valuation reduction, and the iterated converse composite-valuation theorem.

## Main definitions

* `Cslib.ForMathlib.KaehlerForms.SmoothProjectiveModel`, `.chartDVR`, `projectiveSpaceModel`, and
  `HasSmoothModelHierarchy`: smooth projective models, height-`1` chart DVRs, `ℙ^r_F`, and
  inductive smooth model hierarchies down to depth `d`.

## Main results

* `height_eq_one_of_isAssociatedPrime_quotient_span` (part (1), height conclusion) and
  `bot_eq_iInf_height_one_localization` (part (2)) [StacksProject, Tag 031T], together with
  `isDiscreteValuationRing_of_isLocalization_atPrime_of_height_eq_one` and `algebraic_hartogs`.
* `mem_regDiffForms_of_forall_height_one_of_free`,
  `mem_regDiffForms_of_forall_height_one_of_free_kaehler`, and
  `mem_regDiffForms_of_forall_height_one_of_locallyFree`: derived versions of the codimension-one
  intersection result concluding regularity of an individual `d`-form (for comparison,
  [StacksProject, Tag 0AY6] states a scheme-level equivalence about reflexive sheaves, whereas
  `mem_regDiffForms_of_forall_height_one_of_locallyFree` assumes freeness at maximal localizations
  and concludes regularity of an individual form).
* `exists_dominating_dvr_of_finite`, `exists_dominating_dvr_poincareResidue_ne_zero`, and
  `exists_chart_height_one_poincareResidue_ne_zero`: **Global Nonzero-Residue Theorem** (`char 0`).
* `exists_gl_dvrOrder_reduce`, `euclidean_valuation_reduction_step`,
  `exists_dvrStep_of_algebraicIndependent_one`,
  `exists_dvrChain_of_algebraicIndependent_of_smoothModels`.

## References

* [StacksProject]: Tag 031T (Lemma 10.157.6, parts (1) height conclusion and (2)); Tag 0AY6
  (Lemma 31.13.13, background comparison for scheme-level reflexive sheaves); Tag 02G1
  (Lemma 29.35.12, motivation for the rank field in `SmoothProjectiveModel`).
* [Deligne1970] (II.3.7), [Hartshorne1977] (II.4, II.8), [Guo2026DepthFourPIT] (ECCC TR26-377).
* Direct in-repo Kähler-form imports by Samuel Schlesinger: `Basic.lean`, `Logarithmic.lean`,
  `LogPoles.lean`, `PoincareResidue.lean`, and `CompositeValuation.lean`.
-/

public section

namespace Cslib.ForMathlib.KaehlerForms

open scoped KaehlerDifferential ExteriorPower

universe u v

/-! ### Section 1: Height-1 DVR localizations and Algebraic Hartogs (Stacks Tag 031T) -/

section AlgebraicHartogs

private theorem mem_colon_span_of_mem_isAssociatedPrime {A : Type*} [CommRing A]
    [IsNoetherianRing A] {b : A} {p : Ideal A} (hp : IsAssociatedPrime p (A ⧸ Ideal.span {b})) :
    ∃ a : A, p = (Ideal.span {b}).colon {a} := by
  obtain ⟨_, x, hx⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨a, hx.trans <| Ideal.ext fun c => ?_⟩
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
  exact ⟨fun hc => Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa [Algebra.smul_def, map_mul] using hc),
    fun hc => by simpa [Algebra.smul_def, map_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hc⟩

private theorem local_maximalIdeal_eq_colon {A : Type*} [CommRing A] {b a : A} {p : Ideal A}
    [p.IsPrime] (hp : p = (Ideal.span {b}).colon {a}) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      (Ideal.span {algebraMap A (Localization.AtPrime p) b}).colon
        {algebraMap A (Localization.AtPrime p) a} := by
  let Ap := Localization.AtPrime p
  ext r
  obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
  rw [IsLocalization.mk'_mem_iff, ← Ideal.mem_under, IsLocalization.AtPrime.under_maximalIdeal Ap p,
    Submodule.mem_colon_singleton, smul_eq_mul,
    show IsLocalization.mk' Ap c s * algebraMap A Ap a = IsLocalization.mk' Ap (c * a) s by
      rw [← IsLocalization.mk'_one (M := p.primeCompl) Ap a, ← IsLocalization.mk'_mul, mul_one],
    ← Set.image_singleton, ← Ideal.map_span,
    IsLocalization.mk'_mem_map_algebraMap_iff p.primeCompl Ap]
  refine ⟨fun hc => ⟨1, p.primeCompl.one_mem, ?_⟩, fun ⟨t, ht, hm⟩ =>
    (Ideal.IsPrime.mem_or_mem inferInstance (hp.symm ▸
      Submodule.mem_colon_singleton.mpr (by rwa [smul_eq_mul, mul_assoc]) : t * c ∈ p)).resolve_left
        ht⟩
  rw [one_mul, ← smul_eq_mul, ← Submodule.mem_colon_singleton, ← hp]
  exact hc

private theorem local_maximalIdeal_isPrincipal_of_eq_colon {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] {b a : R} (hb : b ≠ 0)
    (hm : IsLocalRing.maximalIdeal R = (Ideal.span {b}).colon {a}) :
    (IsLocalRing.maximalIdeal R).IsPrincipal := by
  let K := FractionRing R
  let g : R →+* K := algebraMap R K
  have hgb : g b ≠ 0 := (map_ne_zero_iff g (IsFractionRing.injective R K)).mpr hb
  let z : K := g a / g b
  have hz_not : z ∉ Set.range g := fun ⟨r, hr⟩ =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top <| Ideal.eq_top_of_isUnit_mem _ (by
      rw [hm, Submodule.mem_colon_singleton, smul_eq_mul, one_mul, Ideal.mem_span_singleton]
      exact ⟨r, IsFractionRing.injective R K <| by
        rw [map_mul, hr, mul_comm, div_mul_cancel₀ _ hgb]⟩) isUnit_one
  let N : Submodule R K := Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R)
  let J : Ideal R := (N.map (z • (LinearMap.id : K →ₗ[R] K))).comap (Algebra.linearMap R K)
  have hJ_top : J = ⊤ := by
    by_contra hne
    have hN_ne : N ≠ ⊥ := fun hbot => hgb <| (Submodule.mem_bot R).mp <| hbot ▸
      ⟨b, hm ▸ Submodule.mem_colon_singleton.mpr
        (smul_eq_mul b a ▸ Ideal.mem_span_singleton.mpr ⟨a, rfl⟩), rfl⟩
    have hz_fix : ∀ n ∈ N, z • n ∈ N := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
        (smul_eq_mul r a ▸ Submodule.mem_colon_singleton.mp (hm ▸ hr))
      have hk_eq : z * g r = g k := by
        change g a / g b * g r = g k
        rw [div_mul_eq_mul_div, div_eq_iff hgb, ← map_mul, ← map_mul, mul_comm a r, hk, mul_comm]
      exact ⟨k, IsLocalRing.le_maximalIdeal hne ⟨g r, ⟨r, hr, rfl⟩, hk_eq⟩, hk_eq.symm⟩
    exact hz_not <| IsIntegrallyClosed.isIntegral_iff.mp <| isIntegral_of_smul_mem_submodule N hN_ne
      ((IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).map _) z hz_fix
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀z⟩ := show (1 : R) ∈ J from hJ_top ▸ Submodule.mem_top
  have hr₀a : r₀ * a = b := IsFractionRing.injective R K <| by
    have hmul := congrArg (· * g b) (hr₀z.trans (map_one g))
    change (g a / g b * g r₀) * g b = 1 * g b at hmul
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hgb, one_mul, mul_comm, ← map_mul] at hmul
    exact hmul
  have ha0 : a ≠ 0 := fun ha => hb (by rw [← hr₀a, ha, mul_zero])
  refine ⟨⟨r₀, le_antisymm (fun r hr => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hr₀)⟩⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    (smul_eq_mul r a ▸ Submodule.mem_colon_singleton.mp (hm ▸ hr))
  exact Ideal.mem_span_singleton.mpr ⟨k, mul_right_cancel₀ ha0 <| by
    rw [hk, ← hr₀a]
    ring⟩

section NormalDomainHartogs

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

/-- A Noetherian normal domain localized at a height-`1` prime is a DVR (used in the proof of
[StacksProject, Tag 031T]). -/
theorem isDiscreteValuationRing_of_isLocalization_atPrime_of_height_eq_one {B : Type*} [CommRing B]
    [IsDomain B] [Algebra A B] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime B p]
    (hp : p.height = 1) : IsDiscreteValuationRing B := by
  have := IsLocalization.isNoetherianRing p.primeCompl B inferInstance
  have := IsLocalization.AtPrime.isLocalRing B p
  have := isIntegrallyClosed_of_isLocalization (S := B) p.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors p)
  have hnf : ¬IsField B := IsLocalization.AtPrime.not_isField A (Ideal.ne_bot_of_height_eq_one hp) B
  have hiff : (IsIntegrallyClosed B ∧ ∃! P : Ideal B, P ≠ ⊥ ∧ P.IsPrime) ↔
      IsDiscreteValuationRing B := (IsDiscreteValuationRing.TFAE B hnf).out 4 1
  refine hiff.mp ⟨inferInstance, IsLocalRing.maximalIdeal B,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf, inferInstance⟩, fun Q ⟨hQne, hQp⟩ => ?_⟩
  have : Q.IsPrime := hQp
  have hle : Q.under A ≤ p := IsLocalization.AtPrime.under_maximalIdeal B p ▸
    Ideal.comap_mono (IsLocalRing.le_maximalIdeal hQp.ne_top)
  have hmap : (Q.under A).map (algebraMap A B) = Q := IsLocalization.map_under p.primeCompl B Q
  have hht : (Q.under A).height = 1 := le_antisymm (hp ▸ Ideal.height_mono hle)
    (Order.one_le_iff_ne_zero.mpr <| (Ideal.height_eq_zero_iff_eq_bot (I := Q.under A)).not.mpr
      fun hbot => hQne (hmap ▸ hbot.symm ▸ Ideal.map_bot))
  rw [← hmap, Ideal.eq_of_le_of_height_le (Q.under A) hle (hp.trans hht.symm).le,
    IsLocalization.AtPrime.map_eq_maximalIdeal p B]

/-- Height conclusion of [StacksProject, Tag 031T] part (1): associated primes of
`A ⧸ Ideal.span {b}` (`b ≠ 0`) have height `1`. -/
theorem height_eq_one_of_isAssociatedPrime_quotient_span {b : A} (hb : b ≠ 0) {p : Ideal A}
    (hp : IsAssociatedPrime p (A ⧸ Ideal.span {b})) : p.height = 1 := by
  have : p.IsPrime := hp.isPrime
  obtain ⟨a, hcolon⟩ := mem_colon_span_of_mem_isAssociatedPrime hp
  let Ap := Localization.AtPrime p
  have := IsLocalization.isNoetherianRing p.primeCompl Ap inferInstance
  have := isIntegrallyClosed_of_isLocalization (S := Ap) p.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors p)
  have : (IsLocalRing.maximalIdeal Ap).IsPrincipal := local_maximalIdeal_isPrincipal_of_eq_colon
    ((map_ne_zero_iff _ (IsLocalization.injective Ap (Ideal.primeCompl_le_nonZeroDivisors p))).mpr
      hb) (local_maximalIdeal_eq_colon hcolon)
  have hp_le : p.height ≤ 1 := by
    have hunder := IsLocalization.height_under p.primeCompl (IsLocalRing.maximalIdeal Ap)
    rw [IsLocalization.AtPrime.under_maximalIdeal Ap p] at hunder
    exact hunder.symm ▸ Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing _
      ⟨⟨inferInstance, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  exact le_antisymm hp_le <| Order.one_le_iff_ne_zero.mpr <|
    (Ideal.height_eq_zero_iff_eq_bot (I := p)).not.mpr fun hbot => hb <| Ideal.mem_bot.mp <|
      hbot ▸ (hcolon ▸ Submodule.mem_colon_singleton.mpr
        (smul_eq_mul b a ▸ Ideal.mem_span_singleton.mpr ⟨a, rfl⟩))

/-- Elementwise **Algebraic Hartogs** ([StacksProject, Tag 031T], part (2)): height-`1`
integrality implies `x ∈ A`. -/
theorem algebraic_hartogs {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] {x : K}
    (hx : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      x ∈ Localization.subalgebra K p.primeCompl (Ideal.primeCompl_le_nonZeroDivisors p)) :
    x ∈ Set.range (algebraMap A K) := by
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  suffices hmem : a ∈ Ideal.span {(b : A)} by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨c, (IsLocalization.mk'_eq_iff_eq_mul.mpr (by rw [← map_mul, hc, mul_comm])).symm⟩
  by_contra hnot
  obtain ⟨p, hp_assoc, hcolon_le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A
    (Ideal.Quotient.mk (Ideal.span {(b : A)}) a)
    fun h0 => hnot (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have : p.IsPrime := hp_assoc.isPrime
  obtain ⟨c, s, hs, hcs⟩ := hx p
    (height_eq_one_of_isAssociatedPrime_quotient_span (nonZeroDivisors.ne_zero b.property) hp_assoc)
  have hrel : s * a = (b : A) * c := IsFractionRing.injective A K <| by
    rw [map_mul, map_mul, ← IsLocalization.mk'_spec' K a b,
      ← IsLocalization.mk'_spec' K c ⟨s, Ideal.primeCompl_le_nonZeroDivisors p hs⟩, hcs]
    ring
  exact hs <| hcolon_le <| by
    simpa [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] using Ideal.mem_span_singleton.mpr ⟨c, hrel⟩

/-- [StacksProject, Tag 031T] part (2): inside `Frac(A)`, a Noetherian normal domain `A` equals
`⋂_{ht p = 1} A_p`. -/
theorem bot_eq_iInf_height_one_localization {K : Type*} [Field K] [Algebra A K]
    [IsFractionRing A K] :
    (⊥ : Subalgebra A K) = ⨅ (p : Ideal A) (_ : p.IsPrime) (_ : p.height = 1),
      Localization.subalgebra K p.primeCompl (Ideal.primeCompl_le_nonZeroDivisors p) :=
  le_antisymm (le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => bot_le) fun _ hx =>
    Algebra.mem_bot.mpr <| algebraic_hartogs fun p hp_prime hp =>
      (iInf_le_of_le p (iInf_le_of_le hp_prime (iInf_le_of_le hp le_rfl)) :
        (⨅ (p : Ideal A) (_ : p.IsPrime) (_ : p.height = 1),
          Localization.subalgebra K p.primeCompl (Ideal.primeCompl_le_nonZeroDivisors p)) ≤ _) hx

end NormalDomainHartogs

end AlgebraicHartogs

/-! ### Section 2: Derived codimension-1 regularity for smooth differential `d`-forms -/

section SmoothDiffFormHartogs

private theorem mapLinear_comp_apply {F A B C : Type*} [CommRing F] [CommRing A] [CommRing B]
    [CommRing C] [Algebra F A] [Algebra F B] [Algebra F C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower F A B] [IsScalarTower F B C] [IsScalarTower F A C]
    [IsScalarTower A B C] (d : ℕ) (η : DiffForm F A d) :
    DiffForm.mapLinear F B C d (DiffForm.mapLinear F A B d η) = DiffForm.mapLinear F A C d η := by
  rw [DiffForm.mapLinear_eq_map, DiffForm.mapLinear_eq_map, DiffForm.mapLinear_eq_map,
    ← DiffForm.map_comp]
  exact congrArg (fun φ => DiffForm.map φ d η)
    (AlgHom.ext fun x => (IsScalarTower.algebraMap_apply A B C x).symm)

/-- Monotonicity of `regDiffForms` under inclusion of `F`-subalgebras `A₁ ≤ A₂` inside `K`. -/
theorem regDiffForms_mono {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {A₁ A₂ : Subalgebra F K} (hle : A₁ ≤ A₂) (d : ℕ) {ω : DiffForm F K d}
    (hω : ω ∈ regDiffForms F A₁ K d) : ω ∈ regDiffForms F A₂ K d := by
  obtain ⟨η, rfl⟩ := (mem_regDiffForms_iff F A₁ K d ω).mp hω
  exact (mem_regDiffForms_iff F A₂ K d _).mpr ⟨DiffForm.map (Subalgebra.inclusion hle) d η, by
    rw [DiffForm.mapLinear_eq_map, DiffForm.mapLinear_eq_map, ← DiffForm.map_comp]
    rfl⟩

private noncomputable def kaehlerBasisOfAlgEquiv {F A B ι : Type*} [CommRing F] [CommRing A]
    [CommRing B] [Algebra F A] [Algebra F B] (e : A ≃ₐ[F] B) (b : Module.Basis ι A Ω[A⁄F]) :
    Module.Basis ι B Ω[B⁄F] :=
  letI : Algebra A B := e.toRingHom.toAlgebra
  haveI : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  haveI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_equiv
    ({ toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
       right_inv := e.apply_symm_apply, map_mul' := map_mul e, map_add' := map_add e,
       map_smul' := fun _ _ => map_mul e _ _ } : A ≃ₐ[A] B)
  IsBaseChange.basis b (KaehlerDifferential.isBaseChange_of_formallyEtale F A B)

private theorem basis_coord_mem_localization_of_reg {F B K ι : Type*} [CommRing F] [CommRing B]
    [IsDomain B] [Algebra F B] [Field K] [Algebra F K] [Algebra B K] [IsScalarTower F B K]
    [IsFractionRing B K] (d : ℕ) (b : Module.Basis ι B (DiffForm F B d))
    (hbcK : IsBaseChange K (DiffForm.mapLinear F B K d)) (q : Ideal B) [q.IsPrime]
    {ω : DiffForm F K d}
    (hωq : ω ∈ regDiffForms F (Localization.subalgebra K q.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors q)) K d) (i : ι) :
    (IsBaseChange.basis b hbcK).repr ω i ∈
      Localization.subalgebra K q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors q) := by
  let Bq := Localization.subalgebra K q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors q)
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Bq) q.primeCompl
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors Bq)
  let b_q := IsBaseChange.basis b (DiffForm.isBaseChange_of_formallyEtale F B Bq d)
  obtain ⟨η, rfl⟩ := (mem_regDiffForms_iff F Bq K d ω).mp hωq
  rw [← (DFunLike.ext _ _ fun j => by
      simp only [b_q, IsBaseChange.basis_apply]
      exact mapLinear_comp_apply (F := F) (A := B) (B := Bq) (C := K) d (b j) :
      IsBaseChange.basis b_q (DiffForm.isBaseChange_of_formallyEtale F Bq K d) =
        IsBaseChange.basis b hbcK), IsBaseChange.basis_repr_comp_apply b_q _ η i]
  exact (b_q.repr η i).property

private theorem localization_subalgebra_le_of_under {B K : Type*} [CommRing B] [IsDomain B]
    [Field K] [Algebra B K] [IsFractionRing B K] (m : Ideal B) [m.IsPrime]
    (Q : Ideal (Localization.subalgebra K m.primeCompl (Ideal.primeCompl_le_nonZeroDivisors m)))
    [Q.IsPrime] :
    (Localization.subalgebra K (Q.under B).primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors (Q.under B))).restrictScalars B ≤
      (Localization.subalgebra K Q.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors Q)).restrictScalars B := by
  rintro x ⟨a, s, hs, rfl⟩
  let Bm := Localization.subalgebra K m.primeCompl (Ideal.primeCompl_le_nonZeroDivisors m)
  refine ⟨algebraMap B Bm a, algebraMap B Bm s, hs, mul_left_cancel₀
    ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
      (nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors (Q.under B) hs))) ?_⟩
  exact (IsLocalization.mk'_spec' K a ⟨s, Ideal.primeCompl_le_nonZeroDivisors (Q.under B) hs⟩).trans
    (IsLocalization.mk'_spec' K (algebraMap B Bm a)
      ⟨algebraMap B Bm s, Ideal.primeCompl_le_nonZeroDivisors Q hs⟩).symm

section FreeAndLocallyFreeHartogs

variable {F B K : Type*} [CommRing F] [CommRing B] [IsDomain B] [IsNoetherianRing B]
  [IsIntegrallyClosed B] [Algebra F B] [Field K] [Algebra F K] [Algebra B K]
  [IsScalarTower F B K] [IsFractionRing B K] (d : ℕ) {ω : DiffForm F K d}

/-- Derived version of the codimension-one intersection result (`algebraic_hartogs` /
`bot_eq_iInf_height_one_localization`) for an individual `d`-form: if `DiffForm F B d` is free
over a Noetherian normal domain `B`, height-`1` regularity implies global regularity. -/
theorem mem_regDiffForms_of_forall_height_one_of_free [Module.Free B (DiffForm F B d)]
    (hω : ∀ (q : Ideal B) [q.IsPrime], q.height = 1 →
      ω ∈ regDiffForms F (Localization.subalgebra K q.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors q)) K d) :
    ω ∈ regDiffForms F B K d := by
  classical
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors B)
  have hbcK := DiffForm.isBaseChange_of_formallyEtale F B K d
  obtain ⟨ι, b⟩ := Module.Free.exists_basis B (DiffForm F B d)
  let bK := IsBaseChange.basis b hbcK
  choose c hc using fun i : ι =>
    algebraic_hartogs fun q _ hq => basis_coord_mem_localization_of_reg d b hbcK q (hω q hq) i
  let c_fs : ι →₀ B := Finsupp.onFinset (bK.repr ω).support
    (fun i => if i ∈ (bK.repr ω).support then c i else 0)
    fun _ h => by_contra fun hi => h (ite_eq_right hi)
  refine (mem_regDiffForms_iff F B K d ω).mpr
    ⟨b.repr.symm c_fs, bK.repr.injective (Finsupp.ext fun i => ?_)⟩
  rw [IsBaseChange.basis_repr_comp_apply b hbcK (b.repr.symm c_fs) i, LinearEquiv.apply_symm_apply,
    Finsupp.onFinset_apply]
  split_ifs with hi
  · exact hc i
  · exact (map_zero _).trans (Finsupp.notMem_support_iff.mp hi).symm

/-- Derived version of the codimension-one intersection result for an individual `d`-form when
`Ω[B⁄F]` is free over `B`, deduced from `mem_regDiffForms_of_forall_height_one_of_free`. -/
theorem mem_regDiffForms_of_forall_height_one_of_free_kaehler [Module.Free B Ω[B⁄F]]
    (hω : ∀ (q : Ideal B) [q.IsPrime], q.height = 1 →
      ω ∈ regDiffForms F (Localization.subalgebra K q.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors q)) K d) :
    ω ∈ regDiffForms F B K d := by
  classical
  obtain ⟨ι, b⟩ := Module.Free.exists_basis B Ω[B⁄F]
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have := Module.Free.of_basis (b.exteriorPower d)
  exact mem_regDiffForms_of_forall_height_one_of_free d hω

/-- Derived version of the codimension-one intersection result for an individual `d`-form: if
`Ω[Localization.AtPrime m⁄F]` is free at every maximal ideal `m` of a Noetherian normal domain `B`,
height-`1` regularity implies global regularity. Unlike the scheme-level equivalence for reflexive
sheaves in [StacksProject, Tag 0AY6] (Lemma 31.13.13), this lemma assumes freeness at maximal
localizations and concludes regularity of an individual form. -/
theorem mem_regDiffForms_of_forall_height_one_of_locallyFree
    (hfree : ∀ (m : Ideal B) [m.IsMaximal],
      Module.Free (Localization.AtPrime m) Ω[Localization.AtPrime m⁄F])
    (hω : ∀ (q : Ideal B) [q.IsPrime], q.height = 1 →
      ω ∈ regDiffForms F (Localization.subalgebra K q.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors q)) K d) :
    ω ∈ regDiffForms F B K d := by
  suffices htop : (regDiffForms F B K d).colon {ω} = ⊤ by
    have h1 : (1 : B) ∈ (regDiffForms F B K d).colon {ω} := htop ▸ Submodule.mem_top
    rwa [Submodule.mem_colon_singleton, one_smul] at h1
  by_contra hne
  obtain ⟨m, hm_max, hIle⟩ := Ideal.exists_le_maximal _ hne
  have : m.IsMaximal := hm_max
  let Bm := Localization.subalgebra K m.primeCompl (Ideal.primeCompl_le_nonZeroDivisors m)
  have := IsLocalization.isNoetherianRing m.primeCompl Bm inferInstance
  have := isIntegrallyClosed_of_isLocalization (S := Bm) m.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors m)
  obtain ⟨ι, bm⟩ := Module.Free.exists_basis (Localization.AtPrime m) Ω[Localization.AtPrime m⁄F]
  have := Module.Free.of_basis (kaehlerBasisOfAlgEquiv
    ((IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) Bm).restrictScalars F) bm)
  obtain ⟨η, hη⟩ := (mem_regDiffForms_iff F Bm K d ω).mp <|
    mem_regDiffForms_of_forall_height_one_of_free_kaehler (B := Bm) d fun Q _ hQ =>
      regDiffForms_mono (A₁ := (Localization.subalgebra K (Q.under B).primeCompl
          (Ideal.primeCompl_le_nonZeroDivisors _)).restrictScalars F)
        (A₂ := (Localization.subalgebra K Q.primeCompl _).restrictScalars F)
        (fun _ hx => localization_subalgebra_le_of_under m Q hx) d
        (hω (Q.under B) ((IsLocalization.height_under m.primeCompl Q).trans hQ))
  obtain ⟨⟨α, s⟩, hα⟩ := (DiffForm.isLocalizedModule_mapLinear F B Bm m.primeCompl d).surj η
  change (s : B) • η = DiffForm.mapLinear F B Bm d α at hα
  refine s.property (hIle (Submodule.mem_colon_singleton.mpr
    ((mem_regDiffForms_iff F B K d _).mpr ⟨α, ?_⟩)))
  rw [← mapLinear_comp_apply (B := Bm) d α, ← hα, ← algebraMap_smul Bm, map_smul, hη,
    algebraMap_smul]

end FreeAndLocallyFreeHartogs

end SmoothDiffFormHartogs

/-! ### Section 3: Scheme-free `SmoothProjectiveModel` and concrete `ℙ^r_F` instance -/

section SmoothProjectiveModels

/-- Scheme-free **smooth projective model** of `K / F`: finite normal affine atlas with locally
free rank-`dim` Kähler differentials and valuative domination [Hartshorne1977, II.4]. -/
structure SmoothProjectiveModel (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] where
  /-- Number of affine charts. -/
  numCharts : ℕ
  /-- The atlas is nonempty. -/
  numCharts_pos : 0 < numCharts
  /-- Dimension (rank of locally free Kähler differentials). -/
  dim : ℕ
  /-- The `j`-th affine coordinate ring `A_j ⊆ K`. -/
  chart : Fin numCharts → Subalgebra F K
  /-- Each chart is finitely generated over `F`. -/
  finiteType : ∀ j : Fin numCharts, Algebra.FiniteType F (chart j)
  /-- Each chart is integrally closed. -/
  integrallyClosed : ∀ j : Fin numCharts, IsIntegrallyClosed (chart j)
  /-- Each chart has fraction field `K`. -/
  isFractionRing : ∀ j : Fin numCharts, IsFractionRing (chart j) K
  /-- Kähler differentials are locally free of rank `dim` at every prime (rank field motivated by
  [StacksProject, Tag 02G1], Lemma 29.35.12). -/
  locallyFree_kaehler : ∀ (j : Fin numCharts) (p : Ideal (chart j)) [p.IsPrime],
    Nonempty (Module.Basis (Fin dim) (Localization.AtPrime p) Ω[Localization.AtPrime p⁄F])
  /-- Projective valuative domination: every DVR `V ⊆ K` with `Frac(V) = K` contains some chart. -/
  valuative_domination : ∀ (V : Subalgebra F K) [IsDiscreteValuationRing V]
    [IsFractionRing V K], ∃ j : Fin numCharts, chart j ≤ V

namespace SmoothProjectiveModel

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
variable (M : SmoothProjectiveModel F K) (j : Fin M.numCharts)

/-- Each chart is finitely generated over `F`. -/
instance chart_finiteType : Algebra.FiniteType F (M.chart j) := M.finiteType j

/-- Each chart is Noetherian. -/
instance chart_isNoetherianRing : IsNoetherianRing (M.chart j) :=
  Algebra.FiniteType.isNoetherianRing F (M.chart j)

/-- Each chart is integrally closed. -/
instance chart_isIntegrallyClosed : IsIntegrallyClosed (M.chart j) := M.integrallyClosed j

/-- Each chart has fraction field `K`. -/
instance chart_isFractionRing : IsFractionRing (M.chart j) K := M.isFractionRing j

variable (q : Ideal (M.chart j)) [q.IsPrime]

/-- Local freeness of `Ω[Localization.AtPrime q⁄F]` on any chart. -/
theorem chart_free_kaehler : Module.Free (Localization.AtPrime q) Ω[Localization.AtPrime q⁄F] :=
  (M.locallyFree_kaehler j q).elim fun b => Module.Free.of_basis b

/-- The localization `(M.chart j)_q ⊆ K` of chart `j` at a prime `q`, as an `F`-subalgebra. -/
noncomputable def chartDVR : Subalgebra F K :=
  (Localization.subalgebra K q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors q)).restrictScalars F

/-- Unfolding lemma for `SmoothProjectiveModel.chartDVR`. -/
theorem chartDVR_eq : M.chartDVR j q = (Localization.subalgebra K q.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors q)).restrictScalars F := by rw [chartDVR]

/-- Membership characterization for `SmoothProjectiveModel.chartDVR`. -/
@[simp, scoped grind =]
theorem mem_chartDVR_iff (x : K) : x ∈ M.chartDVR j q ↔
    x ∈ Localization.subalgebra K q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors q) :=
  M.chartDVR_eq j q ▸ Iff.rfl

/-- `M.chart j` embeds into `M.chartDVR j q`. -/
theorem chart_le_chartDVR : M.chart j ≤ M.chartDVR j q := fun x hx =>
  (M.mem_chartDVR_iff j q x).mpr (Subalgebra.algebraMap_mem _ (⟨x, hx⟩ : M.chart j))

/-- `M.chartDVR j q` is a `M.chart j`-algebra. -/
noncomputable instance instAlgebraChartChartDVR : Algebra (M.chart j) (M.chartDVR j q) :=
  (Subalgebra.inclusion (M.chart_le_chartDVR j q)).toAlgebra

/-- Scalar tower `F → M.chart j → M.chartDVR j q`. -/
instance chartDVR_isScalarTower_F : IsScalarTower F (M.chart j) (M.chartDVR j q) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Scalar tower `M.chart j → M.chartDVR j q → K`. -/
instance chartDVR_isScalarTower_K : IsScalarTower (M.chart j) (M.chartDVR j q) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `M.chartDVR j q` is the localization of `M.chart j` at `q`. -/
instance chartDVR_isLocalization : IsLocalization.AtPrime (M.chartDVR j q) q :=
  IsLocalization.isLocalization_of_algEquiv q.primeCompl
    ({ toFun := fun x => ⟨x.val, (M.mem_chartDVR_iff j q x.val).mpr x.property⟩
       invFun := fun x => ⟨x.val, (M.mem_chartDVR_iff j q x.val).mp x.property⟩
       left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Localization.subalgebra K q.primeCompl _ ≃ₐ[M.chart j] M.chartDVR j q)

/-- `M.chartDVR j q` has fraction field `K`. -/
instance chartDVR_isFractionRing : IsFractionRing (M.chartDVR j q) K :=
  IsFractionRing.isFractionRing_of_isLocalization q.primeCompl (M.chartDVR j q) K
    (Ideal.primeCompl_le_nonZeroDivisors q)

/-- `M.chartDVR j q` is essentially of finite type over `F`. -/
instance chartDVR_essFiniteType : Algebra.EssFiniteType F (M.chartDVR j q) :=
  have := Algebra.EssFiniteType.of_isLocalization (M.chartDVR j q) q.primeCompl
  Algebra.EssFiniteType.comp F (M.chart j) (M.chartDVR j q)

/-- At a height-`1` prime `q`, `M.chartDVR j q` is a discrete valuation ring. -/
theorem chartDVR_isDiscreteValuationRing (hq : q.height = 1) :
    IsDiscreteValuationRing (M.chartDVR j q) :=
  isDiscreteValuationRing_of_isLocalization_atPrime_of_height_eq_one q hq

end SmoothProjectiveModel

/-! #### Concrete `SmoothProjectiveModel` for projective space `ℙ^r_F` -/

section ProjectiveSpace

variable (F : Type u) [Field F] (r : ℕ) (K : Type v) [Field K]
  [Algebra (MvPolynomial (Fin r) F) K]

private def swapMat (k : Fin r) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => if i = k then -1 else if i = j then 1 else 0

private theorem swapMat_mul_self (k : Fin r) : swapMat r k * swapMat r k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun l _ hli => by simp [swapMat, hli]) (by simp)]
      simp [swapMat]
    · rw [ite_eq_right hij, ← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)
        (fun l _ hl => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                          simp [swapMat, hl.1, hl.2]), Finset.sum_pair hij]
      simp [swapMat, Ne.symm hij]
  · rw [Finset.sum_eq_single i (fun l _ hli => by simp [swapMat, hik, hli.symm]) (by simp)]
    by_cases hij : i = j
    · subst hij
      simp [swapMat, hik]
    · simp [swapMat, hik, hij]

private def swapGL (k : Fin r) : Matrix.GeneralLinearGroup (Fin r) ℤ :=
  ⟨swapMat r k, swapMat r k, swapMat_mul_self r k, swapMat_mul_self r k⟩

private noncomputable def projCoord (i : Fin r) : K :=
  algebraMap (MvPolynomial (Fin r) F) K (MvPolynomial.X i)

private noncomputable def swapCoord (k j : Fin r) : K :=
  ∏ i : Fin r, (projCoord F r K i) ^ (swapGL r k : Matrix (Fin r) (Fin r) ℤ) i j

private theorem swapCoord_self (k : Fin r) : swapCoord F r K k k = (projCoord F r K k)⁻¹ := by
  rw [swapCoord, Finset.prod_eq_single k (fun i _ hik => by simp [swapGL, swapMat, hik]) (by simp)]
  simp [swapGL, swapMat]

private theorem swapCoord_ne {k j : Fin r} (hjk : j ≠ k) :
    swapCoord F r K k j = projCoord F r K j * (projCoord F r K k)⁻¹ := by
  rw [swapCoord, ← Finset.prod_subset (s₁ := {j, k}) (Finset.subset_univ _) (fun i _ hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [swapGL, swapMat, hi.1, hi.2]), Finset.prod_pair hjk]
  simp [swapGL, swapMat, hjk]

variable [IsFractionRing (MvPolynomial (Fin r) F) K]

private theorem projCoord_ne_zero (i : Fin r) : projCoord F r K i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin r) F) K)).mpr
    (MvPolynomial.X_ne_zero i)

variable [Algebra F K] [IsScalarTower F (MvPolynomial (Fin r) F) K]

private theorem injective_aeval_swapCoord (k : Fin r) :
    Function.Injective (MvPolynomial.aeval (swapCoord F r K k) : MvPolynomial (Fin r) F →ₐ[F] K) :=
  algebraicIndependent_iff_injective_aeval.mp <|
    (algebraicIndependent_matrix_zpow_iff_of_gl (projCoord F r K) (swapGL r k)).mpr <|
      (MvPolynomial.algebraicIndependent_X (Fin r) F).map'
        (f := IsScalarTower.toAlgHom F (MvPolynomial (Fin r) F) K)
        (IsFractionRing.injective (MvPolynomial (Fin r) F) K)

private noncomputable def swapChartHom (k : Fin r) : K →ₐ[F] K :=
  IsFractionRing.liftAlgHom (g := MvPolynomial.aeval (swapCoord F r K k))
    (injective_aeval_swapCoord F r K k)

private theorem swapChartHom_algebraMap (k : Fin r) (P : MvPolynomial (Fin r) F) :
    swapChartHom F r K k (algebraMap (MvPolynomial (Fin r) F) K P) =
      MvPolynomial.aeval (swapCoord F r K k) P :=
  (IsFractionRing.liftAlgHom_apply _ _).trans (IsFractionRing.lift_algebraMap _ _)

private theorem swapChartHom_comp_self (k : Fin r) :
    (swapChartHom F r K k).comp (swapChartHom F r K k) = AlgHom.id F K := by
  refine AlgHom.ext fun x => RingHom.congr_fun
    (IsFractionRing.ringHom_ext (A := MvPolynomial (Fin r) F) (RingHom.congr_fun
      (MvPolynomial.ringHom_ext
        (f := ((swapChartHom F r K k).comp (swapChartHom F r K k)).toRingHom.comp
          (algebraMap _ K))
        (g := (AlgHom.id F K).toRingHom.comp (algebraMap _ K)) ?_ ?_))) x
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (MvPolynomial (Fin r) F) K,
      AlgHom.commutes]
  · intro i
    have h1 : ∀ l, swapChartHom F r K k (projCoord F r K l) = swapCoord F r K k l := fun l => by
      simpa [projCoord] using swapChartHom_algebraMap F r K k (MvPolynomial.X l)
    change swapChartHom F r K k (swapChartHom F r K k (projCoord F r K i)) = projCoord F r K i
    rw [h1]
    by_cases hik : i = k
    · subst hik
      rw [swapCoord_self, map_inv₀, h1, swapCoord_self, inv_inv]
    · rw [swapCoord_ne F r K hik, map_mul, map_inv₀, h1, h1, swapCoord_ne F r K hik, swapCoord_self,
        inv_inv, mul_assoc, inv_mul_cancel₀ (projCoord_ne_zero F r K k), mul_one]

/-- Involutive coordinate-chart automorphism of `K = Frac(F[X_0, ..., X_{r-1}])` corresponding to
the change of affine chart between `U_0 = {Z_0 ≠ 0}` and `U_{k+1} = {Z_{k+1} ≠ 0}` on `ℙ^r_F`. -/
noncomputable def projSwapEquiv (k : Fin r) : K ≃ₐ[F] K :=
  AlgEquiv.ofAlgHom (swapChartHom F r K k) (swapChartHom F r K k)
    (swapChartHom_comp_self F r K k) (swapChartHom_comp_self F r K k)

/-- `projSwapEquiv F r K k` maps `X_k` to `X_k⁻¹`. -/
@[simp, scoped grind =]
theorem projSwapEquiv_coord_self (k : Fin r) :
    projSwapEquiv F r K k (algebraMap (MvPolynomial (Fin r) F) K (MvPolynomial.X k)) =
      (algebraMap (MvPolynomial (Fin r) F) K (MvPolynomial.X k))⁻¹ :=
  (swapChartHom_algebraMap F r K k (MvPolynomial.X k)).trans <|
    (MvPolynomial.aeval_X _ k).trans (swapCoord_self F r K k)

/-- `projSwapEquiv F r K k` maps `X_i` (`i ≠ k`) to `X_i * X_k⁻¹`. -/
@[simp, scoped grind =]
theorem projSwapEquiv_coord_ne {k i : Fin r} (hik : i ≠ k) :
    projSwapEquiv F r K k (algebraMap (MvPolynomial (Fin r) F) K (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin r) F) K (MvPolynomial.X i) *
        (algebraMap (MvPolynomial (Fin r) F) K (MvPolynomial.X k))⁻¹ :=
  (swapChartHom_algebraMap F r K k (MvPolynomial.X i)).trans <|
    (MvPolynomial.aeval_X _ i).trans (swapCoord_ne F r K hik)

private noncomputable def projChart0 : Subalgebra F K :=
  (IsScalarTower.toAlgHom F (MvPolynomial (Fin r) F) K).range

private noncomputable def projChart (j : Fin (r + 1)) : Subalgebra F K :=
  Fin.cases (projChart0 F r K) (fun k => (projChart0 F r K).map (projSwapEquiv F r K k).toAlgHom) j

private noncomputable def projChartEquiv (j : Fin (r + 1)) :
    MvPolynomial (Fin r) F ≃ₐ[F] projChart F r K j :=
  let e0 : MvPolynomial (Fin r) F ≃ₐ[F] projChart0 F r K :=
    AlgEquiv.ofInjective (IsScalarTower.toAlgHom F (MvPolynomial (Fin r) F) K)
      (IsFractionRing.injective (MvPolynomial (Fin r) F) K)
  Fin.cases e0 (fun k => e0.trans ((projSwapEquiv F r K k).subalgebraMap (projChart0 F r K))) j

private theorem isFractionRing_of_projChart (j : Fin (r + 1)) :
    IsFractionRing (projChart F r K j) K := by
  let σ : K ≃ₐ[F] K := Fin.cases AlgEquiv.refl (projSwapEquiv F r K) j
  let e := projChartEquiv F r K j
  have hcomp : ∀ P : MvPolynomial (Fin r) F,
      algebraMap (projChart F r K j) K (e P) = σ (algebraMap (MvPolynomial (Fin r) F) K P) :=
    fun _ => by cases j using Fin.cases <;> rfl
  refine ⟨fun x => isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr
      (nonZeroDivisors.ne_zero x.property)),
    fun z => ?_, fun hxy => ⟨1, by simp [Subtype.ext hxy]⟩⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin r) F)) (σ.symm z)
  have heb0 : e b ∈ nonZeroDivisors (projChart F r K j) := mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero b.property (e.injective (h0.trans (map_zero e).symm))
  exact ⟨⟨e a, ⟨e b, heb0⟩⟩, by simpa [hcomp, map_mul] using congrArg σ hab⟩

private theorem locallyFree_kaehler_of_algEquiv_mvPolynomial {A : Type v} [CommRing A]
    [Algebra F A] (e : MvPolynomial (Fin r) F ≃ₐ[F] A) (p : Ideal A) [p.IsPrime] :
    Nonempty (Module.Basis (Fin r) (Localization.AtPrime p) Ω[Localization.AtPrime p⁄F]) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime p) p.primeCompl
  exact ⟨IsBaseChange.basis
    (kaehlerBasisOfAlgEquiv e (KaehlerDifferential.mvPolynomialBasis F (Fin r)))
    (KaehlerDifferential.isBaseChange_of_formallyEtale F A (Localization.AtPrime p))⟩

private theorem projChart_valuative_domination (V : Subalgebra F K) [IsDiscreteValuationRing V]
    [IsFractionRing V K] : ∃ j : Fin (r + 1), projChart F r K j ≤ V := by
  let y : Fin (r + 1) → K := Fin.cons 1 (projCoord F r K)
  have hy_ne : ∀ i, y i ≠ 0 := Fin.cases (by simp [y]) (projCoord_ne_zero F r K)
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (r + 1) => dvrOrder V K (y i)) Finset.univ_nonempty
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hdiv : ∀ i, y i * (y j)⁻¹ ∈ V := fun i => by
    have hord : 0 ≤ dvrOrder V K (y i * (y j)⁻¹) := by
      rw [dvrOrder_mul V K (hy_ne i) (inv_ne_zero (hy_ne j)), dvrOrder_inv V K]
      linarith [hj_min i (Finset.mem_univ i)]
    rw [← dvrUnitPartWith_mul_zpow V K hu (mul_ne_zero (hy_ne i) (inv_ne_zero (hy_ne j))),
      ← Int.toNat_of_nonneg hord, zpow_natCast, ← map_pow, ← map_mul]
    exact ((dvrUnitPartWith V K hu (y i * (y j)⁻¹) : V) * u ^ (dvrOrder V K _).toNat).property
  have hmem : ∀ (ψ : MvPolynomial (Fin r) F →ₐ[F] K), (∀ i, ψ (MvPolynomial.X i) ∈ V) →
      ∀ P, ψ P ∈ V := fun ψ hψ P => by
    rw [show ψ = V.val.comp (MvPolynomial.aeval fun i => (⟨ψ (MvPolynomial.X i), hψ i⟩ : V)) from
      MvPolynomial.algHom_ext fun i => by simp]
    exact (MvPolynomial.aeval (fun i => (⟨ψ (MvPolynomial.X i), hψ i⟩ : V)) P).property
  refine ⟨j, ?_⟩
  cases j using Fin.cases with
  | zero =>
    rintro _ ⟨P, rfl⟩
    exact hmem (IsScalarTower.toAlgHom F _ K) (fun i => by simpa [y, projCoord] using hdiv i.succ) P
  | succ k =>
    rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
    refine hmem ((projSwapEquiv F r K k).toAlgHom.comp (IsScalarTower.toAlgHom F _ K))
      (fun i => ?_) P
    by_cases hik : i = k
    · subst hik
      simpa [y, projCoord] using hdiv 0
    · simpa [hik, y, projCoord] using hdiv i.succ

/-- Concrete `SmoothProjectiveModel` for projective space `ℙ^r_F` over any field `F` and any
fraction field `K` of `MvPolynomial (Fin r) F`, covered by its `r + 1` standard affine charts. -/
noncomputable def projectiveSpaceModel : SmoothProjectiveModel F K where
  numCharts := r + 1
  numCharts_pos := Nat.succ_pos r
  dim := r
  chart := projChart F r K
  finiteType j := Algebra.FiniteType.equiv inferInstance (projChartEquiv F r K j)
  integrallyClosed j :=
    have := UniqueFactorizationMonoid.instIsIntegrallyClosed (A := MvPolynomial (Fin r) F)
    IsIntegrallyClosed.of_equiv (projChartEquiv F r K j).toRingEquiv
  isFractionRing j := isFractionRing_of_projChart F r K j
  locallyFree_kaehler j p _ :=
    locallyFree_kaehler_of_algEquiv_mvPolynomial F r (projChartEquiv F r K j) p
  valuative_domination V _ _ := projChart_valuative_domination F r K V

/-- `projectiveSpaceModel F r K` has `r + 1` affine charts. -/
@[simp, scoped grind =]
theorem projectiveSpaceModel_numCharts : (projectiveSpaceModel F r K).numCharts = r + 1 := by
  rw [projectiveSpaceModel]

/-- `projectiveSpaceModel F r K` has dimension `r`. -/
@[simp, scoped grind =]
theorem projectiveSpaceModel_dim : (projectiveSpaceModel F r K).dim = r := by
  rw [projectiveSpaceModel]

/-- Chart `0` of `projectiveSpaceModel F r K` is `F[X_0, ..., X_{r-1}]`. -/
theorem projectiveSpaceModel_chart_zero :
    (projectiveSpaceModel F r K).chart ⟨0, (projectiveSpaceModel F r K).numCharts_pos⟩ =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin r) F) K).range := by
  rw [projectiveSpaceModel]
  rfl

/-- Chart `k + 1` of `projectiveSpaceModel F r K` is chart `0` mapped by `projSwapEquiv`. -/
theorem projectiveSpaceModel_chart_succ (k : Fin r) : (projectiveSpaceModel F r K).chart
    (Fin.cast (projectiveSpaceModel_numCharts F r K).symm k.succ) =
      ((projectiveSpaceModel F r K).chart ⟨0, (projectiveSpaceModel F r K).numCharts_pos⟩).map
        (projSwapEquiv F r K k).toAlgHom := by
  change projChart F r K k.succ = (projChart F r K 0).map (projSwapEquiv F r K k).toAlgHom
  rfl

end ProjectiveSpace

end SmoothProjectiveModels

/-! ### Section 4: Global Nonzero-Residue Theorem over characteristic zero -/

section GlobalNonzeroResidue

open IsLocalRing

section ResidueDVRHelpers

variable {F R K : Type*} [Field F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]
  [HasLogPoleBasis F R]

private theorem poincareResidue_dlogWedge_single_elem {u : R} (hu : Irreducible u) (d : ℕ)
    {x : K} (hx : x ≠ 0) (c : Fin d → Rˣ) :
    poincareResidue F R K d ⟨dlogWedge F K (Fin.cons x (fun j => algebraMap R K (c j : R))),
      dlogWedge_mem_logDiffForms F R K _⟩ = dvrOrder R K x •
        dlogWedgeUnits F (ResidueField R) (fun j => Units.map (residue R : R →* _) (c j)) := by
  rw [show (⟨dlogWedge F K (Fin.cons x (fun j => algebraMap R K (c j : R))),
      dlogWedge_mem_logDiffForms F R K _⟩ : logDiffForms F R K (d + 1)) =
      ⟨dlogWedge F K (Fin.cons (algebraMap R K (dvrUnitPartWith R K hu x : R) *
        algebraMap R K u ^ dvrOrder R K x) (fun j => algebraMap R K (c j : R))),
        dlogWedge_mem_logDiffForms F R K _⟩ from
      Subtype.ext (by rw [dvrUnitPartWith_mul_zpow R K hu hx])]
  exact poincareResidue_dlogWedge_single_pole F R K hu d (dvrUnitPartWith R K hu x) _ c _

private theorem poincareResidue_eq_zero_of_forall_dvrOrder_zero {d : ℕ} {f : Fin (d + 1) → K}
    (hf : ∀ i, f i ≠ 0) (h0 : ∀ i, dvrOrder R K (f i) = 0) :
    poincareResidue F R K d ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F R K f⟩ = 0 := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hfc : (fun i => algebraMap R K (dvrUnitPartWith R K hu (f i) : R)) = f :=
    funext fun i => by simpa [h0 i] using dvrUnitPartWith_mul_zpow R K hu (hf i)
  exact hfc ▸ poincareResidue_dlogWedge_units F R K d (fun i => dvrUnitPartWith R K hu (f i)) _

end ResidueDVRHelpers

private theorem chart_le_adjoin_of_fg {F K : Type*} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) {s : Finset A} (hs : Algebra.adjoin F (s : Set A) = ⊤)
    {T : Subalgebra F K} (hST : (Subtype.val '' (s : Set A)) ⊆ (T : Set K)) : A ≤ T :=
  fun x hx => Algebra.adjoin_le hST <| (Algebra.map_adjoin A.val (s : Set A)) ▸
    ⟨⟨x, hx⟩, hs ▸ Algebra.mem_top, rfl⟩

/-- Any finite algebraically independent family `f : ι → K` in the fraction field `K` of a
finitely generated `F`-subalgebra `A ⊆ K` extends to a finite transcendence basis `u ⊆ K`
with `K` finite-dimensional over `Frac(F[u])`. -/
theorem exists_finite_transcendenceBasis {F : Type u} {K : Type v} [Field F] [Field K]
    [Algebra F K] (A : Subalgebra F K) [Algebra.FiniteType F A] [IsFractionRing A K]
    {ι : Type*} [Finite ι] {f : ι → K} (hf : AlgebraicIndependent F f) :
    ∃ (u : Set K), u.Finite ∧ Set.range f ⊆ u ∧
      ∃ (φ : FractionRing (MvPolynomial u F) →ₐ[F] K),
        (∀ x : u, φ (algebraMap (MvPolynomial u F) _ (MvPolynomial.X x)) = x.val) ∧
        @Module.Finite (FractionRing (MvPolynomial u F)) K _ _ φ.toRingHom.toModule := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := A)
  let S₀ : Set K := Subtype.val '' (s : Set A)
  have hchart_le : A ≤ Algebra.adjoin F (Set.range f ∪ S₀) :=
    chart_le_adjoin_of_fg A hs (Set.subset_union_right.trans Algebra.subset_adjoin)
  have hS_alg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range f ∪ S₀)) K := ⟨fun x => by
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
    refine ⟨Polynomial.C ⟨b.val.val, hchart_le b.val.property⟩ * Polynomial.X -
      Polynomial.C ⟨a.val, hchart_le a.property⟩, fun h0 => by
        simpa [Subtype.ext_iff, nonZeroDivisors.ne_zero b.property] using
          congrArg (fun p => p.coeff 1) h0,
      by simpa [sub_eq_zero] using IsLocalization.mk'_spec' K a b⟩⟩
  obtain ⟨u, hfu, huS, hu_tb⟩ := exists_isTranscendenceBasis_between (Set.range f)
    (Set.range f ∪ S₀) Set.subset_union_left <|
      (algebraicIndependent_equiv (Equiv.ofBijective (Set.rangeFactorization f)
        ⟨fun _ _ h => hf.injective (congrArg Subtype.val h),
          Set.rangeFactorization_surjective⟩)).mp hf
  let L₀ := FractionRing (MvPolynomial u F)
  let φ : L₀ →ₐ[F] K := IsFractionRing.liftAlgHom (g := MvPolynomial.aeval ((↑) : u → K))
    (algebraicIndependent_iff_injective_aeval.mp hu_tb.1)
  have hφX : ∀ x : u, φ (algebraMap (MvPolynomial u F) L₀ (MvPolynomial.X x)) = x.val := fun x =>
    (IsFractionRing.liftAlgHom_apply _ _).trans <|
      (IsFractionRing.lift_algebraMap _ _).trans (MvPolynomial.aeval_X _ x)
  let _ : Algebra L₀ K := φ.toRingHom.toAlgebra
  have hu_le_E : Algebra.adjoin F (Set.range ((↑) : u → K)) ≤ φ.fieldRange.toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨x, hx⟩ => hx ▸ ⟨algebraMap _ L₀ (MvPolynomial.X x), hφX x⟩
  let _ : Algebra (Algebra.adjoin F (Set.range ((↑) : u → K))) L₀ :=
    (φ.equivFieldRange.symm.toAlgHom.comp (Subalgebra.inclusion hu_le_E)).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin F (Set.range ((↑) : u → K))) L₀ K :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (congrArg Subtype.val (φ.equivFieldRange.apply_symm_apply ⟨x.val, hu_le_E x.property⟩)).symm
  have := hu_tb.isAlgebraic
  have hK_alg : Algebra.IsAlgebraic L₀ K :=
    Algebra.IsAlgebraic.extendScalars (R := Algebra.adjoin F (Set.range ((↑) : u → K)))
      (φ.equivFieldRange.symm.injective.comp (Subalgebra.inclusion_injective hu_le_E))
  have hsub : A ≤ (IntermediateField.adjoin L₀ S₀).toSubalgebra.restrictScalars F :=
    chart_le_adjoin_of_fg A hs (IntermediateField.subset_adjoin L₀ S₀)
  have htop : IntermediateField.adjoin L₀ S₀ = ⊤ := eq_top_iff.mpr fun z _ => by
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) z
    exact (eq_div_of_mul_eq (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero b.property))
      (by simpa [mul_comm] using IsLocalization.mk'_spec' K a b) :
        IsLocalization.mk' K a b = a.val / b.val.val) ▸
      div_mem (hsub a.property) (hsub b.val.property)
  have : Finite S₀ := ((Finset.finite_toSet s).image _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := L₀) (S := S₀)
    fun y _ => (hK_alg.isAlgebraic y).isIntegral
  exact ⟨u, ((Set.finite_range f).union ((Finset.finite_toSet s).image _)).subset huS, hfu, φ, hφX,
    Module.Finite.equiv <|
      (IntermediateField.equivOfEq htop).toLinearEquiv.trans
        IntermediateField.topEquiv.toLinearEquiv⟩

private theorem dvrOrder_pos_of_mem_maximalIdeal {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {x : R}
    (hx0 : x ≠ 0) (hx : x ∈ maximalIdeal R) : 1 ≤ dvrOrder R K (algebraMap R K x) := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hu.maximalIdeal_eq ▸ hx)
  obtain ⟨m, c, hc⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (fun h0 => hx0 (ha.trans (h0.symm ▸ mul_zero u))) hu
  have hfac : algebraMap R K ((c⁻¹ : Rˣ) : R) * algebraMap R K u ^ ((m : ℤ) + 1) =
      algebraMap R K x := by
    have ha' : a = ((c⁻¹ : Rˣ) : R) * u ^ m := by
      rw [← hc, mul_comm a (c : R), ← mul_assoc, Units.inv_mul, one_mul]
    rw [ha, ha', map_mul, map_mul, map_pow, zpow_add₀ ((map_ne_zero_iff _
      (IsFractionRing.injective R K)).mpr hu.ne_zero), zpow_natCast, zpow_one]
    ring
  rw [dvrOrder_eq_of_eq_mul_zpow R K hu c⁻¹ ((m : ℤ) + 1) hfac]
  omega

private theorem res_algebraicIndependent_of_localHom_mvPolynomial {F : Type u} {u : Type v}
    [Field F] {V₀ W : Type*} [CommRing V₀] [IsLocalRing V₀] [Algebra F V₀]
    [Algebra (MvPolynomial u F) V₀] [IsScalarTower F (MvPolynomial u F) V₀]
    [CommRing W] [IsLocalRing W] [Algebra F W] {x₀ : u}
    [(Ideal.span {(MvPolynomial.X x₀ : MvPolynomial u F)}).IsPrime]
    [IsLocalization.AtPrime V₀ (Ideal.span {(MvPolynomial.X x₀ : MvPolynomial u F)})]
    (g : V₀ →ₐ[F] W) [IsLocalHom g.toRingHom] {d : ℕ} {idx : Fin d → u}
    (hidx_inj : Function.Injective idx) (hidx_ne : ∀ k, idx k ≠ x₀) :
    AlgebraicIndependent F (fun k : Fin d =>
      residue W (g (algebraMap (MvPolynomial u F) V₀ (MvPolynomial.X (idx k))))) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  let emb : MvPolynomial (Fin d) F →ₐ[F] MvPolynomial u F :=
    MvPolynomial.aeval fun k => MvPolynomial.X (idx k)
  have hP_mem : emb P ∈ Ideal.span {(MvPolynomial.X x₀ : MvPolynomial u F)} := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal V₀
      (Ideal.span {(MvPolynomial.X x₀ : MvPolynomial u F)}), Ideal.mem_under, ← residue_eq_zero_iff]
    refine (ResidueField.map g.toRingHom).injective ?_
    rw [ResidueField.map_residue, map_zero]
    let ψ : MvPolynomial u F →ₐ[F] ResidueField W :=
      (IsScalarTower.toAlgHom F W (ResidueField W)).comp
        (g.comp (IsScalarTower.toAlgHom F (MvPolynomial u F) V₀))
    exact (AlgHom.congr_fun (MvPolynomial.algHom_ext fun k => by
      simp only [AlgHom.comp_apply, ψ, emb, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom',
        ResidueField.algebraMap_eq] :
      ψ.comp emb = MvPolynomial.aeval fun k =>
        residue W (g (algebraMap _ V₀ (MvPolynomial.X (idx k))))) P).trans hP
  let proj : MvPolynomial u F →ₐ[F] MvPolynomial (Fin d) F :=
    MvPolynomial.aeval (Function.extend idx (MvPolynomial.X : Fin d → MvPolynomial (Fin d) F) 0)
  have hproj_comp : proj.comp emb = AlgHom.id F (MvPolynomial (Fin d) F) :=
    MvPolynomial.algHom_ext fun k => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, emb, proj, MvPolynomial.aeval_X]
      exact hidx_inj.extend_apply MvPolynomial.X (0 : u → MvPolynomial (Fin d) F) k
  have hcomp_P : proj (emb P) = P := AlgHom.congr_fun hproj_comp P
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hP_mem
  have hproj_x₀ : proj (MvPolynomial.X x₀) = 0 :=
    (MvPolynomial.aeval_X _ x₀).trans <|
      Function.extend_apply' MvPolynomial.X (0 : u → MvPolynomial (Fin d) F) x₀
        fun ⟨k, hk⟩ => hidx_ne k hk
  rw [← hcomp_P, hq, map_mul, hproj_x₀, zero_mul]

/-- **DVR extension (`char 0`):** a finite extension `φ : L₀ →ₐ[F] K` of `Frac(V₀)` (`V₀` a DVR
essentially of finite type over `F`) extends to a local map `V₀ →ₐ[F] W` into a DVR `W ⊆ K`. -/
theorem exists_dominating_dvr_of_finite {F : Type u} {K : Type v} [Field F] [CharZero F]
    [Field K] [Algebra F K] {V₀ L₀ : Type*} [CommRing V₀] [IsDomain V₀]
    [IsDiscreteValuationRing V₀] [Algebra F V₀] [Algebra.EssFiniteType F V₀] [Field L₀]
    [Algebra F L₀] [Algebra V₀ L₀] [IsScalarTower F V₀ L₀] [IsFractionRing V₀ L₀] (φ : L₀ →ₐ[F] K)
    (hfd : @Module.Finite L₀ K _ _ φ.toRingHom.toModule) :
    ∃ (W : Subalgebra F K) (_ : IsDiscreteValuationRing W) (_ : IsFractionRing W K)
      (_ : HasLogPoleBasis F W) (g : V₀ →ₐ[F] W),
      IsLocalHom g.toRingHom ∧ ∀ v : V₀, (g v : K) = φ (algebraMap V₀ L₀ v) := by
  let _ : Algebra L₀ K := φ.toRingHom.toAlgebra
  let _ : Algebra V₀ K := (φ.toRingHom.comp (algebraMap V₀ L₀)).toAlgebra
  have : IsScalarTower V₀ L₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F L₀ K := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : IsScalarTower F V₀ K := IsScalarTower.of_algebraMap_eq fun r =>
    (φ.commutes r).symm.trans (congrArg φ (IsScalarTower.algebraMap_apply F V₀ L₀ r))
  have : FiniteDimensional L₀ K := hfd
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  let B : Subalgebra V₀ K := integralClosure V₀ K
  have : IsDedekindDomain B := integralClosure.isDedekindDomain V₀ L₀ K
  have : Module.Finite V₀ B := IsIntegralClosure.finite V₀ L₀ K B
  have : IsFractionRing B K := IsIntegralClosure.isFractionRing_of_finite_extension V₀ L₀ K B
  have : Algebra.EssFiniteType F B := Algebra.EssFiniteType.comp F V₀ B
  have hV₀B_inj : Function.Injective (algebraMap V₀ B) := fun _ _ h =>
    IsFractionRing.injective V₀ L₀ (φ.injective (congrArg Subtype.val h))
  obtain ⟨Q, hQ_prime, hQ_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (maximalIdeal V₀) fun a ha =>
      (hV₀B_inj ((RingHom.mem_ker.mp ha).trans (map_zero _).symm)).symm ▸ Ideal.zero_mem _
  have : Q.IsPrime := hQ_prime
  have hQ_ne : Q ≠ ⊥ := fun hbot => IsDiscreteValuationRing.not_a_field' (R := V₀) <|
    hQ_over.symm.trans (hbot ▸ Ideal.comap_bot_of_injective _ hV₀B_inj)
  let W_B : Subalgebra B K :=
    Localization.subalgebra K Q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors Q)
  let W : Subalgebra F K := W_B.restrictScalars F
  have : IsLocalRing W_B := IsLocalization.AtPrime.isLocalRing W_B Q
  have : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ_ne W_B
  have : IsFractionRing W K := Localization.subalgebra.isFractionRing K Q.primeCompl _
  have : Algebra.EssFiniteType F W :=
    have := Algebra.EssFiniteType.of_isLocalization W_B Q.primeCompl
    Algebra.EssFiniteType.comp F B W_B
  have : HasLogPoleBasis F W := HasLogPoleBasis.of_finite_kaehlerDifferential
  let g : V₀ →ₐ[F] W := (IsScalarTower.toAlgHom F B W_B).comp (IsScalarTower.toAlgHom F V₀ B)
  refine ⟨W, inferInstance, inferInstance, inferInstance, g, ⟨fun a ha => ?_⟩, fun _ => rfl⟩
  by_contra hna
  have ha_W : g a ∈ maximalIdeal W := by
    change algebraMap B W_B (algebraMap V₀ B a) ∈ maximalIdeal W_B
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q W_B]
    exact Ideal.mem_map_of_mem _ <| by
      rw [← Ideal.mem_under, hQ_over]
      exact (mem_maximalIdeal a).mpr hna
  exact ((mem_maximalIdeal _).mp ha_W) ha

/-- **Dominating DVR with nonzero residue (`char 0`):** any `AlgebraicIndependent F f` in the
fraction field `K` of a finitely generated `F`-subalgebra `A ⊆ K` has a DVR `W ⊆ K` with
`poincareResidue F W K d (dlogWedge f) ≠ 0`. -/
theorem exists_dominating_dvr_poincareResidue_ne_zero {F : Type u} {K : Type v} [Field F]
    [CharZero F] [Field K] [Algebra F K] (A : Subalgebra F K) [Algebra.FiniteType F A]
    [IsFractionRing A K] {d : ℕ} {f : Fin (d + 1) → K} (hf : AlgebraicIndependent F f) :
    ∃ (W : Subalgebra F K) (_ : IsDiscreteValuationRing W) (_ : IsFractionRing W K)
      (_ : HasLogPoleBasis F W),
      poincareResidue F W K d ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F W K f⟩ ≠ 0 := by
  classical
  obtain ⟨u, hu_fin, hfu, φ, hφX, hfd⟩ := exists_finite_transcendenceBasis A hf
  have : Finite u := hu_fin.to_subtype
  let x₀ : u := ⟨f 0, hfu ⟨0, rfl⟩⟩
  let P₀ : Ideal (MvPolynomial u F) := Ideal.span {MvPolynomial.X x₀}
  have : P₀.IsPrime := (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero x₀)).mpr
    MvPolynomial.prime_X
  let V₀ := Localization.subalgebra (FractionRing (MvPolynomial u F)) P₀.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors P₀)
  have : IsIntegrallyClosed (MvPolynomial u F) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : IsDiscreteValuationRing V₀ :=
    isDiscreteValuationRing_of_isLocalization_atPrime_of_height_eq_one P₀
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero x₀))
        MvPolynomial.prime_X.not_isUnit)
  have : Algebra.EssFiniteType F V₀ :=
    have := Algebra.EssFiniteType.of_isLocalization V₀ P₀.primeCompl
    Algebra.EssFiniteType.comp F (MvPolynomial u F) V₀
  obtain ⟨W, _, _, _, g, hloc, hg_val⟩ := exists_dominating_dvr_of_finite (V₀ := V₀) φ hfd
  have hord0 : 1 ≤ dvrOrder W K (f 0) :=
    ((hg_val _).trans (hφX x₀) :
      algebraMap W K (g (algebraMap (MvPolynomial u F) V₀ (MvPolynomial.X x₀))) = f 0) ▸
      dvrOrder_pos_of_mem_maximalIdeal
        (fun h0 => hf.ne_zero 0 (((hg_val _).trans (hφX x₀)).symm.trans (congrArg Subtype.val h0)))
        ((mem_maximalIdeal _).mpr fun hu => ((mem_maximalIdeal _).mp <|
          IsLocalization.AtPrime.map_eq_maximalIdeal P₀ V₀ ▸
            Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton_self _)))
          (hloc.map_nonunit _ hu))
  let idx : Fin d → u := fun k => ⟨f k.succ, hfu ⟨k.succ, rfl⟩⟩
  have hidx_inj : Function.Injective idx := fun _ _ h =>
    Fin.succ_injective _ (hf.injective (congrArg Subtype.val h))
  have hidx_ne : ∀ k, idx k ≠ x₀ := fun k h =>
    Fin.succ_ne_zero k (hf.injective (congrArg Subtype.val h))
  have hsucc_not_P₀ : ∀ k : Fin d, MvPolynomial.X (idx k) ∈ P₀.primeCompl := fun k hk => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hk
    simpa [hidx_ne k] using
      congrArg (MvPolynomial.eval fun y : u => if y = x₀ then (0 : F) else 1) hq
  let cW : Fin d → Wˣ := fun k => Units.map g.toRingHom.toMonoidHom
    (IsLocalization.map_units V₀ ⟨MvPolynomial.X (idx k), hsucc_not_P₀ k⟩).unit
  obtain ⟨uW, huW⟩ := IsDiscreteValuationRing.exists_irreducible W
  have : CharZero (ResidueField W) :=
    charZero_of_injective_algebraMap (algebraMap F (ResidueField W)).injective
  refine ⟨W, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← (funext <| Fin.cases rfl fun k => (hg_val _).trans (hφX (idx k)) :
      Fin.cons (f 0) (fun k : Fin d => algebraMap W K (cW k : W)) = f),
    poincareResidue_dlogWedge_single_elem huW d (hf.ne_zero 0) cW,
    ← Int.cast_smul_eq_zsmul (ResidueField W)]
  refine smul_ne_zero (Int.cast_ne_zero.mpr (by omega)) ?_
  rw [← dlogWedge_units]
  exact (algebraicIndependent_iff_dlogWedge_ne_zero _).mp
    (res_algebraicIndependent_of_localHom_mvPolynomial g hidx_inj hidx_ne)

/-- **Global Nonzero-Residue Theorem (`char 0`):** on a `SmoothProjectiveModel F K`, any
`dlogWedge F K f ≠ 0` has a chart height-`1` prime `q` with nonzero order and nonzero residue. -/
theorem exists_chart_height_one_poincareResidue_ne_zero {F : Type u} {K : Type v} [Field F]
    [CharZero F] [Field K] [Algebra F K] (M : SmoothProjectiveModel F K) {d : ℕ}
    {f : Fin (d + 1) → K} (hω : dlogWedge F K f ≠ 0) :
    ∃ (j : Fin M.numCharts) (q : Ideal (M.chart j)) (_ : q.IsPrime) (hq : q.height = 1),
      haveI : IsDiscreteValuationRing (M.chartDVR j q) := M.chartDVR_isDiscreteValuationRing j q hq
      haveI : HasLogPoleBasis F (M.chartDVR j q) := HasLogPoleBasis.of_finite_kaehlerDifferential
      (∃ i : Fin (d + 1), dvrOrder (M.chartDVR j q) K (f i) ≠ 0) ∧
        poincareResidue F (M.chartDVR j q) K d
          ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F (M.chartDVR j q) K f⟩ ≠ 0 := by
  have hf_ind : AlgebraicIndependent F f := (algebraicIndependent_iff_dlogWedge_ne_zero f).mpr hω
  obtain ⟨W, _, _, _, hW_ne⟩ :=
    exists_dominating_dvr_poincareResidue_ne_zero (M.chart ⟨0, M.numCharts_pos⟩) hf_ind
  by_contra hall
  push Not at hall
  obtain ⟨j, hjW⟩ := M.valuative_domination W
  refine hW_ne <| (poincareResidue_eq_zero_iff_mem_regDiffForms F W K d _).mpr <|
    regDiffForms_mono hjW (d + 1) <|
      mem_regDiffForms_of_forall_height_one_of_locallyFree (B := M.chart j) (d + 1)
        (fun m _ => M.chart_free_kaehler j m) fun q _ hq => ?_
  have := M.chartDVR_isDiscreteValuationRing j q hq
  have : HasLogPoleBasis F (M.chartDVR j q) := HasLogPoleBasis.of_finite_kaehlerDifferential
  have hres0 : poincareResidue F (M.chartDVR j q) K d
      ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F (M.chartDVR j q) K f⟩ = 0 :=
    if hne : ∃ i : Fin (d + 1), dvrOrder (M.chartDVR j q) K (f i) ≠ 0 then
      hall j q inferInstance hq hne
    else poincareResidue_eq_zero_of_forall_dvrOrder_zero hf_ind.ne_zero (not_exists.mp hne |>
      fun h i => not_ne_iff.mp (h i))
  exact regDiffForms_mono (A₁ := M.chartDVR j q)
    (A₂ := (Localization.subalgebra K q.primeCompl _).restrictScalars F)
    (fun x hx => (M.mem_chartDVR_iff j q x).mp hx) (d + 1)
    ((poincareResidue_eq_zero_iff_mem_regDiffForms F (M.chartDVR j q) K d _).mp hres0)

end GlobalNonzeroResidue

/-! ### Section 5: Euclidean `GL_{d+1}(ℤ)` valuation-reduction step -/

section EuclideanGLReduction

open IsLocalRing
open scoped Matrix

private theorem int_natAbs_step_lt {a b : ℤ} (ha : a ≠ 0) (hle : a.natAbs ≤ b.natAbs) :
    (b + (if 0 < a * b then -1 else 1) * a).natAbs < b.natAbs := by
  by_cases h : 0 < a * b
  · rw [ite_eq_left h]
    rcases mul_pos_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rw [ite_eq_right h]
    rcases mul_nonpos_iff.mp (not_lt.mp h) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem exists_gl_vecMul_single_pos {n : ℕ} :
    ∀ (N : ℕ) (v : Fin n → ℤ), (∑ i, (v i).natAbs) = N → v ≠ 0 →
      ∃ (M : Matrix.GeneralLinearGroup (Fin n) ℤ) (i₀ : Fin n),
        0 < (v ᵥ* (M : Matrix (Fin n) (Fin n) ℤ)) i₀ ∧
          ∀ j : Fin n, j ≠ i₀ → (v ᵥ* (M : Matrix (Fin n) (Fin n) ℤ)) j = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro v hN hv
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := Function.ne_iff.mp hv
    by_cases hother : ∃ b : Fin n, b ≠ a ∧ v b ≠ 0
    · obtain ⟨b, hba, hb⟩ := hother
      obtain ⟨p, q, hpq, hp0, hle⟩ :
          ∃ p q : Fin n, p ≠ q ∧ v p ≠ 0 ∧ (v p).natAbs ≤ (v q).natAbs :=
        (le_total (v a).natAbs (v b).natAbs).elim (fun h => ⟨a, b, hba.symm, ha, h⟩)
          fun h => ⟨b, a, hba, hb, h⟩
      let T : Matrix.GeneralLinearGroup (Fin n) ℤ :=
        Matrix.GeneralLinearGroup.transvection p q hpq (if 0 < v p * v q then -1 else 1)
      let w : Fin n → ℤ := v ᵥ* (T : Matrix (Fin n) (Fin n) ℤ)
      have hw_ne : ∀ k, k ≠ q → w k = v k := fun k hk => by
        simp [w, T, Matrix.GeneralLinearGroup.transvection, Matrix.transvection, Matrix.vecMul,
          dotProduct, Matrix.single, hk.symm, Matrix.one_apply]
      have hw_lt : (w q).natAbs < (v q).natAbs := by
        rw [show w q = v q + (if 0 < v p * v q then -1 else 1) * v p by
          simp [w, T, Matrix.GeneralLinearGroup.transvection, Matrix.transvection, Matrix.vecMul,
            dotProduct, Matrix.single, mul_add, Finset.sum_add_distrib, Matrix.one_apply, mul_comm]]
        exact int_natAbs_step_lt hp0 hle
      obtain ⟨M', i₀, hi₀, hrest⟩ := ih (∑ i, (w i).natAbs)
        (hN ▸ Finset.sum_lt_sum (fun i _ => by
          by_cases hi : i = q
          · exact hi ▸ hw_lt.le
          · rw [hw_ne i hi]) ⟨q, Finset.mem_univ q, hw_lt⟩)
        w rfl fun h0 => hp0 ((hw_ne p hpq).symm.trans (congrFun h0 p))
      exact ⟨T * M', i₀, by simpa [w, Matrix.vecMul_vecMul] using hi₀,
        fun j hj => by simpa [w, Matrix.vecMul_vecMul] using hrest j hj⟩
    · push Not at hother
      by_cases hpos : 0 < v a
      · exact ⟨1, a, by simpa using hpos, fun j hj => by simpa using hother j hj⟩
      · refine ⟨Matrix.GeneralLinearGroup.rowScale a (-1 : ℤˣ), a, by
          have hSa : (v ᵥ* (Matrix.GeneralLinearGroup.rowScale a (-1 : ℤˣ) : Matrix _ _ ℤ)) a =
              -v a := by
            simp [Matrix.GeneralLinearGroup.rowScale, Matrix.rowScale, Matrix.vecMul_diagonal]
          omega,
          fun j hj => by simp [Matrix.GeneralLinearGroup.rowScale, Matrix.rowScale,
            Matrix.vecMul_diagonal, hj, hother j hj]⟩

/-- **Euclidean `GL_{d+1}(ℤ)` vector reduction:** any nonzero `v : Fin (d + 1) → ℤ` has `M ∈ GL(ℤ)`
making `(v ᵥ* M) 0 > 0` and `(v ᵥ* M) j.succ = 0`. -/
theorem exists_gl_dvrOrder_reduce {d : ℕ} {v : Fin (d + 1) → ℤ} (hv : v ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ,
      0 < (v ᵥ* (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) 0 ∧
        ∀ j : Fin d, (v ᵥ* (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) j.succ = 0 := by
  obtain ⟨M₀, i₀, hi₀, hrest⟩ := exists_gl_vecMul_single_pos (∑ i, (v i).natAbs) v rfl hv
  let P : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ := Matrix.GeneralLinearGroup.swap ℤ 0 i₀
  have hmul : v ᵥ* ((M₀ * P : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) : Matrix _ _ ℤ) =
      (v ᵥ* (M₀ : Matrix _ _ ℤ)) ∘ Equiv.swap 0 i₀ := by
    change v ᵥ* ((M₀ : Matrix _ _ ℤ) * Matrix.swap ℤ 0 i₀) = _
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_swap]
  exact ⟨M₀ * P, hmul ▸ by simpa using hi₀, fun j => hmul ▸ hrest _ fun heq =>
    Fin.succ_ne_zero j ((Equiv.swap 0 i₀).injective (heq.trans (Equiv.swap_apply_left 0 i₀).symm))⟩

section ValuationReductionStep

variable {F R K : Type*} [Field F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]

private theorem comp_valMatrix_det_of_single_pole {u : R} (hu : Irreducible u) {d : ℕ}
    (ν' : LexValuation F (ResidueField R) d) {h : Fin (d + 1) → K}
    (hsucc : ∀ j : Fin d, dvrOrder R K (h j.succ) = 0) :
    ((LexValuation.comp F R K hu ν').valMatrix h).det = dvrOrder R K (h 0) *
      (ν'.valMatrix (fun j : Fin d => residue R (dvrUnitPartWith R K hu (h j.succ) : R))).det := by
  let ν := LexValuation.comp F R K hu ν'
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by
      simp [LexValuation.valMatrix_apply, LexValuation.comp_val_zero_coord, hsucc j], add_zero,
    show (ν.valMatrix h).submatrix Fin.succ (0 : Fin (d + 1)).succAbove =
        ν'.valMatrix (fun j : Fin d => residue R (dvrUnitPartWith R K hu (h j.succ) : R)) from by
      ext r j
      simp only [Matrix.submatrix_apply, LexValuation.valMatrix_apply, Fin.succAbove_zero]
      exact LexValuation.comp_val_succ_coord F R K hu ν' (h j.succ) r]
  simp [LexValuation.valMatrix_apply, LexValuation.comp_val_zero_coord]

variable [HasLogPoleBasis F R]

private theorem poincareResidue_dlogWedge_gl_ne_zero {d : ℕ} {f : Fin (d + 1) → K}
    (M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ)
    (hres : poincareResidue F R K d ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F R K f⟩ ≠ 0) :
    poincareResidue F R K d ⟨dlogWedge F K (fun j => ∏ i, (f i) ^ M.val i j),
      dlogWedge_mem_logDiffForms F R K _⟩ ≠ 0 := by
  have hsmul : (⟨dlogWedge F K (fun j => ∏ i, (f i) ^ M.val i j),
      dlogWedge_mem_logDiffForms F R K _⟩ : logDiffForms F R K (d + 1)) =
      M.val.det • ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F R K f⟩ := Subtype.ext <| by
    change dlogWedge F K _ = M.val.det • dlogWedge F K f
    rw [dlogWedge_matrix_zpow F K f M.val]
    exact Int.cast_smul_eq_zsmul K M.val.det (dlogWedge F K f)
  rw [hsmul, map_zsmul (poincareResidue F R K d)]
  rcases Int.isUnit_iff.mp (Units.isUnit (Matrix.GeneralLinearGroup.det M)) with h1 | hm1
  · exact (show M.val.det = 1 from h1) ▸ by simpa using hres
  · exact (show M.val.det = -1 from hm1) ▸ by simpa using hres

/-- **Euclidean `GL_{d+1}(ℤ)` reduction (`char 0`):** nonzero residue yields `M ∈ GL_{d+1}(ℤ)`
with `dvrOrder (h 0) ≥ 1`, `dvrOrder (h j.succ) = 0`, independent `h_bar`, and det lift. -/
theorem euclidean_valuation_reduction_step [CharZero F] {u : R} (hu : Irreducible u) {d : ℕ}
    {f : Fin (d + 1) → K}
    (hres : poincareResidue F R K d ⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F R K f⟩ ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ,
      let h : Fin (d + 1) → K := fun j => ∏ i : Fin (d + 1), (f i) ^ (M : Matrix _ _ ℤ) i j
      let h_bar : Fin d → ResidueField R := fun j =>
        residue R (dvrUnitPartWith R K hu (h j.succ) : R)
      1 ≤ dvrOrder R K (h 0) ∧ (∀ j : Fin d, dvrOrder R K (h j.succ) = 0) ∧
        AlgebraicIndependent F h_bar ∧
        ∀ ν' : LexValuation F (ResidueField R) d, (ν'.valMatrix h_bar).det ≠ 0 →
          ((LexValuation.comp F R K hu ν').valMatrix f).det ≠ 0 := by
  have hf_ne : ∀ i, f i ≠ 0 := fun i hi => hres <|
    (show (⟨dlogWedge F K f, dlogWedge_mem_logDiffForms F R K f⟩ : logDiffForms F R K (d + 1)) = 0
      from Subtype.ext (dlogWedge_eq_zero_of_exists_zero F K hi)) ▸ map_zero _
  obtain ⟨M, hM0, hMsucc⟩ := exists_gl_dvrOrder_reduce fun hv0 =>
    hres (poincareResidue_eq_zero_of_forall_dvrOrder_zero hf_ne (congrFun hv0))
  let h : Fin (d + 1) → K := fun j => ∏ i : Fin (d + 1), (f i) ^ M.val i j
  have hh_ne : ∀ j, h j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hf_ne i)
  have hord : ∀ j, dvrOrder R K (h j) = ((fun i => dvrOrder R K (f i)) ᵥ* M.val) j := fun j => by
    rw [dvrOrder_prod_zpow Finset.univ (fun i _ => hf_ne i)]
    simp [Matrix.vecMul, dotProduct, mul_comm]
  have hord_succ : ∀ j : Fin d, dvrOrder R K (h j.succ) = 0 := fun j =>
    (hord j.succ).trans (hMsucc j)
  refine ⟨M, Int.add_one_le_iff.mpr (hord 0 ▸ hM0), hord_succ, ?_, fun ν' hdet' hdet_f => ?_⟩
  · let c : Fin d → Rˣ := fun j => dvrUnitPartWith R K hu (h j.succ)
    have hcons : Fin.cons (h 0) (fun j : Fin d => algebraMap R K (c j : R)) = h := funext <|
      Fin.cases rfl fun j => by
        simpa [c, hord_succ j] using dvrUnitPartWith_mul_zpow R K hu (hh_ne j.succ)
    have hres_h : poincareResidue F R K d ⟨dlogWedge F K h, dlogWedge_mem_logDiffForms F R K h⟩ ≠
        0 := poincareResidue_dlogWedge_gl_ne_zero M hres
    rw [← hcons, poincareResidue_dlogWedge_single_elem hu d (hh_ne 0) c] at hres_h
    refine (algebraicIndependent_iff_dlogWedge_ne_zero _).mpr fun h0 => hres_h ?_
    rw [show dlogWedgeUnits F (ResidueField R)
      (fun j => Units.map (residue R : R →* ResidueField R) (c j)) = 0 from
        (dlogWedge_units F (ResidueField R) _).symm.trans h0, smul_zero]
  · refine (comp_valMatrix_det_of_single_pole hu ν' hord_succ ▸
      mul_ne_zero (ne_of_gt (hord 0 ▸ hM0)) hdet' :
        ((LexValuation.comp F R K hu ν').valMatrix h).det ≠ 0) ?_
    rw [(LexValuation.comp F R K hu ν').valMatrix_matrix_zpow hf_ne M.val,
      Matrix.det_mul, hdet_f, zero_mul]

end ValuationReductionStep

end EuclideanGLReduction

/-! ### Section 6: Iterated Converse Composite-Valuation Theorem -/

section ConverseCompositeValuation

open IsLocalRing

/-- **Unconditional `d = 1` converse valuation theorem (`char 0`):** any `AlgebraicIndependent F f`
on `SmoothProjectiveModel F K` admits a `DVRStep` with nonzero valuation and nonzero residue. -/
theorem exists_dvrStep_of_algebraicIndependent_one {F : Type u} {K : Type v} [Field F] [CharZero F]
    [Field K] [Algebra F K] (M : SmoothProjectiveModel F K) {f : Fin 1 → K}
    (hf : AlgebraicIndependent F f) :
    ∃ step : DVRStep.{u, v} F K, dvrOrder step.Ring K (f 0) ≠ 0 ∧
      (DVRChain.cons step (DVRChain.nil _)).iteratedPoincareResidue
        ⟨dlogWedge F K f,
          (DVRChain.cons step (DVRChain.nil _)).dlogWedge_mem_iteratedLogDiffForms f⟩ ≠ 0 := by
  obtain ⟨j, q, hqp, hq, ⟨i, hi⟩, _⟩ := exists_chart_height_one_poincareResidue_ne_zero M
    ((algebraicIndependent_iff_dlogWedge_ne_zero f).mp hf)
  have : q.IsPrime := hqp
  have := M.chartDVR_isDiscreteValuationRing j q hq
  have : HasLogPoleBasis F (M.chartDVR j q) := HasLogPoleBasis.of_finite_kaehlerDifferential
  have : CharZero (ResidueField (M.chartDVR j q)) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible (M.chartDVR j q)
  refine ⟨⟨M.chartDVR j q, u, hu⟩, Fin.eq_zero i ▸ hi, ?_⟩
  rw [DVRChain.iteratedPoincareResidue_dlogWedge_eq_det, Matrix.det_fin_one,
    LexValuation.valMatrix_apply, DVRChain.lexValuation_cons, LexValuation.comp_val_zero_coord]
  exact Int.cast_ne_zero.mpr (Fin.eq_zero i ▸ hi)

/-- Inductive smooth projective models at codimension-`1` residue fields down to depth `d`. -/
def HasSmoothModelHierarchy (F : Type u) [Field F] :
    ℕ → ∀ (K : Type v) [Field K] [Algebra F K], Prop
  | 0, _, _, _ => True
  | d + 1, K, _, _ => ∃ M : SmoothProjectiveModel F K,
      ∀ (j : Fin M.numCharts) (q : Ideal (M.chart j)) [q.IsPrime] (hq : q.height = 1),
        haveI := M.chartDVR_isDiscreteValuationRing j q hq
        HasSmoothModelHierarchy F d (ResidueField (M.chartDVR j q))

/-- Depth-`0` `HasSmoothModelHierarchy` always holds. -/
@[simp, scoped grind =]
theorem hasSmoothModelHierarchy_zero (F : Type u) [Field F] (K : Type v) [Field K] [Algebra F K] :
    HasSmoothModelHierarchy F 0 K = True := by rw [HasSmoothModelHierarchy]

/-- Unfolding characterization of `HasSmoothModelHierarchy F (d + 1) K`. -/
theorem hasSmoothModelHierarchy_succ (F : Type u) [Field F] (d : ℕ) (K : Type v) [Field K]
    [Algebra F K] : HasSmoothModelHierarchy F (d + 1) K ↔ ∃ M : SmoothProjectiveModel F K,
      ∀ (j : Fin M.numCharts) (q : Ideal (M.chart j)) [q.IsPrime] (hq : q.height = 1),
        haveI := M.chartDVR_isDiscreteValuationRing j q hq
        HasSmoothModelHierarchy F d (ResidueField (M.chartDVR j q)) := by
  rw [HasSmoothModelHierarchy]

/-- **Iterated converse composite-valuation theorem (`char 0`):** `HasSmoothModelHierarchy` and
`AlgebraicIndependent F f` yield a `DVRChain` with nonzero val determinant and residue. -/
theorem exists_dvrChain_of_algebraicIndependent_of_smoothModels {F : Type u} [Field F]
    [CharZero F] :
    ∀ {d : ℕ} {K : Type v} [Field K] [Algebra F K], HasSmoothModelHierarchy F d K →
      ∀ {f : Fin d → K}, AlgebraicIndependent F f →
        ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (C : DVRChain.{u, v} F K L d),
          (C.lexValuation.valMatrix f).det ≠ 0 ∧
            LinearIndependent ℤ (fun j => ofLex (C.lexValuation.val (f j))) ∧
            C.iteratedPoincareResidue
              ⟨dlogWedge F K f, C.dlogWedge_mem_iteratedLogDiffForms f⟩ ≠ 0
  | 0, K, _, _, _, f, _ =>
    ⟨K, inferInstance, inferInstance, DVRChain.nil K, by simp [Matrix.det_fin_zero],
      linearIndependent_empty_type,
      by simp [DVRChain.iteratedPoincareResidue_dlogWedge_eq_det, Matrix.det_fin_zero]⟩
  | d + 1, K, _, _, hhier, f, hf => by
    obtain ⟨M, hsub⟩ := (hasSmoothModelHierarchy_succ F d K).mp hhier
    obtain ⟨j, q, hqp, hq, _, hres_ne⟩ := exists_chart_height_one_poincareResidue_ne_zero M
      ((algebraicIndependent_iff_dlogWedge_ne_zero f).mp hf)
    have : q.IsPrime := hqp
    have := M.chartDVR_isDiscreteValuationRing j q hq
    have : HasLogPoleBasis F (M.chartDVR j q) := HasLogPoleBasis.of_finite_kaehlerDifferential
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible (M.chartDVR j q)
    obtain ⟨_, _, _, hbar_ind, hdet_lift⟩ := euclidean_valuation_reduction_step hu hres_ne
    obtain ⟨L, hLF, hLA, tail, hdet_tail, _, _⟩ :=
      exists_dvrChain_of_algebraicIndependent_of_smoothModels (hsub j q hq) hbar_ind
    let _ : Field L := hLF
    let _ : Algebra F L := hLA
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    let C : DVRChain.{u, v} F K L (d + 1) := DVRChain.cons ⟨M.chartDVR j q, u, hu⟩ tail
    have hdet_C : (C.lexValuation.valMatrix f).det ≠ 0 := by
      rw [DVRChain.lexValuation_cons]
      exact hdet_lift tail.lexValuation hdet_tail
    refine ⟨L, hLF, hLA, C, hdet_C, ?_, ?_⟩
    · have hrat := Matrix.linearIndependent_cols_of_det_ne_zero <| show
        ((Int.castRingHom ℚ).mapMatrix (C.lexValuation.valMatrix f)).det ≠ 0 by
        rw [← RingHom.map_det]
        exact Int.cast_ne_zero.mpr hdet_C
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      exact Int.cast_eq_zero.mp <| Fintype.linearIndependent_iff.mp hrat (fun j => (c j : ℚ))
        (funext fun r => by
          simpa [LexValuation.valMatrix_apply] using congrArg (Int.cast : ℤ → ℚ) (congrFun hc r)) i
    · rw [DVRChain.iteratedPoincareResidue_dlogWedge_eq_det]
      exact Int.cast_ne_zero.mpr hdet_C

end ConverseCompositeValuation

/-! ### Section 7: Concrete `ℙ^2_ℚ` witness (`f₁ = x`, `f₂ = 1 + x*y + x^3`) -/

section ConcreteWitness

open IsLocalRing

variable (F : Type) [Field F]

private abbrev P2Poly := MvPolynomial (Fin 2) F
private abbrev P2Frac := FractionRing (P2Poly F)

private noncomputable def p2F : Fin 2 → P2Frac F :=
  ![algebraMap (P2Poly F) (P2Frac F) (MvPolynomial.X 0), algebraMap (P2Poly F) (P2Frac F)
    (1 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3)]

private theorem p2F_algebraicIndependent : AlgebraicIndependent F (p2F F) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let x : P2Frac F := algebraMap (P2Poly F) (P2Frac F) (MvPolynomial.X 0)
  let y : P2Frac F := algebraMap (P2Poly F) (P2Frac F) (MvPolynomial.X 1)
  have hx0 : x ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective (P2Poly F) (P2Frac F))).mpr (MvPolynomial.X_ne_zero 0)
  let φ : P2Poly F →ₐ[F] P2Poly F := MvPolynomial.aeval
    ![MvPolynomial.X 0, 1 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3]
  have hφP : φ P = 0 := IsFractionRing.injective (P2Poly F) (P2Frac F) <|
    (AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [φ, p2F] :
      (IsScalarTower.toAlgHom F (P2Poly F) (P2Frac F)).comp φ = MvPolynomial.aeval (p2F F)) P).trans
      (hP.trans (map_zero _).symm)
  have hinv : (MvPolynomial.aeval ![x, (y - 1 - x ^ 3) * x⁻¹] : P2Poly F →ₐ[F] P2Frac F).comp φ =
      IsScalarTower.toAlgHom F (P2Poly F) (P2Frac F) :=
    MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · simp [φ, x]
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', φ, Fin.mk_one,
          MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_one,
          map_mul, map_pow]
        change 1 + x * ((y - 1 - x ^ 3) * x⁻¹) + x ^ 3 = y
        field_simp [hx0]
        ring
  exact IsFractionRing.injective (P2Poly F) (P2Frac F) <|
    ((AlgHom.congr_fun hinv P).symm.trans (by rw [AlgHom.comp_apply, hφP, map_zero])).trans
      (map_zero _).symm

private theorem p2_res_D1 (R₁ : Type*) [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [Algebra F R₁] [Algebra (P2Poly F) R₁] [Algebra R₁ (P2Frac F)] [IsScalarTower F R₁ (P2Frac F)]
    [IsScalarTower (P2Poly F) R₁ (P2Frac F)] [IsFractionRing R₁ (P2Frac F)] [HasLogPoleBasis F R₁]
    [(Ideal.span {(MvPolynomial.X 0 : P2Poly F)}).IsPrime]
    [IsLocalization.AtPrime R₁ (Ideal.span {(MvPolynomial.X 0 : P2Poly F)})] :
    dvrOrder R₁ (P2Frac F) (p2F F 0) = 1 ∧ poincareResidue F R₁ (P2Frac F) 1
      ⟨dlogWedge F (P2Frac F) (p2F F), dlogWedge_mem_logDiffForms F R₁ (P2Frac F) (p2F F)⟩ = 0 := by
  let pA : P2Poly F := 1 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3
  let P₁ : Ideal (P2Poly F) := Ideal.span {MvPolynomial.X 0}
  have hu₁ : Irreducible (algebraMap (P2Poly F) R₁ (MvPolynomial.X 0)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr <| by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P₁ R₁, Ideal.map_span, Set.image_singleton]
  have hp_not : pA ∈ P₁.primeCompl := fun hmem => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    simpa [pA] using congrArg (MvPolynomial.eval ![0, 0]) hq
  let c₁ : R₁ˣ := (IsLocalization.map_units R₁ ⟨pA, hp_not⟩).unit
  have hc₁_res : residue R₁ (c₁ : R₁) = 1 := by
    rw [← sub_eq_zero, ← map_one (residue R₁), ← map_sub, residue_eq_zero_iff,
      (IsLocalization.map_units R₁ ⟨pA, hp_not⟩).unit_spec, ← map_one (algebraMap (P2Poly F) R₁),
      ← map_sub, ← IsLocalization.AtPrime.map_eq_maximalIdeal P₁ R₁]
    exact Ideal.mem_map_of_mem _ <| Ideal.mem_span_singleton.mpr
      ⟨MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2,
        show 1 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3 - 1 =
          MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2) by ring⟩
  have hf_cons : Fin.cons (p2F F 0) (fun _ : Fin 1 => algebraMap R₁ (P2Frac F) (c₁ : R₁)) =
      p2F F := by
    ext i
    fin_cases i
    · rfl
    · change algebraMap R₁ (P2Frac F) (c₁ : R₁) = p2F F 1
      rw [(IsLocalization.map_units R₁ ⟨pA, hp_not⟩).unit_spec,
        ← IsScalarTower.algebraMap_apply (P2Poly F) R₁ (P2Frac F)]
      rfl
  have hp0_ne : p2F F 0 ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective (P2Poly F) (P2Frac F))).mpr (MvPolynomial.X_ne_zero 0)
  refine ⟨?_, ?_⟩
  · change dvrOrder R₁ (P2Frac F) (algebraMap (P2Poly F) (P2Frac F) (MvPolynomial.X 0)) = 1
    rw [IsScalarTower.algebraMap_apply (P2Poly F) R₁ (P2Frac F)]
    exact dvrOrder_uniformizer R₁ (P2Frac F) hu₁
  rw [← hf_cons, poincareResidue_dlogWedge_single_elem hu₁ 1 hp0_ne (fun _ => c₁),
    show (fun _ : Fin 1 => Units.map (residue R₁ : R₁ →* ResidueField R₁) c₁) = fun _ => 1 from
      funext fun _ => Units.ext hc₁_res, dlogWedgeUnits_eq_ιMulti,
    (exteriorPower.ιMulti (ResidueField R₁) 1).map_coord_zero (0 : Fin 1) (dlog_one _ _),
    smul_zero]

private theorem p2_d1_dvr : ∃ (hP : (Ideal.span {(MvPolynomial.X 0 : P2Poly F)}).IsPrime)
    (R₁ : Subalgebra (P2Poly F) (P2Frac F)), haveI := hP
    IsDiscreteValuationRing R₁ ∧ Algebra.EssFiniteType F R₁ ∧ IsFractionRing R₁ (P2Frac F) ∧
      IsLocalization.AtPrime R₁ (Ideal.span {(MvPolynomial.X 0 : P2Poly F)}) := by
  let P₁ : Ideal (P2Poly F) := Ideal.span {MvPolynomial.X 0}
  have hP : P₁.IsPrime := (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr
    MvPolynomial.prime_X
  let R₁ := Localization.subalgebra (P2Frac F) P₁.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors P₁)
  have : IsIntegrallyClosed (P2Poly F) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : Algebra.EssFiniteType F R₁ :=
    have := Algebra.EssFiniteType.of_isLocalization R₁ P₁.primeCompl
    Algebra.EssFiniteType.comp F (P2Poly F) R₁
  exact ⟨hP, R₁, isDiscreteValuationRing_of_isLocalization_atPrime_of_height_eq_one P₁
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)) MvPolynomial.prime_X.not_isUnit),
    inferInstance, inferInstance, inferInstance⟩

private theorem p2_global_nonzero [CharZero F] : let M := projectiveSpaceModel F 2 (P2Frac F)
    ∃ (j : Fin M.numCharts) (q : Ideal (M.chart j)) (_ : q.IsPrime) (hq : q.height = 1),
      haveI := M.chartDVR_isDiscreteValuationRing j q hq
      haveI : HasLogPoleBasis F (M.chartDVR j q) := HasLogPoleBasis.of_finite_kaehlerDifferential
      (∃ i : Fin 2, dvrOrder (M.chartDVR j q) (P2Frac F) (p2F F i) ≠ 0) ∧
        poincareResidue F (M.chartDVR j q) (P2Frac F) 1 ⟨dlogWedge F (P2Frac F) (p2F F),
          dlogWedge_mem_logDiffForms F (M.chartDVR j q) (P2Frac F) (p2F F)⟩ ≠ 0 :=
  exists_chart_height_one_poincareResidue_ne_zero (projectiveSpaceModel F 2 (P2Frac F))
    ((algebraicIndependent_iff_dlogWedge_ne_zero (p2F F)).mp (p2F_algebraicIndependent F))

end ConcreteWitness

/-- Concrete `ℙ^2_ℚ` witness (`f₁ = x`, `f₂ = 1 + x*y + x^3`): zero residue at `(x)` yet nonzero
residue on some chart height-`1` prime of `projectiveSpaceModel ℚ 2`. -/
private example := And.intro (p2_d1_dvr ℚ) (And.intro (@p2_res_D1 ℚ _) (p2_global_nonzero ℚ))

end Cslib.ForMathlib.KaehlerForms
