/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Lasker
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Noether Normalization Rank, Polynomial Prime Chains, Lasker–Noether Uniqueness, & Krull Sharpness

Strictly zero-`Real` and zero-`Complex` commutative-algebra extensions and sharpness counterexamples
over arbitrary fields (including finite fields such as `ZMod 2`) and Noetherian commutative rings,
built directly on Mathlib's `Mathlib.RingTheory.NoetherNormalization`, `Ideal.GoingUp`,
`IntegralClosure.GoingDown`, `Ideal.Colon`, `Ideal.IsPrimary`, `Lasker`, and `Filtration`:

1. **Exact-rank Noether Normalization (`noether_normalization_mvPolynomial`):**
   strengthening `exists_integral_inj_algHom_of_quotient`
   (`Mathlib.RingTheory.NoetherNormalization`) with simultaneous integrality and module-finiteness
   over `φ.range`, `AlgebraicIndependent` coordinate images, exact rank characterization
   `r = n ↔ I = ⊥`, and (for prime `I`) `r = 0 ↔ I.IsMaximal`.
2. **Lying-Over non-injective sharpness & exact finite polynomial prime chains:**
   concrete sharpness counterexample `lying_over_zmod6_zmod2_counterexample` showing injectivity
   cannot be dropped from Lying-Over (`ZMod 6 →+* ZMod 2`), finite `List (Ideal R)` strict prime
   chains (`IsStrictPrimeChain`), exact maximum chain length `n + 1` in `MvPolynomial (Fin n) K`
   (`mvPolynomial_strictPrimeChain_exact`), uniqueness of the Noether normalization rank `r` as the
   exact maximum strict prime-chain length in `MvPolynomial (Fin n) K ⧸ I`, and existence of a
   length-`n + 1` strict prime chain in `MvPolynomial (Fin n) K` passing through any prime ideal `P`
   (`mvPolynomial_normalization_rank_unique_and_chain_through`).
3. **Lasker–Noether primary decomposition uniqueness & embedded non-uniqueness:**
   over Mathlib's `Submodule.IsMinimalPrimaryDecomposition` and `Submodule.colon`, explicit
   elementary localization-contraction ideal `isolatedPrimaryComp I P = {r | ∃ s ∉ P, s * r ∈ I}`
   (`mem_isolatedPrimaryComp_iff`), First Uniqueness combining colon-radical, Noetherian
   exact-colon, and component-count invariance (`noether_first_uniqueness`), Second Uniqueness
   identifying every isolated primary component with `isolatedPrimaryComp I P`
   (`noether_second_uniqueness`), and all-field embedded-component non-uniqueness on
   `(X_0 ^ 2, X_0 * X_1)` (`embedded_primary_component_nonunique`).
4. **Uniform Krull intersection & `ZMod 6` sharpness counterexample:**
   uniform and pointwise characterization `x ∈ (⨅ m : ℕ, I ^ m) ↔ ∃ a ∈ I, (1 - a) * x = 0`
   (`krull_intersection_mem_iInf_pow_iff`) and the concrete non-domain counterexample
   `Ideal.span {(2 : ZMod 6)}` with `⨅ m, I ^ m = I ≠ ⊥`
   (`krull_intersection_zmod6_counterexample`).

## References

* E. Lasker, *Zur Theorie der Moduln und Ideale*, *Math. Ann.* 60 (1905), 20–116
* E. Noether, *Idealtheorie in Ringbereichen*, *Math. Ann.* 83 (1921), 24–66
* E. Noether, *Der Endlichkeitssatz der Invarianten endlicher linearer Gruppen der
  Charakteristik p*, *Nachr. Ges. Wiss. Göttingen* (1926), 28–35
* W. Krull, *Dimensionstheorie in Stellenringen*, *J. Reine Angew. Math.* 179 (1938), 204–226
* I. S. Cohen, A. Seidenberg, *Prime ideals and integral dependence*, *Bull. Amer. Math. Soc.* 52
  (1946), 252–261
* D. Rees, *Two classical theorems of ideal theory*, *Proc. Cambridge Philos. Soc.* 52 (1956),
  155–157
* M. Nagata, *Local Rings*, Interscience, 1962
* M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.NoetherLaskerKrull

universe u v

/-! ### 1. Exact-Rank Noether Normalization over `Mathlib.RingTheory.NoetherNormalization` -/

section NoetherNormPrivate

private theorem isMaximal_bot_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : (⊥ : Ideal A).IsMaximal ↔ (⊥ : Ideal B).IsMaximal :=
  ⟨fun h => by have := h; simpa only [Ideal.map_bot] using Ideal.map_isMaximal_of_equiv e (p := ⊥),
   fun h => by
    have := h; simpa only [Ideal.map_bot] using Ideal.map_isMaximal_of_equiv e.symm (p := ⊥)⟩

private theorem mvPolynomial_isMaximal_bot_iff {K : Type u} [Field K] (r : ℕ) :
    (⊥ : Ideal (MvPolynomial (Fin r) K)).IsMaximal ↔ r = 0 := by
  constructor
  · intro hmax
    by_contra hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    let ev0 := MvPolynomial.eval (fun _ : Fin (m + 1) => (0 : K))
    have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)) < RingHom.ker ev0 := by
      refine bot_lt_iff_ne_bot.mpr fun h0 => MvPolynomial.X_ne_zero (R := K) (0 : Fin (m + 1)) ?_
      exact Ideal.mem_bot.mp (h0 ▸ show ev0 (MvPolynomial.X 0) = 0 by simp [ev0])
    have hne_top : RingHom.ker ev0 ≠ ⊤ := RingHom.ker_ne_top ev0
    exact hbot_lt.ne (hmax.eq_of_le hne_top hbot_lt.le)
  · rintro rfl
    exact (isMaximal_bot_iff_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv).mpr
      Ideal.bot_isMaximal

private theorem algebra_isIntegral_range_of_hom {K A B : Type u} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {φ : A →ₐ[K] B} (hφ : φ.toRingHom.IsIntegral) :
    Algebra.IsIntegral φ.range B :=
  ⟨fun b =>
    let ⟨p, hp_monic, hp_eval⟩ := hφ b
    ⟨p.map φ.rangeRestrict.toRingHom, hp_monic.map _, by rwa [Polynomial.eval₂_map]⟩⟩

private theorem module_finite_range_of_isIntegral_quot {K : Type u} [Field K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I))
    (hInt : Algebra.IsIntegral φ.range (MvPolynomial (Fin n) K ⧸ I)) :
    Module.Finite φ.range (MvPolynomial (Fin n) K ⧸ I) := by
  have : Algebra.FiniteType K (MvPolynomial (Fin n) K ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have hft : (algebraMap φ.range (MvPolynomial (Fin n) K ⧸ I)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.of_restrictScalars_finiteType K _ _)
  have hint : (algebraMap φ.range (MvPolynomial (Fin n) K ⧸ I)).IsIntegral := hInt.isIntegral
  exact RingHom.finite_algebraMap.mp (hint.to_finite hft)

/-- Given `f ∈ J` (`f ≠ 0`) in `MvPolynomial (Fin (m + 1)) K` after applying
`NoetherNormalization.varChange f`, the natural map `MvPolynomial (Fin m) K →ₐ[K] ... ⧸ J` via
`Fin.succ` is integral (reusing `NoetherNormalization.varChange_leadingCoeff_isUnit`). -/
private theorem isIntegral_rename_succ_quot_of_varChange {K : Type u} [Field K] {m : ℕ}
    {f : MvPolynomial (Fin (m + 1)) K} (hf : f ≠ 0)
    (J : Ideal (MvPolynomial (Fin (m + 1)) K)) (hfJ : NoetherNormalization.varChange f f ∈ J) :
    ((Ideal.Quotient.mkₐ K J).comp
      (MvPolynomial.rename (R := K) Fin.succ)).toRingHom.IsIntegral := by
  let u := NoetherNormalization.varChange_leadingCoeff_isUnit f hf
  let eF := MvPolynomial.finSuccEquiv K m
  let J' : Ideal (Polynomial (MvPolynomial (Fin m) K)) := J.map eF.toRingHom
  let p : Polynomial (MvPolynomial (Fin m) K) :=
    u.unit⁻¹.val • eF (NoetherNormalization.varChange f f)
  let hom1 : MvPolynomial (Fin m) K →ₐ[MvPolynomial (Fin m) K]
      Polynomial (MvPolynomial (Fin m) K) ⧸ J' :=
    (Ideal.Quotient.mkₐ _ J').comp (Algebra.ofId _ _)
  have h1_int : hom1.toRingHom.IsIntegral :=
    (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul u).quotient_isIntegral
      (Submodule.smul_of_tower_mem _ u.unit⁻¹.val (Ideal.mem_map_of_mem eF.toRingHom hfJ))
  let e0 : (MvPolynomial (Fin (m + 1)) K ⧸ J) ≃ₐ[K]
      (Polynomial (MvPolynomial (Fin m) K) ⧸ J') := Ideal.quotientEquivAlg J J' eF rfl
  have hrh : e0.symm.toRingHom.comp hom1.toRingHom =
      ((Ideal.Quotient.mkₐ K J).comp (MvPolynomial.rename (R := K) Fin.succ)).toRingHom := by
    have hcomp : e0.symm.toAlgHom.comp (hom1.restrictScalars K) =
        (Ideal.Quotient.mkₐ K J).comp (MvPolynomial.rename (R := K) Fin.succ) := by
      refine MvPolynomial.algHom_ext fun j => e0.injective ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.apply_symm_apply, hom1, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
        MvPolynomial.rename_X, e0]
      change Ideal.Quotient.mk J' (Polynomial.C (MvPolynomial.X j)) =
        Ideal.Quotient.mk J' (eF (MvPolynomial.X (Fin.succ j)))
      rw [MvPolynomial.finSuccEquiv_X_succ]
    exact RingHom.ext fun a => AlgHom.congr_fun hcomp a
  intro y
  obtain ⟨q, hq_monic, hq_eval⟩ := h1_int (e0 y)
  refine ⟨q, hq_monic, ?_⟩
  rw [← hrh, ← e0.symm_apply_apply y]
  change Polynomial.eval₂ (e0.symm.toRingHom.comp hom1.toRingHom) (e0.symm.toRingHom (e0 y)) q = 0
  rw [← Polynomial.hom_eval₂, hq_eval, map_zero]

end NoetherNormPrivate

/-- **Exact-rank Noether Normalization (strengthening `Mathlib.RingTheory.NoetherNormalization`):**
for every field `K` (finite or infinite, including `ZMod 2`), every `n : ℕ`, and every proper
ideal `I : Ideal (MvPolynomial (Fin n) K)` (`I ≠ ⊤`), there exist `r ≤ n` and an injective
`K`-algebra map `φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)` such that the
quotient is both integral and module-finite over `φ.range`, with algebraically independent
coordinate images, `r = n ↔ I = ⊥`, and (when `I` is prime) `r = 0 ↔ I.IsMaximal`. -/
theorem noether_normalization_mvPolynomial {K : Type u} [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤) :
    ∃ (r : ℕ) (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)),
      r ≤ n ∧
        Function.Injective φ ∧
        Algebra.IsIntegral φ.range (MvPolynomial (Fin n) K ⧸ I) ∧
        Module.Finite φ.range (MvPolynomial (Fin n) K ⧸ I) ∧
        AlgebraicIndependent K (fun i : Fin r => φ (MvPolynomial.X i)) ∧
        (r = n ↔ I = ⊥) ∧
        (I.IsPrime → (r = 0 ↔ I.IsMaximal)) := by
  have hex_strict : ∃ (r : ℕ) (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)),
      r ≤ n ∧ Function.Injective φ ∧ φ.toRingHom.IsIntegral ∧ (r = n ↔ I = ⊥) := by
    by_cases hIbot : I = ⊥
    · subst hIbot
      have hbij := (Ideal.Quotient.mk_bijective_iff_eq_bot (⊥ : Ideal (MvPolynomial (Fin n) K))).mpr
        rfl
      exact ⟨n, Ideal.Quotient.mkₐ K ⊥, le_rfl, hbij.1,
        RingHom.isIntegral_of_surjective _ hbij.2, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · cases n with
      | zero =>
        exact absurd (((mvPolynomial_isMaximal_bot_iff (K := K) 0).mpr rfl).eq_of_le hI bot_le).symm
          hIbot
      | succ m =>
        obtain ⟨f, hfI, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
        let σ := NoetherNormalization.varChange f
        let J : Ideal (MvPolynomial (Fin (m + 1)) K) := I.map σ.toRingHom
        let ι : MvPolynomial (Fin m) K →ₐ[K] (MvPolynomial (Fin (m + 1)) K ⧸ J) :=
          (Ideal.Quotient.mkₐ K J).comp (MvPolynomial.rename (R := K) Fin.succ)
        let eQuot : (MvPolynomial (Fin (m + 1)) K ⧸ J) ≃ₐ[K]
            (MvPolynomial (Fin (m + 1)) K ⧸ I) :=
          Ideal.quotientEquivAlg J I σ.symm (by
            change I = (I.map σ.toRingHom).map σ.symm.toRingHom
            have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ :=
              RingEquiv.symm_toRingHom_comp_toRingHom σ.toRingEquiv
            rw [Ideal.map_map, hcomp, Ideal.map_id])
        let hom2 := eQuot.toAlgHom.comp ι
        have hhom2_int : hom2.toRingHom.IsIntegral :=
          (isIntegral_rename_succ_quot_of_varChange hf_ne J (Ideal.mem_map_of_mem _ hfI)).trans _ _
            (RingHom.isIntegral_of_surjective _ eQuot.surjective)
        have : Nontrivial (MvPolynomial (Fin (m + 1)) K ⧸ I) :=
          Ideal.Quotient.nontrivial_iff.mpr hI
        obtain ⟨r, hr_le, g, hg_inj, hg_int⟩ :=
          exists_integral_inj_algHom_of_quotient (RingHom.ker hom2.toRingHom)
            (RingHom.ker_ne_top hom2.toRingHom)
        exact ⟨r, (Ideal.kerLiftAlg hom2).comp g, by omega,
          (Ideal.kerLiftAlg_injective hom2).comp hg_inj,
          hg_int.trans _ _ hhom2_int.kerLift, ⟨fun h => by omega, fun h => absurd h hIbot⟩⟩
  obtain ⟨r, φ, hr_le, hφ_inj, hφ_int_hom, hreq⟩ := hex_strict
  have hφ_int := algebra_isIntegral_range_of_hom hφ_int_hom
  have halgInd : AlgebraicIndependent K (fun i : Fin r => φ (MvPolynomial.X i)) := by
    have haeval : MvPolynomial.aeval (fun i : Fin r => φ (MvPolynomial.X i)) = φ :=
      MvPolynomial.algHom_ext fun i => by simp
    simpa only [AlgebraicIndependent, haeval] using hφ_inj
  refine ⟨r, φ, hr_le, hφ_inj, hφ_int, module_finite_range_of_isIntegral_quot I φ hφ_int,
    halgInd, hreq, fun hprime => ?_⟩
  have : I.IsPrime := hprime
  have : IsDomain (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.isDomain I
  have hbot_under : (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ I)).under φ.range = ⊥ :=
    Ideal.ext fun x => by
      simp only [Ideal.mem_under, Ideal.mem_bot]
      exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  rw [← Ideal.bot_quotient_isMaximal_iff I, ← mvPolynomial_isMaximal_bot_iff (K := K) r,
    isMaximal_bot_iff_of_ringEquiv (AlgEquiv.ofInjective φ hφ_inj).toRingEquiv, ← hbot_under]
  exact ⟨fun h => Ideal.isMaximal_of_isIntegral_of_isMaximal_under (⊥ : Ideal _) h,
    fun h => @Ideal.isMaximal_under_of_isIntegral_of_isMaximal φ.range _ _ _ _ hφ_int _ h⟩

/-! ### 2. Lying-Over Non-Injective Sharpness & Exact Polynomial Prime Chains -/

/-- A list `ps` of ideals of a commutative ring `R` is a strict prime-ideal chain if it is
nonempty, every ideal in `ps` is prime, and `ps[i] < ps[j]` whenever `i < j` (its chain length is
`ps.length - 1`). -/
@[expose] def IsStrictPrimeChain (R : Type u) [CommRing R] (ps : List (Ideal R)) : Prop :=
  ps ≠ [] ∧
    (∀ P ∈ ps, P.IsPrime) ∧
    ∀ i j : Fin ps.length, i < j → ps[i.val] < ps[j.val]

/-- **Lying-Over non-injective sharpness counterexample:** injectivity cannot be dropped from
Cohen–Seidenberg Lying-Over: for the surjective (hence integral) ring homomorphism
`ZMod 6 →+* ZMod 2`, the prime ideal `ker (ZMod 6 →+* ZMod 3)` has no prime ideal of `ZMod 2`
lying over it. -/
theorem lying_over_zmod6_zmod2_counterexample :
    ∃ P₃ : Ideal (ZMod 6), P₃.IsPrime ∧
      ¬ ∃ Q : Ideal (ZMod 2), Q.IsPrime ∧
        Q.comap (ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2)) = P₃ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ₃ : ZMod 6 →+* ZMod 3 := ZMod.castHom (⟨2, rfl⟩ : 3 ∣ 6) (ZMod 3)
  refine ⟨RingHom.ker φ₃, RingHom.ker_isPrime φ₃, ?_⟩
  rintro ⟨Q, _, hQ⟩
  have h2_mem : (2 : ZMod 6) ∈ Q.comap (ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2)) := by
    change ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2) 2 ∈ Q
    have h20 : ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2) 2 = 0 := by decide
    rw [h20]
    exact Q.zero_mem
  rw [hQ] at h2_mem
  have h2_ne : ZMod.castHom (⟨2, rfl⟩ : 3 ∣ 6) (ZMod 3) 2 ≠ 0 := by
    rw [map_ofNat]
    intro h0
    exact Nat.succ_ne_zero 1 (congrArg ZMod.val h0)
  exact h2_ne h2_mem

section PrimeChainPrivate

private theorem isStrictPrimeChain_iff_pairwise {R : Type u} [CommRing R] {ps : List (Ideal R)} :
    IsStrictPrimeChain R ps ↔ ps ≠ [] ∧ (∀ P ∈ ps, P.IsPrime) ∧ ps.Pairwise (· < ·) := by
  simp only [IsStrictPrimeChain, List.pairwise_iff_getElem]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i j hi hj hij => h3 ⟨i, hi⟩ ⟨j, hj⟩ hij⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i j hij => h3 i.val j.val i.isLt j.isLt hij⟩⟩

private theorem isStrictPrimeChain_singleton {R : Type u} [CommRing R] {P : Ideal R}
    (hP : P.IsPrime) : IsStrictPrimeChain R [P] :=
  isStrictPrimeChain_iff_pairwise.mpr ⟨by simp, by simpa using hP, List.pairwise_singleton _ _⟩

private theorem isStrictPrimeChain_sublist {R : Type u} [CommRing R] {qs ps : List (Ideal R)}
    (hps : IsStrictPrimeChain R ps) (hsub : qs.Sublist ps) (hne : qs ≠ []) :
    IsStrictPrimeChain R qs :=
  isStrictPrimeChain_iff_pairwise.mpr
    ⟨hne, fun P hP => hps.2.1 P (hsub.subset hP),
      (isStrictPrimeChain_iff_pairwise.mp hps).2.2.sublist hsub⟩

private theorem isStrictPrimeChain_cons {R : Type u} [CommRing R] {P : Ideal R}
    {ps : List (Ideal R)} (hP : P.IsPrime) (hps : IsStrictPrimeChain R ps)
    (hlt : P < ps[0]'(List.length_pos_of_ne_nil hps.1)) :
    IsStrictPrimeChain R (P :: ps) := by
  rw [isStrictPrimeChain_iff_pairwise] at hps ⊢
  refine ⟨by simp, fun Q hQ => (List.mem_cons.mp hQ).elim (fun h => h ▸ hP) (hps.2.1 Q),
    List.pairwise_cons.mpr ⟨fun Q hQ => ?_, hps.2.2⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hQ
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hlt
  · exact hlt.trans (List.pairwise_iff_getElem.mp hps.2.2 0 k (by omega) hk hkpos)

private theorem isStrictPrimeChain_glue {R : Type u} [CommRing R] {lo hi : List (Ideal R)}
    (hlo : IsStrictPrimeChain R lo) (hhi : IsStrictPrimeChain R hi)
    (hmeet : lo[lo.length - 1]'(by have := List.length_pos_of_ne_nil hlo.1; omega) =
      hi[0]'(List.length_pos_of_ne_nil hhi.1)) :
    IsStrictPrimeChain R (lo ++ hi.tail) := by
  have hlo_p := isStrictPrimeChain_iff_pairwise.mp hlo
  have hhi_p := isStrictPrimeChain_iff_pairwise.mp hhi
  refine isStrictPrimeChain_iff_pairwise.mpr ⟨by simp [hlo.1], fun X hX => ?_,
    List.pairwise_append.mpr ⟨hlo_p.2.2, hhi_p.2.2.sublist (List.tail_sublist hi), ?_⟩⟩
  · exact (List.mem_append.mp hX).elim (hlo.2.1 X) (fun h => hhi.2.1 X (List.mem_of_mem_tail h))
  · intro a ha b hb
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hb
    have ha_le : lo[i] ≤ lo[lo.length - 1]'(by omega) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi_lt) with rfl | hilt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hlo_p.2.2 i (lo.length - 1) hi_lt (by omega) hilt).le
    have hlt_b : hi[0]'(List.length_pos_of_ne_nil hhi.1) < hi.tail[j] := by
      have hhi_pos := List.length_pos_of_ne_nil hhi.1
      rw [List.getElem_tail]
      exact List.pairwise_iff_getElem.mp hhi_p.2.2 0 (j + 1) hhi_pos
        (by simp only [List.length_tail] at hj_lt; omega) (Nat.succ_pos j)
    exact lt_of_le_of_lt (ha_le.trans_eq hmeet) hlt_b

private theorem isStrictPrimeChain_map_of_mem {R S : Type u} [CommRing R] [CommRing S]
    {f : Ideal R → Ideal S} {ps : List (Ideal R)} (hps : IsStrictPrimeChain R ps)
    (hprime : ∀ P ∈ ps, (f P).IsPrime)
    (hlt : ∀ ⦃P Q⦄, P ∈ ps → Q ∈ ps → P < Q → f P < f Q) :
    IsStrictPrimeChain S (ps.map f) := by
  rw [isStrictPrimeChain_iff_pairwise] at hps ⊢
  refine ⟨by simpa using hps.1, fun Q hQ => ?_, List.pairwise_map.mpr ?_⟩
  · rcases List.mem_map.mp hQ with ⟨P, hP, rfl⟩; exact hprime P hP
  · rw [List.pairwise_iff_getElem] at hps ⊢
    exact fun i j hi hj hij =>
      hlt (List.getElem_mem hi) (List.getElem_mem hj) (hps.2.2 i j hi hj hij)

private theorem isStrictPrimeChain_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {ps : List (Ideal R)} (hps : IsStrictPrimeChain R ps) :
    IsStrictPrimeChain S (ps.map (Ideal.map e.toRingHom)) :=
  isStrictPrimeChain_map_of_mem hps
    (fun P hP => by have := hps.2.1 P hP; exact Ideal.map_isPrime_of_equiv e)
    (fun P Q _ _ hlt => lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne <| by
      simpa only [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id] using
        congrArg (Ideal.map e.symm.toRingHom) heq)

private theorem isStrictPrimeChain_comap_integral {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] {qs : List (Ideal S)} (hqs : IsStrictPrimeChain S qs) :
    IsStrictPrimeChain R (qs.map (Ideal.comap (algebraMap R S))) :=
  isStrictPrimeChain_map_of_mem hqs
    (fun Q hQ => by have := hqs.2.1 Q hQ; exact Ideal.IsPrime.comap _)
    (fun Q₁ _ hQ₁ _ hlt => by
      have := hqs.2.1 Q₁ hQ₁
      exact Ideal.IsIntegral.under_lt_under (R := R) hlt)

private theorem lift_prime_step_going_up {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] {P₁ P₂ : Ideal R} {Q₁ : Ideal S}
    (hP₂ : P₂.IsPrime) (hQ₁ : Q₁.IsPrime) (hle : P₁ ≤ P₂)
    (hQ₁_over : Q₁.comap (algebraMap R S) = P₁) :
    ∃ Q₂ : Ideal S, Q₂.IsPrime ∧ Q₁ ≤ Q₂ ∧ Q₂.comap (algebraMap R S) = P₂ ∧
      (P₁ < P₂ → Q₁ < Q₂) := by
  have : P₂.IsPrime := hP₂
  have : Q₁.IsPrime := hQ₁
  obtain ⟨Q₂, hQ_le, hQ₂_prime, hQ₂_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P₂ Q₁
      (by rwa [Ideal.under_def, hQ₁_over])
  refine ⟨Q₂, hQ₂_prime, hQ_le, hQ₂_over, fun hlt => lt_of_le_of_ne hQ_le ?_⟩
  rintro rfl
  exact hlt.ne (hQ₁_over.symm.trans hQ₂_over)

private theorem lift_going_up_chain {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ∀ (ps : List (Ideal R)) (hps : IsStrictPrimeChain R ps) (Q : Ideal S),
      Q.IsPrime →
      Q.comap (algebraMap R S) = ps[0]'(List.length_pos_of_ne_nil hps.left) →
      ∃ (qs : List (Ideal S)) (hlen : qs.length = ps.length),
        IsStrictPrimeChain S qs ∧
          qs[0]'(by have := List.length_pos_of_ne_nil hps.left; omega) = Q
  | [], hps, _, _, _ => absurd rfl hps.left
  | [_], _, Q, hQ, _ => ⟨[Q], rfl, isStrictPrimeChain_singleton hQ, rfl⟩
  | P :: P' :: rest, hps, Q, hQ, hQ_over => by
    have hlt : P < P' := hps.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩ Nat.zero_lt_one
    obtain ⟨Q', hQ'_prime, _, hQ'_over, hQ_lt⟩ :=
      lift_prime_step_going_up (R := R) (S := S) (hps.2.1 P' (by simp)) hQ hlt.le hQ_over
    have htail_chain := isStrictPrimeChain_sublist hps (List.tail_sublist _) (by simp)
    obtain ⟨qs_tail, hlen_tail, hqs_chain, hqs_head⟩ :=
      lift_going_up_chain (P' :: rest) htail_chain Q' hQ'_prime hQ'_over
    exact ⟨Q :: qs_tail, by simp [hlen_tail],
      isStrictPrimeChain_cons hQ hqs_chain (hqs_head.symm ▸ hQ_lt hlt), rfl⟩

private theorem isStrictPrimeChain_going_up {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hInj : Function.Injective (algebraMap R S))
    (ps : List (Ideal R)) (hchain : IsStrictPrimeChain R ps) :
    ∃ (qs : List (Ideal S)), qs.length = ps.length ∧ IsStrictPrimeChain S qs := by
  have : (ps[0]'(List.length_pos_of_ne_nil hchain.1)).IsPrime :=
    hchain.2.1 _ (List.getElem_mem _)
  have hker : Ideal.under R (⊥ : Ideal S) ≤ ps[0]'(List.length_pos_of_ne_nil hchain.1) := by
    rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp hInj]
    exact bot_le
  obtain ⟨Q₀, _, hQ₀_prime, hQ₀_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral
      (ps[0]'(List.length_pos_of_ne_nil hchain.1)) ⊥ hker
  obtain ⟨qs, hlen, hqs_chain, _⟩ :=
    lift_going_up_chain ps hchain Q₀ hQ₀_prime (by rwa [Ideal.under_def] at hQ₀_over)
  exact ⟨qs, hlen, hqs_chain⟩

private theorem isStrictPrimeChain_mvPolynomial_length_le {K : Type u} [Field K] :
    ∀ (n : ℕ) (ps : List (Ideal (MvPolynomial (Fin n) K))),
      IsStrictPrimeChain (MvPolynomial (Fin n) K) ps → ps.length ≤ n + 1
  | 0, ps, hps => by
    have hall : ∀ P ∈ ps, P = ⊥ := fun P hP =>
      (((mvPolynomial_isMaximal_bot_iff (K := K) 0).mpr rfl).eq_of_le
        (hps.2.1 P hP).ne_top bot_le).symm
    by_contra hgt
    have hlt := hps.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    rw [hall _ (List.getElem_mem _), hall _ (List.getElem_mem _)] at hlt
    exact lt_irrefl _ hlt
  | m + 1, [], _ => by simp
  | m + 1, [_], _ => by simp
  | m + 1, P₀ :: P₁ :: tail, hps => by
    have hP₀_lt : P₀ < P₁ := hps.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩ Nat.zero_lt_one
    have hP₁_ne_bot : P₁ ≠ ⊥ := fun h => not_lt_bot (h ▸ hP₀_lt)
    obtain ⟨r, φ, hr_le, hφ_inj, hφ_int, _, _, hreq, _⟩ :=
      noether_normalization_mvPolynomial (K := K) (m + 1) P₁ (hps.2.1 P₁ (by simp)).ne_top
    have hr_lt : r < m + 1 := lt_of_le_of_ne hr_le fun h => hP₁_ne_bot (hreq.mp h)
    have htail := isStrictPrimeChain_sublist hps (List.tail_sublist _) (by simp)
    have hP₁_le : ∀ P ∈ P₁ :: tail, P₁ ≤ P := fun P hP => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_rfl
      · exact (htail.2.2 ⟨0, by simp⟩ ⟨k, hk⟩ hkpos).le
    let mk := Ideal.Quotient.mk P₁
    have hq_chain : IsStrictPrimeChain (MvPolynomial (Fin (m + 1)) K ⧸ P₁)
        ((P₁ :: tail).map (Ideal.map mk)) :=
      isStrictPrimeChain_map_of_mem htail
        (fun P hP => by
          have := htail.2.1 P hP
          exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker]; exact hP₁_le P hP))
        (fun P Q hP hQ hlt => lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne <| by
          have hcom := congrArg (Ideal.comap mk) heq
          rwa [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective,
            Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
            sup_eq_left.mpr (hP₁_le P hP), sup_eq_left.mpr (hP₁_le Q hQ)] at hcom)
    have hcom_r := isStrictPrimeChain_map_ringEquiv
      (AlgEquiv.ofInjective φ hφ_inj).symm.toRingEquiv
      (isStrictPrimeChain_comap_integral (R := φ.range) hq_chain)
    have hle_r := isStrictPrimeChain_mvPolynomial_length_le r _ hcom_r
    simp only [List.length_map, List.length_cons] at hle_r ⊢
    omega

private theorem monomial_eq_X_mul_sub {R : Type u} [CommRing R] {σ : Type*}
    (α : σ →₀ ℕ) (a : R) (i : σ) (hα : 0 < α i) :
    MvPolynomial.monomial α a =
      MvPolynomial.X i * MvPolynomial.monomial (α - Finsupp.single i 1) a := by
  classical
  change MvPolynomial.monomial α a =
    MvPolynomial.monomial (Finsupp.single i 1) 1 *
      MvPolynomial.monomial (α - Finsupp.single i 1) a
  rw [MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun β => MvPolynomial.monomial β a) (Finsupp.ext fun j => ?_)
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · simp

private theorem span_X_eq_ker_aeval {K : Type u} [Field K] {n : ℕ}
    (S : Fin n → Prop) [DecidablePred S] :
    Ideal.span {MvPolynomial.X (R := K) i | (i : Fin n) (_ : S i)} =
      RingHom.ker (MvPolynomial.aeval (R := K)
        (fun i : Fin n =>
          if S i then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)).toRingHom := by
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span {MvPolynomial.X (R := K) i | (i : Fin n) (_ : S i)}
  let π : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin n => if S i then 0 else MvPolynomial.X i
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro f ⟨i, hi, rfl⟩
    change π (MvPolynomial.X i) = 0
    simp [π, hi]
  · intro f hf
    have hsub : f - π f ∈ I := by
      clear hf
      induction f using MvPolynomial.induction_on' with
      | monomial α a =>
        by_cases hex : ∃ i : Fin n, S i ∧ 0 < α i
        · obtain ⟨i, hi, hαi⟩ := hex
          have hπ0 : π (MvPolynomial.monomial α a) = 0 := by
            rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod]
            have hfac0 : π (MvPolynomial.X i ^ α i) = 0 := by
              rw [map_pow]; simp only [π, MvPolynomial.aeval_X, hi, ↓reduceIte]
              exact zero_pow (Nat.ne_of_gt hαi)
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac0, mul_zero]
          rw [hπ0, sub_zero, monomial_eq_X_mul_sub α a i hαi]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
        · push Not at hex
          have hπ_id : π (MvPolynomial.monomial α a) = MvPolynomial.monomial α a := by
            rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod, show π (MvPolynomial.C a) = MvPolynomial.C a by simp [π]]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_pow]
            by_cases hi : S i
            · simp [Nat.eq_zero_of_le_zero (hex i hi)]
            · simp [π, hi]
          rw [hπ_id, sub_self]
          exact I.zero_mem
      | add p q hp hq =>
        rw [map_add, show p + q - (π p + π q) = (p - π p) + (q - π q) by ring]
        exact I.add_mem hp hq
    rw [show π f = 0 from hf, sub_zero] at hsub
    exact hsub

private theorem coordinate_chain_isStrictPrimeChain {K : Type u} [Field K] (n : ℕ) :
    IsStrictPrimeChain (MvPolynomial (Fin n) K)
      (List.ofFn fun k : Fin (n + 1) =>
        Ideal.span {MvPolynomial.X i | (i : Fin n) (_ : i.val < k.val)}) := by
  let P (k : Fin (n + 1)) : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span {MvPolynomial.X i | (i : Fin n) (_ : i.val < k.val)}
  refine ⟨by simp, fun Q hQ => ?_, fun i j hij => ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hQ
    change (P k).IsPrime
    dsimp only [P]
    rw [span_X_eq_ker_aeval (fun idx : Fin n => idx.val < k.val)]
    exact RingHom.ker_isPrime _
  · simp only [List.getElem_ofFn]
    have hij' : i.val < j.val := hij
    change P ⟨i.val, by simpa using i.isLt⟩ < P ⟨j.val, by simpa using j.isLt⟩
    refine lt_of_le_of_ne
      (Ideal.span_mono fun _ ⟨idx, hidx, h⟩ => ⟨idx, lt_trans hidx hij', h⟩) fun heq => ?_
    have hi_lt_n : i.val < n := by have := j.isLt; simp only [List.length_ofFn] at this; omega
    let idx : Fin n := ⟨i.val, hi_lt_n⟩
    have hmem : MvPolynomial.X idx ∈ P ⟨i.val, by simpa using i.isLt⟩ :=
      heq ▸ Ideal.subset_span ⟨idx, hij', rfl⟩
    dsimp only [P] at hmem
    rw [span_X_eq_ker_aeval (fun t : Fin n => t.val < i.val)] at hmem
    change MvPolynomial.aeval (R := K)
      (fun t : Fin n => if t.val < i.val then 0 else MvPolynomial.X t) (MvPolynomial.X idx) = 0
      at hmem
    simp only [MvPolynomial.aeval_X, idx, lt_irrefl, ↓reduceIte] at hmem
    exact MvPolynomial.X_ne_zero idx hmem

private theorem lift_going_down_chain_aux {R S : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (hInj : Function.Injective (algebraMap R S)) :
    ∀ (k : ℕ) (ps : List (Ideal R)) (hlen : ps.length = k) (hps : IsStrictPrimeChain R ps)
      (Q : Ideal S), Q.IsPrime →
      Q.comap (algebraMap R S) = ps[ps.length - 1]'(by
        have := List.length_pos_of_ne_nil hps.left; omega) →
      ∃ (qs : List (Ideal S)) (hlenq : qs.length = ps.length),
        IsStrictPrimeChain S qs ∧
          qs[qs.length - 1]'(by
            have := List.length_pos_of_ne_nil hps.left; omega) = Q
  | 0, ps, hlen, hps, _, _, _ => absurd (List.eq_nil_of_length_eq_zero hlen) hps.left
  | 1, ps, hlen, _, Q, hQ, _ => ⟨[Q], by simp [hlen], isStrictPrimeChain_singleton hQ, by simp⟩
  | k' + 2, ps, hlen, hps, Q, hQ, hQ_over => by
    let init := ps.dropLast
    have hinit_len : init.length = k' + 1 := by simp [init, hlen]
    have hinit_pos : 0 < init.length := by omega
    have hinit_chain := isStrictPrimeChain_sublist hps (List.dropLast_sublist ps)
      (List.ne_nil_of_length_pos hinit_pos)
    let P' : Ideal R := init[init.length - 1]'(by omega)
    let P : Ideal R := ps[ps.length - 1]'(by omega)
    have hP'_eq : P' = ps[k']'(by omega) := by
      simp only [P', hinit_len, Nat.add_sub_cancel]
      exact List.getElem_dropLast (i := k') (by simp [hlen])
    have hP_lt : P' < P := by
      rw [hP'_eq]
      exact hps.2.2 ⟨k', by omega⟩ ⟨ps.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have : P'.IsPrime := hinit_chain.2.1 P' (List.getElem_mem _)
    have : P.IsPrime := hps.2.1 P (List.getElem_mem _)
    have : Q.IsPrime := hQ
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hInj
    have : Q.LiesOver P := ⟨hQ_over.symm⟩
    obtain ⟨Q', hQ'_lt, hQ'_prime, hQ'_over⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt (p := P') Q hP_lt
    obtain ⟨qs_init, hqs_len, hqs_chain, hqs_last⟩ :=
      lift_going_down_chain_aux hInj (k' + 1) init hinit_len hinit_chain Q' hQ'_prime
        hQ'_over.over.symm
    have hpair : IsStrictPrimeChain S [Q', Q] :=
      isStrictPrimeChain_cons hQ'_prime (isStrictPrimeChain_singleton hQ) hQ'_lt
    exact ⟨qs_init ++ [Q], by simp [hqs_len, hinit_len, hlen],
      isStrictPrimeChain_glue hqs_chain hpair hqs_last, by simp⟩

private theorem lift_going_down_chain {R S : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (hInj : Function.Injective (algebraMap R S))
    (ps : List (Ideal R)) (hps : IsStrictPrimeChain R ps) (Q : Ideal S) (hQ : Q.IsPrime)
    (hQ_over : Q.comap (algebraMap R S) = ps[ps.length - 1]'(by
      have := List.length_pos_of_ne_nil hps.left; omega)) :
    ∃ (qs : List (Ideal S)) (hlen : qs.length = ps.length),
      IsStrictPrimeChain S qs ∧
        qs[qs.length - 1]'(by
          have := List.length_pos_of_ne_nil hps.left; omega) = Q :=
  lift_going_down_chain_aux hInj ps.length ps rfl hps Q hQ hQ_over

private theorem mvPolynomial_catenary_aux {K : Type u} [Field K] :
    ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) K)), P.IsPrime →
      ∃ ps : List (Ideal (MvPolynomial (Fin n) K)),
        IsStrictPrimeChain (MvPolynomial (Fin n) K) ps ∧ ps.length = n + 1 ∧ P ∈ ps
  | 0, P, hP => by
    have hbot : P = ⊥ :=
      (((mvPolynomial_isMaximal_bot_iff (K := K) 0).mpr rfl).eq_of_le hP.ne_top bot_le).symm
    exact ⟨[⊥], isStrictPrimeChain_singleton Ideal.isPrime_bot, rfl, by simp [hbot]⟩
  | m + 1, P, hP => by
    by_cases hbot : P = ⊥
    · subst hbot
      exact ⟨_, coordinate_chain_isStrictPrimeChain (K := K) (m + 1), by simp,
        List.mem_ofFn.mpr ⟨0, Ideal.ext fun _ => by simp⟩⟩
    · obtain ⟨g, hgP, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have : UniqueFactorizationMonoid (MvPolynomial (Fin (m + 1)) K) :=
        MvPolynomial.uniqueFactorizationMonoid (Fin (m + 1))
      obtain ⟨factors, hfac_prime, u, hu⟩ :=
        UniqueFactorizationMonoid.exists_prime_factors g hg_ne
      have hprod_mem : factors.prod ∈ P := by
        rw [show factors.prod = g * (u⁻¹ : (MvPolynomial (Fin (m + 1)) K)ˣ) by
          rw [← hu, mul_assoc, Units.mul_inv, mul_one]]
        exact P.mul_mem_right _ hgP
      have hmem_prime : ∃ f ∈ factors, f ∈ P := by
        clear hu hgP hg_ne g u
        induction factors using Multiset.induction_on with
        | zero => exact absurd (Ideal.eq_top_of_isUnit_mem P hprod_mem isUnit_one) hP.ne_top
        | cons a s ih =>
          rw [Multiset.prod_cons] at hprod_mem
          rcases hP.mem_or_mem hprod_mem with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨f, hf, hfP⟩ := ih (fun x hx => hfac_prime x (Multiset.mem_cons_of_mem hx)) hs
            exact ⟨f, Multiset.mem_cons_of_mem hf, hfP⟩
      obtain ⟨f, hf_fac, hfP⟩ := hmem_prime
      have hf_prime : Prime f := hfac_prime f hf_fac
      set σ := NoetherNormalization.varChange f
      let f' := σ f
      have hf'_prime : Prime f' := (MulEquiv.prime_iff σ.toRingEquiv.toMulEquiv).mpr hf_prime
      let F' : Ideal (MvPolynomial (Fin (m + 1)) K) := Ideal.span {f'}
      have hF'_prime : F'.IsPrime := (Ideal.span_singleton_prime hf'_prime.ne_zero).mpr hf'_prime
      let P' := P.map σ.toRingHom
      have : P.IsPrime := hP
      have hF'_le_P' : F' ≤ P' := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_map_of_mem σ.toRingHom hfP
      let u0 := NoetherNormalization.varChange_leadingCoeff_isUnit f hf_prime.ne_zero
      let p : Polynomial (MvPolynomial (Fin m) K) :=
        u0.unit⁻¹.val • MvPolynomial.finSuccEquiv K m f'
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra hlt
        have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero
          (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul u0) (by omega)
        have h1_mem : (1 : Polynomial (MvPolynomial (Fin m) K)) ∈
            F'.map (MvPolynomial.finSuccEquiv K m).toRingHom :=
          hp1 ▸ Submodule.smul_of_tower_mem _ u0.unit⁻¹.val
            (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
        obtain ⟨a, haF', ha1⟩ := (Ideal.mem_map_iff_of_surjective _
          (MvPolynomial.finSuccEquiv K m).surjective).mp h1_mem
        have ha_eq : a = 1 := (MvPolynomial.finSuccEquiv K m).injective (ha1.trans (map_one _).symm)
        exact hF'_prime.ne_top ((Ideal.eq_top_iff_one F').mpr (ha_eq ▸ haF'))
      let A := MvPolynomial (Fin m) K
      let D := MvPolynomial (Fin (m + 1)) K ⧸ F'
      let ι : A →ₐ[K] D :=
        (Ideal.Quotient.mkₐ K F').comp (MvPolynomial.rename (R := K) Fin.succ)
      have : F'.IsPrime := hF'_prime
      have : IsDomain D := Ideal.Quotient.isDomain F'
      have hι_inj : Function.Injective ι := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        by_contra ha_ne
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp ha)
        have hfl_a : MvPolynomial.finSuccEquiv K m (MvPolynomial.rename Fin.succ a) =
            Polynomial.C a := by
          have hcomp : (MvPolynomial.finSuccEquiv K m).toAlgHom.comp
              (MvPolynomial.rename (R := K) Fin.succ) = Polynomial.CAlgHom :=
            MvPolynomial.algHom_ext fun j => by simp [MvPolynomial.finSuccEquiv_X_succ]
          exact AlgHom.congr_fun hcomp a
        have hdvd : p ∣ Polynomial.C a := by
          refine ⟨u0.unit.val • MvPolynomial.finSuccEquiv K m q, ?_⟩
          have hq' := congrArg (MvPolynomial.finSuccEquiv K m) hq
          change MvPolynomial.finSuccEquiv K m (MvPolynomial.rename Fin.succ a) =
            MvPolynomial.finSuccEquiv K m (f' * q) at hq'
          rw [hfl_a, map_mul] at hq'
          simpa only [p, smul_mul_smul_comm, Units.inv_mul, one_smul] using hq'
        have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr ha_ne)
        rw [Polynomial.natDegree_C] at hle; omega
      let instAlg : Algebra A D := ι.toRingHom.toAlgebra
      have : Algebra.IsIntegral A D :=
        ⟨isIntegral_rename_succ_quot_of_varChange hf_prime.ne_zero F' (Ideal.subset_span rfl)⟩
      have : UniqueFactorizationMonoid A := MvPolynomial.uniqueFactorizationMonoid (Fin m)
      have : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
      have : P'.IsPrime := Ideal.map_isPrime_of_equiv σ.toRingEquiv
      let Pbar : Ideal D := P'.map (Ideal.Quotient.mk F')
      have hPbar_prime : Pbar.IsPrime := Ideal.map_isPrime_of_surjective
        Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hF'_le_P')
      have : Pbar.IsPrime := hPbar_prime
      obtain ⟨qsA, hqsA_chain, hqsA_len, hP₀_mem⟩ :=
        mvPolynomial_catenary_aux m (Pbar.comap (algebraMap A D)) (Ideal.IsPrime.comap _)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hP₀_mem
      let loA := qsA.take (idx + 1)
      let hiA := qsA.drop idx
      have hloA_len : loA.length = idx + 1 := by simp [loA]; omega
      have hhiA_len : hiA.length = m + 1 - idx := by simp [hiA, hqsA_len]
      obtain ⟨loD, hloD_len, hloD_chain, hloD_last⟩ := lift_going_down_chain (R := A) (S := D)
        hι_inj loA (isStrictPrimeChain_sublist hqsA_chain (List.take_sublist _ _)
          (List.ne_nil_of_length_pos (by omega))) Pbar hPbar_prime
        (by simp only [loA, hloA_len, Nat.add_sub_cancel, List.getElem_take]; exact hidx_eq.symm)
      obtain ⟨hiD, hhiD_len, hhiD_chain, hhiD_head⟩ := lift_going_up_chain (R := A) (S := D)
        hiA (isStrictPrimeChain_sublist hqsA_chain (List.drop_sublist _ _)
          (List.ne_nil_of_length_pos (by omega))) Pbar hPbar_prime
        (by simp only [hiA, List.getElem_drop, add_zero]; exact hidx_eq.symm)
      let csD := loD ++ hiD.tail
      have hcsD_chain : IsStrictPrimeChain D csD :=
        isStrictPrimeChain_glue hloD_chain hhiD_chain (hloD_last.trans hhiD_head.symm)
      let csUp := csD.map (Ideal.comap (Ideal.Quotient.mk F'))
      have hcsUp_chain : IsStrictPrimeChain (MvPolynomial (Fin (m + 1)) K) csUp :=
        isStrictPrimeChain_map_of_mem hcsD_chain
          (fun Q hQ => by have := hcsD_chain.2.1 Q hQ; exact Ideal.IsPrime.comap _)
          (fun Q₁ Q₂ _ _ hlt => lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne <| by
            have hmap := congrArg (Ideal.map (Ideal.Quotient.mk F')) heq
            rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
              Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap)
      have hbot_lt_csUp : (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)) <
          csUp[0]'(List.length_pos_of_ne_nil hcsUp_chain.1) := by
        refine bot_lt_iff_ne_bot.mpr fun h0 => hf'_prime.ne_zero (Ideal.mem_bot.mp (h0 ▸ ?_))
        simp only [csUp, List.getElem_map, Ideal.mem_comap]
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)]
        exact Submodule.zero_mem _
      have hP'_in_csUp : P' ∈ csUp := by
        have hcom : Pbar.comap (Ideal.Quotient.mk F') = P' := by
          dsimp only [Pbar]
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hF'_le_P']
        exact hcom ▸ List.mem_map_of_mem (List.mem_append_left _ (hloD_last ▸ List.getElem_mem _))
      refine ⟨(⊥ :: csUp).map (Ideal.map σ.symm.toRingHom),
        isStrictPrimeChain_map_ringEquiv σ.symm.toRingEquiv
          (isStrictPrimeChain_cons Ideal.isPrime_bot hcsUp_chain hbot_lt_csUp),
        by simp only [List.length_map, List.length_cons, csUp, csD, List.length_append,
          List.length_tail, hloD_len, hhiD_len, hloA_len, hhiA_len]; omega, ?_⟩
      have hP_eq : P = P'.map σ.symm.toRingHom := by
        dsimp only [P']
        have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ :=
          RingEquiv.symm_toRingHom_comp_toRingHom σ.toRingEquiv
        rw [Ideal.map_map, hcomp, Ideal.map_id]
      exact hP_eq ▸ List.mem_map_of_mem (List.mem_cons_of_mem ⊥ hP'_in_csUp)

end PrimeChainPrivate

/-- **Exact polynomial prime-chain length `n` over every field `K`:** the coordinate prime chain
`(0) < (X_0) < (X_0, X_1) < ⋯ < (X_0, …, X_{n-1})` is a strict chain of `n + 1` prime ideals (chain
length `n`), and every strict prime chain in `MvPolynomial (Fin n) K` has at most `n + 1` ideals
(so no strict chain of `n + 2` prime ideals exists). -/
theorem mvPolynomial_strictPrimeChain_exact {K : Type u} [Field K] (n : ℕ) :
    IsStrictPrimeChain (MvPolynomial (Fin n) K)
        (List.ofFn fun k : Fin (n + 1) =>
          Ideal.span {MvPolynomial.X i | (i : Fin n) (_ : i.val < k.val)}) ∧
      ∀ ps : List (Ideal (MvPolynomial (Fin n) K)),
        IsStrictPrimeChain (MvPolynomial (Fin n) K) ps → ps.length ≤ n + 1 :=
  ⟨coordinate_chain_isStrictPrimeChain n, isStrictPrimeChain_mvPolynomial_length_le n⟩

/-- **Uniqueness of Noether normalization rank and length-`n + 1` prime chain through `P`:**
for every field `K`, every proper ideal `I ≠ ⊤` of `MvPolynomial (Fin n) K`, and any injective
integral normalization `φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)`, `r + 1`
is the exact maximum length of a strict prime chain in `MvPolynomial (Fin n) K ⧸ I`; and for every
prime ideal `P` of `MvPolynomial (Fin n) K`, there exists a strict prime chain of exact length
`n + 1` containing `P` (witnessing `height(P) + coheight(P) = n`). -/
theorem mvPolynomial_normalization_rank_unique_and_chain_through {K : Type u} [Field K] (n : ℕ) :
    (∀ (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ)
        (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)),
      I ≠ ⊤ → Function.Injective φ →
      Algebra.IsIntegral φ.range (MvPolynomial (Fin n) K ⧸ I) →
        (∃ qs : List (Ideal (MvPolynomial (Fin n) K ⧸ I)),
          IsStrictPrimeChain (MvPolynomial (Fin n) K ⧸ I) qs ∧ qs.length = r + 1) ∧
          ∀ qs : List (Ideal (MvPolynomial (Fin n) K ⧸ I)),
            IsStrictPrimeChain (MvPolynomial (Fin n) K ⧸ I) qs → qs.length ≤ r + 1) ∧
      ∀ P : Ideal (MvPolynomial (Fin n) K), P.IsPrime →
        ∃ ps : List (Ideal (MvPolynomial (Fin n) K)),
          IsStrictPrimeChain (MvPolynomial (Fin n) K) ps ∧ ps.length = n + 1 ∧ P ∈ ps := by
  refine ⟨fun I r φ _ hφ_inj hφ_int => ?_, mvPolynomial_catenary_aux n⟩
  let eR : MvPolynomial (Fin r) K ≃ₐ[K] φ.range := AlgEquiv.ofInjective φ hφ_inj
  constructor
  · have hrange_chain := isStrictPrimeChain_map_ringEquiv eR.toRingEquiv
      (coordinate_chain_isStrictPrimeChain (K := K) r)
    obtain ⟨qs, hlen, hqs_chain⟩ :=
      isStrictPrimeChain_going_up (R := φ.range) (S := MvPolynomial (Fin n) K ⧸ I)
        Subtype.val_injective _ hrange_chain
    exact ⟨qs, hqs_chain, by simpa using hlen⟩
  · intro qs hqs
    have hcom := isStrictPrimeChain_comap_integral (R := φ.range) hqs
    have hback := isStrictPrimeChain_map_ringEquiv eR.symm.toRingEquiv hcom
    have hle := isStrictPrimeChain_mvPolynomial_length_le r _ hback
    simpa using hle

/-! ### 3. Lasker–Noether Isolated Primary Components, Uniqueness Extensions, & Embedded Example -/

/-- Explicit localization-contraction ideal `{r : R | ∃ s ∉ P, s * r ∈ I}` computing the unique
isolated `P`-primary component of `I` at a minimal associated prime `P`. -/
noncomputable def isolatedPrimaryComp {R : Type u} [CommRing R] (I P : Ideal R) [P.IsPrime] :
    Ideal R where
  carrier := {r : R | ∃ s : R, s ∉ P ∧ s * r ∈ I}
  add_mem' := fun {r₁ r₂} ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩ =>
    ⟨s₁ * s₂, Ideal.IsPrime.mul_notMem ‹P.IsPrime› hs₁ hs₂, by
      change s₁ * s₂ * (r₁ + r₂) ∈ I
      have heq : s₁ * s₂ * (r₁ + r₂) = s₂ * (s₁ * r₁) + s₁ * (s₂ * r₂) := by ring
      rw [heq]
      exact I.add_mem (I.mul_mem_left s₂ h₁) (I.mul_mem_left s₁ h₂)⟩
  zero_mem' := ⟨1, Ideal.IsPrime.one_notMem ‹P.IsPrime›, by
    rw [mul_zero]
    exact I.zero_mem⟩
  smul_mem' := fun c r ⟨s, hs, hr⟩ =>
    ⟨s, hs, by
      change s * (c • r) ∈ I
      rw [smul_eq_mul, ← mul_assoc, mul_comm s c, mul_assoc]
      exact I.mul_mem_left c hr⟩

/-- Membership in `isolatedPrimaryComp I P`: `r ∈ isolatedPrimaryComp I P ↔ ∃ s ∉ P, s * r ∈ I`. -/
@[simp] theorem mem_isolatedPrimaryComp_iff {R : Type u} [CommRing R] {I P : Ideal R} [P.IsPrime]
    {r : R} :
    r ∈ isolatedPrimaryComp I P ↔ ∃ s : R, s ∉ P ∧ s * r ∈ I :=
  Iff.rfl

/-- **Noether's First Uniqueness Theorem (over Mathlib's `Submodule.IsMinimalPrimaryDecomposition`
and `Submodule.colon`):** for any minimal primary decomposition `t : Finset (Ideal R)` of `I`,
`Ideal.radical '' t` equals `{P | P.IsPrime ∧ ∃ x : R, (I.colon {x}).radical = P}` (and when `R` is
Noetherian, also `{P | P.IsPrime ∧ ∃ x : R, I.colon {x} = P}`), and any two minimal primary
decompositions have the exact same radical set and exact same cardinality. -/
theorem noether_first_uniqueness {R : Type u} [CommRing R] {I : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) :
    Ideal.radical '' (t : Set (Ideal R)) =
        {P : Ideal R | P.IsPrime ∧ ∃ x : R, (I.colon {x}).radical = P} ∧
      (IsNoetherianRing R →
        Ideal.radical '' (t : Set (Ideal R)) =
          {P : Ideal R | P.IsPrime ∧ ∃ x : R, I.colon {x} = P}) ∧
      ∀ t' : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t' →
        Ideal.radical '' (t : Set (Ideal R)) = Ideal.radical '' (t' : Set (Ideal R)) ∧
          t.card = t'.card := by
  have himg : Ideal.radical '' (t : Set (Ideal R)) = I.associatedPrimes := by
    simpa only [Submodule.colon_univ] using ht.image_radical_eq_associated_primes
  have hrad : Ideal.radical '' (t : Set (Ideal R)) =
      {P : Ideal R | P.IsPrime ∧ ∃ x : R, (I.colon {x}).radical = P} := by
    rw [himg]
    ext P
    simp only [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def,
      Set.mem_ofPred_eq, eq_comm]
  refine ⟨hrad, fun hNoeth => ?_, fun t' ht' => ?_⟩
  · have : IsNoetherianRing R := hNoeth
    rw [himg]
    ext P
    simp only [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff,
      Set.mem_ofPred_eq, eq_comm]
  · have himg' : Ideal.radical '' (t' : Set (Ideal R)) = I.associatedPrimes := by
      simpa only [Submodule.colon_univ] using ht'.image_radical_eq_associated_primes
    have heq : Ideal.radical '' (t : Set (Ideal R)) = Ideal.radical '' (t' : Set (Ideal R)) :=
      himg.trans himg'.symm
    refine ⟨heq, ?_⟩
    classical
    have hinj : Set.InjOn Ideal.radical (t : Set (Ideal R)) := by
      simpa only [Submodule.colon_univ] using ht.injOn
    have hinj' : Set.InjOn Ideal.radical (t' : Set (Ideal R)) := by
      simpa only [Submodule.colon_univ] using ht'.injOn
    have hfin_eq : t.image Ideal.radical = t'.image Ideal.radical := by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image]
      exact heq
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_image_of_injOn hinj', hfin_eq]

/-- **Noether's Second Uniqueness Theorem (explicit elementary isolated component over Mathlib's
`Submodule.IsMinimalPrimaryDecomposition`):** for any minimal primary decomposition `t` of `I` and
any minimal prime `P` over `I`, there is a `P`-primary component `Q ∈ t` and every `Q ∈ t` with
`Q.radical = P` equals `isolatedPrimaryComp I P = {r | ∃ s ∉ P, s * r ∈ I}`. -/
theorem noether_second_uniqueness {R : Type u} [CommRing R] {I P : Ideal R} [P.IsPrime]
    (hIP : I ≤ P) (hMin : ∀ P' : Ideal R, P'.IsPrime → I ≤ P' → P' ≤ P → P' = P)
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) :
    (∃ Q ∈ t, Q.radical = P ∧ Q = isolatedPrimaryComp I P) ∧
      ∀ Q ∈ t, Q.radical = P → Q = isolatedPrimaryComp I P := by
  classical
  have hP_min : P ∈ I.minimalPrimes := ⟨⟨‹P.IsPrime›, hIP⟩, fun P' ⟨hP'p, hIP'⟩ hle =>
    (hMin P' hP'p hIP' hle).ge⟩
  obtain ⟨Q₀, hQ₀t, hQ₀rad⟩ :=
    Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical ht hP_min
  have hP_ass : P ∈ I.associatedPrimes := by
    rw [← hQ₀rad]
    simpa only [Submodule.colon_univ] using ht.mem_associatedPrimes hQ₀t
  have huniq : ∀ Q ∈ t, Q.radical = P → Q = isolatedPrimaryComp I P := by
    intro Q hQt hQrad
    let s₀ : Finset I.associatedPrimes := {⟨P, hP_ass⟩}
    have hs₀ : IsLowerSet (s₀ : Set I.associatedPrimes) := by
      intro p₁ p₂ hle hp₁
      have hp₁P : p₁.val = P := congrArg Subtype.val (Finset.mem_singleton.mp hp₁)
      have himg : Ideal.radical '' (t : Set (Ideal R)) = I.associatedPrimes := by
        simpa only [Submodule.colon_univ] using ht.image_radical_eq_associated_primes
      have hp₂_img : p₂.val ∈ Ideal.radical '' (t : Set (Ideal R)) := by
        rw [himg]
        exact p₂.property
      obtain ⟨J, hJt, hJrad⟩ := hp₂_img
      have hI_le : I ≤ p₂.val :=
        ht.inf_eq.symm.trans_le ((Finset.inf_le hJt).trans (hJrad ▸ Ideal.le_radical))
      exact Finset.mem_singleton.mpr (Subtype.ext
        (hMin p₂.val (hJrad ▸ Ideal.isPrime_radical (ht.primary hJt)) hI_le (hp₁P ▸ hle)))
    have hs' : (({Q} : Finset (Ideal R)).image fun q => (q.colon Set.univ).radical) =
        s₀.image (↑) := by
      simp only [Finset.image_singleton, Submodule.colon_univ, hQrad, s₀]
    have hloc := ht.comap_localized₀_eq_iInf s₀ hs₀ {Q} (Finset.singleton_subset_iff.mpr hQt) hs'
    simp only [Finset.mem_singleton, iInf_iInf_eq_left] at hloc
    set S : Submonoid R := ⨅ q ∈ s₀, q.val.primeCompl
    have hSP : S = P.primeCompl := by
      simp only [S, s₀, Finset.mem_singleton, iInf_iInf_eq_left]
    rw [← hloc]
    ext r
    rw [Submodule.mem_comap, Submodule.mem_localized₀, mem_isolatedPrimaryComp_iff]
    constructor
    · rintro ⟨m, hm, s, hs⟩
      rw [IsLocalizedModule.mk'_eq_iff, ← LinearMap.map_smul_of_tower] at hs
      obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S
        (LocalizedModule.mkLinearMap S R)).mp hs
      refine ⟨c.val * s.val, P.primeCompl.mul_mem (hSP ▸ c.property) (hSP ▸ s.property), ?_⟩
      change c.val * m = c.val * (s.val * r) at hc
      rw [mul_assoc, ← hc]
      exact Ideal.mul_mem_left I c.val hm
    · rintro ⟨s, hs, hsr⟩
      refine ⟨s * r, hsr, ⟨s, hSP.symm ▸ hs⟩, IsLocalizedModule.mk'_eq_iff.mpr ?_⟩
      rw [← LinearMap.map_smul_of_tower]
      rfl
  exact ⟨⟨Q₀, hQ₀t, hQ₀rad, huniq Q₀ hQ₀t hQ₀rad⟩, huniq⟩

/-- **Embedded-component non-uniqueness over every field `K`:** in `MvPolynomial (Fin 2) K`
(including `char K = 2`), `I = (X_0 ^ 2, X_0 * X_1)` has two distinct minimal primary
decompositions `{Q₀, Q₁}` and `{Q₀, Q₂}` (with `Q₀ = (X_0)`, `Q₁ = (X_0 ^ 2, X_1)`,
`Q₂ = (X_0 ^ 2, X_0 + X_1)`) sharing the associated primes `{Q₀, (X_0, X_1)}` (`Q₀ < (X_0, X_1)`)
and the isolated component `Q₀`, while having distinct embedded components `Q₁ ≠ Q₂`. -/
theorem embedded_primary_component_nonunique (K : Type u) [Field K] :
    let X₀ : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀ ^ 2, X₀ * X₁}
    let Q₀ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀}
    let Q₁ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀ ^ 2, X₁}
    let Q₂ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀ ^ 2, X₀ + X₁}
    let M : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀, X₁}
    I = Q₀ ⊓ Q₁ ∧
      I = Q₀ ⊓ Q₂ ∧
      Q₁ ≠ Q₂ ∧
      I.IsMinimalPrimaryDecomposition ({Q₀, Q₁} : Finset _) ∧
      I.IsMinimalPrimaryDecomposition ({Q₀, Q₂} : Finset _) ∧
      Q₀.radical = Q₀ ∧
      Q₁.radical = M ∧
      Q₂.radical = M ∧
      Q₀ < M := by
  classical
  intro X₀ X₁ I Q₀ Q₁ Q₂ M
  let ev0 : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval ![0, 0]
  let evX1 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := MvPolynomial.aeval ![0, Polynomial.X]
  -- Reuse `span_X_eq_ker_aeval` for `Q₀ = (X₀)` and `M = (X₀, X₁)`.
  have hQ0_eq_ker : Q₀ = RingHom.ker evX1.toRingHom := by
    have hspan : Q₀ = Ideal.span {MvPolynomial.X (R := K) i | (i : Fin 2) (_ : i = 0)} := by
      dsimp only [Q₀, X₀]; apply congrArg Ideal.span; ext f; simp
    rw [hspan, span_X_eq_ker_aeval (fun i : Fin 2 => i = 0)]
    have hcomp : (Polynomial.aeval (R := K) X₁).comp evX1 =
        MvPolynomial.aeval (R := K) (fun i : Fin 2 => if i = 0 then 0 else MvPolynomial.X i) :=
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [evX1, X₁]
    have hX1_inj : Function.Injective (Polynomial.aeval (R := K) X₁) :=
      (injective_iff_map_eq_zero _).mpr fun p hp => by
        have h := congrArg evX1 hp
        have hcomp2 : evX1.comp (Polynomial.aeval (R := K) X₁) = AlgHom.id K (Polynomial K) :=
          Polynomial.algHom_ext (by simp [evX1, X₁])
        simpa using (AlgHom.congr_fun hcomp2 p).symm.trans h
    ext f
    change MvPolynomial.aeval _ f = 0 ↔ evX1 f = 0
    rw [← AlgHom.congr_fun hcomp f, AlgHom.comp_apply]
    exact map_eq_zero_iff (Polynomial.aeval (R := K) X₁) hX1_inj
  have hQ0_mem : ∀ f, f ∈ Q₀ ↔ evX1 f = 0 := fun f => by rw [hQ0_eq_ker]; rfl
  have hQ0_prime : Q₀.IsPrime := hQ0_eq_ker ▸ RingHom.ker_isPrime evX1.toRingHom
  have hQ0_rad : Q₀.radical = Q₀ := hQ0_prime.radical
  have hM_eq_ker : M = RingHom.ker ev0.toRingHom := by
    have hspan : M = Ideal.span {MvPolynomial.X (R := K) i | (i : Fin 2) (_ : True)} := by
      dsimp only [M, X₀, X₁]; apply congrArg Ideal.span; ext f
      simp [Fin.exists_fin_two, eq_comm]
    rw [hspan, span_X_eq_ker_aeval (fun _ : Fin 2 => True)]
    have hcomp : (Algebra.ofId K (MvPolynomial (Fin 2) K)).comp ev0 =
        MvPolynomial.aeval (R := K) (fun _ : Fin 2 => (0 : MvPolynomial (Fin 2) K)) :=
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [ev0]
    ext f
    change MvPolynomial.aeval (fun _ : Fin 2 => if True then (0 : MvPolynomial (Fin 2) K)
      else MvPolynomial.X _) f = 0 ↔ ev0 f = 0
    simp only [↓reduceIte, ← AlgHom.congr_fun hcomp f, AlgHom.comp_apply,
      Algebra.ofId_apply, MvPolynomial.algebraMap_eq, MvPolynomial.C_eq_zero]
  have hM_max : M.IsMaximal :=
    hM_eq_ker ▸ RingHom.ker_isMaximal_of_surjective ev0.toRingHom
      fun c => ⟨MvPolynomial.C c, by simp [ev0]⟩
  have hQ0_lt_M : Q₀ < M := lt_of_le_of_ne (Ideal.span_mono (by simp)) fun heq => by
    have hX1 := (hQ0_mem X₁).mp (heq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    simp [evX1, X₁] at hX1
  -- Uniform treatment of `Q_c = (X₀ ^ 2, c • X₀ + X₁)` (`c = 0` gives `Q₁`, `c = 1` gives `Q₂`).
  let Qc (c : K) : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀ ^ 2, c • X₀ + X₁}
  let evc (c : K) : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval ![Polynomial.X, -(Polynomial.C c * Polynomial.X)]
  have hQc_dvd : ∀ c f, f ∈ Qc c → (Polynomial.X : Polynomial K) ^ 2 ∣ evc c f := by
    intro c f hf
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
    have hev_lin : evc c (c • X₀ + X₁) = 0 := by
      simp [evc, X₀, X₁, Polynomial.smul_eq_C_mul]
    simp only [map_add, map_mul, map_pow, hev_lin, mul_zero, add_zero, evc, X₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero]
    exact dvd_mul_left _ _
  have hQc_prop : ∀ c : K, I = Q₀ ⊓ Qc c ∧ (Qc c).radical = M ∧
      I.IsMinimalPrimaryDecomposition ({Q₀, Qc c} : Finset _) := fun c => by
    have hX0_mem_rad : X₀ ∈ (Qc c).radical := ⟨2, Ideal.subset_span (Set.mem_insert_self _ _)⟩
    have hrad : (Qc c).radical = M := by
      refine le_antisymm (hM_max.isPrime.radical_le_iff.mpr ?_) (Ideal.span_le.mpr ?_)
      · rw [Ideal.span_le]
        rintro f (rfl | rfl)
        · exact pow_two X₀ ▸ M.mul_mem_left X₀ (Ideal.subset_span (Set.mem_insert_self _ _))
        · exact M.add_mem (Submodule.smul_of_tower_mem M c
              (Ideal.subset_span (Set.mem_insert_self _ _)))
            (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · rintro f (rfl | rfl)
        · exact hX0_mem_rad
        · rw [show X₁ = (c • X₀ + X₁) - c • X₀ by simp]
          exact (Qc c).radical.sub_mem
            (Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
            (Submodule.smul_of_tower_mem _ c hX0_mem_rad)
    have hIeq : I = Q₀ ⊓ Qc c := by
      refine le_antisymm (le_inf (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)) ?_
      · rintro f (rfl | rfl)
        · exact pow_two X₀ ▸ Q₀.mul_mem_left X₀ (Ideal.subset_span rfl)
        · exact Q₀.mul_mem_right X₁ (Ideal.subset_span rfl)
      · rintro f (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert_self _ _)
        · rw [show X₀ * X₁ = X₀ * (c • X₀ + X₁) - c • X₀ ^ 2 by
            rw [mul_add, Algebra.mul_smul_comm, sq]; abel]
          exact (Qc c).sub_mem
            ((Qc c).mul_mem_left X₀ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
            (Submodule.smul_of_tower_mem _ c (Ideal.subset_span (Set.mem_insert_self _ _)))
      · intro f ⟨hf0, hfc⟩
        obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hfc
        have h0 : evX1 (a * X₀ ^ 2 + b * (c • X₀ + X₁)) = 0 := (hQ0_mem _).mp hf0
        simp only [map_add, map_mul, map_pow, map_smul, evX1, X₀, X₁, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero, mul_zero,
          zero_add] at h0
        have hb0 : evX1 b = 0 := (mul_eq_zero.mp h0).resolve_right Polynomial.X_ne_zero
        obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton.mp ((hQ0_mem b).mpr hb0)
        refine Ideal.mem_span_pair.mpr ⟨a + c • b', b', ?_⟩
        simp only [Algebra.smul_def]
        ring
    have hX0_not : X₀ ∉ Qc c := fun hm => by
      have hdvd : (Polynomial.X : Polynomial K) ^ 2 ∣ Polynomial.X := by
        simpa [evc, X₀] using hQc_dvd c X₀ hm
      have hle := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at hle; omega
    have hnot_le : ¬ Qc c ≤ Q₀ := fun hle => by
      have hm := (hQ0_mem _).mp (hle (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      simp [evX1, X₀, X₁] at hm
    have hne : Q₀ ≠ Qc c := fun h => hX0_not (h ▸ Ideal.subset_span rfl)
    refine ⟨hIeq, hrad, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.inf_insert, Finset.inf_singleton, id_eq, hIeq]
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · exact hQ0_prime.isPrimary
      · rw [Finset.mem_singleton.mp hJ']
        exact Ideal.isPrimary_of_isMaximal_radical (hrad ▸ hM_max)
    · intro J₁ hJ₁ J₂ hJ₂ hJne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hJ₁ hJ₂
      simp only [Function.onFun, Submodule.colon_univ]
      rcases hJ₁ with rfl | rfl <;> rcases hJ₂ with rfl | rfl
      · exact absurd rfl hJne
      · rw [hQ0_rad, hrad]; exact hQ0_lt_M.ne
      · rw [hQ0_rad, hrad]; exact hQ0_lt_M.ne'
      · exact absurd rfl hJne
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hne), Finset.inf_singleton, id_eq]
        exact hnot_le
      · rw [Finset.mem_singleton.mp hJ',
          show ({Q₀, Qc c} : Finset _).erase (Qc c) = {Q₀} by
            rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hne.symm)],
          Finset.inf_singleton, id_eq]
        exact fun hle => hX0_not (hle (Ideal.subset_span rfl))
  have hQc0 : Qc 0 = Q₁ := by simp [Qc, Q₁]
  have hQc1 : Qc 1 = Q₂ := by simp [Qc, Q₂]
  obtain ⟨hI1, hrad1, hmin1⟩ := hQc0 ▸ hQc_prop 0
  obtain ⟨hI2, hrad2, hmin2⟩ := hQc1 ▸ hQc_prop 1
  have hQ1_ne_Q2 : Q₁ ≠ Q₂ := fun heq => by
    have hdvd : (Polynomial.X : Polynomial K) ^ 2 ∣ -Polynomial.X := by
      simpa [evc, X₁] using hQc_dvd 1 X₁ (hQc1.symm ▸ heq ▸ Ideal.subset_span
        (Set.mem_insert_of_mem _ rfl))
    have hle := Polynomial.natDegree_le_of_dvd hdvd (neg_ne_zero.mpr Polynomial.X_ne_zero)
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at hle; omega
  exact ⟨hI1, hI2, hQ1_ne_Q2, hmin1, hmin2, hQ0_rad, hrad1, hrad2, hQ0_lt_M⟩

/-! ### 4. Uniform Krull Intersection Theorem and `ZMod 6` Sharpness Counterexample -/

/-- **Krull's Intersection Theorem (uniform and pointwise `iff`, W. Krull 1938):** for every
Noetherian commutative ring `R` (including trivial rings) and every ideal `I : Ideal R` (including
`I = ⊥` and `I = ⊤`, with `I ^ 0 = ⊤`), there exists a uniform `a ∈ I` with
`∀ x, x ∈ (⨅ m : ℕ, I ^ m) ↔ (1 - a) * x = 0`, and hence for every `x : R`,
`x ∈ (⨅ m : ℕ, I ^ m) ↔ ∃ a ∈ I, (1 - a) * x = 0`. -/
theorem krull_intersection_mem_iInf_pow_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    (∃ a ∈ I, ∀ x : R, x ∈ (⨅ m : ℕ, I ^ m) ↔ (1 - a) * x = 0) ∧
      ∀ x : R, x ∈ (⨅ m : ℕ, I ^ m) ↔ ∃ a ∈ I, (1 - a) * x = 0 := by
  let J : Ideal R := ⨅ m : ℕ, I ^ m
  have hJ_eq : J = (⨅ m : ℕ, I ^ m • (⊤ : Submodule R R)) := by
    simp only [J, smul_eq_mul, Ideal.mul_top]
  have hJ_le_IJ : J ≤ I • J := by
    obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (M := R) J
    have hc1 := hc (c + 1) (Nat.le_succ c)
    simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at hc1
    rw [inf_eq_right.mpr (iInf_le (fun m => I ^ m) (c + 1)),
      inf_eq_right.mpr (iInf_le (fun m => I ^ m) c)] at hc1
    exact le_of_eq hc1
  obtain ⟨a, haI, ha_fix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I J
    (IsNoetherian.noetherian J) hJ_le_IJ
  have hpt : ∀ x : R, x ∈ J ↔ ∃ b ∈ I, (1 - b) * x = 0 := fun x => by
    rw [hJ_eq, I.mem_iInf_smul_pow_eq_bot_iff x]
    exact ⟨fun ⟨⟨b, hb⟩, hbx⟩ =>
        ⟨b, hb, by rw [sub_mul, one_mul, show b * x = x from hbx, sub_self]⟩,
      fun ⟨b, hb, hbx⟩ => ⟨⟨b, hb⟩, by
        rw [sub_mul, one_mul, sub_eq_zero] at hbx
        exact hbx.symm⟩⟩
  refine ⟨⟨a, haI, fun x => ⟨fun hx => ?_, fun hax => (hpt x).mpr ⟨a, haI, hax⟩⟩⟩, hpt⟩
  rw [sub_mul, one_mul, show a * x = x from ha_fix x hx, sub_self]

/-- **Non-domain sharpness counterexample for Krull's intersection theorem:** in the finite
(hence Noetherian) commutative ring `ZMod 6`, `I := Ideal.span {2}` is a proper nonzero ideal with
`I ^ 0 = ⊤`, `I ^ m = I` for every `m ≥ 1`, and `(⨅ m : ℕ, I ^ m) = I ≠ ⊥` (witnessed by the
uniform element `4 ∈ I` satisfying `(1 - 4) * x = 0 ↔ x ∈ I`). -/
theorem krull_intersection_zmod6_counterexample :
    let I : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
    I ≠ ⊤ ∧
      I ≠ ⊥ ∧
      (∀ m : ℕ, 1 ≤ m → I ^ m = I) ∧
      (⨅ m : ℕ, I ^ m) = I ∧
      (4 : ZMod 6) ∈ I ∧
      ∀ x : ZMod 6, x ∈ I ↔ (1 - (4 : ZMod 6)) * x = 0 := by
  intro I
  have hdiv : ∀ x : ZMod 6, (∃ r : ZMod 6, x = 2 * r) ↔ (1 - (4 : ZMod 6)) * x = 0 := by decide
  have hmem_iff : ∀ x : ZMod 6, x ∈ I ↔ (1 - (4 : ZMod 6)) * x = 0 := fun x =>
    Ideal.mem_span_singleton.trans (hdiv x)
  have hne_top : I ≠ ⊤ := fun h => absurd ((hmem_iff 1).mp (h ▸ Submodule.mem_top)) (by decide)
  have hne_bot : I ≠ ⊥ := fun h => by
    have h2 : (2 : ZMod 6) ∈ (⊥ : Ideal (ZMod 6)) := h ▸ Ideal.subset_span rfl
    exact absurd (Ideal.mem_bot.mp h2) (by decide)
  have h4 : (4 : ZMod 6) ∈ I := (hmem_iff 4).mpr (by decide)
  have hsq : I * I = I := le_antisymm Ideal.mul_le_left <|
    (Ideal.span_singleton_le_iff_mem _).mpr <|
      (show (2 : ZMod 6) = 2 * 4 by decide) ▸ Ideal.mul_mem_mul (Ideal.subset_span rfl) h4
  have hpow : ∀ m : ℕ, 1 ≤ m → I ^ m = I := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact pow_one I
    | succ k _ ih => rw [pow_succ, ih, hsq]
  have hiInf : (⨅ m : ℕ, I ^ m) = I :=
    le_antisymm ((iInf_le (fun m => I ^ m) 1).trans_eq (pow_one I)) <|
      le_iInf fun | 0 => by rw [pow_zero, Ideal.one_eq_top]; exact le_top
                  | k + 1 => (hpow (k + 1) (Nat.succ_pos k)).ge
  exact ⟨hne_top, hne_bot, hpow, hiInf, h4, hmem_iff⟩

end Cslib.RingTheory.NoetherLaskerKrull

