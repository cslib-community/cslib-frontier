/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Nakayama

/-!
# Vasconcelos Inverses, Local Minimal Generators, Krull Intersection, & Artinian Structure

Strictly zero-`Real`, zero-`Complex`, and zero-`CategoryTheory` (`assert_not_exists Real`,
`assert_not_exists Complex`, `assert_not_exists CategoryTheory.Category`) commutative-algebra
extensions and concrete decompositions over Mathlib's canonical local-ring, torsion-quotient,
`I`-adic filtration, module-length, and Artinian-ring APIs:

1. **Vasconcelos's surjective-endomorphism theorem with explicit polynomial inverse
   (`vasconcelos_surjective_endomorphism_bijective`):** over every commutative ring `R`, every
   surjective `R`-linear endomorphism `f : M →ₗ[R] M` of a finitely generated `R`-module `M` is
   bijective and admits a two-sided `R`-linear inverse `Polynomial.aeval f q` (`q : Polynomial R`).
2. **Local-ring minimal generating cardinality & residue-span lifting
   (`nakayama_local_min_gen_eq_finrank`):** over Mathlib's `[IsLocalRing R]` with maximal ideal
   `𝔪 := IsLocalRing.maximalIdeal R` and Mathlib's canonical `(R ⧸ 𝔪)`-module structure on
   `M ⧸ (𝔪 • ⊤)`, a finite tuple `v : Fin k → M` spans `M` over `R` iff `mk ∘ v` spans
   `M ⧸ (𝔪 • ⊤)` over `R ⧸ 𝔪`, and `d = Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` is the exact
   minimum cardinality of an `R`-generating tuple.
3. **Uniform module Krull intersection (`krull_module_intersection_eq`):** over any Noetherian
   commutative ring `R`, ideal `I`, and finitely generated `R`-module `M`,
   `⨅ n, I ^ n • ⊤ = {m | ∃ a ∈ I, (1 - a) • m = 0}`, witnessed by a single uniform element
   `a ∈ I` satisfying `∀ m : M, m ∈ ⨅ n, I ^ n • ⊤ ↔ (1 - a) • m = 0`.
4. **General non-reduced Artinian local-CRT structure (`artinian_structure_crt_local_decomp`) and
   all-characteristic witnesses (`artinian_structure_zmod72_and_poly_examples`):** canonical
   decomposition `R ≃+* ∀ i : Fin s, R ⧸ (𝔪 i ^ k)` of any `[IsArtinianRing R]` (including
   non-reduced and subsingleton rings) into `[IsArtinianRing]` and `[IsLocalRing]` factors indexed
   by the distinct maximal ideals of `R`, together with concrete non-local, non-reduced Artinian
   decompositions for `ZMod 72 ≃+* ZMod 8 × ZMod 9` and
   `K[X] ⧸ (X ^ 2 * (X - 1) ^ 3) ≃ₐ[K] (K[X] ⧸ (X ^ 2)) × (K[X] ⧸ ((X - 1) ^ 3))` over every
   field `K`.

## Relationship to Mathlib and Sibling Modules

Every statement and proof builds directly on Mathlib's canonical predicates (`IsLocalRing`,
`IsArtinianRing`, `Ring.jacobson`, `nilradical`, `Module.length`, and the built-in
`Module (R ⧸ I) (M ⧸ (I • ⊤))` instance from `Mathlib.Algebra.Module.Torsion.Basic`):

* `vasconcelos_surjective_endomorphism_bijective` strengthens
  `OrzechProperty.bijective_of_surjective_endomorphism` (`Mathlib.RingTheory.OrzechProperty`) by
  exhibiting an explicit two-sided polynomial inverse `Polynomial.aeval f q`, proved directly from
  Mathlib's Cayley–Hamilton theorem for finitely generated modules
  `LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero`
  (`Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap`) applied to `LinearMap.id` over `Polynomial R`.
* Mathlib's `IsLocalRing.spanFinrank_eq_finrank_quotient`
  (`Mathlib.Algebra.Module.SpanRankOperations`) equates `(⊤ : Submodule R M).spanFinrank` with
  `Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` via `TensorProduct` base change; here
  `nakayama_local_min_gen_eq_finrank` gives the `TensorProduct`-free `Fin k`-tuple residue-span
  lift equivalence (`span R (range v) = ⊤ ↔ span (R ⧸ 𝔪) (range (mk ∘ v)) = ⊤`) alongside explicit
  `Fin d` upper and lower generating-tuple bounds directly from `Mathlib.RingTheory.Nakayama`.
* `krull_module_intersection_eq` strengthens Mathlib's pointwise
  `Ideal.mem_iInf_smul_pow_eq_bot_iff` (`Mathlib.RingTheory.Filtration`) with a single uniform
  element `a ∈ I` annihilating `⨅ n, I ^ n • ⊤` via `1 - a`, generalizing the ring-level (`M := R`)
  theorem `Cslib.RingTheory.NoetherLaskerKrull.krull_intersection_mem_iInf_pow_iff` in
  `CslibFrontier.Foundations.RingTheory.NoetherNormalizationCohenSeidenbergAndLaskerNoether`.
* `artinian_structure_crt_local_decomp` extends Mathlib's reduced `IsArtinianRing.equivPi` and
  nilradical-quotient `IsArtinianRing.quotNilradicalPowEquivPi`
  (`Mathlib.RingTheory.Artinian.Module`) via `IsArtinianRing.isNilpotent_jacobson` /
  `IsArtinianRing.isNilpotent_nilradical` (`Mathlib.RingTheory.Artinian.Ring`) and
  `Ideal.quotientInfRingEquivPiQuotient` to an unconditional isomorphism
  `R ≃+* ∀ i : Fin s, R ⧸ (𝔪 i ^ k)` with certified `IsArtinianRing` and `IsLocalRing` factors.

## Main results

* `Cslib.RingTheory.VasconcelosKrullAndArtinian.vasconcelos_surjective_endomorphism_bijective`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.nakayama_local_min_gen_eq_finrank`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.krull_module_intersection_eq`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.artinian_structure_crt_local_decomp`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.artinian_structure_zmod72_and_poly_examples`

## References

* W. Krull, *Primidealketten in allgemeinen Ringbereichen*, Sitzungsber. Heidelb. Akad. Wiss.
  Math.-Natur. Kl. (1928), 7. Abh., 3–14, and *Dimensionstheorie in Stellenringen*, J. Reine
  Angew. Math. 179 (1938), 204–226.
* T. Nakayama, *A remark on finitely generated modules*, Nagoya Math. J. 3 (1951), 139–140.
* D. Rees, *Two classical theorems of ideal theory*, Proc. Cambridge Philos. Soc. 52 (1956),
  no. 1, 155–157.
* W. V. Vasconcelos, *On finitely generated flat modules*, Trans. Amer. Math. Soc. 138 (1969),
  505–512 (Prop. 1.2, p. 506).
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison–Wesley
  (1969), Props. 2.4, 2.6, 2.8, Thm. 8.7, and Cor. 10.18.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press (1989), Thms. 2.1, 2.3, and 8.4.
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists CategoryTheory.Category

namespace Cslib.RingTheory.VasconcelosKrullAndArtinian

universe u v

/-! ### 1. Vasconcelos's surjective-endomorphism theorem and local minimal generators -/

/-- **W. V. Vasconcelos's Surjective Endomorphism Theorem (1969, Prop. 1.2):** over every
commutative ring `R`, every surjective `R`-linear endomorphism `f : M →ₗ[R] M` of a finitely
generated `R`-module `M` is bijective, with an explicit two-sided `R`-linear inverse of the form
`Polynomial.aeval f q` (`q : Polynomial R`). -/
theorem vasconcelos_surjective_endomorphism_bijective {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {f : M →ₗ[R] M}
    (hf : Function.Surjective f) :
    Function.Bijective f ∧
      ∃ q : Polynomial R,
        f.comp (Polynomial.aeval f q) = LinearMap.id ∧
          (Polynomial.aeval f q).comp f = LinearMap.id := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have : Subsingleton M := Module.subsingleton R M
    exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, hf⟩, 0,
      LinearMap.ext fun _ => Subsingleton.elim _ _, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · let : Module (Polynomial R) M := Module.compHom M (Polynomial.aeval f).toRingHom
    have : IsScalarTower R (Polynomial R) M := IsScalarTower.of_algebraMap_smul fun r m => by
      change Polynomial.aeval f (Polynomial.C r) m = r • m
      rw [Polynomial.aeval_C, Module.algebraMap_end_apply]
    have : Module.Finite (Polynomial R) M := Module.Finite.of_restrictScalars_finite R _ M
    let J : Ideal (Polynomial R) := Ideal.span ({Polynomial.X} : Set (Polynomial R))
    have hrange : LinearMap.range (LinearMap.id : Module.End (Polynomial R) M) ≤
        J • (⊤ : Submodule (Polynomial R) M) := by
      rintro m -
      obtain ⟨m', hm'⟩ := hf m
      have hx : (Polynomial.X : Polynomial R) • m' = m := by
        change Polynomial.aeval f Polynomial.X m' = m
        rw [Polynomial.aeval_X, hm']
      exact hx ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
    obtain ⟨p, hmon, _, hcoeff, haev⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
        (Polynomial R) (LinearMap.id : Module.End (Polynomial R) M) J hrange
    let a : Polynomial R := -(∑ k ∈ Finset.range p.natDegree, p.coeff k)
    have haJ : a ∈ J := J.neg_mem (J.sum_mem fun k hk =>
      Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)) (hcoeff k))
    have hann : ∀ m : M, (1 - a) • m = 0 := fun m => by
      have heval :
          Polynomial.aeval (LinearMap.id : Module.End (Polynomial R) M) p m = p.eval 1 • m := by
        change Polynomial.aeval (1 : Module.End (Polynomial R) M) p m = p.eval 1 • m
        simp [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_smul]
      have hpe : p.eval 1 = 1 - a := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, sub_neg_eq_add, add_comm,
          ← Polynomial.leadingCoeff, hmon.leadingCoeff]
        simp only [one_pow, mul_one]
      rw [← hpe, ← heval, haev, LinearMap.zero_apply]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp haJ
    have hfg : f.comp (Polynomial.aeval f q) = LinearMap.id := LinearMap.ext fun m => by
      have h0 := hann m
      change Polynomial.aeval f (1 - a) m = 0 at h0
      rw [hq, map_sub, map_one, map_mul, Polynomial.aeval_X, LinearMap.sub_apply,
        one_apply_eq_self, mul_apply_eq_comp, sub_eq_zero] at h0
      exact h0.symm
    have hgf : (Polynomial.aeval f q).comp f = LinearMap.id := LinearMap.ext fun m => by
      have h0 := hann m
      change Polynomial.aeval f (1 - a) m = 0 at h0
      rw [hq, mul_comm, map_sub, map_one, map_mul, Polynomial.aeval_X, LinearMap.sub_apply,
        one_apply_eq_self, mul_apply_eq_comp, sub_eq_zero] at h0
      exact h0.symm
    refine ⟨⟨fun x y hxy => ?_, hf⟩, q, hfg, hgf⟩
    have hx := LinearMap.congr_fun hgf x
    have hy := LinearMap.congr_fun hgf y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]

/-- **Nakayama Minimal Generating Cardinality over Local Rings:** for a commutative local ring `R`
with maximal ideal `𝔪 := IsLocalRing.maximalIdeal R` and a finitely generated `R`-module `M`, a
finite tuple `v : Fin k → M` spans `M` over `R` iff `mk ∘ v` spans `M ⧸ (𝔪 • ⊤)` over `R ⧸ 𝔪`
(under Mathlib's canonical `Module (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` instance); hence
`d = Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` is the exact minimum size of an `R`-generating tuple. -/
theorem nakayama_local_min_gen_eq_finrank (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
    let d : ℕ := Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule R M)))
    (∀ {k : ℕ} (v : Fin k → M),
      Submodule.span R (Set.range v) = ⊤ ↔
        Submodule.span (R ⧸ 𝔪)
          (Set.range (Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule R M)) ∘ v)) = ⊤) ∧
      (∃ v : Fin d → M, Submodule.span R (Set.range v) = ⊤) ∧
      ∀ k : ℕ, (∃ v : Fin k → M, Submodule.span R (Set.range v) = ⊤) → d ≤ k := by
  let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
  let K : Submodule R M := 𝔪 • (⊤ : Submodule R M)
  have hspan : ∀ {k : ℕ} (v : Fin k → M),
      Submodule.span R (Set.range v) = ⊤ ↔
        Submodule.span (R ⧸ 𝔪)
          (Set.range (Submodule.Quotient.mk (p := K) ∘ v)) = ⊤ := fun v => by
    have hmap : (Submodule.span R (Set.range v)).map K.mkQ =
        (Submodule.span (R ⧸ 𝔪)
          (Set.range (Submodule.Quotient.mk (p := K) ∘ v))).restrictScalars R := by
      rw [Submodule.restrictScalars_span R (R ⧸ 𝔪) Ideal.Quotient.mk_surjective,
        Submodule.map_span, Set.range_comp]
      rfl
    constructor
    · intro hv
      refine eq_top_iff.mpr fun q _ => ?_
      obtain ⟨m, rfl⟩ := K.mkQ_surjective q
      have hmem : K.mkQ m ∈ (Submodule.span R (Set.range v)).map K.mkQ := by
        rw [hv]
        exact ⟨m, trivial, rfl⟩
      rw [hmap] at hmem
      exact hmem
    · intro hq
      refine top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge fun m _ => ?_)
      have hm1 : K.mkQ m ∈ (Submodule.span R (Set.range v)).map K.mkQ := by
        rw [hmap]
        change K.mkQ m ∈ Submodule.span (R ⧸ 𝔪) _
        rw [hq]
        trivial
      obtain ⟨w, hw, hwm⟩ := hm1
      have hdiff : m - w ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hwm.symm
      rw [show m = w + (m - w) by abel]
      exact Submodule.add_mem_sup hw hdiff
  have : Module.Finite (R ⧸ 𝔪) (M ⧸ K) := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
    exact Module.Finite.of_fg_top ((hspan g).mp hg ▸ Submodule.fg_span (Set.finite_range _))
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  refine ⟨hspan, ?_, ?_⟩
  · let b := Module.finBasis (R ⧸ 𝔪) (M ⧸ K)
    choose v hv using fun i => Submodule.Quotient.mk_surjective K (b i)
    exact ⟨v, (hspan v).mpr <| by
      rw [show Submodule.Quotient.mk (p := K) ∘ v = b from funext hv]
      exact b.span_eq⟩
  · rintro k ⟨v, hv⟩
    have hLsurj : Function.Surjective
        (Fintype.linearCombination (R ⧸ 𝔪) (Submodule.Quotient.mk (p := K) ∘ v)) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, (hspan v).mp hv]
    simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hLsurj

/-! ### 2. W. Krull's (1928/1938) uniform module intersection theorem -/

/-- **W. Krull's Uniform Module Intersection Identity (1928/1938; Rees 1956):** for every Noetherian
commutative ring `R`, ideal `I : Ideal R`, and finitely generated `R`-module `M`,
`⨅ n : ℕ, I ^ n • ⊤ = {m : M | ∃ a ∈ I, (1 - a) • m = 0}`, with a single uniform element `a ∈ I`
satisfying `∀ m : M, m ∈ ⨅ n : ℕ, I ^ n • ⊤ ↔ (1 - a) • m = 0`. -/
theorem krull_module_intersection_eq {R : Type u} {M : Type v} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R) :
    (((⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)) : Submodule R M) : Set M) =
        {m : M | ∃ a : R, a ∈ I ∧ (1 - a) • m = 0} ∧
      ∃ a : R, a ∈ I ∧ ∀ m : M,
        m ∈ (⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)) ↔ (1 - a) • m = 0 := by
  let E : Submodule R M := ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)
  have hpt : ∀ m : M, m ∈ E ↔ ∃ b : R, b ∈ I ∧ (1 - b) • m = 0 := fun m => by
    rw [I.mem_iInf_smul_pow_eq_bot_iff m]
    exact ⟨fun ⟨⟨b, hb⟩, hbm⟩ => ⟨b, hb, by rw [sub_smul, one_smul, hbm, sub_self]⟩,
      fun ⟨b, hb, hbm⟩ => ⟨⟨b, hb⟩, by
        rw [sub_smul, one_smul, sub_eq_zero] at hbm
        exact hbm.symm⟩⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I E
  have hE_le : E ≤ I • E := by
    have h := hk (k + 1) (Nat.le_succ k)
    rw [inf_eq_right.mpr (iInf_le (fun n => I ^ n • (⊤ : Submodule R M)) (k + 1)),
      inf_eq_right.mpr (iInf_le (fun n => I ^ n • (⊤ : Submodule R M)) k),
      Nat.add_sub_cancel_left, pow_one] at h
    exact le_of_eq h
  obtain ⟨a, ha, ha_fix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I E
    (IsNoetherian.noetherian E) hE_le
  exact ⟨Set.ext hpt, a, ha, fun m =>
    ⟨fun hm => by rw [sub_smul, one_smul, ha_fix m hm, sub_self],
      fun hm => (hpt m).mpr ⟨a, ha, hm⟩⟩⟩

/-! ### 3. Commutative Artinian local-CRT structure and all-characteristic decompositions -/

/-- **Commutative Artinian Structure Theorem (Canonical CRT Local-Ring Decomposition):**
every commutative Artinian ring `R` decomposes canonically via `r ↦ (r mod 𝔪 i ^ k)_i` into a
finite product `∀ i : Fin s, R ⧸ (𝔪 i ^ k)` of commutative Artinian local rings indexed by the `s`
distinct maximal ideals of `R` (`s = 0 ↔ Subsingleton R`), with `Ring.jacobson R ^ k = ⊥` and
`nilradical R ^ k = ⊥` for some `k ≥ 1`. -/
theorem artinian_structure_crt_local_decomp (R : Type u) [CommRing R] [IsArtinianRing R] :
    ∃ (s k : ℕ) (𝔪 : Fin s → Ideal R) (e : R ≃+* (∀ i : Fin s, R ⧸ (𝔪 i ^ k))),
      1 ≤ k ∧
        Function.Injective 𝔪 ∧
        Set.range 𝔪 = {M : Ideal R | M.IsMaximal} ∧
        (s = 0 ↔ Subsingleton R) ∧
        Ring.jacobson R ^ k = ⊥ ∧
        nilradical R ^ k = ⊥ ∧
        (∀ i : Fin s, IsArtinianRing (R ⧸ (𝔪 i ^ k)) ∧ IsLocalRing (R ⧸ (𝔪 i ^ k))) ∧
        ∀ r : R, ∀ i : Fin s, e r i = Ideal.Quotient.mk (𝔪 i ^ k) r := by
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  let s : ℕ := Fintype.card (MaximalSpectrum R)
  let σ : Fin s ≃ MaximalSpectrum R := (Fintype.equivFin (MaximalSpectrum R)).symm
  let 𝔪 : Fin s → Ideal R := fun i => (σ i).asIdeal
  obtain ⟨k₀, hk₀⟩ := IsArtinianRing.isNilpotent_jacobson R
  let k : ℕ := k₀ + 1
  have hk1 : 1 ≤ k := Nat.succ_pos k₀
  have hJk : Ring.jacobson R ^ k = ⊥ := by rw [pow_succ, hk₀, zero_mul, Ideal.zero_eq_bot]
  have hNk : nilradical R ^ k = ⊥ := by
    rw [nilradical, Ideal.zero_eq_bot, ← IsArtinianRing.jacobson_eq_radical, Ideal.jacobson_bot,
      hJk]
  have h𝔪_max : ∀ i : Fin s, (𝔪 i).IsMaximal := fun i => (σ i).isMaximal
  have hrange : Set.range 𝔪 = {M : Ideal R | M.IsMaximal} := Set.ext fun M =>
    ⟨fun ⟨i, hi⟩ => hi ▸ h𝔪_max i,
      fun hM => ⟨σ.symm ⟨M, hM⟩, congrArg MaximalSpectrum.asIdeal (σ.apply_symm_apply ⟨M, hM⟩)⟩⟩
  have hs0 : s = 0 ↔ Subsingleton R := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun hempty => ?_, fun hsub => ⟨fun M => M.isMaximal.ne_top (Subsingleton.elim _ ⊤)⟩⟩
    by_contra hns
    have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hns
    obtain ⟨M, hM⟩ := Ideal.exists_maximal R
    exact hempty.false ⟨M, hM⟩
  let e : R ≃+* (∀ i : Fin s, R ⧸ (𝔪 i ^ k)) :=
    (RingEquiv.quotientBot R).symm.trans <|
      (Ideal.quotEquivOfEq hNk.symm).trans <|
        (IsArtinianRing.quotNilradicalPowEquivPi R k).toRingEquiv.trans
          (RingEquiv.piCongrLeft' (fun I : MaximalSpectrum R => R ⧸ I.asIdeal ^ k) σ.symm)
  refine ⟨s, k, 𝔪, e, hk1, fun i j hij => σ.injective (MaximalSpectrum.ext hij), hrange, hs0, hJk,
    hNk, fun i => ⟨Ideal.Quotient.mk_surjective.isArtinianRing, ?_⟩, fun _ _ => rfl⟩
  have hpow_le : 𝔪 i ^ k ≤ 𝔪 i := Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp hk1)
  let mk := Ideal.Quotient.mk (𝔪 i ^ k)
  refine IsLocalRing.of_unique_max_ideal ⟨(𝔪 i).map mk, ?_, ?_⟩
  · have hcomap : ((𝔪 i).map mk).comap mk = 𝔪 i := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hpow_le]
    dsimp only
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => (h𝔪_max i).ne_top ((Ideal.eq_top_iff_one _).mpr (hcomap ▸ h1)),
      fun J q hle hq hqJ => ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have htop : J.comap mk = ⊤ := by
      by_contra hJne
      have heq := (h𝔪_max i).eq_of_le hJne (hcomap.symm.le.trans (Ideal.comap_mono hle))
      exact hq (Ideal.mem_map_of_mem _ (heq ▸ hqJ))
    simpa only [Ideal.mem_comap, map_one] using (htop ▸ Submodule.mem_top : (1 : R) ∈ J.comap mk)
  · intro Q hQ
    have hPmax : (Q.comap mk).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hle : 𝔪 i ^ k ≤ Q.comap mk := fun r hr => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact Q.zero_mem
    have heq := (h𝔪_max i).eq_of_le hPmax.ne_top (hPmax.isPrime.le_of_pow_le hle)
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q, ← heq]

/-! #### Principal-nilpotent local ring and product helpers for concrete examples -/

private lemma local_principal_nilpotent_structure {R : Type u} [CommRing R]
    (π : R) (e : ℕ) (he : 1 ≤ e) (hzero : π ^ e = 0) (hne : π ^ (e - 1) ≠ 0)
    (hdich : ∀ x : R, IsUnit x ∨ ∃ y : R, x = π * y) :
    IsArtinianRing R ∧ IsLocalRing R ∧ Module.length R R = e ∧
      Ring.jacobson R = Ideal.span ({π} : Set R) := by
  have : Nontrivial R := ⟨⟨π ^ (e - 1), 0, hne⟩⟩
  have hdesc : ∀ (d j : ℕ) (x : R), j + d = e → x ≠ 0 →
      (∃ y : R, x = π ^ j * y) → ∃ (m : ℕ) (u : R), m < e ∧ IsUnit u ∧ x = u * π ^ m := by
    intro d
    induction d with
    | zero =>
      rintro j x hj hx ⟨y, rfl⟩
      rw [show j = e by omega, hzero, zero_mul] at hx
      exact False.elim (hx rfl)
    | succ d ih =>
      rintro j x hj hx ⟨y, rfl⟩
      rcases hdich y with hyu | ⟨z, rfl⟩
      · exact ⟨j, y, by omega, hyu, mul_comm (π ^ j) y⟩
      · exact ih (j + 1) _ (by omega) hx ⟨z, by rw [pow_succ, mul_assoc]⟩
  have hfactor (x : R) (hx : x ≠ 0) : ∃ (m : ℕ) (u : R), m < e ∧ IsUnit u ∧ x = u * π ^ m :=
    hdesc e 0 x (by omega) hx ⟨x, by rw [pow_zero, one_mul]⟩
  have hIdeal_eq : ∀ I : Ideal R, ∃ j : ℕ, j ≤ e ∧ I = Ideal.span ({π ^ j} : Set R) := fun I => by
    by_cases hbot : I = ⊥
    · exact ⟨e, le_rfl, by rw [hbot, hzero, Ideal.span_singleton_zero]⟩
    · have hmem_pow : ∀ x ∈ I, x ≠ 0 → ∃ m < e, π ^ m ∈ I ∧
          ∃ u : Rˣ, x = (u : R) * π ^ m := fun x hxI hx0 => by
        obtain ⟨m, _, hme, ⟨u, rfl⟩, hxu⟩ := hfactor x hx0
        refine ⟨m, hme, ?_, u, hxu⟩
        have h1 : (u⁻¹ : Rˣ) * x ∈ I := I.mul_mem_left _ hxI
        rw [hxu] at h1
        simpa only [Units.inv_mul_cancel_left] using h1
      have hneI : Set.Nonempty {j : ℕ | j < e ∧ π ^ j ∈ I} := by
        obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨m, hme, hpm, _⟩ := hmem_pow x hxI hx0
        exact ⟨m, hme, hpm⟩
      let j₀ := WellFounded.min Nat.lt_wfRel.wf _ hneI
      have hj₀ := WellFounded.min_mem Nat.lt_wfRel.wf _ hneI
      refine ⟨j₀, hj₀.1.le, le_antisymm (fun x hxI => ?_)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj₀.2))⟩
      by_cases hx0 : x = 0
      · exact hx0 ▸ Submodule.zero_mem _
      · obtain ⟨m, hme, hpm, u, hxu⟩ := hmem_pow x hxI hx0
        have hjm : j₀ ≤ m :=
          not_lt.mp (WellFounded.not_lt_min Nat.lt_wfRel.wf {j : ℕ | j < e ∧ π ^ j ∈ I}
            ⟨hme, hpm⟩)
        rw [Ideal.mem_span_singleton, hxu, show m = j₀ + (m - j₀) by omega, pow_add]
        exact ⟨(u : R) * π ^ (m - j₀), by ring⟩
  have hpow_le_iff : ∀ a b : ℕ, a ≤ e → b ≤ e →
      (Ideal.span ({π ^ b} : Set R) ≤ Ideal.span ({π ^ a} : Set R) ↔ a ≤ b) := fun a b ha hb => by
    constructor
    · intro hle
      by_contra hlt
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
      apply hne
      calc π ^ (e - 1) = π ^ b * π ^ (e - 1 - b) := by
            rw [← pow_add, show b + (e - 1 - b) = e - 1 by omega]
        _ = (π ^ a * π ^ (e - 1 - b)) * r := by
            rw [hr]
            ring
        _ = π ^ (a + (e - 1 - b)) * r := by rw [← pow_add]
        _ = π ^ e * π ^ (a + (e - 1 - b) - e) * r := by
            rw [← pow_add, show e + (a + (e - 1 - b) - e) = a + (e - 1 - b) by omega]
        _ = 0 := by rw [hzero, zero_mul, zero_mul]
    · intro hab
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
        ⟨π ^ (b - a), by rw [← pow_add, show a + (b - a) = b by omega]⟩))
  let cs : CompositionSeries (Submodule R R) :=
    { length := e
      toFun := fun i : Fin (e + 1) => Ideal.span ({π ^ (e - i.val)} : Set R)
      step := fun i => by
        change Ideal.span ({π ^ (e - i.val)} : Set R) ⋖
          Ideal.span ({π ^ (e - (i.val + 1))} : Set R)
        rw [covBy_iff_lt_and_eq_or_eq]
        refine ⟨lt_of_le_of_ne ((hpow_le_iff _ _ (by omega) (by omega)).mpr (by omega))
          (fun heq => ?_), fun W hW1 hW2 => ?_⟩
        · have := (hpow_le_iff _ _ (by omega) (by omega)).mp heq.ge
          omega
        · obtain ⟨j, hje, rfl⟩ := hIdeal_eq W
          have h1 := (hpow_le_iff _ _ hje (by omega)).mp hW1
          have h2 := (hpow_le_iff _ _ (by omega) hje).mp hW2
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (by rw [show j = e - (i.val + 1) by omega]) }
  have hhead : cs.head = ⊥ := by
    change Ideal.span ({π ^ (e - 0)} : Set R) = ⊥
    rw [Nat.sub_zero, hzero, Ideal.span_singleton_zero]
  have hlast : cs.last = ⊤ := by
    change Ideal.span ({π ^ (e - e)} : Set R) = ⊤
    rw [Nat.sub_self, pow_zero, Ideal.span_singleton_one]
  have hFL : IsFiniteLength R R := isFiniteLength_of_exists_compositionSeries ⟨cs, hhead, hlast⟩
  have hLoc : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x =>
    (hdich x).imp_right fun ⟨y, hy⟩ =>
      hy ▸ IsNilpotent.isUnit_one_sub ⟨e, by rw [mul_pow, hzero, zero_mul]⟩
  have : IsLocalRing R := hLoc
  have hJac : Ring.jacobson R = Ideal.span ({π} : Set R) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
    exact ⟨fun hnu => (hdich x).resolve_left hnu, fun ⟨y, hy⟩ hu =>
      not_isUnit_zero <| by
        rw [← zero_mul (y ^ e), ← hzero, ← mul_pow, ← hy]
        exact hu.pow e⟩
  exact ⟨(isFiniteLength_iff_isNoetherian_isArtinian.mp hFL).2, hLoc,
    (Module.length_compositionSeries cs hhead hlast).symm, hJac⟩

private lemma poly_linear_pow_quotient_structure {K : Type u} [Field K] (a : K) (e : ℕ)
    (he : 1 ≤ e) :
    let p : Polynomial K := (Polynomial.X - Polynomial.C a) ^ e
    let Q := Polynomial K ⧸ Ideal.span ({p} : Set (Polynomial K))
    IsArtinianRing Q ∧ IsLocalRing Q ∧ Module.length Q Q = e ∧
      Ring.jacobson Q =
        Ideal.span ({Ideal.Quotient.mk _ (Polynomial.X - Polynomial.C a)} : Set Q) := by
  intro p Q
  let π : Q := Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial K)))
    (Polynomial.X - Polynomial.C a)
  have hzero : π ^ e = 0 := by
    change Ideal.Quotient.mk _ ((Polynomial.X - Polynomial.C a) ^ e) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hne : π ^ (e - 1) ≠ 0 := by
    change Ideal.Quotient.mk _ ((Polynomial.X - Polynomial.C a) ^ (e - 1)) ≠ 0
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h0 =>
      ((Polynomial.monic_X_sub_C a).pow (e - 1)).ne_zero (by simpa [h0] using hq)
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C a).pow e).ne_zero hq0,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  refine local_principal_nilpotent_structure π e he hzero hne fun x => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, hg⟩ : (Polynomial.X - Polynomial.C a) ∣ (f - Polynomial.C (f.eval a)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
      sub_self]
  have hf : f = Polynomial.C (f.eval a) + (Polynomial.X - Polynomial.C a) * g := by
    rw [← hg]
    ring
  by_cases h0 : f.eval a = 0
  · exact Or.inr ⟨Ideal.Quotient.mk _ g, by rw [hf, h0, map_zero, zero_add, map_mul]⟩
  · left
    let c : K := f.eval a
    let t : Q := π * Ideal.Quotient.mk _ (Polynomial.C c⁻¹ * g)
    have hmk : Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial K))) f =
        Ideal.Quotient.mk _ (Polynomial.C c) * (1 + t) := by
      rw [hf, map_add, mul_add, mul_one]
      congr 1
      simp only [t, π, ← map_mul]
      congr 1
      rw [mul_left_comm (Polynomial.C c), ← mul_assoc (Polynomial.C c), ← Polynomial.C_mul,
        mul_inv_cancel₀ h0, map_one, one_mul]
    rw [hmk]
    refine IsUnit.mul (isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ (Polynomial.C c⁻¹), by
      rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ h0, map_one, map_one]⟩)
      (IsNilpotent.isUnit_one_add ⟨e, by rw [mul_pow, hzero, zero_mul]⟩)

private lemma length_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  let o : Submodule R R ≃o Submodule S S :=
    { toFun := Ideal.map e.toRingHom
      invFun := Ideal.comap e.toRingHom
      left_inv := fun I => Ideal.comap_map_of_bijective e.toRingHom e.bijective
      right_inv := fun I => Ideal.map_comap_of_surjective e.toRingHom e.surjective I
      map_rel_iff' := fun {I J} =>
        ⟨fun h => by
          rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := I),
            ← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)]
          exact Ideal.comap_mono h,
         fun h => Ideal.map_mono h⟩ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso o

private lemma length_prod_ring {A B : Type u} [CommRing A] [CommRing B] :
    Module.length (A × B) (A × B) = Module.length A A + Module.length B B := by
  let algA : Algebra (A × B) A := RingHom.toAlgebra (RingHom.fst A B)
  let algB : Algebra (A × B) B := RingHom.toAlgebra (RingHom.snd A B)
  let : IsScalarTower (A × B) A A := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (A × B) B B := IsScalarTower.of_algebraMap_eq' rfl
  let f : A →ₗ[A × B] A × B :=
    { toFun := fun a => (a, 0)
      map_add' := fun _ _ => by simp only [Prod.mk_add_mk, add_zero]
      map_smul' := fun p a => by
        change (p.1 * a, 0) = (p.1 * a, p.2 * 0)
        simp only [mul_zero] }
  let g : A × B →ₗ[A × B] B :=
    { toFun := fun p => p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex : Function.Exact f g := fun p =>
    ⟨fun hp => ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨_, ha⟩ => congrArg Prod.snd ha.symm⟩
  rw [Module.length_eq_add_of_exact f g (fun _ _ h => congrArg Prod.fst h) Prod.snd_surjective hex,
    Module.length_eq_of_surjective (S := A × B) (R := A) (M := A) Prod.fst_surjective,
    Module.length_eq_of_surjective (S := A × B) (R := B) (M := B) Prod.snd_surjective]

private lemma not_isLocalRing_of_ringEquiv_prod {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Nontrivial A] [Nontrivial B] (e : R ≃+* A × B) : ¬ IsLocalRing R := fun hloc => by
  have : IsLocalRing (A × B) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hsum : ((1 : A), (0 : B)) + ((0 : A), (1 : B)) = 1 := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add, Prod.fst_one, Prod.snd_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu1 | hu2
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu1).2
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu2).1

private lemma mem_jacobson_prod_iff {A B : Type u} [CommRing A] [CommRing B] (x : A × B) :
    x ∈ Ring.jacobson (A × B) ↔ x.1 ∈ Ring.jacobson A ∧ x.2 ∈ Ring.jacobson B := by
  simp only [Ring.mem_jacobson_iff, Prod.forall, Prod.isUnit_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_one, Prod.snd_one, Prod.fst_mul, Prod.snd_mul]
  exact ⟨fun h => ⟨fun a => (h a 0).1, fun b => (h 0 b).2⟩, fun h a b => ⟨h.1 a, h.2 b⟩⟩

private lemma mem_jacobson_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) : x ∈ Ring.jacobson R ↔ e x ∈ Ring.jacobson S := by
  simp only [Ring.mem_jacobson_iff]
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · simpa only [map_add, map_one, map_mul, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      using (h (e.symm y)).map e.toRingHom
  · simpa only [map_add, map_one, map_mul, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
      using (h (e y)).map e.symm.toRingHom

/-- **Concrete Non-Reduced Artinian Decompositions (`ZMod 72` and `K[X] ⧸ (X ^ 2 * (X - 1) ^ 3)`):**
`ZMod 72 ≃+* ZMod 8 × ZMod 9` is Artinian and non-local, with Artinian local factors of lengths
`3 + 2 = 5`, `Ring.jacobson (ZMod 72) = span {6}`, `J ^ 2 ≠ ⊥`, and `J ^ 3 = ⊥`; and over every
field `K` (including `ZMod 2` and `ZMod 3`),
`K[X] ⧸ (X ^ 2 * (X - 1) ^ 3) ≃ₐ[K] (K[X] ⧸ (X ^ 2)) × (K[X] ⧸ ((X - 1) ^ 3))` is Artinian and
non-local, with Artinian local factors of lengths `2 + 3 = 5`, `J ^ 2 ≠ ⊥`, and `J ^ 3 = ⊥`. -/
theorem artinian_structure_zmod72_and_poly_examples (K : Type u) [Field K] :
    (Nonempty (ZMod 72 ≃+* ZMod 8 × ZMod 9) ∧
      IsArtinianRing (ZMod 72) ∧ ¬ IsLocalRing (ZMod 72) ∧
      IsArtinianRing (ZMod 8) ∧ IsLocalRing (ZMod 8) ∧
      IsArtinianRing (ZMod 9) ∧ IsLocalRing (ZMod 9) ∧
      Module.length (ZMod 8) (ZMod 8) = 3 ∧
      Module.length (ZMod 9) (ZMod 9) = 2 ∧
      Module.length (ZMod 72) (ZMod 72) = 5 ∧
      Ring.jacobson (ZMod 72) = Ideal.span {(6 : ZMod 72)} ∧
      Ring.jacobson (ZMod 72) ^ 2 ≠ ⊥ ∧
      Ring.jacobson (ZMod 72) ^ 3 = ⊥) ∧
      (let p₀ : Polynomial K := Polynomial.X ^ 2
       let p₁ : Polynomial K := (Polynomial.X - 1) ^ 3
       let Q := Polynomial K ⧸ Ideal.span ({p₀ * p₁} : Set (Polynomial K))
       let Q₀ := Polynomial K ⧸ Ideal.span ({p₀} : Set (Polynomial K))
       let Q₁ := Polynomial K ⧸ Ideal.span ({p₁} : Set (Polynomial K))
       Nonempty (Q ≃ₐ[K] Q₀ × Q₁) ∧
         IsArtinianRing Q ∧ ¬ IsLocalRing Q ∧
         IsArtinianRing Q₀ ∧ IsLocalRing Q₀ ∧
         IsArtinianRing Q₁ ∧ IsLocalRing Q₁ ∧
         Module.length Q₀ Q₀ = 2 ∧
         Module.length Q₁ Q₁ = 3 ∧
         Module.length Q Q = 5 ∧
         Ring.jacobson Q ^ 2 ≠ ⊥ ∧
         Ring.jacobson Q ^ 3 = ⊥) := by
  constructor
  · obtain ⟨hArt8, hLoc8, hLen8, hJac8⟩ := local_principal_nilpotent_structure (2 : ZMod 8) 3
      (by omega) (by decide) (by decide) fun x => by
        by_cases h : x.val % 2 = 0
        · exact Or.inr ⟨(x.val / 2 : ℕ), by
            revert x h
            decide⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨x, by
            revert x h
            decide⟩)
    obtain ⟨hArt9, hLoc9, hLen9, hJac9⟩ := local_principal_nilpotent_structure (3 : ZMod 9) 2
      (by omega) (by decide) (by decide) fun x => by
        by_cases h : x.val % 3 = 0
        · exact Or.inr ⟨(x.val / 3 : ℕ), by
            revert x h
            decide⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨x ^ 5, by
            revert x h
            decide⟩)
    have : IsArtinianRing (ZMod 8) := hArt8
    have : IsArtinianRing (ZMod 9) := hArt9
    have : IsLocalRing (ZMod 8) := hLoc8
    have : IsLocalRing (ZMod 9) := hLoc9
    let e72 : ZMod 72 ≃+* ZMod 8 × ZMod 9 := ZMod.chineseRemainder (by decide : Nat.Coprime 8 9)
    have h6 : e72 (6 : ZMod 72) = (6, 6) := by
      change e72 ((6 : ℕ) : ZMod 72) = (6, 6)
      rw [map_natCast]
      rfl
    have hJ72 : Ring.jacobson (ZMod 72) = Ideal.span ({(6 : ZMod 72)} : Set (ZMod 72)) := by
      ext x
      rw [mem_jacobson_ringEquiv e72, mem_jacobson_prod_iff, hJac8, hJac9,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨e72.symm (3 * a, 2 * b), e72.injective ?_⟩
        rw [map_mul, RingEquiv.apply_symm_apply, h6]
        exact Prod.ext
          (by
            change (e72 x).1 = (6 : ZMod 8) * (3 * a)
            rw [ha, ← mul_assoc, show (6 : ZMod 8) * 3 = 2 by decide])
          (by
            change (e72 x).2 = (6 : ZMod 9) * (2 * b)
            rw [hb, ← mul_assoc, show (6 : ZMod 9) * 2 = 3 by decide])
      · rintro ⟨r, rfl⟩
        rw [map_mul, h6]
        exact ⟨⟨3 * (e72 r).1, by
            change (6 : ZMod 8) * (e72 r).1 = 2 * (3 * (e72 r).1)
            rw [← mul_assoc, show (2 : ZMod 8) * 3 = 6 by decide]⟩,
          ⟨2 * (e72 r).2, by
            change (6 : ZMod 9) * (e72 r).2 = 3 * (2 * (e72 r).2)
            rw [← mul_assoc, show (3 : ZMod 9) * 2 = 6 by decide]⟩⟩
    refine ⟨⟨e72⟩, e72.symm.isArtinianRing, not_isLocalRing_of_ringEquiv_prod e72,
      hArt8, hLoc8, hArt9, hLoc9, hLen8, hLen9,
      by
        rw [length_of_ringEquiv e72, length_prod_ring, hLen8, hLen9]
        rfl, hJ72, ?_, ?_⟩
    · rw [hJ72, Ideal.span_singleton_pow]
      intro hbot
      exact absurd ((Submodule.mem_bot (ZMod 72)).mp (hbot ▸ Ideal.subset_span rfl)) (by decide)
    · rw [hJ72, Ideal.span_singleton_pow, show (6 : ZMod 72) ^ 3 = 0 by decide,
        Ideal.span_singleton_zero]
  · dsimp only
    let p₀ : Polynomial K := Polynomial.X ^ 2
    let p₁ : Polynomial K := (Polynomial.X - 1) ^ 3
    let I₀ : Ideal (Polynomial K) := Ideal.span ({p₀} : Set (Polynomial K))
    let I₁ : Ideal (Polynomial K) := Ideal.span ({p₁} : Set (Polynomial K))
    let Q := Polynomial K ⧸ Ideal.span ({p₀ * p₁} : Set (Polynomial K))
    let Q₀ := Polynomial K ⧸ I₀
    let Q₁ := Polynomial K ⧸ I₁
    have hcop : IsCoprime I₀ I₁ := Ideal.isCoprime_iff_exists.mpr
      ⟨Polynomial.X ^ 2 * (6 - 8 * Polynomial.X + 3 * Polynomial.X ^ 2),
        Ideal.mem_span_singleton.mpr ⟨6 - 8 * Polynomial.X + 3 * Polynomial.X ^ 2, rfl⟩,
        (-(Polynomial.X - 1) ^ 3) * (1 + 3 * Polynomial.X),
        Ideal.mem_span_singleton.mpr ⟨-(1 + 3 * Polynomial.X), by ring⟩, by ring⟩
    let eR : Q ≃+* Q₀ × Q₁ :=
      (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton p₀ p₁).symm).trans
        (Ideal.quotientMulEquivQuotientProd I₀ I₁ hcop)
    let eA : Q ≃ₐ[K] Q₀ × Q₁ := AlgEquiv.ofCommutes eR fun _ => Prod.ext rfl rfl
    obtain ⟨hArt0, hLoc0, hLen0, hJac0⟩ :
        IsArtinianRing Q₀ ∧ IsLocalRing Q₀ ∧ Module.length Q₀ Q₀ = 2 ∧
          Ring.jacobson Q₀ = Ideal.span ({Ideal.Quotient.mk I₀ Polynomial.X} : Set Q₀) := by
      have h0 := poly_linear_pow_quotient_structure (0 : K) 2 (by omega)
      rw [show (Polynomial.X - Polynomial.C (0 : K)) = Polynomial.X by simp] at h0
      exact h0
    obtain ⟨hArt1, hLoc1, hLen1, hJac1⟩ :
        IsArtinianRing Q₁ ∧ IsLocalRing Q₁ ∧ Module.length Q₁ Q₁ = 3 ∧
          Ring.jacobson Q₁ =
            Ideal.span ({Ideal.Quotient.mk I₁ (Polynomial.X - 1)} : Set Q₁) := by
      have h1 := poly_linear_pow_quotient_structure (1 : K) 3 (by omega)
      rw [show (Polynomial.X - Polynomial.C (1 : K)) = Polynomial.X - 1 by simp] at h1
      exact h1
    have : IsArtinianRing Q₀ := hArt0
    have : IsArtinianRing Q₁ := hArt1
    have : IsLocalRing Q₀ := hLoc0
    have : IsLocalRing Q₁ := hLoc1
    let z : Q := Ideal.Quotient.mk _ (Polynomial.X * (Polynomial.X - 1))
    have hJQ : Ring.jacobson Q = Ideal.span ({z} : Set Q) := by
      ext x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [mem_jacobson_ringEquiv eR, mem_jacobson_prod_iff, hJac0, hJac1]
      change Ideal.Quotient.mk I₀ f ∈ Ideal.span {Ideal.Quotient.mk I₀ Polynomial.X} ∧
          Ideal.Quotient.mk I₁ f ∈ Ideal.span {Ideal.Quotient.mk I₁ (Polynomial.X - 1)} ↔
        Ideal.Quotient.mk _ f ∈ Ideal.span {z}
      constructor
      · rintro ⟨h0, h1⟩
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h0
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at ha
        obtain ⟨q₀, hq₀⟩ := ha
        have hXdvd : Polynomial.X ∣ f := ⟨a' + Polynomial.X * q₀, by
          dsimp only [p₀] at hq₀
          linear_combination hq₀⟩
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h1
        obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at hb
        obtain ⟨q₁, hq₁⟩ := hb
        have hX1dvd : (Polynomial.X - 1 : Polynomial K) ∣ f :=
          ⟨b' + (Polynomial.X - 1) ^ 2 * q₁, by
            dsimp only [p₁] at hq₁
            linear_combination hq₁⟩
        have hcopX : IsCoprime (Polynomial.X : Polynomial K) (Polynomial.X - 1) :=
          ⟨1, -1, by ring⟩
        obtain ⟨g, hg⟩ := hcopX.mul_dvd hXdvd hX1dvd
        exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ g, by rw [hg, map_mul]⟩
      · intro hz
        obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hz
        obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective g
        rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at hg
        obtain ⟨q, hq⟩ := hg
        have hf : f = Polynomial.X * (Polynomial.X - 1) * g' + p₀ * p₁ * q := by
          linear_combination hq
        refine ⟨Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk I₀ ((Polynomial.X - 1) * g'), ?_⟩,
          Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk I₁ (Polynomial.X * g'), ?_⟩⟩
        · rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton]
          exact ⟨p₁ * q, by
            rw [hf]
            ring⟩
        · rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton]
          exact ⟨p₀ * q, by
            rw [hf]
            ring⟩
    refine ⟨⟨eA⟩, eR.symm.isArtinianRing, not_isLocalRing_of_ringEquiv_prod eR,
      hArt0, hLoc0, hArt1, hLoc1, hLen0, hLen1,
      by
        rw [length_of_ringEquiv eR, length_prod_ring, hLen0, hLen1]
        rfl, ?_, ?_⟩
    · rw [hJQ, Ideal.span_singleton_pow]
      intro hbot
      have hz2 : z ^ 2 = 0 := (Submodule.mem_bot Q).mp (hbot ▸ Ideal.subset_span rfl)
      change Ideal.Quotient.mk _ ((Polynomial.X * (Polynomial.X - 1)) ^ 2) = 0 at hz2
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz2
      obtain ⟨q, hq⟩ := hz2
      have hX1m : (Polynomial.X - 1 : Polynomial K).Monic := by
        simpa only [map_one] using Polynomial.monic_X_sub_C (1 : K)
      have hdegX1 : (Polynomial.X - 1 : Polynomial K).natDegree = 1 := by
        simpa only [map_one] using Polynomial.natDegree_X_sub_C (1 : K)
      have hne0 : (Polynomial.X * (Polynomial.X - 1) : Polynomial K) ^ 2 ≠ 0 :=
        ((Polynomial.monic_X.mul hX1m).pow 2).ne_zero
      have hq0 : q ≠ 0 := fun h0 => hne0 (by simpa [h0] using hq)
      have hdeg := congrArg Polynomial.natDegree hq
      have hdegL : ((Polynomial.X * (Polynomial.X - 1) : Polynomial K) ^ 2).natDegree = 4 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero hX1m.ne_zero,
          Polynomial.natDegree_X, hdegX1]
      have hdegR : (p₀ * p₁).natDegree = 5 := by
        dsimp only [p₀, p₁]
        rw [Polynomial.natDegree_mul (Polynomial.monic_X.pow 2).ne_zero (hX1m.pow 3).ne_zero,
          Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X, hdegX1]
      have hp01ne : p₀ * p₁ ≠ 0 := ((Polynomial.monic_X.pow 2).mul (hX1m.pow 3)).ne_zero
      rw [Polynomial.natDegree_mul hp01ne hq0, hdegL, hdegR] at hdeg
      omega
    · rw [hJQ, Ideal.span_singleton_pow]
      have hz3 : z ^ 3 = 0 := by
        change Ideal.Quotient.mk _ ((Polynomial.X * (Polynomial.X - 1)) ^ 3) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨Polynomial.X, by
          dsimp [p₀, p₁]
          ring⟩
      rw [hz3, Ideal.span_singleton_zero]

end Cslib.RingTheory.VasconcelosKrullAndArtinian
