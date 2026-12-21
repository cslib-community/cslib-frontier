/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RepresentationTheory.Character

import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurSecond
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Finite-Order Spectral Decomposition and Frobenius Degree Divisibility

Establishes two characteristic-zero algebraic tools built without `Real` or `Complex`:

1. **Finite-order spectral decomposition (`rootsOfUnityFinset`, `finite_order_spectral_decomp`):**
   for any endomorphism `T : V →ₗ[K] V` satisfying `T ^ m = 1` (`1 ≤ m`) over an algebraically
   closed field of characteristic `0`, Lagrange interpolation polynomials on the `m`-th roots of
   unity produce spectral projections decomposing `V` into eigenspaces, expressing `trace T` as the
   multiplicity-weighted root sum, and certifying `T = id` when only the `1`-eigenspace is nonzero.
2. **Frobenius's (1896) degree divisibility theorem (`frobenius_irred_finrank_dvd_card`):**
   for every irreducible representation `ρ` of a finite group `G` over an algebraically closed
   field of characteristic `0`, the normalized central character `|Cl(g)| χ_ρ(g) / dim V` is an
   algebraic integer over `ℤ`, and `Module.finrank K V ∣ Fintype.card G`.

## Main definitions

* `Cslib.RepresentationTheory.CharactersAndMackey.rootsOfUnityFinset`: the finset of `m`-th roots
  of unity in `K`, defined as the distinct roots of `X ^ m - 1`.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.card_rootsOfUnityFinset`,
  `Cslib.RepresentationTheory.CharactersAndMackey.mem_rootsOfUnityFinset`: cardinality and
  membership characterization of `rootsOfUnityFinset K m`.
* `Cslib.RepresentationTheory.CharactersAndMackey.finite_order_spectral_decomp`: eigenspace
  dimension sum, trace formula, and triviality criterion for finite-order linear operators.
* `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_irred_finrank_dvd_card`: central
  character integrality and Frobenius's divisibility `Module.finrank K V ∣ Fintype.card G`.

## Implementation notes

* Central class-sum integrality is proved purely algebraically by applying Cayley–Hamilton
  (`Matrix.aeval_self_charpoly`) to the integer class-multiplication structure-constant matrix `M`.
* Rational integrality `IsIntegral ℤ (|G| / d)` yields `d ∣ |G|` via
  `IsIntegrallyClosed.isIntegral_iff` on `ℚ` without invoking `Real` or `Complex`.

## References

* G. Frobenius, *Über Gruppencharaktere*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1896)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey

open scoped BigOperators Polynomial

universe u v w

/-! ### Roots of unity and finite-order spectral decomposition -/

/-- The finset of `m`-th roots of unity in `K`, i.e., the distinct roots of `X ^ m - 1`. -/
@[expose] noncomputable def rootsOfUnityFinset (K : Type u) [Field K] [DecidableEq K] (m : ℕ) :
    Finset K :=
  ((Polynomial.X : K[X]) ^ m - 1).roots.toFinset

private theorem monic_X_pow_sub_one {K : Type u} [Field K] {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X : K[X]) ^ m - 1).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : K) (by omega : m ≠ 0)

private theorem nodup_roots_X_pow_sub_one {K : Type u} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X : K[X]) ^ m - 1).roots.Nodup := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Polynomial.nodup_roots <| by
    simpa using Polynomial.separable_X_pow_sub_C (1 : K) hmK one_ne_zero

/-- In an algebraically closed field of characteristic `0`, there are `m` distinct `m`-th roots of
unity. -/
theorem card_rootsOfUnityFinset {K : Type u} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
    {m : ℕ} (hm : 1 ≤ m) :
    (rootsOfUnityFinset K m).card = m := by
  dsimp only [rootsOfUnityFinset]
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_X_pow_sub_one (K := K) hm),
    IsAlgClosed.card_roots_eq_natDegree]
  simpa using Polynomial.natDegree_X_pow_sub_C (1 : K) (n := m)

/-- Membership in `rootsOfUnityFinset K m` is equivalent to `μ ^ m = 1`. -/
theorem mem_rootsOfUnityFinset {K : Type u} [Field K] [DecidableEq K] {m : ℕ} (hm : 1 ≤ m)
    (μ : K) :
    μ ∈ rootsOfUnityFinset K m ↔ μ ^ m = 1 := by
  have hP_ne : (Polynomial.X : K[X]) ^ m - 1 ≠ 0 := (monic_X_pow_sub_one (K := K) hm).ne_zero
  rw [rootsOfUnityFinset, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    sub_eq_zero]

/-- If `T v = μ • v`, then `Polynomial.aeval T q v = q.eval μ • v`. -/
private theorem aeval_apply_of_eigenvector {K : Type u} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (μ : K) (v : V) (hTv : T v = μ • v) (q : K[X]) :
    (Polynomial.aeval T q) v = q.eval μ • v := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, Polynomial.eval_add, add_smul]
  | monomial k a =>
    have hpow : (T ^ k) v = μ ^ k • v := by
      induction k with
      | zero => simp [Module.End.one_eq_id]
      | succ k ihk =>
        rw [pow_succ', mul_apply_eq_comp, ihk, map_smul, hTv, smul_smul, mul_comm, pow_succ']
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id,
      mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, hpow, smul_smul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Lagrange interpolation polynomial at `μ` on `rootsOfUnityFinset K m`. -/
private noncomputable def lagrangeRootPoly {K : Type u} [Field K] [DecidableEq K]
    (m : ℕ) (μ : K) : K[X] :=
  ∏ ν ∈ (rootsOfUnityFinset K m).erase μ,
    Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)

private theorem lagrangeRootPoly_eval_self {K : Type u} [Field K] [DecidableEq K]
    {m : ℕ} (μ : K) :
    (lagrangeRootPoly m μ).eval μ = 1 := by
  dsimp only [lagrangeRootPoly]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun ν hν => ?_
  have hne : μ - ν ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hν).left.symm
  simp [hne]

private theorem lagrangeRootPoly_eval_of_ne {K : Type u} [Field K] [DecidableEq K]
    {m : ℕ} {μ ν : K}
    (hν : ν ∈ rootsOfUnityFinset K m) (hne : ν ≠ μ) :
    (lagrangeRootPoly m μ).eval ν = 0 := by
  dsimp only [lagrangeRootPoly]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hν⟩) ?_
  simp

private theorem sum_lagrangeRootPoly_eq_one {K : Type u} [Field K] [DecidableEq K]
    [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 1 ≤ m) :
    (∑ μ ∈ rootsOfUnityFinset K m, lagrangeRootPoly m μ) = 1 := by
  let R_m := rootsOfUnityFinset K m
  have hRm_card : R_m.card = m := card_rootsOfUnityFinset hm
  have hL_deg : ∀ μ ∈ R_m, (lagrangeRootPoly m μ).natDegree < m := by
    intro μ hμ
    dsimp only [lagrangeRootPoly]
    have hle := Polynomial.natDegree_prod_le ((rootsOfUnityFinset K m).erase μ)
      (fun ν => Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν))
    have hterm : ∀ ν ∈ (rootsOfUnityFinset K m).erase μ,
        (Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)).natDegree ≤ 1 := fun ν _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
    have hsum_le : (∑ ν ∈ (rootsOfUnityFinset K m).erase μ,
        (Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)).natDegree) ≤
        ((rootsOfUnityFinset K m).erase μ).card := by
      calc _ ≤ ∑ _ν ∈ (rootsOfUnityFinset K m).erase μ, 1 := Finset.sum_le_sum hterm
        _ = ((rootsOfUnityFinset K m).erase μ).card := by simp
    have hcard_erase : ((rootsOfUnityFinset K m).erase μ).card = m - 1 := by
      rw [Finset.card_erase_of_mem hμ, hRm_card]
    omega
  let Q : K[X] := (∑ μ ∈ R_m, lagrangeRootPoly m μ) - 1
  by_contra hne
  have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr hne
  have hQ_roots : R_m ⊆ Q.roots.toFinset := by
    intro ν hν
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sub, map_sum, map_one, Finset.sum_eq_single ν]
    · exact sub_eq_zero.mpr (lagrangeRootPoly_eval_self ν)
    · intro μ _ hμν
      exact lagrangeRootPoly_eval_of_ne hν hμν.symm
    · intro hnot
      exact absurd hν hnot
  have hcard_le : m ≤ Q.natDegree := by
    calc m = R_m.card := hRm_card.symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hQ_roots
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  have hQ_lt : Q.natDegree < m := by
    have hsum_lt : (∑ μ ∈ R_m, lagrangeRootPoly m μ).natDegree < m := by
      by_cases hs : (∑ μ ∈ R_m, lagrangeRootPoly m μ) = 0
      · rw [hs, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_sum_le R_m (lagrangeRootPoly m)).trans_lt
          ((Finset.sup_lt_iff (by omega : 0 < m)).mpr hL_deg)
    dsimp only [Q]
    rw [sub_eq_add_neg]
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hsum_lt ?_)
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_one]
    omega
  omega

/-- Spectral decomposition of a finite-order endomorphism `T ^ m = 1` over an algebraically closed
field of characteristic `0`: eigenspace dimension sum, trace formula, and triviality criterion. -/
theorem finite_order_spectral_decomp {K : Type u} [Field K] [DecidableEq K] [CharZero K]
    [IsAlgClosed K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {m : ℕ} (hm : 1 ≤ m) (T : V →ₗ[K] V) (hTm : T ^ m = 1) :
    (∀ μ ∈ rootsOfUnityFinset K m, μ ^ m = 1) ∧
    (∑ μ ∈ rootsOfUnityFinset K m,
        Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) = Module.finrank K V) ∧
    (LinearMap.trace K V T =
      ∑ μ ∈ rootsOfUnityFinset K m,
        (Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) : K) * μ) ∧
    ((∀ μ ∈ rootsOfUnityFinset K m,
        μ ≠ 1 → Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) = 0) →
      T = LinearMap.id) := by
  let P : K[X] := (Polynomial.X : K[X]) ^ m - 1
  let R_m : Finset K := rootsOfUnityFinset K m
  have hP_mon : P.Monic := monic_X_pow_sub_one (K := K) hm
  have hP_nodup : P.roots.Nodup := nodup_roots_X_pow_sub_one (K := K) hm
  have hP_prod : (∏ μ ∈ R_m, (Polynomial.X - Polynomial.C μ)) = P := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_mon
      IsAlgClosed.card_roots_eq_natDegree
    have hval : R_m.val = P.roots := by
      dsimp only [R_m, rootsOfUnityFinset]
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hP_nodup]
    change (R_m.val.map fun μ => Polynomial.X - Polynomial.C μ).prod = P
    rw [hval]
    exact h1
  -- Evaluate Lagrange polynomials at `T` to form orthogonal spectral projections `E μ`.
  have hPT : Polynomial.aeval T P = 0 := by
    dsimp only [P]
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, hTm, sub_self]
  let E (μ : K) : V →ₗ[K] V := Polynomial.aeval T (lagrangeRootPoly m μ)
  have hE_sum : (∑ μ ∈ R_m, E μ) = LinearMap.id := by
    have h := congrArg (Polynomial.aeval T) (sum_lagrangeRootPoly_eq_one (K := K) hm)
    rw [map_sum, map_one, Module.End.one_eq_id] at h
    exact h
  have hE_eig : ∀ μ ∈ R_m, (T - μ • LinearMap.id).comp (E μ) = 0 := by
    intro μ hμ
    have hmul : (Polynomial.X - Polynomial.C μ) * lagrangeRootPoly m μ =
        Polynomial.C (∏ ν ∈ R_m.erase μ, (μ - ν)⁻¹) * P := by
      dsimp only [lagrangeRootPoly]
      rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc,
        mul_comm (Polynomial.X - Polynomial.C μ), mul_assoc,
        Finset.mul_prod_erase R_m (fun ν => Polynomial.X - Polynomial.C ν) hμ, hP_prod]
    have h := congrArg (Polynomial.aeval T) hmul
    rw [map_mul, map_mul, hPT, mul_zero, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, Module.End.mul_eq_comp] at h
    exact h
  have hE_mul : ∀ μ ∈ R_m, ∀ ν ∈ R_m, (E μ).comp (E ν) = if μ = ν then E μ else 0 := by
    intro μ _ ν hν
    apply LinearMap.ext
    intro v
    have hTv : T (E ν v) = ν • E ν v := by
      have h0 := LinearMap.congr_fun (hE_eig ν hν) v
      change T (E ν v) - ν • E ν v = 0 at h0
      exact sub_eq_zero.mp h0
    rw [LinearMap.comp_apply, aeval_apply_of_eigenvector T ν (E ν v) hTv (lagrangeRootPoly m μ)]
    by_cases hμν : μ = ν
    · subst hμν
      rw [ite_eq_left rfl, lagrangeRootPoly_eval_self, one_smul]
    · rw [ite_eq_right hμν, lagrangeRootPoly_eval_of_ne hν (Ne.symm hμν), zero_smul,
        LinearMap.zero_apply]
  -- Identify `range (E μ) = ker (T - μ • id)` and construct the eigenspace decomposition `eDec`.
  have hrange_eq_ker : ∀ μ ∈ R_m, LinearMap.range (E μ) = LinearMap.ker (T - μ • LinearMap.id) := by
    intro μ hμ
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (hE_eig μ hμ) v
    · intro v hv
      have hTv : T v = μ • v := by
        have h0 := LinearMap.mem_ker.mp hv
        change T v - μ • v = 0 at h0
        exact sub_eq_zero.mp h0
      refine ⟨v, ?_⟩
      change Polynomial.aeval T (lagrangeRootPoly m μ) v = v
      rw [aeval_apply_of_eigenvector T μ v hTv, lagrangeRootPoly_eval_self, one_smul]
  let eDec : V ≃ₗ[K] (∀ μ : R_m, LinearMap.ker (T - μ.val • LinearMap.id)) :=
    { toFun := fun v μ => ⟨E μ.val v, (hrange_eq_ker μ.val μ.property) ▸ ⟨v, rfl⟩⟩
      invFun := fun f => ∑ μ : R_m, (f μ).val
      map_add' := fun v₁ v₂ => funext fun μ => Subtype.ext (map_add (E μ.val) v₁ v₂)
      map_smul' := fun c v => funext fun μ => Subtype.ext (map_smul (E μ.val) c v)
      left_inv := fun v => by
        dsimp only
        rw [Finset.univ_eq_attach, Finset.sum_attach R_m (fun μ => E μ v), ← LinearMap.sum_apply,
          hE_sum]
        rfl
      right_inv := fun f => funext fun μ => Subtype.ext (by
        dsimp only
        rw [map_sum, Finset.sum_eq_single μ]
        · have hmem : (f μ).val ∈ LinearMap.range (E μ.val) :=
            (hrange_eq_ker μ.val μ.property).symm ▸ (f μ).property
          obtain ⟨w, hw⟩ := hmem
          rw [← hw, ← LinearMap.comp_apply,
            hE_mul μ.val μ.property μ.val μ.property, ite_eq_left rfl]
        · intro ν _ hνμ
          have hmem : (f ν).val ∈ LinearMap.range (E ν.val) :=
            (hrange_eq_ker ν.val ν.property).symm ▸ (f ν).property
          obtain ⟨w, hw⟩ := hmem
          rw [← hw, ← LinearMap.comp_apply, hE_mul μ.val μ.property ν.val ν.property,
            ite_eq_right (fun h => hνμ (Subtype.ext h.symm))]
          rfl
        · intro hnot
          exact absurd (Finset.mem_univ μ) hnot) }
  have hfin_sum : ∑ μ ∈ R_m, Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) =
      Module.finrank K V := by
    rw [eDec.finrank_eq, Module.finrank_pi_fintype, Finset.univ_eq_attach,
      Finset.sum_attach R_m (fun μ => Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)))]
  -- Compute `trace T` from `T = ∑ μ ∈ R_m, μ • E μ` and idempotency of `E μ`.
  have htrace_eq : LinearMap.trace K V T =
      ∑ μ ∈ R_m, (Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) : K) * μ := by
    have hT_decomp : T = ∑ μ ∈ R_m, μ • E μ := by
      calc T = T.comp LinearMap.id := (LinearMap.comp_id T).symm
        _ = T.comp (∑ μ ∈ R_m, E μ) := by rw [hE_sum]
        _ = ∑ μ ∈ R_m, T.comp (E μ) := by
            apply LinearMap.ext
            intro v
            simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        _ = ∑ μ ∈ R_m, μ • E μ := Finset.sum_congr rfl fun μ hμ => by
            have h0 := hE_eig μ hμ
            rw [LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.id_comp, sub_eq_zero] at h0
            exact h0
    conv_lhs => rw [hT_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hproj : LinearMap.IsProj (LinearMap.range (E μ)) (E μ) :=
      ⟨fun v => ⟨v, rfl⟩, fun v ⟨w, hw⟩ => by
        rw [← hw, ← LinearMap.comp_apply, hE_mul μ hμ μ hμ, ite_eq_left rfl]⟩
    rw [map_smul, smul_eq_mul, mul_comm, hproj.trace, hrange_eq_ker μ hμ]
  refine ⟨fun μ hμ => (mem_rootsOfUnityFinset (K := K) hm μ).mp hμ, hfin_sum, htrace_eq,
    fun hall => ?_⟩
  -- If every `μ ≠ 1` eigenspace vanishes, then `E 1 = id` and hence `T = id`.
  have h1_mem : (1 : K) ∈ R_m := (mem_rootsOfUnityFinset (K := K) hm 1).mpr (one_pow m)
  have hE1 : E 1 = LinearMap.id := by
    rw [← hE_sum, Finset.sum_eq_single 1]
    · intro μ hμ hμ1
      have hsub : Subsingleton (LinearMap.ker (T - μ • LinearMap.id)) :=
        Module.finrank_zero_iff.mp (hall μ hμ hμ1)
      apply LinearMap.ext
      intro v
      have hmem : E μ v ∈ LinearMap.ker (T - μ • LinearMap.id) :=
        (hrange_eq_ker μ hμ) ▸ ⟨v, rfl⟩
      exact congrArg Subtype.val (Subsingleton.elim (⟨E μ v, hmem⟩ : _) 0)
    · intro hnot
      exact absurd h1_mem hnot
  have h0 := hE_eig 1 h1_mem
  rw [hE1, LinearMap.comp_id, one_smul, sub_eq_zero] at h0
  exact h0

/-! ### Frobenius's degree divisibility theorem (`finrank K V ∣ |G|`) -/

/-- If `(n : ℚ) / (d : ℚ)` is integral over `ℤ` and `0 < d`, then `d ∣ n`. -/
private theorem nat_dvd_of_isIntegral_rat_div {n d : ℕ} (hd : 0 < d)
    (hint : IsIntegral ℤ ((n : ℚ) / (d : ℚ))) : d ∣ n := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hmul_int : z * (d : ℤ) = (n : ℤ) := by
    have hmul_rat : (z : ℚ) * (d : ℚ) = (n : ℚ) := by
      have h := congrArg (· * (d : ℚ)) hz
      rwa [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')] at h
    exact_mod_cast hmul_rat
  exact Int.ofNat_dvd.mp ⟨z, by rw [mul_comm, hmul_int]⟩

section FrobeniusDivisibility

variable {K : Type u} {G : Type v} {V : Type w}
  [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

/-- On an irreducible representation `ρ`, every conjugacy-class sum `∑ x ∈ C, ρ x` acts as the
scalar `(|C| * χ_ρ(g) / dim V) • id`. -/
private theorem classSum_eq_central_char_smul [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K V] [DecidableEq G]
    (ρ : Representation K G V) (hirr : ρ.IsIrreducible)
    (C : conjClassesFinset G) :
    ∃ ω : K, (∑ x ∈ C.val, ρ x) = ω • LinearMap.id ∧
      ∀ g ∈ C.val, ω = (C.val.card : K) * ρ.character g / (Module.finrank K V : K) := by
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (Module.finrank K V : K) ≠ 0 := irred_finrank_ne_zero hcard hirr
  obtain ⟨g₀, _, hC⟩ := Finset.mem_image.mp C.property
  let Z : Representation.IntertwiningMap ρ ρ :=
    (∑ x ∈ C.val, ρ x).intertwiningMap_of_isIntertwiningMap ρ ρ fun h v => by
      simp only [LinearMap.sum_apply, map_sum]
      refine Finset.sum_bij (fun x _ => h⁻¹ * x * h) ?_ ?_ ?_ ?_
      · intro x hx
        rw [← hC, mem_conjClassFinset_iff_isConj] at hx ⊢
        exact (isConj_iff.mpr ⟨h, by group⟩).trans hx
      · intro x₁ _ x₂ _ heq
        exact mul_left_cancel (mul_right_cancel heq)
      · intro y hy
        refine ⟨h * y * h⁻¹, ?_, by group⟩
        rw [← hC, mem_conjClassFinset_iff_isConj] at hy ⊢
        exact (isConj_iff.mpr ⟨h⁻¹, by group⟩).trans hy
      · intro x _
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
        congr 2
        group
  obtain ⟨ω, hω⟩ := schur_end_eq_smul_id hirr Z
  refine ⟨ω, hω, fun g hg => ?_⟩
  have hCg : conjClassFinset g = C.val := by
    rw [← hC] at hg ⊢
    exact (conjClassFinset_eq_iff_isConj g g₀).mpr ((mem_conjClassFinset_iff_isConj g g₀).mp hg)
  have htr := congrArg (LinearMap.trace K V) hω
  change LinearMap.trace K V (∑ x ∈ C.val, ρ x) = _ at htr
  rw [map_sum, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
  have hsum_tr : (∑ x ∈ C.val, LinearMap.trace K V (ρ x)) = (C.val.card : K) * ρ.character g := by
    have hterm : ∀ x ∈ C.val, LinearMap.trace K V (ρ x) = ρ.character g := by
      intro x hx
      rw [← hCg] at hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact Representation.char_conj ρ g u
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_tr] at htr
  exact (eq_div_iff hd_ne).mpr htr.symm

/-- Every central-character eigenvalue `ω C` of an irreducible representation is integral over `ℤ`,
by Cayley–Hamilton applied to the integer class-multiplication structure-constant matrix. -/
private theorem isIntegral_central_char [DecidableEq G]
    (ρ : Representation K G V) (hirr : ρ.IsIrreducible)
    (ω : conjClassesFinset G → K)
    (hω_spec : ∀ C : conjClassesFinset G, (∑ x ∈ C.val, ρ x) = ω C • LinearMap.id)
    (hω_one : ω ⟨conjClassFinset 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩ = 1)
    (C₁ : conjClassesFinset G) :
    IsIntegral ℤ (ω C₁) := by
  let repOf (C : conjClassesFinset G) : G := (Finset.mem_image.mp C.property).choose
  have hrep_eq : ∀ C : conjClassesFinset G, conjClassFinset (repOf C) = C.val :=
    fun C => (Finset.mem_image.mp C.property).choose_spec.right
  let M : Matrix (conjClassesFinset G) (conjClassesFinset G) ℤ := fun C₂ C₃ =>
    ((Finset.univ.filter fun p : G × G =>
      p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = repOf C₃).card : ℤ)
  -- Establish the central character multiplication table `ω C₁ * ω C₂ = ∑ C₃, M C₂ C₃ * ω C₃`.
  have hclass_mul : ∀ C₂ : conjClassesFinset G,
      ω C₁ * ω C₂ = ∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃ := by
    intro C₂
    have hfib_eq : ∀ (C₃ : conjClassesFinset G) (z : G), z ∈ C₃.val →
        (Finset.univ.filter fun p : G × G =>
            p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z).card =
          (Finset.univ.filter fun p : G × G =>
            p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = repOf C₃).card := by
      intro C₃ z hz
      rw [← hrep_eq C₃, mem_conjClassFinset_iff_isConj] at hz
      obtain ⟨u, hu⟩ := isConj_iff.mp hz
      obtain ⟨g₁, _, hC₁⟩ := Finset.mem_image.mp C₁.property
      obtain ⟨g₂, _, hC₂⟩ := Finset.mem_image.mp C₂.property
      refine Finset.card_bij (fun p _ => (u * p.fst * u⁻¹, u * p.snd * u⁻¹)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, h1, h2, hmul⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · rw [← hC₁, mem_conjClassFinset_iff_isConj] at h1 ⊢
          exact (isConj_iff.mpr ⟨u⁻¹, by group⟩).trans h1
        · rw [← hC₂, mem_conjClassFinset_iff_isConj] at h2 ⊢
          exact (isConj_iff.mpr ⟨u⁻¹, by group⟩).trans h2
        · calc (u * p.fst * u⁻¹) * (u * p.snd * u⁻¹) = u * (p.fst * p.snd) * u⁻¹ := by group
            _ = u * z * u⁻¹ := by rw [hmul]
            _ = repOf C₃ := hu
      · intro p₁ _ p₂ _ heq
        have hf := mul_left_cancel (mul_right_cancel (congrArg Prod.fst heq))
        have hs := mul_left_cancel (mul_right_cancel (congrArg Prod.snd heq))
        exact Prod.ext hf hs
      · intro q hq
        obtain ⟨_, h1, h2, hmul⟩ := Finset.mem_filter.mp hq
        refine ⟨(u⁻¹ * q.fst * u, u⁻¹ * q.snd * u),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, Prod.ext (by group) (by group)⟩
        · rw [← hC₁, mem_conjClassFinset_iff_isConj] at h1 ⊢
          exact (isConj_iff.mpr ⟨u, by group⟩).trans h1
        · rw [← hC₂, mem_conjClassFinset_iff_isConj] at h2 ⊢
          exact (isConj_iff.mpr ⟨u, by group⟩).trans h2
        · calc (u⁻¹ * q.fst * u) * (u⁻¹ * q.snd * u) = u⁻¹ * (q.fst * q.snd) * u := by group
            _ = u⁻¹ * repOf C₃ * u := by rw [hmul]
            _ = z := by
                rw [← hu]
                group
    have hop : (ω C₁ * ω C₂) • (LinearMap.id : V →ₗ[K] V) =
        (∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃) • LinearMap.id := by
      calc (ω C₁ * ω C₂) • (LinearMap.id : V →ₗ[K] V)
          = (ω C₁ • LinearMap.id) * (ω C₂ • LinearMap.id) := by
            rw [smul_mul_smul_comm, Module.End.one_eq_id.symm, mul_one]
        _ = (∑ x ∈ C₁.val, ρ x) * (∑ y ∈ C₂.val, ρ y) := by
            rw [hω_spec C₁, hω_spec C₂]
        _ = ∑ p ∈ C₁.val ×ˢ C₂.val, ρ (p.fst * p.snd) := by
            rw [Finset.sum_mul_sum, Finset.sum_product]
            exact Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => (ρ.map_mul x y).symm
        _ = ∑ z : G, ((Finset.univ.filter fun p : G × G =>
              p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z).card : K) • ρ z := by
            have hpart : ∀ p ∈ C₁.val ×ˢ C₂.val, ρ (p.fst * p.snd) =
                ∑ z : G, if p.fst * p.snd = z then ρ z else 0 := fun p _ => by
              rw [Finset.sum_eq_single (p.fst * p.snd)]
              · simp
              · intro z _ hz
                simp [Ne.symm hz]
              · intro hnot
                exact absurd (Finset.mem_univ _) hnot
            rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hfilt : (C₁.val ×ˢ C₂.val).filter (fun p : G × G => p.fst * p.snd = z) =
                Finset.univ.filter (fun p : G × G =>
                  p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z) := by
              ext p
              simp [Finset.mem_product, and_assoc]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
              Nat.cast_smul_eq_nsmul]
        _ = ∑ C₃ : conjClassesFinset G, ∑ z ∈ C₃.val, ((Finset.univ.filter fun p : G × G =>
              p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z).card : K) • ρ z := by
            exact sum_univ_eq_sum_conjClassesFinset _
        _ = ∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) • (ω C₃ • LinearMap.id) := by
            refine Finset.sum_congr rfl fun C₃ _ => ?_
            rw [← hω_spec C₃, Finset.smul_sum]
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [hfib_eq C₃ z hz]
            dsimp only [M]
            rw [Int.cast_natCast]
        _ = (∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃) • LinearMap.id := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun C₃ _ => smul_smul _ _ _
    have : Nontrivial V := ((isIrreducible_iff ρ).mp hirr).left
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    exact smul_left_injective K hv₀ (LinearMap.congr_fun hop v₀)
  -- Apply Cayley–Hamilton to `M` on the eigenvector `ω` (nonzero since `ω {1} = 1`).
  refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_⟩
  let MK : Matrix (conjClassesFinset G) (conjClassesFinset G) K := M.map (Int.castRingHom K)
  have hmulVec : MK.mulVec ω = ω C₁ • ω := by
    funext C₂
    change (∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃) = ω C₁ * ω C₂
    exact (hclass_mul C₂).symm
  have haeval_vec : ∀ (p : Polynomial ℤ), (Polynomial.aeval MK p).mulVec ω =
      (Polynomial.aeval (ω C₁) p) • ω := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, Matrix.add_mulVec, ih₁, ih₂, add_smul]
    | monomial k a =>
      have hpow : ∀ n : ℕ, (MK ^ n).mulVec ω = (ω C₁ ^ n) • ω := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihn, Matrix.mulVec_smul,
            hmulVec, smul_smul, mul_comm, pow_succ']
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.smul_mulVec, hpow k]
      funext C₂
      simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, eq_intCast]
      ring
  have hchar0 : Polynomial.aeval MK M.charpoly = 0 := by
    have h0 := Matrix.aeval_self_charpoly M
    have hmap : (Polynomial.aeval M M.charpoly).map (Int.castRingHom K) =
        Polynomial.aeval MK M.charpoly := by
      let φ : Matrix (conjClassesFinset G) (conjClassesFinset G) ℤ →+*
          Matrix (conjClassesFinset G) (conjClassesFinset G) K :=
        RingHom.mapMatrix (Int.castRingHom K)
      change φ (Polynomial.aeval M M.charpoly) = Polynomial.aeval (φ M) M.charpoly
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext n i j
      simp [φ]
    rw [← hmap, h0]
    ext i j
    simp
  have h0vec := haeval_vec M.charpoly
  rw [hchar0, Matrix.zero_mulVec] at h0vec
  let C0 : conjClassesFinset G :=
    ⟨conjClassFinset 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩
  have h0at := congrFun h0vec.symm C0
  simp only [Pi.smul_apply, smul_eq_mul, C0, hω_one, mul_one, Pi.zero_apply] at h0at
  exact h0at

/-- **Frobenius's (1896) Degree Divisibility Theorem:** over an algebraically closed field of
characteristic `0`, for every irreducible representation `ρ`, every normalized central character
`|Cl(g)| χ(g) / dim V` is an algebraic integer and `Module.finrank K V ∣ Fintype.card G`.
(Character integrality `∀ g, IsIntegral ℤ (ρ.character g)` is already provided by Mathlib's
`Representation.isIntegral_character`.) -/
theorem frobenius_irred_finrank_dvd_card [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K V] (ρ : Representation K G V) (hirr : ρ.IsIrreducible) :
    (∀ g : G,
      IsIntegral ℤ
        ((Nat.card (ConjClasses.mk g).carrier : K) * ρ.character g / (Module.finrank K V : K))) ∧
    Module.finrank K V ∣ Fintype.card G := by
  let instDecEqG := Classical.decEq G
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (Module.finrank K V : K) ≠ 0 := irred_finrank_ne_zero hcard hirr
  have hchar_int : ∀ g : G, IsIntegral ℤ (ρ.character g) := Representation.isIntegral_character ρ
  -- Extract central character scalars `ω C` and verify `ω {1} = 1`.
  have hZ := fun C => classSum_eq_central_char_smul ρ hirr C
  let ω (C : conjClassesFinset G) : K := (hZ C).choose
  have hω_spec : ∀ C : conjClassesFinset G, (∑ x ∈ C.val, ρ x) = ω C • LinearMap.id :=
    fun C => (hZ C).choose_spec.left
  have hω_formula : ∀ (C : conjClassesFinset G) (g : G), g ∈ C.val →
      ω C = (C.val.card : K) * ρ.character g / (Module.finrank K V : K) :=
    fun C => (hZ C).choose_spec.right
  have hω_one : ω ⟨conjClassFinset 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩ = 1 := by
    have h1_mem : (1 : G) ∈ conjClassFinset (1 : G) :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
    rw [hω_formula _ 1 h1_mem]
    have hcl1 : conjClassFinset (1 : G) = {1} := by
      ext x
      simp [conjClassFinset, eq_comm]
    dsimp only
    rw [hcl1, Finset.card_singleton, Nat.cast_one, one_mul]
    dsimp only [Representation.character]
    rw [map_one, LinearMap.trace_one, div_self hd_ne]
  have hω_int : ∀ C : conjClassesFinset G, IsIntegral ℤ (ω C) :=
    isIntegral_central_char ρ hirr ω hω_spec hω_one
  have hnorm_int : ∀ g : G,
      IsIntegral ℤ (((conjClassFinset g).card : K) * ρ.character g / (Module.finrank K V : K)) := by
    intro g
    let Cg : conjClassesFinset G :=
      ⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
    have hg_mem : g ∈ Cg.val := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
    rw [← hω_formula Cg g hg_mem]
    exact hω_int Cg
  refine ⟨fun g => ?_, ?_⟩
  · rw [natCard_conjClass_carrier g]
    exact hnorm_int g
  -- Schur row orthogonality gives `|G| / dim V = ∑_C ω C * χ(repOf C⁻¹)`, which is integral.
  let repOf (C : conjClassesFinset G) : G := (Finset.mem_image.mp C.property).choose
  have hrep_eq : ∀ C : conjClassesFinset G, conjClassFinset (repOf C) = C.val :=
    fun C => (Finset.mem_image.mp C.property).choose_spec.right
  have hquot_eq : (Fintype.card G : K) / (Module.finrank K V : K) =
      ∑ C : conjClassesFinset G, ω C * ρ.character (repOf C)⁻¹ := by
    have horth := charInner_irred_self hcard hirr
    dsimp only [charInner] at horth
    have hsum_G : (∑ g : G, ρ.character g * ρ.character g⁻¹) = (Fintype.card G : K) := by
      have := congrArg ((Fintype.card G : K) * ·) horth
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, mul_one] at this
      exact this
    have hsum_cl : (Fintype.card G : K) =
        ∑ C : conjClassesFinset G,
          (C.val.card : K) * ρ.character (repOf C) * ρ.character (repOf C)⁻¹ := by
      rw [← hsum_G, sum_univ_eq_sum_conjClassesFinset]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hterm : ∀ z ∈ C.val,
          ρ.character z * ρ.character z⁻¹ = ρ.character (repOf C) * ρ.character (repOf C)⁻¹ := by
        intro z hz
        rw [← hrep_eq C] at hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
        have hinv : (u * repOf C * u⁻¹)⁻¹ = u * (repOf C)⁻¹ * u⁻¹ := by group
        rw [Representation.char_conj ρ (repOf C) u, hinv, Representation.char_conj ρ (repOf C)⁻¹ u]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum_cl, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hrep_mem : repOf C ∈ C.val := by
      rw [← hrep_eq C]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
    rw [hω_formula C (repOf C) hrep_mem, div_eq_mul_inv]
    ring
  have hquot_int : IsIntegral ℤ ((Fintype.card G : K) / (Module.finrank K V : K)) := by
    rw [hquot_eq]
    exact IsIntegral.sum _ fun C _ => IsIntegral.mul (hω_int C) (hchar_int (repOf C)⁻¹)
  have hrat_int : IsIntegral ℤ ((Fintype.card G : ℚ) / (Module.finrank K V : ℚ)) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := K)).mp (by simpa [map_div₀] using hquot_int)
  have hd_pos : 0 < Module.finrank K V := by
    have : Nontrivial V := ((isIrreducible_iff _).mp hirr).left
    exact Module.finrank_pos
  exact nat_dvd_of_isIntegral_rat_div hd_pos hrat_int

end FrobeniusDivisibility

end Cslib.RepresentationTheory.CharactersAndMackey
