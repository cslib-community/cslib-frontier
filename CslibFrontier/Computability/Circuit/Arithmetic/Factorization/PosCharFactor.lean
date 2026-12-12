/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect

import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ImplicitRootClosure
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ParameterizedRootPoly
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Constant-Depth Closure Under Factorization

This module establishes positive-characteristic constant-depth and formula closure under
multivariate polynomial factorization over algebraically closed extensions inside
`namespace Cslib.Circuits.Arithmetic`, proved under standard Lean axioms. For any perfect
field `F` of prime characteristic `p` (including all finite fields) and any algebraically closed
extension `L` of `F`:

1. If `g ∈ F[X_1, ..., X_n]` is an irreducible factor of `f` (`f ≠ 0`, `deg(f) ≤ d`) of exact
   multiplicity `p ^ ℓ * e` (`Nat.Coprime p e`, `f = g ^ (p ^ ℓ * e) * q`, `¬ g ∣ q`),
   then `g ^ (p ^ ℓ)` is computed over `L` by unbounded-fan-in formulas, unbounded-fan-in circuits,
   and binary arithmetic formulas of constant additive depth overhead and size `poly(d, n) * s`.
2. For an arbitrary divisor `g ∣ f`, there exists `ℓ ≤ Nat.log p d` such that `g ^ (p ^ ℓ)` is
   computed over `L` within the same complexity bounds.

The proof combines Furstenberg's diagonal power-series root representation in positive
characteristic (`exists_spFormula_implicit_root_charP` and
`exists_spCircuit_implicit_root_charP`) with resultant-based generic affine preprocessing over
perfect fields and the Frobenius identity `(ψ + α) ^ (p ^ ℓ) = ψ ^ (p ^ ℓ) + α ^ (p ^ ℓ)`.

### Scope note

`charPFormulaCost d = (d + 5) ^ 30` and `charPCircuitCost d n = (d + n + 6) ^ 40` are original
unoptimized explicit polynomial bounds sufficient to establish polynomial-size constant-depth
closure; internal theorem and page locators in [BhattacharjeeEtAl2025],
[ChouKumarSolomon2019], and [Furstenberg1967] were not verified against the primary texts.

## Main definitions

* `Cslib.Circuits.Arithmetic.charPFormulaCost`: polynomial size factor for
  positive-characteristic formula factor closure.
* `Cslib.Circuits.Arithmetic.charPCircuitCost`: polynomial wire-size factor for
  positive-characteristic constant-depth circuit factor closure.

## Main results

* `Cslib.Circuits.Arithmetic.exists_pderiv_ne_zero_of_irreducible_perfectField`: every
  irreducible multivariate polynomial over a perfect field has a nonzero partial derivative.
* `Cslib.Circuits.Arithmetic.exists_spFormula_pow_charP_of_irreducible_dvd`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_pow_charP_of_irreducible_dvd`,
  `Cslib.Circuits.Arithmetic.exists_arithFormula_pow_charP_of_irreducible_dvd`:
  positive-characteristic closure for irreducible factors over a perfect base field `F` via an
  algebraically closed extension `L` (in particular, taking `F = L` covers any algebraically closed
  field directly).
* `Cslib.Circuits.Arithmetic.exists_spCircuit_pow_charP_of_dvd_log`: positive-characteristic
  closure for arbitrary divisors `g ∣ f` up to a `p ^ ℓ`-th power with `ℓ ≤ Nat.log p d`.

## References

* [S. Bhattacharjee, M. Kumar, S. S. Rai, V. Ramanathan, R. Saptharishi, and S. Saraf, *Closure
  under factorization from a result of Furstenberg*][BhattacharjeeEtAl2025] (unrefereed preprint).
* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits

/-! ### Nonvanishing partial derivatives and generic preprocessing over perfect fields -/

section PerfectFieldPreprocessing

/-- Polynomial node-count factor for positive-characteristic formula factor closure. -/
@[expose] def charPFormulaCost (d : ℕ) : ℕ :=
  (d + 5) ^ 30

/-- Polynomial wire-size factor for positive-characteristic constant-depth circuit factor
closure. -/
@[expose] def charPCircuitCost (d n : ℕ) : ℕ :=
  (d + n + 6) ^ 40

/-- Over any perfect field `F`, every irreducible multivariate polynomial `g` has at least one
nonzero partial derivative. -/
theorem exists_pderiv_ne_zero_of_irreducible_perfectField {F : Type*} [Field F] [PerfectField F]
    {n : ℕ} {g : MvPolynomial (Fin n) F} (hg : Irreducible g) :
    ∃ i₀ : Fin n, MvPolynomial.pderiv i₀ g ≠ 0 := by
  classical
  have hm1 : 1 ≤ g.totalDegree := Nat.pos_of_ne_zero fun h0 => hg.not_isUnit <| by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0]
    exact (show g.coeff 0 ≠ 0 from fun hc => hg.ne_zero <| by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, hc, map_zero]).isUnit.map C
  obtain ⟨p, _instChar⟩ := CharP.exists F
  rcases eq_or_ne p 0 with rfl | hp0
  · have : CharZero F := CharP.charP_to_charZero F
    exact exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun k hk1 _ =>
      Nat.cast_ne_zero.mpr (by omega)
  · have _ : NeZero p := ⟨hp0⟩
    have _ : Fact p.Prime := CharP.char_is_prime_of_pos (R := F) p
    have hp_prime : p.Prime := Fact.out
    have _ : ExpChar F p := ExpChar.prime hp_prime
    have _ : PerfectRing F p := PerfectField.toPerfectRing p
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hdvd_exp : ∀ s ∈ g.support, ∀ i : Fin n, p ∣ s i := by
      intro s hs i
      rcases eq_or_ne (s i) 0 with hsi0 | hsi0
      · rw [hsi0]; exact dvd_zero p
      · have hsub : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
          ext j
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hji
          · subst hji; omega
          · omega
        have hc : (MvPolynomial.pderiv i g).coeff (s - Finsupp.single i 1) = 0 := by
          rw [hall i]; rfl
        have hd_i : (DFunLike.coe (s - Finsupp.single i 1) i : ℕ) = s i - 1 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hsi_eq : ((DFunLike.coe (s - Finsupp.single i 1) i : ℕ) : F) + 1 = (s i : F) := by
          rw [hd_i, ← Nat.cast_one (R := F), ← Nat.cast_add,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hsi0)]
        rw [coeff_pderiv, hsub, hsi_eq] at hc
        have hcast0 : ((s i : ℕ) : F) = 0 :=
          (mul_eq_zero.mp hc).resolve_left (mem_support_iff.mp hs)
        exact (CharP.cast_eq_zero_iff F p (s i)).mp hcast0
    let g_root : MvPolynomial (Fin n) F :=
      ∑ s ∈ g.support,
        monomial (s.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv F p).symm (g.coeff s))
    have hg_pow : g_root ^ p = g := by
      rw [← MvPolynomial.map_frobenius_expand p]
      dsimp only [g_root]
      rw [map_sum, map_sum]
      conv_rhs => rw [← g.support_sum_monomial_coeff]
      refine sum_congr rfl fun s hs => ?_
      rw [expand_monomial, map_monomial, frobenius_apply_frobeniusEquiv_symm]
      refine congrArg (fun u => monomial u _) ?_
      ext i
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply,
        Nat.mul_div_cancel' (hdvd_exp s hs i)]
    rw [← hg_pow] at hg
    exact not_irreducible_pow hp_prime.ne_one hg

private theorem totalDegree_map_eq_of_injective {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  apply le_antisymm (totalDegree_map_le f p)
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  refine le_totalDegree (mem_support_iff.mpr ?_)
  rw [coeff_map]
  exact fun h0 => mem_support_iff.mp hs (hf (by simpa using h0))

/-- Generic shear equivalence mapping `MvPolynomial (Option (Fin n ⊕ Fin n)) F` to
`Polynomial (MvPolynomial (Fin n ⊕ Fin n) F)` so that `X (some (Sum.inr i))` becomes
`C (X (Sum.inr i)) + C (X (Sum.inl i)) * X`. -/
private noncomputable def genericPreprocEquiv (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Option (Fin n ⊕ Fin n)) F ≃ₐ[F] Polynomial (MvPolynomial (Fin n ⊕ Fin n) F) :=
  let σ_big := Option (Fin n ⊕ Fin n)
  let shearHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial σ_big F :=
    aeval fun v => Option.elim v (X none) (Sum.elim (fun i => X (some (Sum.inl i)))
      fun i => X (some (Sum.inr i)) + X (some (Sum.inl i)) * X none)
  let unshearHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial σ_big F :=
    aeval fun v => Option.elim v (X none) (Sum.elim (fun i => X (some (Sum.inl i)))
      fun i => X (some (Sum.inr i)) - X (some (Sum.inl i)) * X none)
  let shearEquiv : MvPolynomial σ_big F ≃ₐ[F] MvPolynomial σ_big F :=
    AlgEquiv.ofAlgHom shearHom unshearHom
      (algHom_ext fun v => by cases v with
        | none => simp [shearHom, unshearHom]
        | some s => cases s <;> simp [shearHom, unshearHom])
      (algHom_ext fun v => by cases v with
        | none => simp [shearHom, unshearHom]
        | some s => cases s <;> simp [shearHom, unshearHom])
  shearEquiv.trans (MvPolynomial.optionEquivLeft F (Fin n ⊕ Fin n))

private theorem genericPreprocEquiv_rename_inr {F : Type*} [CommRing F] {n : ℕ}
    (f₀ : MvPolynomial (Fin n) F) :
    genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) f₀) =
      aeval (fun i => Polynomial.C (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) +
        Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) F) * Polynomial.X) f₀ := by
  have hhom : ((genericPreprocEquiv F n).toAlgHom.comp
      (MvPolynomial.rename (fun i => some (Sum.inr i)))) =
      aeval (fun i => Polynomial.C (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) +
        Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) F) * Polynomial.X) :=
    algHom_ext fun i => by
      simp only [genericPreprocEquiv, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
        Function.comp_apply, rename_X, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply,
        aeval_X, Option.elim_some, Sum.elim_inr, map_add, map_mul]
      rw [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_some,
        MvPolynomial.optionEquivLeft_X_none]
  exact AlgHom.congr_fun hhom f₀

private theorem map_genericPreprocEquiv_eq_specZeroPoly {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (a b : Fin n → L) (f₀ : MvPolynomial (Fin n) F) :
    (genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) f₀)).map
        ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L))) =
      specZeroPoly (preprocPoly a b (MvPolynomial.map (algebraMap F L) f₀)) := by
  let ι : F →+* L := algebraMap F L
  let φ_ab : MvPolynomial (Fin n ⊕ Fin n) F →+* L := (eval (Sum.elim a b)).comp (MvPolynomial.map ι)
  rw [genericPreprocEquiv_rename_inr, specZeroPoly_preprocPoly]
  have hΛ : (Polynomial.mapRingHom φ_ab).comp
      (aeval (fun i => Polynomial.C (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) +
        Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) F) * Polynomial.X)).toRingHom =
      (aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) :
        MvPolynomial (Fin n) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map ι) :=
    ringHom_ext (fun c => by simp [φ_ab, Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq])
      fun i => by
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_X, MvPolynomial.map_X]
        change Polynomial.map φ_ab
            (Polynomial.C (X (Sum.inr i)) + Polynomial.C (X (Sum.inl i)) * Polynomial.X) =
          Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)
        simp [φ_ab, add_comm]
  exact RingHom.congr_fun hΛ f₀

/-- Specializing the generic preprocessed polynomials `P_G` and `P_Q` at a point `(a, b)` where
the resultants and leading coefficients stay nonzero yields valid preprocessing parameters. -/
private theorem valid_preproc_of_generic_eval_ne_zero {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} {g q : MvPolynomial (Fin n) F} (hm1 : 1 ≤ g.totalDegree)
    {P_G P_Q : Polynomial (MvPolynomial (Fin n ⊕ Fin n) F)}
    (hPG_def : P_G = genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) g))
    (hPQ_def : P_Q = genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) q))
    (hPG_deg : P_G.natDegree = g.totalDegree) (a b : Fin n → L)
    (hφR₁ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      (Polynomial.resultant P_G P_G.derivative) ≠ 0)
    (hφR₂ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      (Polynomial.resultant P_G P_Q) ≠ 0)
    (hφL₀ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      P_G.leadingCoeff ≠ 0)
    (hφL₁ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      P_G.derivative.leadingCoeff ≠ 0)
    (hφL₂ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      P_Q.leadingCoeff ≠ 0) :
    let g_L := MvPolynomial.map (algebraMap F L) g
    let q_L := MvPolynomial.map (algebraMap F L) q
    let c_m := eval a (homogeneousComponent g.totalDegree g_L)
    let P_g := C c_m⁻¹ * preprocPoly a b g_L
    let P_q := preprocPoly a b q_L
    c_m ≠ 0 ∧ (lastVariableEquiv L n P_g).Monic ∧
    (lastVariableEquiv L n P_g).natDegree = g.totalDegree ∧ (specZeroPoly P_g).Monic ∧
    (specZeroPoly P_g).natDegree = g.totalDegree ∧ (specZeroPoly P_g).Separable ∧
    IsCoprime (specZeroPoly P_g) (specZeroPoly P_q) := by
  let ι : F →+* L := algebraMap F L
  let φ_ab : MvPolynomial (Fin n ⊕ Fin n) F →+* L := (eval (Sum.elim a b)).comp (MvPolynomial.map ι)
  set g_L := MvPolynomial.map ι g
  set m := g.totalDegree
  have hgL_deg : g_L.totalDegree = m := totalDegree_map_eq_of_injective ι.injective g
  set c_m : L := eval a (homogeneousComponent m g_L)
  have hmap_g : P_G.map φ_ab = specZeroPoly (preprocPoly a b g_L) :=
    hPG_def ▸ map_genericPreprocEquiv_eq_specZeroPoly a b g
  have hmap_q : P_Q.map φ_ab = specZeroPoly (preprocPoly a b (MvPolynomial.map ι q)) :=
    hPQ_def ▸ map_genericPreprocEquiv_eq_specZeroPoly a b q
  have hPG_lc : P_G.coeff m = P_G.leadingCoeff := by
    rw [← hPG_deg]
    rfl
  have hc_m_eq_L₀ : c_m = φ_ab P_G.leadingCoeff := by
    have h1 := congrArg (fun P => P.coeff m) hmap_g
    rw [Polynomial.coeff_map, hPG_lc, coeff_specZeroPoly,
      coeff_last_preprocPoly_of_totalDegree_le a b hgL_deg.le, constantCoeff_C] at h1
    exact h1.symm
  have hc_m_ne : c_m ≠ 0 := hc_m_eq_L₀ ▸ hφL₀
  set P_g := C c_m⁻¹ * preprocPoly a b g_L
  have hPg_deg_le : (lastVariableEquiv L n P_g).natDegree ≤ m := by
    rw [natDegree_lastVariableEquiv]
    have hpre : (preprocPoly a b g_L).totalDegree ≤ m :=
      (totalDegree_preprocPoly_le a b g_L).trans hgL_deg.le
    refine (degreeOf_le_totalDegree _ _).trans ?_
    dsimp only [P_g]
    total_degree
  have hPg_top : (lastVariableEquiv L n P_g).coeff m = 1 := by
    rw [show P_g = C c_m⁻¹ * preprocPoly a b g_L from rfl, map_mul, lastVariableEquiv_C,
      Polynomial.coeff_C_mul, coeff_last_preprocPoly_of_totalDegree_le a b hgL_deg.le,
      ← map_mul C, inv_mul_cancel₀ hc_m_ne, map_one]
  have hPg_deg : (lastVariableEquiv L n P_g).natDegree = m :=
    le_antisymm hPg_deg_le (Polynomial.le_natDegree_of_ne_zero (hPg_top ▸ one_ne_zero))
  have hspec_Pg_eq : specZeroPoly P_g = Polynomial.C c_m⁻¹ * P_G.map φ_ab := by
    rw [show P_g = C c_m⁻¹ * preprocPoly a b g_L from rfl, map_mul,
      show specZeroPoly (C c_m⁻¹) = Polynomial.C c_m⁻¹ by simp [specZeroPoly], ← hmap_g]
  have hmapPG_deg : (P_G.map φ_ab).natDegree = P_G.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hφL₀)
  have hspec_deg : (specZeroPoly P_g).natDegree = m := by
    rw [hspec_Pg_eq, Polynomial.natDegree_C_mul (inv_ne_zero hc_m_ne), hmapPG_deg, hPG_deg]
  have hcop_of_res {Q : Polynomial (MvPolynomial (Fin n ⊕ Fin n) F)}
      (hL : φ_ab Q.leadingCoeff ≠ 0) (hR : φ_ab (P_G.resultant Q) ≠ 0) :
      IsCoprime (P_G.map φ_ab) (Q.map φ_ab) := by
    by_contra hnc
    have hne : P_G.map φ_ab ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero, hPG_deg] at hmapPG_deg
      omega
    have h0 := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hne, hnc⟩
    rw [hmapPG_deg, Polynomial.natDegree_map_eq_iff.mpr (Or.inl hL),
      Polynomial.resultant_map_map] at h0
    exact hR h0
  have hcop_cm (r : Polynomial L) : IsCoprime (Polynomial.C c_m⁻¹) r :=
    ⟨Polynomial.C c_m, 0, by simp [← Polynomial.C_mul, hc_m_ne]⟩
  refine ⟨hc_m_ne, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hPg_deg, hPg_top], hPg_deg,
    by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hspec_deg, hspec_Pg_eq,
        Polynomial.coeff_C_mul, Polynomial.coeff_map, hPG_lc,
        ← hc_m_eq_L₀, inv_mul_cancel₀ hc_m_ne],
    hspec_deg, ?_, ?_⟩
  · rw [hspec_Pg_eq, Polynomial.Separable, Polynomial.derivative_C_mul]
    have hsep : IsCoprime (P_G.map φ_ab) (P_G.map φ_ab).derivative := by
      rw [Polynomial.derivative_map]
      exact hcop_of_res hφL₁ hφR₁
    exact (hcop_cm _).mul_left ((hcop_cm _).symm.mul_right hsep)
  · rw [hspec_Pg_eq, ← hmap_q]
    exact (hcop_cm _).mul_left (hcop_of_res hφL₂ hφR₂)

/-- By Gauss's lemma, a primitive polynomial `P_G` over a GCD domain `R` that does not divide
`P_Q ≠ 0` in `R[X]` also does not divide `P_Q` after mapping to `(FractionRing R)[X]`. -/
private theorem not_dvd_fractionRing_of_isPrimitive {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {P_G P_Q : Polynomial R} (hPG_prim : P_G.IsPrimitive)
    (hPQ_ne : P_Q ≠ 0) (hndvd : ¬ P_G ∣ P_Q) :
    ¬ (P_G.map (algebraMap R (FractionRing R)) ∣ P_Q.map (algebraMap R (FractionRing R))) := by
  intro hdvdK
  have hmap_ne : algebraMap R (FractionRing R) P_Q.content ≠ 0 := fun h0 =>
    (Polynomial.content_eq_zero_iff.not.mpr hPQ_ne)
      (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
  rw [P_Q.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C] at hdvdK
  exact hndvd (P_Q.eq_C_content_mul_primPart ▸ dvd_mul_of_dvd_right
    ((hPG_prim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing R)).mpr
      ((Polynomial.isUnit_C.mpr hmap_ne.isUnit).dvd_mul_left.mp hdvdK)) _)

/-- Over any perfect field `F` and algebraically closed extension `L / F`, any positive-degree
irreducible polynomial `g ∈ F[X]` and nonzero `q ∈ F[X]` with `¬ g ∣ q` admit valid affine
preprocessing vectors `a, b : Fin n → L` over `L`. -/
private theorem exists_valid_preproc_perfectField_ext {F L : Type*} [Field F] [PerfectField F]
    [Field L] [IsAlgClosed L] [Algebra F L] {n : ℕ}
    {g q : MvPolynomial (Fin n) F} (hg_irr : Irreducible g) (hm1 : 1 ≤ g.totalDegree)
    (hndvd : ¬ g ∣ q) :
    ∃ (a b : Fin n → L) (c_m : L),
      let g_L := MvPolynomial.map (algebraMap F L) g
      let q_L := MvPolynomial.map (algebraMap F L) q
      let P_g := C c_m⁻¹ * preprocPoly a b g_L
      let P_q := preprocPoly a b q_L
      c_m ≠ 0 ∧ (lastVariableEquiv L n P_g).Monic ∧
      (lastVariableEquiv L n P_g).natDegree = g.totalDegree ∧ (specZeroPoly P_g).Monic ∧
      (specZeroPoly P_g).natDegree = g.totalDegree ∧ (specZeroPoly P_g).Separable ∧
      IsCoprime (specZeroPoly P_g) (specZeroPoly P_q) := by
  classical
  let ι : F →+* L := algebraMap F L
  set g_L := MvPolynomial.map ι g
  set m := g.totalDegree
  have hq0 : q ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero g)
  have hgL_deg : g_L.totalDegree = m := totalDegree_map_eq_of_injective ι.injective g
  have hgL_ne : g_L ≠ 0 := fun h0 =>
    hg_irr.ne_zero (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_irreducible_perfectField hg_irr
  let σ_big := Option (Fin n ⊕ Fin n)
  let R_AX := MvPolynomial (Fin n ⊕ Fin n) F
  let K_AX := FractionRing R_AX
  let _ : NormalizedGCDMonoid R_AX := Classical.arbitrary (NormalizedGCDMonoid R_AX)
  let embVar : Fin n → σ_big := fun i => some (Sum.inr i)
  let S_inr : Set σ_big := Set.range embVar
  let eqS : Fin n ≃ S_inr :=
    Equiv.ofInjective embVar ((Option.some_injective _).comp Sum.inr_injective)
  have hg_emb_irr : Irreducible (MvPolynomial.rename embVar g) := by
    rw [show MvPolynomial.rename embVar g =
      MvPolynomial.rename ((↑) : S_inr → σ_big) (MvPolynomial.rename eqS g) by
        rw [MvPolynomial.rename_rename]; rfl]
    exact ((MvPolynomial.prime_rename_iff S_inr).mpr
      ((MulEquiv.prime_iff (MvPolynomial.renameEquiv F eqS).toMulEquiv).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr))).irreducible
  let retractHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial (Fin n) F :=
    aeval fun v => Option.elim v 0 (Sum.elim 0 X)
  have hretract (f₀ : MvPolynomial (Fin n) F) :
      retractHom (MvPolynomial.rename embVar f₀) = f₀ := by
    have hhom : retractHom.comp (MvPolynomial.rename embVar) = AlgHom.id F _ :=
      algHom_ext fun i => by simp [retractHom, embVar]
    exact AlgHom.congr_fun hhom f₀
  let toPolyEquiv := genericPreprocEquiv F n
  let P_G : Polynomial R_AX := toPolyEquiv (MvPolynomial.rename embVar g)
  let P_Q : Polynomial R_AX := toPolyEquiv (MvPolynomial.rename embVar q)
  have hPG_irr : Irreducible P_G := (MulEquiv.irreducible_iff toPolyEquiv.toMulEquiv).mpr hg_emb_irr
  have hPQ_ne : P_Q ≠ 0 := fun h0 =>
    hq0 (by rw [← hretract q, toPolyEquiv.injective (h0.trans (map_zero _).symm), map_zero])
  have hndvd_PQ : ¬ (P_G ∣ P_Q) := fun ⟨u, hu⟩ => hndvd ⟨retractHom (toPolyEquiv.symm u), by
    have h1 := congrArg (fun x => retractHom (toPolyEquiv.symm x)) hu
    simpa [P_Q, P_G, hretract] using h1⟩
  have hPG_deg_le : P_G.natDegree ≤ m := by
    change (genericPreprocEquiv F n (MvPolynomial.rename embVar g)).natDegree ≤ m
    rw [genericPreprocEquiv_rename_inr, ← g.support_sum_monomial_coeff, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    rw [aeval_monomial, show algebraMap F (Polynomial R_AX) (g.coeff s) =
      Polynomial.C (MvPolynomial.C (g.coeff s)) by
        rw [IsScalarTower.algebraMap_apply F R_AX (Polynomial R_AX), Polynomial.algebraMap_eq]; rfl]
    refine (?_ : _ ≤ s.degree).trans (le_totalDegree hs)
    rw [Finsupp.prod, Finsupp.degree_apply]
    nat_degree
  have hPG_cm_ne : P_G.coeff m ≠ 0 := by
    have hPhom_ne : homogeneousComponent m g_L ≠ 0 := by
      obtain ⟨u, hu, hu_sup⟩ := exists_mem_eq_sup g_L.support (support_nonempty.mpr hgL_ne)
        fun v => v.sum fun _ e => e
      intro h0
      have hc : (homogeneousComponent m g_L).coeff u = 0 := by simp [h0]
      rw [coeff_homogeneousComponent,
        ite_eq_left (show u.degree = m from hu_sup.symm.trans hgL_deg)] at hc
      exact mem_support_iff.mp hu hc
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin n → L, eval a₀ (homogeneousComponent m g_L) ≠ 0 :=
      not_forall.mp fun hall => hPhom_ne (MvPolynomial.funext fun x => by simpa using hall x)
    intro hcm0
    have h1 := congrArg (fun P => P.coeff m) (map_genericPreprocEquiv_eq_specZeroPoly a₀ 0 g)
    rw [Polynomial.coeff_map, show (genericPreprocEquiv F n
      (MvPolynomial.rename embVar g)).coeff m = P_G.coeff m from rfl, hcm0, map_zero,
      coeff_specZeroPoly, coeff_last_preprocPoly_of_totalDegree_le a₀ 0 hgL_deg.le,
      constantCoeff_C] at h1
    exact ha₀ h1.symm
  have hPG_deg : P_G.natDegree = m :=
    le_antisymm hPG_deg_le (Polynomial.le_natDegree_of_ne_zero hPG_cm_ne)
  have hPG_prim : P_G.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨u, hu⟩ =>
    (hPG_irr.isUnit_or_isUnit hu).elim Polynomial.isUnit_C.mp fun hu_unit => by
      have hC_ne : (Polynomial.C r : Polynomial R_AX) ≠ 0 := fun h0 =>
        hPG_irr.ne_zero (hu.trans (by rw [h0, zero_mul]))
      have hdeg := congrArg Polynomial.natDegree hu
      rw [hPG_deg, Polynomial.natDegree_mul hC_ne hu_unit.ne_zero, Polynomial.natDegree_C,
        Polynomial.natDegree_eq_zero_of_isUnit hu_unit] at hdeg
      omega
  have hPG_K_irr : Irreducible (P_G.map (algebraMap R_AX K_AX)) :=
    hPG_prim.irreducible_iff_irreducible_map_fraction_map.mp hPG_irr
  have hPG_der_ne : P_G.derivative ≠ 0 := by
    have hpdL_ne : MvPolynomial.pderiv i₀ g_L ≠ 0 := by
      rw [show g_L = MvPolynomial.map ι g from rfl, MvPolynomial.pderiv_map]
      exact fun h0 => hi₀ (MvPolynomial.map_injective ι ι.injective (by simpa using h0))
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin n → L, eval b₀ (MvPolynomial.pderiv i₀ g_L) ≠ 0 :=
      not_forall.mp fun hall => hpdL_ne (MvPolynomial.funext fun x => by simpa using hall x)
    let a₁ : Fin n → L := Pi.single i₀ 1
    intro hder0
    have hc0 := congrArg
      (fun P => (P.map ((eval (Sum.elim a₁ b₀)).comp (MvPolynomial.map ι))).coeff 0) hder0
    rw [Polynomial.map_zero, Polynomial.coeff_zero, ← Polynomial.derivative_map,
      map_genericPreprocEquiv_eq_specZeroPoly a₁ b₀ g, Polynomial.coeff_derivative,
      zero_add, Nat.cast_zero, zero_add, mul_one, coeff_specZeroPoly,
      ← show (lastVariableEquiv L n (MvPolynomial.pderiv (Fin.last n)
        (preprocPoly a₁ b₀ g_L))).coeff 0 =
        (lastVariableEquiv L n (preprocPoly a₁ b₀ g_L)).coeff 1 by
        rw [← polyHasseDerivLast_one, lastVariableEquiv_polyHasseDerivLast,
          Polynomial.hasseDeriv_one, Polynomial.coeff_derivative]; simp,
      pderiv_last_preprocPoly, show ∑ i : Fin n, C (a₁ i) * pderiv i g_L = pderiv i₀ g_L by
        rw [sum_eq_single i₀ (fun k _ hki => by simp [a₁, Pi.single_eq_of_ne hki])
          (fun h => absurd (mem_univ i₀) h)]; simp [a₁],
      ← coeff_specZeroPoly, Polynomial.coeff_zero_eq_eval_zero, specZeroPoly_preprocPoly] at hc0
    have hev : (Polynomial.aeval (0 : L)).comp
        (aeval fun i => Polynomial.C (a₁ i) * Polynomial.X + Polynomial.C (b₀ i)) = aeval b₀ :=
      algHom_ext fun i => by simp
    exact hb₀ (by
      simpa [Polynomial.aeval_def] using (AlgHom.congr_fun hev (pderiv i₀ g_L)).symm.trans hc0)
  have hinjK := IsFractionRing.injective R_AX K_AX
  have hres_ne {Q : Polynomial R_AX}
      (hc : IsCoprime (P_G.map (algebraMap R_AX K_AX)) (Q.map (algebraMap R_AX K_AX))) :
      Polynomial.resultant P_G Q ≠ 0 := fun h0 =>
    (Polynomial.resultant_eq_zero_iff.mp (by
      rw [Polynomial.natDegree_map_eq_of_injective hinjK,
        Polynomial.natDegree_map_eq_of_injective hinjK,
        Polynomial.resultant_map_map, h0, map_zero])).2 hc
  have hR₁_ne : Polynomial.resultant P_G P_G.derivative ≠ 0 := hres_ne <|
    (Irreducible.coprime_iff_not_dvd hPG_K_irr).mpr fun hdvd => by
      have hle := Polynomial.natDegree_le_of_dvd hdvd fun h0 =>
        hPG_der_ne (Polynomial.map_injective _ hinjK (by simpa using h0))
      rw [Polynomial.natDegree_map_eq_of_injective hinjK,
        Polynomial.natDegree_map_eq_of_injective hinjK] at hle
      exact (Polynomial.natDegree_derivative_lt (hPG_deg.symm ▸ (by omega : m ≠ 0))).not_ge hle
  have hR₂_ne : Polynomial.resultant P_G P_Q ≠ 0 := hres_ne <|
    (Irreducible.coprime_iff_not_dvd hPG_K_irr).mpr
      (not_dvd_fractionRing_of_isPrimitive hPG_prim hPQ_ne hndvd_PQ)
  let Bad : R_AX := Polynomial.resultant P_G P_G.derivative * Polynomial.resultant P_G P_Q *
    P_G.leadingCoeff * P_G.derivative.leadingCoeff * P_Q.leadingCoeff
  have hBadL_ne : MvPolynomial.map ι Bad ≠ 0 := fun h0 =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hR₁_ne hR₂_ne)
      (Polynomial.leadingCoeff_ne_zero.mpr hPG_irr.ne_zero))
      (Polynomial.leadingCoeff_ne_zero.mpr hPG_der_ne))
      (Polynomial.leadingCoeff_ne_zero.mpr hPQ_ne)
      (MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm))
  obtain ⟨ab, hab_ne⟩ : ∃ ab : Fin n ⊕ Fin n → L, eval ab (MvPolynomial.map ι Bad) ≠ 0 :=
    not_forall.mp fun hall => hBadL_ne (MvPolynomial.funext fun x => by simpa using hall x)
  let a : Fin n → L := fun i => ab (Sum.inl i)
  let b : Fin n → L := fun i => ab (Sum.inr i)
  have hφ_Bad : ((eval (Sum.elim a b)).comp (MvPolynomial.map ι)) Bad ≠ 0 := by
    have : Sum.elim a b = ab := funext fun x => by cases x <;> rfl
    change eval (Sum.elim a b) (MvPolynomial.map ι Bad) ≠ 0; rwa [this]
  simp only [Bad, map_mul] at hφ_Bad
  have h1201 := left_ne_zero_of_mul hφ_Bad
  have h120 := left_ne_zero_of_mul h1201
  have h12 := left_ne_zero_of_mul h120
  exact ⟨a, b, eval a (homogeneousComponent m g_L),
    valid_preproc_of_generic_eval_ne_zero hm1 rfl rfl hPG_deg a b (left_ne_zero_of_mul h12)
      (right_ne_zero_of_mul h12) (right_ne_zero_of_mul h120) (right_ne_zero_of_mul h1201)
      (right_ne_zero_of_mul hφ_Bad)⟩

end PerfectFieldPreprocessing

/-! ### Positive-characteristic constant-depth factor closure -/

section CharPClosure

private lemma pow_scale_le {M b c a k : ℕ} (hM : b ≤ M) (hc : c ≤ b ^ k) :
    c * M ^ a ≤ M ^ (a + k) :=
  (Nat.mul_le_mul_right (M ^ a) (hc.trans (Nat.pow_le_pow_left hM k))).trans_eq
    (by rw [← pow_add, add_comm])

private theorem truncTotal_charP_pow_recovery {L : Type*} [Field L] [DecidableEq L] {p : ℕ}
    [CharP L p] [Fact p.Prime] [IsAlgClosed L] {n d m ℓ : ℕ} {g_L : MvPolynomial (Fin n) L}
    (hpow_deg : p ^ ℓ * m ≤ d) (hgL_deg : g_L.totalDegree = m)
    {a b : Fin n → L} {c_m : L} (hc_m : c_m ≠ 0)
    (hPg_mon : (lastVariableEquiv L n (C c_m⁻¹ * preprocPoly a b g_L)).Monic)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).natDegree = m)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).Separable)
    {α : Fin m → L}
    (heqZ : ∏ i : Fin m, mvHenselRoot (C c_m⁻¹ * preprocPoly a b g_L) (α i) =
      ∏ x ∈ (specZeroPoly (C c_m⁻¹ * preprocPoly a b g_L)).roots.toFinset,
        mvHenselRoot (C c_m⁻¹ * preprocPoly a b g_L) x) :
    let P_g := C c_m⁻¹ * preprocPoly a b g_L
    let ψ := fun i : Fin m => mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)
    (∀ i : Fin m,
      MvPowerSeries.truncTotal (d + 1) (ψ i ^ (p ^ ℓ)) + MvPolynomial.C (α i ^ (p ^ ℓ)) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) ∧
    MvPolynomial.shift (-b)
      (MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
        truncateTotalDegree d
          (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1)
            (mvHenselRoot P_g (α i) ^ (p ^ ℓ)))) = g_L ^ (p ^ ℓ) := by
  intro P_g ψ
  have _ : CharP (MvPowerSeries (Fin n) L) p :=
    charP_of_injective_ringHom (f := MvPowerSeries.C)
      (fun x y h => by simpa using congrArg MvPowerSeries.constantCoeff h) p
  refine ⟨fun i => ?_, ?_⟩
  · rw [show mvHenselRoot P_g (α i) = ψ i + MvPowerSeries.C (α i) by simp [ψ],
      add_pow_char_pow, map_add, ← map_pow MvPowerSeries.C]
    congr 1
    rw [← MvPolynomial.coe_C]
    exact ((MvPowerSeries.truncTotal_coe_eq_self_iff
      (MvPolynomial.C (α i ^ (p ^ ℓ)) : MvPolynomial (Fin n) L)
      (Nat.succ_ne_zero d)).mpr (by rw [totalDegree_C]; exact Nat.succ_pos d)).symm
  · have hZ_card : #(specZeroPoly P_g).roots.toFinset = m := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep),
        ← (IsAlgClosed.splits (specZeroPoly P_g)).natDegree_eq_card_roots, hspec_deg]
    have hcoeff0 : (mvPolyToPowerSeriesPoly (L := L) P_g).coeff 0 =
        (-1) ^ m * ∏ i : Fin m, mvHenselRoot P_g (α i) := by
      have h0 : (mvPolyToPowerSeriesPoly (L := L) P_g).coeff 0 =
          (∏ x ∈ (specZeroPoly P_g).roots.toFinset,
            (Polynomial.X - Polynomial.C (mvHenselRoot P_g x) :
              Polynomial (MvPowerSeries (Fin n) L))).coeff 0 := by
        convert congrArg (fun P => P.coeff 0) (prod_X_sub_C_mvHenselRoot (L := L) hPg_mon hspec_sep)
        rw [Algebra.algebraMap_self, Polynomial.map_id]
      rw [h0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg, hZ_card, heqZ]
    have hlhs0 : (mvPolyToPowerSeriesPoly (L := L) P_g).coeff 0 =
        (((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
          MvPolynomial.shift b g_L) : MvPowerSeries (Fin n) L) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_mvPolyToPowerSeriesPoly_eq_aeval,
        Algebra.algebraMap_self, MvPolynomial.map_id, show P_g = C c_m⁻¹ * preprocPoly a b g_L
          from rfl, map_mul, aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, MvPolynomial.coe_C]
      congr 1
      exact RingHom.congr_fun (ringHom_ext
        (fun c => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply])
        (fun i => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply]) :
          ((aeval (Fin.lastCases (0 : MvPowerSeries (Fin n) L) MvPowerSeries.X) :
            MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp (preprocPoly a b).toRingHom) =
          MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.shift b).toRingHom) g_L
    have hpow_eq : (((((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
          MvPolynomial.shift b g_L) ^ (p ^ ℓ) : MvPolynomial (Fin n) L)) :
          MvPowerSeries (Fin n) L) =
        MvPowerSeries.C (((-1 : L) ^ m) ^ (p ^ ℓ)) *
          ∏ i : Fin m, mvHenselRoot P_g (α i) ^ (p ^ ℓ) := by
      rw [MvPolynomial.coe_pow, MvPolynomial.coe_mul, prod_pow, map_pow, map_pow, map_neg, map_one,
        ← mul_pow]
      exact congrArg (· ^ (p ^ ℓ)) (hlhs0.symm.trans hcoeff0)
    have hdeg_lhs : (((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
        MvPolynomial.shift b g_L) ^ (p ^ ℓ)).totalDegree < d + 1 := by
      have hsh : (MvPolynomial.shift b g_L).totalDegree ≤ m :=
        (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun i => by total_degree) _).trans
          hgL_deg.le
      have h1 : ((MvPolynomial.C c_m⁻¹ : MvPolynomial (Fin n) L) *
          MvPolynomial.shift b g_L).totalDegree ≤ m := by total_degree
      exact Nat.lt_succ_of_le
        ((totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (p ^ ℓ) h1).trans hpow_deg))
    have htr_scalar : MvPowerSeries.truncTotal (d + 1)
        (MvPowerSeries.C (((-1 : L) ^ m) ^ (p ^ ℓ)) *
          ∏ i : Fin m, mvHenselRoot P_g (α i) ^ (p ^ ℓ)) =
        MvPolynomial.C (((-1 : L) ^ m) ^ (p ^ ℓ)) *
          MvPowerSeries.truncTotal (d + 1) (∏ i : Fin m, mvHenselRoot P_g (α i) ^ (p ^ ℓ)) := by
      ext u
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_C_mul, coeff_C_mul,
        MvPowerSeries.coeff_truncTotal_eq_ite]
      split_ifs <;> ring
    have htrunc_eq := congrArg (MvPowerSeries.truncTotal (d + 1)) hpow_eq
    rw [(MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero d)).mpr hdeg_lhs,
      htr_scalar, truncTotal_prod_eq_truncateTotalDegree] at htrunc_eq
    have hcancel : MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
        truncateTotalDegree d
          (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) =
        (MvPolynomial.shift b g_L) ^ (p ^ ℓ) := by
      rw [mul_pow, C_mul, mul_comm (MvPolynomial.C (((-1 : L) ^ m) ^ (p ^ ℓ))), mul_assoc,
        ← htrunc_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc_m,
        one_pow, map_one, one_mul]
    rw [hcancel, ← map_pow]
    exact MvPolynomial.shift_neg_shift b (g_L ^ (p ^ ℓ))

private theorem totalDegree_pow_eq_mul_of_ne_zero {R σ : Type*} [CommRing R] [IsDomain R]
    {g : MvPolynomial σ R} (hg0 : g ≠ 0) : ∀ k : ℕ, (g ^ k).totalDegree = k * g.totalDegree
  | 0 => by simp
  | k + 1 => by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero k hg0) hg0,
        totalDegree_pow_eq_mul_of_ne_zero hg0 k]; ring

private theorem charP_size_poly_bounds (d n q e : ℕ) (hqe : q * e ≤ d) (hq : q ≤ d) (he : e ≤ d) :
    let M := d + 5
    let R := d + n + 6
    (d + q * e + 1) * (2 * e * (d + q) + 1) + 2 ≤ 8 * M ^ 3 ∧
    3 * (d ^ 2 + 1) ≤ 3 * M ^ 2 ∧
    n * (4 * n + 9) + (n + 1) ≤ 5 * R ^ 2 ∧
    (n + 1) * (3 * n + 7) + (n + 1) ≤ 5 * R ^ 2 ∧
    (d + q * e + 1) * (2 * e * (d + q) + 1) + n + 3 ≤ 8 * R ^ 3 ∧
    d ^ 2 + 1 ≤ R ^ 2 ∧
    (n + 1) ^ 2 ≤ R ^ 2 ∧
    (d ^ 2 + 1) + n + 1 ≤ 2 * R ^ 2 ∧
    n * (3 * n + 4) + n ≤ 4 * R ^ 2 := by
  dsimp only
  have hM2 : (d + 5) ^ 2 = d ^ 2 + 10 * d + 25 := by ring
  have hM3 : 8 * (d + 5) ^ 3 = 8 * d ^ 3 + 120 * d ^ 2 + 600 * d + 1000 := by ring
  have hR2 : (d + n + 6) ^ 2 = d ^ 2 + 2 * d * n + n ^ 2 + 12 * d + 12 * n + 36 := by ring
  have hR3 : 8 * (d + n + 6) ^ 3 =
      8 * (d + n) ^ 3 + 144 * (d + n) ^ 2 + 864 * (d + n) + 1728 := by ring
  have h1 : d + q * e + 1 ≤ 2 * d + 1 := by omega
  have h2 : 2 * e * (d + q) + 1 ≤ 4 * d ^ 2 + 1 := by
    have : e * (d + q) ≤ d * (2 * d) := Nat.mul_le_mul he (by omega)
    linarith [show d * (2 * d) = 2 * d ^ 2 by ring]
  have hmul : (d + q * e + 1) * (2 * e * (d + q) + 1) ≤ 8 * d ^ 3 + 4 * d ^ 2 + 2 * d + 1 :=
    (Nat.mul_le_mul h1 h2).trans_eq (by ring)
  have hd2_dn : d ^ 2 ≤ (d + n) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right d n) 2
  have hd3_dn : d ^ 3 ≤ (d + n) ^ 3 := Nat.pow_le_pow_left (Nat.le_add_right d n) 3
  have e1 : n * (4 * n + 9) + (n + 1) = 4 * n ^ 2 + 10 * n + 1 := by ring
  have e2 : (n + 1) * (3 * n + 7) + (n + 1) = 3 * n ^ 2 + 11 * n + 8 := by ring
  have e3 : n * (3 * n + 4) + n = 3 * n ^ 2 + 5 * n := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Nat.pow_le_pow_left (by omega) 2, ?_, ?_⟩
  · rw [hM3]
    omega
  · rw [hM2]
    omega
  · rw [e1, hR2]
    omega
  · rw [e2, hR2]
    omega
  · rw [hR3]
    omega
  · rw [hR2]
    omega
  · rw [hR2]
    omega
  · rw [e3, hR2]
    omega

private theorem subsetDegree_univ_prod_truncTotal_le {L : Type*} [Field L] {n m d q : ℕ}
    (hm_le : m ≤ d) (P : MvPolynomial (Fin (n + 1)) L) (α : Fin m → L)
    (F_poly : MvPolynomial (Fin n) L)
    (hF_poly : F_poly = ∏ i : Fin m, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P (α i) ^ q)) :
    ∀ s ∈ F_poly.support, subsetDegree univ s ≤ d ^ 2 := by
  intro s hs
  rw [subsetDegree_univ]
  refine (le_totalDegree hs).trans (hF_poly ▸ (totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i : Fin m, (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P (α i) ^ q)).totalDegree
      ≤ ∑ _i : Fin m, d := sum_le_sum fun _ _ =>
          Nat.lt_succ_iff.mp (MvPowerSeries.totalDegree_truncTotal_lt _ (Nat.succ_ne_zero d))
    _ = m * d := by rw [sum_const, card_fin, smul_eq_mul]
    _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d hm_le

private theorem exists_charP_irreducible_root_setup {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L]
    {n d ℓ e : ℕ} (he1 : 1 ≤ e) {f g q : MvPolynomial (Fin n) F}
    (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q)
    (hf_eq : f = g ^ (p ^ ℓ * e) * q) :
    ∃ (a b : Fin n → L) (c_m : L) (α : Fin g.totalDegree → L),
      let ι := algebraMap F L
      let g_L := MvPolynomial.map ι g
      let f_L := MvPolynomial.map ι f
      let P_g := C c_m⁻¹ * preprocPoly a b g_L
      let P_f := preprocPoly a b f_L
      g.totalDegree ≤ d ∧ p ^ ℓ * e ≤ d ∧ p ^ ℓ ≤ d ∧ e ≤ d ∧ c_m ≠ 0 ∧
      (∀ i, (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
          P_f).totalDegree ≤ d) ∧
      (∀ i, ∃ Q_i : MvPowerSeries (Fin (n + 1)) L,
        MvPowerSeries.constantCoeff (mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)) = 0 ∧
        MvPowerSeries.constantCoeff Q_i ≠ 0 ∧
        ((MvPolynomial.map (algebraMap L L)
          (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f)) :
            MvPowerSeries (Fin (n + 1)) L) =
          (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc
            (mvHenselRoot P_g (α i) - MvPowerSeries.C (α i))) ^ (p ^ ℓ * e) * Q_i) ∧
      (∀ i, MvPowerSeries.truncTotal (d + 1)
          ((mvHenselRoot P_g (α i) - MvPowerSeries.C (α i)) ^ (p ^ ℓ)) +
          MvPolynomial.C (α i ^ (p ^ ℓ)) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C (((-1 : L) ^ g.totalDegree * c_m) ^ (p ^ ℓ)) *
          truncateTotalDegree d
            (∏ i, MvPowerSeries.truncTotal (d + 1)
              (mvHenselRoot P_g (α i) ^ (p ^ ℓ)))) = g_L ^ (p ^ ℓ) := by
  classical
  have hp_prime : p.Prime := Fact.out
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  have hq0 : q ≠ 0 := fun h0 => hf0 (hf_eq.trans (by rw [h0, mul_zero]))
  set m := g.totalDegree
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => hg_irr.not_isUnit <| by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0]
    exact (show g.coeff 0 ≠ 0 from fun hc => hg_irr.ne_zero <| by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, hc, map_zero]).isUnit.map C
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp_prime.pos
  have hdeg_fac : p ^ ℓ * e * m ≤ d := by
    have htot := hf_eq ▸ hd
    rw [MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hg_irr.ne_zero) hq0,
      totalDegree_pow_eq_mul_of_ne_zero hg_irr.ne_zero] at htot
    linarith
  have hpow_m_le : p ^ ℓ * m ≤ d :=
    (Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right (p ^ ℓ) he1)).trans hdeg_fac
  have hm_le : m ≤ d := (Nat.le_mul_of_pos_left m hpℓ_pos).trans hpow_m_le
  have hpℓe_le : p ^ ℓ * e ≤ d := (Nat.le_mul_of_pos_right _ hm1).trans hdeg_fac
  obtain ⟨a, b, c_m, hc_m, hPg_mon, _, hspec_mon, hspec_deg, hspec_sep, hspec_cop⟩ :=
    exists_valid_preproc_perfectField_ext (L := L) hg_irr hm1 hndvd
  set g_L := MvPolynomial.map ι g
  set q_L := MvPolynomial.map ι q
  set P_g := C c_m⁻¹ * preprocPoly a b g_L
  set P_q' := C (c_m ^ (p ^ ℓ * e)) * preprocPoly a b q_L
  have hPf_fac : preprocPoly a b (MvPolynomial.map ι f) = P_g ^ (p ^ ℓ * e) * P_q' := by
    have hPg_mul : C c_m * P_g = preprocPoly a b g_L := by
      simp [P_g, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_m]
    rw [hf_eq, map_mul, map_pow, map_mul, map_pow, ← hPg_mul, mul_pow, ← C_pow]
    dsimp only [P_q', q_L]
    ring
  have hcop' : IsCoprime (specZeroPoly P_g) (specZeroPoly P_q') := by
    rw [show specZeroPoly P_q' = Polynomial.C (c_m ^ (p ^ ℓ * e)) *
      specZeroPoly (preprocPoly a b q_L) by simp [P_q', specZeroPoly]]
    have hu : IsCoprime (specZeroPoly P_g) (Polynomial.C (c_m ^ (p ^ ℓ * e))) :=
      ⟨0, Polynomial.C (c_m ^ (p ^ ℓ * e))⁻¹, by
        rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero _ hc_m),
          Polynomial.C_1]⟩
    exact hu.mul_right hspec_cop
  set Z := (specZeroPoly P_g).roots.toFinset
  have hZ_card : #Z = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep),
      ← (IsAlgClosed.splits (specZeroPoly P_g)).natDegree_eq_card_roots, hspec_deg]
  let eqZ : Fin m ≃ Z := Fintype.equivOfCardEq (by simp [hZ_card])
  let α : Fin m → L := fun i => (eqZ i).val
  have hα_root (i : Fin m) : ((specZeroPoly P_g).map (algebraMap L L)).eval (α i) = 0 := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact (Polynomial.mem_roots hspec_mon.ne_zero).mp (Multiset.mem_toFinset.mp (eqZ i).property)
  have hsh_deg (i : Fin m) :
      (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
        (preprocPoly a b (MvPolynomial.map ι f))).totalDegree ≤ d :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
      (Fin.lastCases (by rw [Fin.lastCases_last]; total_degree)
        fun j => by rw [Fin.lastCases_castSucc]; total_degree) _).trans
      ((totalDegree_preprocPoly_le a b _).trans ((totalDegree_map_le ι f).trans hd))
  obtain ⟨hadd_φ, hrec_g⟩ := truncTotal_charP_pow_recovery hpow_m_le
    (totalDegree_map_eq_of_injective ι.injective g) hc_m hPg_mon hspec_deg hspec_sep
    (by rw [← prod_coe_sort Z]; exact eqZ.prod_comp fun x : Z => mvHenselRoot P_g x.val)
  refine ⟨a, b, c_m, α, hm_le, hpℓe_le, (Nat.le_mul_of_pos_right _ he1).trans hpℓe_le,
    (Nat.le_mul_of_pos_left _ hpℓ_pos).trans hpℓe_le, hc_m, hsh_deg, fun i => ?_, hadd_φ, hrec_g⟩
  obtain ⟨Q_i, hψ0, _, hQ0_ne, hfac_ps⟩ :=
    mvPoly_taylor_factor_pow (L := L) hPf_fac hspec_sep hcop' (hα_root i)
  rw [Algebra.algebraMap_self, MvPolynomial.map_id] at hfac_ps ⊢
  exact ⟨Q_i, hψ0, hQ0_ne, hfac_ps⟩

/-! #### Unified `SPFormula`/`SPCircuit` irreducible factor pipeline -/

private structure CharPOps.{u, v} (L : Type u) [Field L] (Repr : ℕ → Type v) where
  poly : ∀ {k}, Repr k → MvPolynomial (Fin k) L
  pDepth : ∀ {k}, Repr k → ℕ
  depth : ∀ {k}, Repr k → ℕ
  const : ∀ {k}, L → Repr k
  add : ∀ {k m}, (Fin m → L) → (Fin m → Repr k) → Repr k
  prodOn : ∀ {k} {ι : Type}, Finset ι → (ι → Repr k) → Repr k
  subst : ∀ {k₁ k₂}, (Fin k₁ → Repr k₂) → Repr k₁ → Repr k₂
  preprocIn : ∀ {k}, (Fin k → L) → (Fin k → L) → Fin k → Repr (k + 1)
  shiftIn : ∀ {k}, (Fin k → L) → Fin k → Repr k
  subsetLowPartNodes : ∀ {k D}, (Fin (D + 1) ↪ L) → Finset (Fin k) → ℕ → Repr k → Repr k
  poly_const : ∀ {k} (c : L), poly (const (k := k) c) = MvPolynomial.C c
  pDepth_const : ∀ {k} (c : L), pDepth (const (k := k) c) = 0
  depth_const_le : ∀ {k} (c : L), depth (const (k := k) c) ≤ 1
  poly_add : ∀ {k m} (c : Fin m → L) (xs : Fin m → Repr k),
    poly (add c xs) = ∑ i, MvPolynomial.C (c i) * poly (xs i)
  pDepth_add_le : ∀ {k m Δ} (c : Fin m → L) {xs : Fin m → Repr k},
    (∀ i, pDepth (xs i) ≤ Δ) → pDepth (add c xs) ≤ Δ
  depth_add_le : ∀ {k m D} (c : Fin m → L) {xs : Fin m → Repr k},
    (∀ i, depth (xs i) ≤ D) → depth (add c xs) ≤ D + 1
  poly_prodOn : ∀ {k} {ι : Type} (s : Finset ι) (xs : ι → Repr k),
    poly (prodOn s xs) = ∏ i ∈ s, poly (xs i)
  pDepth_prodOn_le : ∀ {k Δ} {ι : Type} (s : Finset ι) {xs : ι → Repr k},
    (∀ i ∈ s, pDepth (xs i) ≤ Δ) → pDepth (prodOn s xs) ≤ Δ + 1
  depth_prodOn_le : ∀ {k D} {ι : Type} (s : Finset ι) {xs : ι → Repr k},
    (∀ i ∈ s, depth (xs i) ≤ D) → depth (prodOn s xs) ≤ D + 1
  poly_subst : ∀ {k₁ k₂} (gs : Fin k₁ → Repr k₂) (x : Repr k₁),
    poly (subst gs x) = aeval (fun i => poly (gs i)) (poly x)
  pDepth_subst_le : ∀ {k₁ k₂ B} {gs : Fin k₁ → Repr k₂},
    (∀ i, pDepth (gs i) ≤ B) → ∀ x, pDepth (subst gs x) ≤ pDepth x + B
  depth_subst_le : ∀ {k₁ k₂ B} {gs : Fin k₁ → Repr k₂},
    (∀ i, depth (gs i) ≤ B) → ∀ x, depth (subst gs x) ≤ depth x + B
  poly_preprocIn : ∀ {k} (a b : Fin k → L) (i : Fin k),
    poly (preprocIn a b i) = X i.castSucc + C (a i) * X (Fin.last k) + C (b i)
  pDepth_preprocIn : ∀ {k} (a b : Fin k → L) (i : Fin k), pDepth (preprocIn a b i) = 0
  depth_preprocIn_le : ∀ {k} (a b : Fin k → L) (i : Fin k), depth (preprocIn a b i) ≤ 2
  poly_shiftIn : ∀ {k} (v : Fin k → L) (i : Fin k), poly (shiftIn v i) = X i + C (v i)
  pDepth_shiftIn : ∀ {k} (v : Fin k → L) (i : Fin k), pDepth (shiftIn v i) = 0
  depth_shiftIn_le : ∀ {k} (v : Fin k → L) (i : Fin k), depth (shiftIn v i) ≤ 2
  poly_subsetLowPartNodes : ∀ {k D} (nodes : Fin (D + 1) ↪ L) (S : Finset (Fin k)) {x : Repr k},
    (∀ s ∈ (poly x).support, subsetDegree S s ≤ D) → ∀ r,
    poly (subsetLowPartNodes nodes S r x) = subsetLowPart S r (poly x)
  pDepth_subsetLowPartNodes_le : ∀ {k D} (nodes : Fin (D + 1) ↪ L) (S : Finset (Fin k)) (r : ℕ)
    (x : Repr k), pDepth (subsetLowPartNodes nodes S r x) ≤ pDepth x + 1
  depth_subsetLowPartNodes_le : ∀ {k D} (nodes : Fin (D + 1) ↪ L) (S : Finset (Fin k)) (r : ℕ)
    (x : Repr k), depth (subsetLowPartNodes nodes S r x) ≤ depth x + 3

private structure CharPSizeSpec.{u, v} {L : Type u} [Field L] {Repr : ℕ → Type v}
    (ops : CharPOps L Repr) (size : ∀ {k}, Repr k → ℕ) (n d R k_root : ℕ) (C_in : Repr n) :
    Prop where
  root_step : ∀ {p ℓ e : ℕ} [CharP L p] [Fact p.Prime] [IsAlgClosed L],
    Nat.Coprime p e → p ^ ℓ * e ≤ d → p ^ ℓ ≤ d → e ≤ d →
    ∀ (a b : Fin n → L) (α_i : L) (ψ : MvPowerSeries (Fin n) L)
      (Q : MvPowerSeries (Fin (n + 1)) L),
    let C_sh := ops.subst (ops.shiftIn (Fin.lastCases α_i fun _ => 0))
      (ops.subst (ops.preprocIn a b) C_in)
    (ops.poly C_sh).totalDegree ≤ d →
    MvPowerSeries.constantCoeff ψ = 0 → MvPowerSeries.constantCoeff Q ≠ 0 →
    ((MvPolynomial.map (algebraMap L L) (ops.poly C_sh) : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ (p ^ ℓ * e) * Q) →
    ∃ C_ψ : Repr n,
      ops.poly C_ψ = MvPowerSeries.truncTotal (d + 1) (ψ ^ (p ^ ℓ)) ∧
      ops.pDepth C_ψ ≤ ops.pDepth C_sh + 3 ∧
      ops.depth C_ψ ≤ ops.depth C_sh + 11 ∧
      size (ops.add ![1, α_i ^ (p ^ ℓ)] ![C_ψ, ops.const 1]) ≤ R ^ k_root * size C_in
  prodOn_le : ∀ {m : ℕ} (xs : Fin m → Repr n), m ≤ d →
    (∀ i, size (xs i) ≤ R ^ k_root * size C_in) →
    size (ops.prodOn univ xs) ≤ 2 * R ^ (k_root + 1) * size C_in
  subsetLowPart_le : ∀ (nodes : Fin (d ^ 2 + 1) ↪ L) (x : Repr n),
    size x ≤ 2 * R ^ (k_root + 1) * size C_in →
    size (ops.subsetLowPartNodes nodes univ d x) ≤ 7 * R ^ (k_root + 3) * size C_in
  scale_shift_le : ∀ (c : L) (v : Fin n → L) (x : Repr n),
    size x ≤ 7 * R ^ (k_root + 3) * size C_in →
    size (ops.subst (ops.shiftIn v) (ops.add ![c] ![x])) ≤ R ^ (k_root + 5) * size C_in

private theorem exists_charP_repr_pow_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L]
    {Repr : ℕ → Type*} (ops : CharPOps L Repr) (size : ∀ {k}, Repr k → ℕ)
    {n d ℓ e R k_root : ℕ} (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (C_in : Repr n) (hC_in : ops.poly C_in = MvPolynomial.map (algebraMap F L) f)
    (spec : CharPSizeSpec ops size n d R k_root C_in) :
    ∃ C_out : Repr n,
      ops.poly C_out = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      ops.pDepth C_out ≤ ops.pDepth C_in + 5 ∧
      ops.depth C_out ≤ ops.depth C_in + 23 ∧
      size C_out ≤ R ^ (k_root + 5) * size C_in := by
  classical
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  set m := g.totalDegree
  obtain ⟨a, b, c_m, α, hm_le, hpℓe_le, hpℓ_le, he_le, _, hsh_deg, htaylor, hadd_φ, hrec_g⟩ :=
    exists_charP_irreducible_root_setup (L := L)
      (Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.coprime_zero_right] at hpe; exact (Fact.out : p.Prime).ne_one hpe)
      hf0 hd hg_irr hndvd hf_eq
  set P_g := C c_m⁻¹ * preprocPoly a b (MvPolynomial.map ι g)
  set P_f := preprocPoly a b (MvPolynomial.map ι f)
  let C_Pf := ops.subst (ops.preprocIn a b) C_in
  have hCPf_poly : ops.poly C_Pf = P_f := by
    rw [ops.poly_subst, hC_in]
    exact congrArg (fun u => aeval u _) (funext fun i => ops.poly_preprocIn a b i)
  have hroot : ∀ i : Fin m, ∃ C_φi : Repr n,
      ops.poly C_φi = MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_g (α i) ^ (p ^ ℓ)) ∧
      ops.pDepth C_φi ≤ ops.pDepth C_in + 3 ∧ ops.depth C_φi ≤ ops.depth C_in + 16 ∧
      size C_φi ≤ R ^ k_root * size C_in := fun i => by
    obtain ⟨Q_i, hψ0, hQ0_ne, hfac_ps⟩ := htaylor i
    let C_sh := ops.subst (ops.shiftIn (Fin.lastCases (α i) fun _ => 0)) C_Pf
    have hCsh_poly : ops.poly C_sh =
        aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc) P_f := by
      rw [ops.poly_subst, hCPf_poly]
      exact congrArg (fun u => aeval u P_f) (funext (Fin.lastCases
        (by simp [ops.poly_shiftIn]) fun k => by simp [ops.poly_shiftIn]))
    obtain ⟨C_ψi, hCψ_poly, hCψ_pd, hCψ_d, hCφ_sz⟩ :=
      spec.root_step hpe hpℓe_le hpℓ_le he_le a b (α i) _ Q_i
        (hCsh_poly ▸ hsh_deg i) hψ0 hQ0_ne (by rw [hCsh_poly]; exact hfac_ps)
    have hCsh_pd : ops.pDepth C_sh ≤ ops.pDepth C_in := by
      refine (ops.pDepth_subst_le (B := 0) (fun k => (ops.pDepth_shiftIn _ k).le) C_Pf).trans ?_
      simpa using ops.pDepth_subst_le (B := 0) (fun j => (ops.pDepth_preprocIn a b j).le) C_in
    have hCsh_d : ops.depth C_sh ≤ ops.depth C_in + 4 :=
      (ops.depth_subst_le (fun k => ops.depth_shiftIn_le _ k) C_Pf).trans <|
        Nat.add_le_add_right (ops.depth_subst_le (fun j => ops.depth_preprocIn_le a b j) C_in) 2
    change ops.pDepth C_ψi ≤ ops.pDepth C_sh + 3 at hCψ_pd
    change ops.depth C_ψi ≤ ops.depth C_sh + 11 at hCψ_d
    refine ⟨ops.add ![1, α i ^ (p ^ ℓ)] ![C_ψi, ops.const 1], ?_, ?_, ?_, hCφ_sz⟩
    · simp only [ops.poly_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hCψ_poly, ops.poly_const, map_one, one_mul, mul_one]
      exact hadd_φ i
    · exact ops.pDepth_add_le _ (Fin.forall_fin_two.mpr
        ⟨hCψ_pd.trans (by omega), by simp [ops.pDepth_const]⟩)
    · exact (ops.depth_add_le (D := ops.depth C_in + 15) _ (Fin.forall_fin_two.mpr
        ⟨hCψ_d.trans (by omega),
          (ops.depth_const_le (1 : L)).trans (by omega)⟩)).trans (by omega)
  choose C_φ hCφ_poly hCφ_pd hCφ_d hCφ_sz using hroot
  let C_prod := ops.prodOn univ C_φ
  let nodes_d2 : Fin (d ^ 2 + 1) ↪ L := Fin.valEmbedding.trans (Infinite.natEmbedding L)
  let C_tr := ops.subsetLowPartNodes nodes_d2 univ d C_prod
  let C_sc := ops.add ![((-1 : L) ^ m * c_m) ^ (p ^ ℓ)] ![C_tr]
  let C_out := ops.subst (ops.shiftIn (-b)) C_sc
  refine ⟨C_out, ?_, ?_, ?_, spec.scale_shift_le _ _ _
    (spec.subsetLowPart_le nodes_d2 C_prod (spec.prodOn_le C_φ hm_le hCφ_sz))⟩
  · have hprod_deg := subsetDegree_univ_prod_truncTotal_le (q := p ^ ℓ) hm_le P_g α
      (ops.poly C_prod) (by simp [C_prod, ops.poly_prodOn, hCφ_poly]; rfl)
    rw [ops.poly_subst, show ops.poly C_sc = MvPolynomial.C (((-1 : L) ^ m * c_m) ^ (p ^ ℓ)) *
      truncateTotalDegree d (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1)
        (mvHenselRoot P_g (α i) ^ (p ^ ℓ))) by
        simp [C_sc, C_tr, C_prod, ops.poly_add,
          ops.poly_subsetLowPartNodes nodes_d2 univ hprod_deg d,
          subsetLowPart_univ, ops.poly_prodOn, hCφ_poly],
      _root_.map_pow (MvPolynomial.map (algebraMap F L)) g (p ^ ℓ), ← hrec_g, MvPolynomial.shift]
    exact congrArg (fun u => aeval u _) (funext fun i => by simp [ops.poly_shiftIn])
  · refine (ops.pDepth_subst_le (B := 0) (fun i => (ops.pDepth_shiftIn _ i).le) C_sc).trans ?_
    rw [add_zero]
    refine ops.pDepth_add_le _ fun idx => ?_
    fin_cases idx
    exact (ops.pDepth_subsetLowPartNodes_le nodes_d2 univ d C_prod).trans <|
      Nat.add_le_add_right (ops.pDepth_prodOn_le (Δ := ops.pDepth C_in + 3) univ
        fun i _ => hCφ_pd i) 1
  · have htr_d : ops.depth C_tr ≤ ops.depth C_in + 20 :=
      (ops.depth_subsetLowPartNodes_le nodes_d2 univ d C_prod).trans <| Nat.add_le_add_right
        (ops.depth_prodOn_le (D := ops.depth C_in + 16) univ fun i _ => hCφ_d i) 3
    have hsc_d : ops.depth C_sc ≤ ops.depth C_in + 21 :=
      ops.depth_add_le (D := ops.depth C_in + 20) _ fun idx => by fin_cases idx; exact htr_d
    exact (ops.depth_subst_le (fun i => ops.depth_shiftIn_le _ i) C_sc).trans (by omega)

private noncomputable def spFormulaCharPOps (L : Type*) [Field L] : CharPOps L (SPFormula L) where
  poly := SPFormula.polynomial
  pDepth := SPFormula.productDepth
  depth _ := 0
  const := SPFormula.const
  add := SPFormula.add
  prodOn := SPFormula.prodOn
  subst := SPFormula.substFormula
  preprocIn := preprocInputFormula
  shiftIn v := SPFormula.affineInput id (fun _ => 1) v
  subsetLowPartNodes := SPFormula.subsetLowPartNodes
  poly_const := SPFormula.polynomial_const
  pDepth_const := SPFormula.productDepth_const
  depth_const_le _ := Nat.zero_le 1
  poly_add := SPFormula.polynomial_add
  pDepth_add_le c _ h := (SPFormula.productDepth_add c _).le.trans (Finset.sup_le fun i _ => h i)
  depth_add_le _ _ _ := Nat.zero_le _
  poly_prodOn s xs := SPFormula.polynomial_prodOn s xs
  pDepth_prodOn_le _ _ h := SPFormula.productDepth_prodOn_le h
  depth_prodOn_le _ _ _ := Nat.zero_le _
  poly_subst := SPFormula.polynomial_substFormula
  pDepth_subst_le h x := SPFormula.productDepth_substFormula_le h x
  depth_subst_le _ _ := Nat.zero_le _
  poly_preprocIn := polynomial_preprocInputFormula
  pDepth_preprocIn := productDepth_preprocInputFormula
  depth_preprocIn_le _ _ _ := Nat.zero_le _
  poly_shiftIn v i := by simp [SPFormula.polynomial_affineInput]
  pDepth_shiftIn v i := SPFormula.productDepth_affineInput _ _ _ i
  depth_shiftIn_le _ _ := Nat.zero_le _
  poly_subsetLowPartNodes := SPFormula.polynomial_subsetLowPartNodes
  pDepth_subsetLowPartNodes_le nodes S r x :=
    (SPFormula.productDepth_subsetLowPartNodes_le nodes S r x).trans (Nat.le_succ _)
  depth_subsetLowPartNodes_le _ _ _ _ := Nat.zero_le _

private noncomputable def spCircuitCharPOps (L : Type*) [Field L] : CharPOps L (SPCircuit L) where
  poly := SPCircuit.polynomial
  pDepth := SPCircuit.productDepth
  depth := Circuit.depth
  const := SPCircuit.const
  add := SPCircuit.add
  prodOn := SPCircuit.prodOn
  subst := SPCircuit.substCircuit
  preprocIn := preprocInputCircuit
  shiftIn v := SPCircuit.affineInput id (fun _ => 1) v
  subsetLowPartNodes := SPCircuit.subsetLowPartNodes
  poly_const := SPCircuit.polynomial_const
  pDepth_const := SPCircuit.productDepth_const
  depth_const_le c := (SPCircuit.depth_const c).le
  poly_add := SPCircuit.polynomial_add
  pDepth_add_le := SPCircuit.productDepth_add_le
  depth_add_le := SPCircuit.depth_add_le
  poly_prodOn := SPCircuit.polynomial_prodOn
  pDepth_prodOn_le _ _ h := SPCircuit.productDepth_prodOn_le h
  depth_prodOn_le _ _ h := SPCircuit.depth_prodOn_le h
  poly_subst := SPCircuit.polynomial_substCircuit
  pDepth_subst_le h x := SPCircuit.productDepth_substCircuit_le h x
  depth_subst_le h x := SPCircuit.depth_substCircuit_le h x
  poly_preprocIn := polynomial_preprocInputCircuit
  pDepth_preprocIn := productDepth_preprocInputCircuit
  depth_preprocIn_le := depth_preprocInputCircuit_le
  poly_shiftIn v i := by simp [SPCircuit.polynomial_affineInput]
  pDepth_shiftIn v i := SPCircuit.productDepth_affineInput _ _ _ i
  depth_shiftIn_le v i := SPCircuit.depth_affineInput_le _ _ _ i
  poly_subsetLowPartNodes := SPCircuit.polynomial_subsetLowPartNodes
  pDepth_subsetLowPartNodes_le nodes S r x :=
    (SPCircuit.productDepth_subsetLowPartNodes_le nodes S r x).trans (Nat.le_succ _)
  depth_subsetLowPartNodes_le := SPCircuit.depth_subsetLowPartNodes_le

private theorem spFormulaCharPSizeSpec {L : Type*} [Field L] {n d : ℕ} (F_in : SPFormula L n) :
    CharPSizeSpec (spFormulaCharPOps L) (fun x => x.nodeCount) n d (d + 5) 25 F_in := by
  set M := d + 5
  have hM5 : 5 ≤ M := by omega
  have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p ℓ e _ _ _ hpe hpℓe hpℓ he a b α_i ψ Q F_sh hdeg hψ0 hQ0 hfac
    dsimp only [spFormulaCharPOps] at F_sh hdeg hfac ⊢
    obtain ⟨F_ψ, hFψ_p, hFψ_pd, hFψ_nc⟩ :=
      exists_spFormula_implicit_root_charP (F := L) (L := L) (Fact.out : p.Prime).pos hpe
        F_sh hdeg hψ0 hQ0 hfac
    refine ⟨F_ψ, hFψ_p, hFψ_pd, Nat.zero_le _, ?_⟩
    have hbase : (d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + 2 ≤ 8 * M ^ 3 :=
      (charP_size_poly_bounds d n (p ^ ℓ) e hpℓe hpℓ he).1
    have hFsh_nc : F_sh.nodeCount ≤ 12 * F_in.nodeCount := by
      have h1 := SPFormula.nodeCount_substFormula_le (S := 4)
        (fun j => (nodeCount_preprocInputFormula a b j).le) (by omega) F_in
      have h2 := SPFormula.nodeCount_substFormula_le (S := 3)
        (G := (SPFormula.affineInput id (fun _ => (1 : L)) (Fin.lastCases α_i fun _ => 0) :
          Fin (n + 1) → SPFormula L (n + 1)))
        (fun k => (SPFormula.nodeCount_affineInput _ _ _ k).le) (by omega)
        (SPFormula.substFormula (preprocInputFormula a b) F_in)
      change (SPFormula.substFormula
        (SPFormula.affineInput id (fun _ => (1 : L)) (Fin.lastCases α_i fun _ => 0))
        (SPFormula.substFormula (preprocInputFormula a b) F_in)).nodeCount ≤ _
      linarith
    have hpow5 : ((d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + 2) ^ 5 ≤ 32768 * M ^ 15 :=
      (Nat.pow_le_pow_left hbase 5).trans_eq (by rw [mul_pow, ← pow_mul]; norm_num)
    have hψ_b : F_ψ.nodeCount ≤ 9437184 * M ^ 15 * F_in.nodeCount := by
      have h1 := hFψ_nc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 24 hpow5) hFsh_nc); linarith
    have h2 : 2 ≤ 2 * (M ^ 15 * F_in.nodeCount) :=
      Nat.le_mul_of_pos_right 2 (Nat.mul_pos (Nat.pow_pos (by omega)) hFin1)
    have hnc_add : (SPFormula.add ![1, α_i ^ (p ^ ℓ)] ![F_ψ, SPFormula.const 1]).nodeCount =
        F_ψ.nodeCount + 2 := by simp [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
    have h_m25 : 9437186 * M ^ 15 ≤ M ^ 25 := pow_scale_le (k := 10) hM5 (by norm_num)
    linarith [Nat.mul_le_mul_right F_in.nodeCount h_m25,
      show 2 * (M ^ 15 * F_in.nodeCount) = 2 * M ^ 15 * F_in.nodeCount by ring]
  · intro m xs hm hxs
    dsimp only [spFormulaCharPOps]
    change (SPFormula.prodOn univ xs).nodeCount ≤ 2 * M ^ 26 * F_in.nodeCount
    rw [SPFormula.nodeCount_prodOn]
    have hs : ∑ i : Fin m, (xs i).nodeCount ≤ d * (M ^ 25 * F_in.nodeCount) :=
      ((sum_le_sum fun i _ => hxs i).trans_eq (by rw [sum_const, card_fin, smul_eq_mul])).trans
        (Nat.mul_le_mul_right _ hm)
    have h1 : 1 ≤ M ^ 25 * F_in.nodeCount :=
      (Nat.one_le_pow 25 M (by omega)).trans (Nat.le_mul_of_pos_right _ hFin1)
    have h26 : (d + 1) * (M ^ 25 * F_in.nodeCount) ≤ M ^ 26 * F_in.nodeCount :=
      (Nat.mul_le_mul_right _ (by omega : d + 1 ≤ M)).trans_eq (by rw [← mul_assoc, ← pow_succ'])
    linarith [Nat.zero_le (M ^ 26 * F_in.nodeCount)]
  · intro nodes x hx
    dsimp only [spFormulaCharPOps]
    change (SPFormula.subsetLowPartNodes nodes univ d x).nodeCount ≤ 7 * M ^ 28 * F_in.nodeCount
    have hx' : x.nodeCount ≤ 2 * M ^ 26 * F_in.nodeCount := hx
    have hd2 : 3 * (d ^ 2 + 1) ≤ 3 * M ^ 2 := by
      have : M ^ 2 = d ^ 2 + 10 * d + 25 := by dsimp [M]; ring
      omega
    have h1 : 1 ≤ M ^ 28 * F_in.nodeCount :=
      (Nat.one_le_pow 28 M (by omega)).trans (Nat.le_mul_of_pos_right _ hFin1)
    refine (SPFormula.nodeCount_subsetLowPartNodes_le nodes univ d x).trans ?_
    have hmul := Nat.mul_le_mul hd2 hx'
    have heq (A B W : ℕ) : (3 * A) * (2 * B * W) = 6 * (A * B) * W := by ring
    rw [heq, show M ^ 2 * M ^ 26 = M ^ 28 by rw [← pow_add]] at hmul
    linarith
  · intro c v x hx
    dsimp only [spFormulaCharPOps]
    change (SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) v)
      (SPFormula.add ![c] ![x])).nodeCount ≤ M ^ 30 * F_in.nodeCount
    have hx' : x.nodeCount ≤ 7 * M ^ 28 * F_in.nodeCount := hx
    have h1 : 1 ≤ M ^ 28 * F_in.nodeCount :=
      (Nat.one_le_pow 28 M (by omega)).trans (Nat.le_mul_of_pos_right _ hFin1)
    have hsc : (SPFormula.add ![c] ![x]).nodeCount ≤ 8 * M ^ 28 * F_in.nodeCount := by
      have : (SPFormula.add ![c] ![x]).nodeCount = x.nodeCount + 1 := by
        simp [SPFormula.add, Formula.nodeCount_gate]
      linarith
    refine (SPFormula.nodeCount_substFormula_le (S := 3)
      (fun i => (SPFormula.nodeCount_affineInput _ _ _ i).le) (by omega) _).trans ?_
    have h24 : 24 * M ^ 28 ≤ M ^ 30 := pow_scale_le (k := 2) hM5 (by norm_num)
    exact ((Nat.mul_le_mul_right 3 hsc).trans_eq (by ring)).trans (Nat.mul_le_mul_right _ h24)

private theorem spCircuitCharPSizeSpec {L : Type*} [Field L] {n d : ℕ} (C_in : SPCircuit L n) :
    CharPSizeSpec (spCircuitCharPOps L) (fun x => x.wireSize) n d (d + n + 6) 31 C_in := by
  set R := d + n + 6
  have ⟨hR6, hR1⟩ : 6 ≤ R ∧ 1 ≤ R := by omega
  have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
  have hleR {a k : ℕ} (hk : 1 ≤ k) (ha : a ≤ R) : a ≤ R ^ k * C_in.wireSize :=
    (ha.trans (Nat.le_self_pow (by omega) R)).trans (Nat.le_mul_of_pos_right _ hW1)
  have hleR3 {a k : ℕ} (hk : 3 ≤ k) (ha : a ≤ 6 * R ^ 2) : a ≤ R ^ k * C_in.wireSize :=
    ((ha.trans (pow_scale_le (k := 1) hR6 (by norm_num))).trans
      (Nat.pow_le_pow_right hR1 hk)).trans (Nat.le_mul_of_pos_right _ hW1)
  obtain ⟨-, -, hnR1, hnR2, -, hd2_R2, hn1_sq_R2, hd2n_R2, haff_R2⟩ :=
    charP_size_poly_bounds d n 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  change _ ≤ 5 * R ^ 2 at hnR1 hnR2
  change _ ≤ R ^ 2 at hd2_R2 hn1_sq_R2
  change _ ≤ 2 * R ^ 2 at hd2n_R2
  change _ ≤ 4 * R ^ 2 at haff_R2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p ℓ e _ _ _ hpe hpℓe hpℓ he a b α_i ψ Q C_sh hdeg hψ0 hQ0 hfac
    dsimp only [spCircuitCharPOps] at C_sh hdeg hfac ⊢
    let C_Pf := SPCircuit.substCircuit (preprocInputCircuit a b) C_in
    let shIn : Fin (n + 1) → SPCircuit L (n + 1) :=
      SPCircuit.affineInput id (fun _ => (1 : L)) (Fin.lastCases α_i fun _ => 0)
    obtain ⟨C_ψ, hCψ_p, hCψ_pd, hCψ_d, hCψ_ws⟩ :=
      exists_spCircuit_implicit_root_charP (F := L) (L := L) (Fact.out : p.Prime).pos hpe
        C_sh hdeg hψ0 hQ0 hfac
    refine ⟨C_ψ, hCψ_p, hCψ_pd, hCψ_d, ?_⟩
    have hbase : (d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + n + 3 ≤ 8 * R ^ 3 :=
      (charP_size_poly_bounds d n (p ^ ℓ) e hpℓe hpℓ he).2.2.2.2.1
    have hCPf_ws : C_Pf.wireSize ≤ 6 * R ^ 2 * C_in.wireSize := by
      have h1 := SPCircuit.wireSize_substCircuit_le (preprocInputCircuit a b) C_in
      have hs : ∑ j : Fin n, (preprocInputCircuit a b j).wireSize ≤ n * (4 * n + 9) :=
        (sum_le_sum fun j _ => wireSize_preprocInputCircuit_le a b j).trans_eq
          (by rw [sum_const, card_fin, smul_eq_mul])
      have h5 := ((Nat.add_le_add_right hs (n + 1)).trans hnR1).trans
        (Nat.le_mul_of_pos_right _ hW1)
      have h1R : C_in.wireSize ≤ R ^ 2 * C_in.wireSize := by
        simpa using Nat.mul_le_mul_right C_in.wireSize (Nat.one_le_pow 2 R hR1)
      linarith
    have hCsh_ws : C_sh.wireSize ≤ 11 * R ^ 2 * C_in.wireSize := by
      have h1 := SPCircuit.wireSize_substCircuit_le shIn C_Pf
      have hs : ∑ k : Fin (n + 1), (shIn k).wireSize ≤ (n + 1) * (3 * n + 7) :=
        (sum_le_sum fun k _ => show (shIn k).wireSize ≤ 3 * n + 7 from
          (SPCircuit.wireSize_affineInput_le (id : Fin (n + 1) → Fin (n + 1))
            (fun _ => (1 : L)) (Fin.lastCases α_i fun _ => 0) k).trans (by omega)).trans_eq
          (by rw [sum_const, card_fin, smul_eq_mul])
      have h5 := ((Nat.add_le_add_right hs (n + 1)).trans hnR2).trans
        (Nat.le_mul_of_pos_right _ hW1)
      change (SPCircuit.substCircuit shIn C_Pf).wireSize ≤ _
      linarith
    have hpow6 : ((d + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + n + 3) ^ 6 ≤
        262144 * R ^ 18 :=
      (Nat.pow_le_pow_left hbase 6).trans_eq (by rw [mul_pow, ← pow_mul]; norm_num)
    have hψ_ws : C_ψ.wireSize ≤ 69206016 * R ^ 20 * C_in.wireSize := by
      have h1 := hCψ_ws.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 24 hpow6) hCsh_ws)
      have hlin (A B W : ℕ) : 24 * (262144 * A) * (11 * B * W) = 69206016 * (A * B) * W := by ring
      rwa [hlin, ← pow_add] at h1
    have hφ_ws := SPCircuit.wireSize_add_le ![1, α_i ^ (p ^ ℓ)] ![C_ψ, SPCircuit.const 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      SPCircuit.wireSize_const] at hφ_ws
    have htail : 2 * n + 4 ≤ 4 * R ^ 20 * C_in.wireSize :=
      (show 2 * n + 4 ≤ 4 * R by omega).trans
        ((Nat.mul_le_mul_left 4 (hleR (k := 20) (by omega) le_rfl)).trans_eq (by ring))
    exact (show (SPCircuit.add ![1, α_i ^ (p ^ ℓ)] ![C_ψ, SPCircuit.const 1]).wireSize ≤
        69206020 * R ^ 20 * C_in.wireSize by linarith).trans
      (Nat.mul_le_mul_right _ (pow_scale_le (k := 11) hR6 (by norm_num)))
  · intro m xs hm hxs
    dsimp only [spCircuitCharPOps]
    change (SPCircuit.prodOn univ xs).wireSize ≤ 2 * R ^ 32 * C_in.wireSize
    refine (SPCircuit.wireSize_prodOn_le univ xs).trans ?_
    have hs : ∑ i ∈ (univ : Finset (Fin m)), (xs i).wireSize ≤ R ^ 32 * C_in.wireSize :=
      (((sum_le_sum fun i _ => hxs i).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])).trans
        (Nat.mul_le_mul_right _ (by omega : m ≤ R))).trans_eq (by rw [← mul_assoc, ← pow_succ'])
    rw [card_univ, Fintype.card_fin]
    linarith [hleR (a := m + n + 1) (k := 32) (by omega) (by omega)]
  · intro nodes x hx
    dsimp only [spCircuitCharPOps]
    change (SPCircuit.subsetLowPartNodes nodes univ d x).wireSize ≤ 7 * R ^ 34 * C_in.wireSize
    have hx' : x.wireSize ≤ 2 * R ^ 32 * C_in.wireSize := hx
    refine (SPCircuit.wireSize_subsetLowPartNodes_le nodes univ d x).trans ?_
    have hn2 : 4 * (n + 1) ^ 2 ≤ R ^ 32 * C_in.wireSize :=
      hleR3 (by omega) (by linarith [hn1_sq_R2])
    have hmul : (d ^ 2 + 1) * (x.wireSize + 4 * (n + 1) ^ 2) ≤ 3 * R ^ 34 * C_in.wireSize := by
      have h1 := Nat.mul_le_mul hd2_R2 (Nat.add_le_add hx' hn2)
      have heq (A B W : ℕ) : A * (2 * B * W + B * W) = 3 * (A * B) * W := by ring
      rwa [heq, show R ^ 2 * R ^ 32 = R ^ 34 by rw [← pow_add]] at h1
    linarith [hleR3 (a := (d ^ 2 + 1) + n + 1) (k := 34) (by omega)
        (by linarith [hd2n_R2, Nat.zero_le (R ^ 2)]),
      Nat.zero_le (R ^ 34 * C_in.wireSize)]
  · intro c v x hx
    dsimp only [spCircuitCharPOps]
    change (SPCircuit.substCircuit (SPCircuit.affineInput id (fun _ => 1) v)
      (SPCircuit.add ![c] ![x])).wireSize ≤ R ^ 36 * C_in.wireSize
    have hx' : x.wireSize ≤ 7 * R ^ 34 * C_in.wireSize := hx
    have hsc_ws : (SPCircuit.add ![c] ![x]).wireSize ≤ 8 * R ^ 34 * C_in.wireSize := by
      have h1 := SPCircuit.wireSize_add_le ![c] ![x]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
      linarith [hleR (a := n + 2) (k := 34) (by omega) (by omega)]
    refine (SPCircuit.wireSize_substCircuit_le _ _).trans ?_
    have haff : (∑ i : Fin n, (SPCircuit.affineInput id (fun _ => (1 : L)) v i).wireSize) + n ≤
        R ^ 34 * C_in.wireSize := by
      have hs : ∑ i : Fin n, (SPCircuit.affineInput id (fun _ => (1 : L)) v i).wireSize ≤
          n * (3 * n + 4) :=
        (sum_le_sum fun i _ => SPCircuit.wireSize_affineInput_le _ _ _ i).trans_eq
          (by rw [sum_const, card_fin, smul_eq_mul])
      exact hleR3 (by omega)
        (by linarith [Nat.add_le_add_right hs n, haff_R2, Nat.zero_le (R ^ 2)])
    exact (show (∑ i : Fin n, (SPCircuit.affineInput id (fun _ => (1 : L)) v i).wireSize) +
      (SPCircuit.add ![c] ![x]).wireSize + n ≤ 9 * R ^ 34 * C_in.wireSize by linarith).trans
      (Nat.mul_le_mul_right _ (pow_scale_le (k := 2) hR6 (by norm_num)))

/-- **Positive-characteristic `SPFormula` factor closure over PerfectField → IsAlgClosed** for an
irreducible divisor `g ∣ f` of exact multiplicity `p ^ ℓ * e` (`Nat.Coprime p e`). -/
theorem exists_spFormula_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L] {n d ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (F_in : SPFormula F n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula L n,
      F_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      F_out.productDepth ≤ F_in.productDepth + 5 ∧
      F_out.nodeCount ≤ charPFormulaCost d * F_in.nodeCount := by
  let F_L := SPFormula.mapScalars F_in (algebraMap F L)
  obtain ⟨F_out, hpoly, hpd, -, hnc⟩ :=
    exists_charP_repr_pow_of_irreducible_dvd (spFormulaCharPOps L) (fun x => x.nodeCount)
      hpe hf0 hd hg_irr hndvd hf_eq F_L
      ((SPFormula.polynomial_mapScalars (algebraMap F L) F_in).trans (congrArg _ hF_in))
      (spFormulaCharPSizeSpec F_L)
  dsimp only [spFormulaCharPOps] at hpoly hpd
  rw [SPFormula.productDepth_mapScalars] at hpd
  rw [SPFormula.nodeCount_mapScalars] at hnc
  exact ⟨F_out, hpoly, hpd, hnc⟩

/-- **Positive-characteristic `SPCircuit` factor closure over PerfectField → IsAlgClosed** for an
irreducible divisor `g ∣ f` of exact multiplicity `p ^ ℓ * e` (`Nat.Coprime p e`). -/
theorem exists_spCircuit_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L] {n d ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ C_out : SPCircuit L n,
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 5 ∧
      C_out.depth ≤ C_in.depth + 23 ∧
      SPCircuit.wireSize C_out ≤ (d + n + 6) ^ 36 * SPCircuit.wireSize C_in := by
  let C_L := SPCircuit.mapScalars C_in (algebraMap F L)
  obtain ⟨C_out, hpoly, hpd, hd_out, hws⟩ :=
    exists_charP_repr_pow_of_irreducible_dvd (spCircuitCharPOps L) (fun x => x.wireSize)
      hpe hf0 hd hg_irr hndvd hf_eq C_L
      ((SPCircuit.polynomial_mapScalars (algebraMap F L) C_in).trans (congrArg _ hC_in))
      (spCircuitCharPSizeSpec C_L)
  dsimp only [spCircuitCharPOps] at hpoly hpd hd_out
  rw [SPCircuit.productDepth_mapScalars] at hpd
  rw [SPCircuit.depth_mapScalars] at hd_out
  rw [SPCircuit.wireSize_mapScalars] at hws
  exact ⟨C_out, hpoly, hpd, hd_out, hws⟩

/-- **Positive-characteristic binary `Formula` factor closure** for an irreducible divisor `g ∣ f`
of exact multiplicity `p ^ ℓ * e` over `PerfectField F` via `IsAlgClosed L`. -/
theorem exists_arithFormula_pow_charP_of_irreducible_dvd {F L : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [PerfectField F] [Field L] [IsAlgClosed L] [Algebra F L]
    {n d ℓ e : ℕ} (hpe : Nat.Coprime p e)
    {f g q : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hg_irr : Irreducible g) (hndvd : ¬ g ∣ q) (hf_eq : f = g ^ (p ^ ℓ * e) * q)
    (F_in : Formula (arithSignature F) n) (hF_in : Formula.arithPoly F_in = f) :
    ∃ F_out : Formula (arithSignature L) n,
      Formula.arithPoly F_out = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      F_out.nodeCount ≤ 5 * charPFormulaCost d * F_in.nodeCount := by
  obtain ⟨F_sp, hpoly, -, hnc⟩ :=
    exists_spFormula_pow_charP_of_irreducible_dvd (L := L) hpe hf0 hd hg_irr hndvd hf_eq
      (arithFormulaToSPFormula F_in)
      ((polynomial_arithFormulaToSPFormula F_in).trans hF_in)
  refine ⟨spFormulaToArithFormula F_sp,
    (arithPoly_spFormulaToArithFormula F_sp).trans hpoly, ?_⟩
  rw [nodeCount_arithFormulaToSPFormula] at hnc
  exact (nodeCount_spFormulaToArithFormula_le F_sp).trans
    ((Nat.mul_le_mul_left 5 hnc).trans_eq (by ring))

/-- **Positive-characteristic constant-depth `SPCircuit` closure for arbitrary divisors `g ∣ f`**:
for any divisor `g ∣ f` (`f ≠ 0`, `f.totalDegree ≤ d`), there exists `ℓ ≤ Nat.log p d` such that
`g ^ (p ^ ℓ)` is computed over `L` within constant additive depth and `poly(d, n)` wire-size
overhead. -/
theorem exists_spCircuit_pow_charP_of_dvd_log {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Field L] [IsAlgClosed L] [Algebra F L] {n d : ℕ}
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ (ℓ : ℕ) (C_out : SPCircuit L n),
      ℓ ≤ Nat.log p d ∧
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 8 ∧
      C_out.depth ≤ C_in.depth + 26 ∧
      SPCircuit.wireSize C_out ≤ charPCircuitCost d n * SPCircuit.wireSize C_in := by
  classical
  have hp_prime : p.Prime := Fact.out
  let ι : F →+* L := algebraMap F L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  set f_L := MvPolynomial.map ι f
  set g_L := MvPolynomial.map ι g
  have hfL0 : f_L ≠ 0 :=
    fun h0 => hf0 (MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm))
  have hgL0 : g_L ≠ 0 := fun h0 =>
    hf0 (zero_dvd_iff.mp ((MvPolynomial.map_injective ι ι.injective
      (h0.trans (map_zero _).symm)) ▸ hdvd))
  have hfL_deg : f_L.totalDegree ≤ d := (totalDegree_map_le ι f).trans hd
  have hdvd_L : g_L ∣ f_L := map_dvd (MvPolynomial.map ι) hdvd
  have hgL_deg : g_L.totalDegree ≤ d := by
    obtain ⟨u, hu⟩ := hdvd_L
    have htot := hu ▸ hfL_deg
    rw [MvPolynomial.totalDegree_mul_of_isDomain hgL0 (right_ne_zero_of_mul (hu ▸ hfL0))] at htot
    omega
  obtain ⟨c_g, k_irr, hs, _, hk_le, hgL_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hgL0
  let C_fL : SPCircuit L n := SPCircuit.mapScalars C_in ι
  have hCfL_poly : C_fL.polynomial = f_L :=
    (SPCircuit.polynomial_mapScalars ι C_in).trans (congrArg (MvPolynomial.map ι) hC_in)
  have hirr_data : ∀ j : Fin k_irr, ∃ (ℓ_j : ℕ) (C_j : SPCircuit L n),
      p ^ ℓ_j ≤ d ∧ ℓ_j ≤ Nat.log p d ∧ C_j.polynomial = (hs j) ^ (p ^ ℓ_j) ∧
      C_j.productDepth ≤ C_in.productDepth + 5 ∧ C_j.depth ≤ C_in.depth + 23 ∧
      SPCircuit.wireSize C_j ≤ (d + n + 6) ^ 36 * SPCircuit.wireSize C_in := fun j => by
    obtain ⟨hh_irr, hm1, hh_dvd_gL⟩ := hhs j
    obtain ⟨M_j, u_j, hM1, hMd_mul, _, hndvd_u, hfL_fac⟩ :=
      exists_pow_mul_not_dvd_of_irreducible hh_irr hfL0 (hh_dvd_gL.trans hdvd_L)
    have hM0 : M_j ≠ 0 := by omega
    have hM_le : M_j ≤ d := (Nat.le_mul_of_pos_right M_j hm1).trans (hMd_mul.trans hfL_deg)
    let ℓ_j := M_j.factorization p
    let e_j := ordCompl[p] M_j
    have hM_eq : M_j = p ^ ℓ_j * e_j := (Nat.ordProj_mul_ordCompl_eq_self M_j p).symm
    have hpℓ_le_d : p ^ ℓ_j ≤ d :=
      (Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos p hM0)).trans (hM_eq ▸ hM_le)
    obtain ⟨C_j, hCj_poly, hCj_pd, hCj_d, hCj_ws⟩ :=
      exists_spCircuit_pow_charP_of_irreducible_dvd (F := L) (L := L)
        (Nat.coprime_ordCompl hp_prime hM0) hfL0 hfL_deg hh_irr hndvd_u
        (hM_eq ▸ hfL_fac) C_fL hCfL_poly
    rw [Algebra.algebraMap_self, MvPolynomial.map_id] at hCj_poly
    rw [SPCircuit.productDepth_mapScalars] at hCj_pd
    rw [SPCircuit.depth_mapScalars] at hCj_d
    rw [SPCircuit.wireSize_mapScalars] at hCj_ws
    exact ⟨ℓ_j, C_j, hpℓ_le_d, Nat.le_log_of_pow_le hp_prime.one_lt hpℓ_le_d,
      hCj_poly, hCj_pd, hCj_d, hCj_ws⟩
  choose ℓ_fn C_fn hpℓ_fn hℓ_log_fn hC_poly_fn hC_pd_fn hC_d_fn hC_ws_fn using hirr_data
  let ℓ : ℕ := (univ : Finset (Fin k_irr)).sup ℓ_fn
  have hpℓ_max_le : p ^ ℓ ≤ d + 1 := by
    rcases eq_or_ne k_irr 0 with rfl | hk0
    · simp [ℓ]
    · obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup univ
        (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk0))) ℓ_fn
      exact (show ℓ = ℓ_fn j₀ from hj₀) ▸ (hpℓ_fn j₀).trans (Nat.le_succ d)
  let C_raised (j : Fin k_irr) : SPCircuit L n :=
    SPCircuit.prodOn (range (p ^ (ℓ - ℓ_fn j))) fun _ => C_fn j
  let C_prod : SPCircuit L n := SPCircuit.prodOn univ C_raised
  let C_out : SPCircuit L n := SPCircuit.add ![c_g ^ (p ^ ℓ)] ![C_prod]
  refine ⟨ℓ, C_out, Finset.sup_le fun j _ => hℓ_log_fn j, ?_, ?_, ?_, ?_⟩
  · have hraised_poly (j : Fin k_irr) : (C_raised j).polynomial = (hs j) ^ (p ^ ℓ) := by
      simp only [C_raised, SPCircuit.polynomial_prodOn, prod_const, card_range, hC_poly_fn,
        ← pow_mul, ← pow_add]
      rw [Nat.add_sub_of_le (Finset.le_sup (f := ℓ_fn) (mem_univ j))]
    simp only [C_out, C_prod, SPCircuit.polynomial_add, Fin.sum_univ_one, Matrix.cons_val_zero,
      SPCircuit.polynomial_prodOn, hraised_poly]
    rw [_root_.map_pow (MvPolynomial.map ι) g (p ^ ℓ)]
    change _ = g_L ^ (p ^ ℓ)
    rw [hgL_eq, mul_pow, ← C_pow, prod_pow]
  · refine SPCircuit.productDepth_add_le _ _ fun idx => by
      fin_cases idx
      exact (SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 6) fun j _ =>
        (SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 5)
          fun _ _ => hC_pd_fn j).trans (by omega)).trans (by omega)
  · refine (SPCircuit.depth_add_le (D := C_in.depth + 25) _ _ fun idx => by
      fin_cases idx
      exact SPCircuit.depth_prodOn_le (D := C_in.depth + 24) fun j _ =>
        SPCircuit.depth_prodOn_le (D := C_in.depth + 23) fun _ _ => hC_d_fn j).trans (by omega)
  · rw [charPCircuitCost]
    have hk_d : k_irr ≤ d := hk_le.trans hgL_deg
    have hp_sub_all (j : Fin k_irr) : p ^ (ℓ - ℓ_fn j) ≤ d + 1 :=
      (Nat.pow_le_pow_right hp_prime.pos (Nat.sub_le _ _)).trans hpℓ_max_le
    set R := d + n + 6
    have ⟨hR6, hR1⟩ : 6 ≤ R ∧ 1 ≤ R := by omega
    have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
    have hleR {a k : ℕ} (hk : 2 ≤ k) (ha : a ≤ 2 * R) : a ≤ R ^ k * C_in.wireSize :=
      ((ha.trans (by nlinarith : 2 * R ≤ R ^ 2)).trans (Nat.pow_le_pow_right hR1 hk)).trans
        (Nat.le_mul_of_pos_right _ hW1)
    have hraised_ws (j : Fin k_irr) : (C_raised j).wireSize ≤ 2 * R ^ 37 * C_in.wireSize := by
      refine (SPCircuit.wireSize_prodOn_le _ _).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
      have hmul : p ^ (ℓ - ℓ_fn j) * (C_fn j).wireSize ≤ R ^ 37 * C_in.wireSize :=
        (Nat.mul_le_mul ((hp_sub_all j).trans (by omega : d + 1 ≤ R))
          (hC_ws_fn j)).trans_eq (by rw [← mul_assoc, ← pow_succ'])
      linarith [hleR (a := p ^ (ℓ - ℓ_fn j) + n + 1) (k := 37) (by omega)
        (by have := hp_sub_all j; omega)]
    have hprod_ws : C_prod.wireSize ≤ 3 * R ^ 38 * C_in.wireSize := by
      refine (SPCircuit.wireSize_prodOn_le univ C_raised).trans ?_
      have hs_sum : ∑ j ∈ (univ : Finset (Fin k_irr)), (C_raised j).wireSize ≤
          2 * R ^ 38 * C_in.wireSize := by
        have h1 := ((sum_le_sum fun j _ => hraised_ws j).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])).trans
          (Nat.mul_le_mul_right _ (by omega : k_irr ≤ R))
        have hlin (A B W : ℕ) : A * (2 * B * W) = 2 * (A * B) * W := by ring
        rwa [hlin, show R * R ^ 37 = R ^ 38 by rw [← pow_succ']] at h1
      rw [card_univ, Fintype.card_fin]
      linarith [hleR (a := k_irr + n + 1) (k := 38) (by omega) (by omega)]
    have h1 := SPCircuit.wireSize_add_le ![c_g ^ (p ^ ℓ)] ![C_prod]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
    exact (show C_out.wireSize ≤ 4 * R ^ 38 * C_in.wireSize by
      linarith [hleR (a := n + 2) (k := 38) (by omega) (by omega)]).trans
      (Nat.mul_le_mul_right _ (pow_scale_le (k := 2) hR6 (by norm_num)))

end CharPClosure

section SanityChecks

private example :
    let F := ZMod 2
    let L := AlgebraicClosure F
    let g : MvPolynomial (Fin 2) F := X 0
    (∃ F_out : SPFormula L 2,
      F_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (2 ^ 1)) ∧
      F_out.productDepth ≤ 6 ∧
      F_out.nodeCount ≤ charPFormulaCost 3 * 4) ∧
    (∃ C_out : SPCircuit L 2,
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (2 ^ 1)) ∧
      C_out.productDepth ≤ 6) ∧
    (∃ ℓ : ℕ, ∃ C_out : SPCircuit L 2,
      ℓ ≤ Nat.log 2 3 ∧
      C_out.polynomial = MvPolynomial.map (algebraMap F L) (g ^ (2 ^ ℓ))) := by
  intro F L g
  let f : MvPolynomial (Fin 2) F := (X 0) ^ 2 * X 1
  have hq : ¬ g ∣ (X 1 : MvPolynomial (Fin 2) F) := by
    rintro ⟨u, hu⟩
    have h0 := congrArg (MvPolynomial.eval ![0, 1]) hu
    simp [g] at h0
  have hf_eq : f = g ^ (2 ^ 1 * 1) * X 1 := by simp [f, g]
  have hf0 : f ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![1, 1]) h0
    simp [f] at h1
  have hdeg : f.totalDegree ≤ 3 := by
    dsimp only [f]
    total_degree
  have hg_irr : Irreducible g := by
    rw [← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv F 1).toMulEquiv]
    simpa [g, MvPolynomial.finSuccEquiv_X_zero] using
      (Polynomial.irreducible_X (R := MvPolynomial (Fin 1) F))
  let F_in : SPFormula F 2 := SPFormula.mul ![Formula.input 0, Formula.input 0, Formula.input 1]
  have hF_poly : F_in.polynomial = f := by
    simp [F_in, f, SPFormula.polynomial_mul, Fin.prod_univ_three, sq]
  have hF_pd : F_in.productDepth ≤ 1 := by
    rw [show F_in = SPFormula.mul ![Formula.input 0, Formula.input 0, Formula.input 1] from rfl,
      SPFormula.productDepth_mul]
    refine Nat.add_le_add_right (Finset.sup_le fun i _ => ?_) 1
    fin_cases i <;> simp
  have hF_nc : F_in.nodeCount = 4 := by
    simp [F_in, SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_three]
  obtain ⟨F_out, hFp, hFpd, hFnc⟩ :=
    exists_spFormula_pow_charP_of_irreducible_dvd (F := F) (L := L) (p := 2) (d := 3)
      (ℓ := 1) (e := 1) (by decide) hf0 hdeg hg_irr hq hf_eq F_in hF_poly
  let C_in : SPCircuit F 2 :=
    SPCircuit.mul ![SPCircuit.input 0, SPCircuit.input 0, SPCircuit.input 1]
  have hC_poly : C_in.polynomial = f := by
    simp [C_in, f, SPCircuit.polynomial_mul, SPCircuit.polynomial_input, Fin.prod_univ_three, sq]
  have hC_pd : C_in.productDepth ≤ 1 := by
    refine (SPCircuit.productDepth_mul_le (Δ := 0) _ fun i => ?_).trans (by omega)
    fin_cases i <;> simp [SPCircuit.productDepth_input]
  obtain ⟨C_out, hCp, hCpd, -, -⟩ :=
    exists_spCircuit_pow_charP_of_irreducible_dvd (F := F) (L := L) (p := 2) (d := 3)
      (ℓ := 1) (e := 1) (by decide) hf0 hdeg hg_irr hq hf_eq C_in hC_poly
  obtain ⟨ℓ, C_log, hℓ, hClp, -, -, -⟩ :=
    exists_spCircuit_pow_charP_of_dvd_log (F := F) (L := L) (p := 2) (d := 3) hf0 hdeg
      ⟨g * X 1, by simp [f, g, sq]; ring⟩ C_in hC_poly
  exact ⟨⟨F_out, hFp, by omega, by simpa [hF_nc] using hFnc⟩,
    ⟨C_out, hCp, by omega⟩, ⟨ℓ, C_log, hℓ, hClp⟩⟩

end SanityChecks

end Cslib.Circuits.Arithmetic
