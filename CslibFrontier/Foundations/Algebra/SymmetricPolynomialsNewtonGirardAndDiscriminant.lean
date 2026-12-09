/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherBoundMolienAndRichmanChasm
import CslibFrontier.Foundations.Combinatorics.LindstromGesselViennotAndJacobiTrudi
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.LinearCombination

/-!
# Symmetric Polynomials, Girard–Newton, Brioschi–Trudi, Discriminants, and Quartic Resolvent

Characteristic-free, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of weighted-degree conservation for symmetric
polynomials, Girard–Newton recurrences, determinantal basis transitions, alternating polynomials,
universal integer discriminants, and the quartic resolvent cubic over arbitrary commutative rings
(including rings with zero divisors and characteristic `2`). All public statements use canonical
Mathlib `MvPolynomial.esymm`, `MvPolynomial.hsymm`, `MvPolynomial.psum`, `MvPolynomial.IsSymmetric`,
and `MvPolynomial.esymmAlgHom`:

1. **Exact `sup`-weighted degree conservation:** inhomogeneous `sup`-isobaric weighted degree law
   `g.support.sup (fun α => ∑ i, (i.val + 1) * α i) = f.totalDegree`
   (`gauss_symm_weightedDegree_eq`) over every commutative ring `R`.
2. **Girard–Newton and Brioschi–Trudi determinants:** all three power-sum recurrences for `e_k`,
   `p_k`, and `h_k` including `k > n` (`girard_newton_identities`), and lower-Hessenberg
   determinantal formulas for `p_k`, `k! · e_k`, and `h_k`
   (`brioschi_and_trudi_det_identities`), reusing `Cslib.Combinatorics.LGV.sum_alt_esymm_mul_hsymm`
   for the alternating convolution duality `∑ (-1)^r e_r h_{m-r} = 0`.
3. **Cauchy alternating polynomials, Sylvester's universal `ℤ`-discriminant, Stickelberger `mod 4`,
   and Ferrari–Lagrange's quartic resolvent:** unique `altVandermondePoly R n * s` factorization
   over `2`-regular rings (`cauchy_altMvPoly_iff_of_two_regular`), exact ring-level `2`-regularity
   equivalence and characteristic-`2` counterexample
   (`cauchy_altMvPoly_all_iff_two_regular_and_charTwo`), universal integer discriminant
   `univDiscrimPoly n` with base-change uniqueness, Hankel determinant `det [p_{i + j}]` (delegated
   to `Cslib.Algebra.InvariantTheory.discriminantPoly_eq_det_powerSum` and
   `discriminantPoly_mem_symSubalgebra_and_unique_elemSym`), signed Vieta-derivative product
   (`univDiscrimPoly_spec_and_hankel`), Stickelberger–Schur `P ^ 2 - 4 * Q` decomposition
   (`univDiscrimPoly_stickelberger_mod_four`), exact closed forms for `n = 0..4`
   (`univDiscrimPoly_zero_one_two_three`, `univDiscrimPoly_four`), and Ferrari–Lagrange's resolvent
   cubic satisfying `disc_3(R) = disc_4(f)` over every commutative ring `R`
   (`ferrari_lagrange_quartic_resolvent`).

Relationship to Mathlib and other `CslibFrontier` modules: builds directly on canonical zero-`Real`
Mathlib `Mathlib.RingTheory.MvPolynomial.Symmetric.Defs` / `FundamentalTheorem` / `NewtonIdentities`
and privately reuses `LindstromGesselViennotAndJacobiTrudi.sum_alt_esymm_mul_hsymm` and
`NoetherBoundMolienAndRichmanChasm.discriminantPoly_eq_det_powerSum` /
`discriminantPoly_mem_symSubalgebra_and_unique_elemSym`. Note that
`Mathlib.RingTheory.Polynomial.Resultant.Basic` (`Polynomial.discr`, `Polynomial.resultant_deriv`)
formalizes univariate `R[X]` Sylvester-resultant discriminants rather than universal multivariate
root discriminants. New results here are inhomogeneous `sup`-weighted degree conservation
(`gauss_symm_weightedDegree_eq`), the dual `h_k` Girard–Newton recurrence
(`girard_newton_identities` conjunct 3), Brioschi's `p_k` and `k! · e_k` lower-Hessenberg
determinants (`brioschi_and_trudi_det_identities`), Cauchy's all-ring `2`-regularity `iff` and
`ZMod 2` counterexample, universal `ℤ`-discriminant base-change and signed Vieta-derivative product,
Stickelberger's `P ^ 2 - 4 * Q` identity, the `16`-term quartic `univDiscrimPoly_four`, and
Ferrari–Lagrange's quartic resolvent (`ferrari_lagrange_quartic_resolvent`).

## Main definitions

* `Cslib.Algebra.SymmetricAndDiscriminant.brioschiElemToPowMatrix`,
  `Cslib.Algebra.SymmetricAndDiscriminant.brioschiPowToElemMatrix`,
  `Cslib.Algebra.SymmetricAndDiscriminant.trudiElemToCompHomMatrix`: the three Brioschi–Trudi
  lower-Hessenberg transition matrices on canonical `MvPolynomial.esymm` and `MvPolynomial.psum`.
* `Cslib.Algebra.SymmetricAndDiscriminant.altVandermondePoly`,
  `Cslib.Algebra.SymmetricAndDiscriminant.IsAltMvPoly`,
  `Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly`,
  `Cslib.Algebra.SymmetricAndDiscriminant.ferrariResolventRoots`,
  `Cslib.Algebra.SymmetricAndDiscriminant.ferrariResolventCoeffs`: alternating Vandermonde product,
  alternating polynomial predicate, Sylvester's universal integer discriminant, and Ferrari–Lagrange
  quartic resolvent roots and coefficients.

## Main results

* `Cslib.Algebra.SymmetricAndDiscriminant.gauss_symm_weightedDegree_eq`
* `Cslib.Algebra.SymmetricAndDiscriminant.girard_newton_identities`
* `Cslib.Algebra.SymmetricAndDiscriminant.brioschi_and_trudi_det_identities`
* `Cslib.Algebra.SymmetricAndDiscriminant.cauchy_altMvPoly_iff_of_two_regular`
* `Cslib.Algebra.SymmetricAndDiscriminant.cauchy_altMvPoly_all_iff_two_regular_and_charTwo`
* `Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_spec_and_hankel`
* `Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_stickelberger_mod_four`
* `Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_zero_one_two_three`
* `Cslib.Algebra.SymmetricAndDiscriminant.univDiscrimPoly_four`
* `Cslib.Algebra.SymmetricAndDiscriminant.ferrari_lagrange_quartic_resolvent`

## References

* F. Viète, *De aequationum recognitione et emendatione tractatus duo*, Paris, 1615; A. Girard,
  *Invention nouvelle en l'algèbre*, Amsterdam, 1629; I. Newton, *Arithmetica Universalis*,
  Cambridge, 1707 (manuscript c. 1666); C. F. Gauss, *Demonstratio nova altera theorematis omnem
  functionem algebraicam rationalem integram unius variabilis in factores reales primi vel secundi
  gradus resolvi posse*, *Comment. Soc. Reg. Sci. Gottingensis Recent.* 3 (1816), 107–134 (*Werke*
  Vol. 3, 31–56); I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford
  University Press, 1995, Ch. I, §2, pp. 19–28.
* F. Brioschi, *Sulle funzioni simmetriche delle radici delle equazioni*, *Ann. Sci. Mat. Fis.* 5
  (1854), 313–315 & 422–428; N. Trudi, *Intorno ad un determinante più generale di quello che suol
  dirsi determinante delle radici di una equazione, ed alle funzioni simmetriche complete di queste
  radici*, *Rend. Accad. Sci. Fis. Mat. Napoli* 3 (1864), 121–134 (and *Intorno ad alcune formole
  di sviluppo*, *Rend. Accad. Sci. Fis. Mat. Napoli* 1 (1862), 135–143).
* A.-L. Cauchy, *Mémoire sur les fonctions qui ne peuvent obtenir que deux valeurs égales et de
  signes contraires par suite des transpositions opérées entre les variables qu'elles renferment*,
  *J. École Polytech.* 10, Cahier 17 (1815), 29–112; J. J. Sylvester, *On Rational Derivation from
  Equations of Coexistence, that is to say, a New and Extended Theory of Elimination*, *Phil. Mag.*
  15 (1839), 428–435 & 16 (1840), 37–43, and *A Method of determining by mere Inspection the
  Derivatives from two Equations of any Degree*, *Phil. Mag.* 16 (1840), 132–135; L. Stickelberger,
  *Über eine neue Eigenschaft der Diskriminanten algebraischer Zahlkörper*, *Verh. I. Internat.
  Math.-Kongr. Zürich 1897*, Teubner, Leipzig, 1898, 182–193; I. Schur, *Elementarer Beweis eines
  Satzes von L. Stickelberger*, *Math. Z.* 29 (1929), 464–465; L. Ferrari, in G. Cardano, *Ars
  Magna*, Nuremberg, 1545; J.-L. Lagrange, *Réflexions sur la résolution algébrique des équations*,
  *Nouv. Mém. Acad. Roy. Berlin* 1770 (pub. 1772), 134–215 & 1771 (pub. 1773), 138–253.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.SymmetricAndDiscriminant

open scoped BigOperators

universe u

/-! ### 1. Exact inhomogeneous `sup`-weighted degree conservation -/

private theorem esymm_fin_self (R : Type u) [CommRing R] (n : ℕ) :
    MvPolynomial.esymm (Fin n) R n = ∏ i : Fin n, MvPolynomial.X i := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  simp only [MvPolynomial.esymm, ← hcard, Finset.powersetCard_self, Finset.sum_singleton]

private theorem isHomogeneous_esymm_fin (R : Type u) [CommRing R] (n k : ℕ) :
    (MvPolynomial.esymm (Fin n) R k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).right
  have hk : k = ∑ _i ∈ s, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
  rw [hk]
  exact MvPolynomial.IsHomogeneous.prod s _ (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X R i

private theorem isHomogeneous_esymmAlgHomMonomial_fin (R : Type u) [CommRing R] {n : ℕ}
    (t : Fin n →₀ ℕ) (r : R) :
    (MvPolynomial.esymmAlgHomMonomial (Fin n) t r).IsHomogeneous
      (∑ i : Fin n, (i.val + 1) * t i) := by
  induction t using Finsupp.induction₂ with
  | zero =>
    rw [MvPolynomial.esymmAlgHom_zero]
    simpa only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using
      MvPolynomial.isHomogeneous_C (Fin n) r
  | add_single i k t hi _hk ih =>
    rw [MvPolynomial.esymmAlgHomMonomial_add, MvPolynomial.esymmAlgHomMonomial_single_one]
    have hpow : ((MvPolynomial.esymm (Fin n) R (i.val + 1)) ^ k).IsHomogeneous
        ((i.val + 1) * k) :=
      (isHomogeneous_esymm_fin R n (i.val + 1)).pow k
    have hsum : (∑ j : Fin n, (j.val + 1) * (t + Finsupp.single i k) j) =
        (∑ j : Fin n, (j.val + 1) * t j) + (i.val + 1) * k := by
      simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, Finsupp.single_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    exact ih.mul hpow

private theorem weight_one_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    Finsupp.weight 1 m = m.sum fun _ e => e := by
  rw [Finsupp.weight_apply]
  refine Finsupp.sum_congr fun _ _ => ?_
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

private theorem sum_esymmAlgHomMonomial_ne_zero {R : Type u} [CommRing R] {n : ℕ}
    (g : MvPolynomial (Fin n) R) {S : Finset (Fin n →₀ ℕ)}
    (hS_ne : S.Nonempty) (hS_sub : S ⊆ g.support) :
    ∑ α ∈ S, MvPolynomial.esymmAlgHomMonomial (Fin n) α (g.coeff α) ≠ 0 := by
  refine AddMonoidAlgebra.sum_ne_zero_of_injOn_supDegree (D := toLex) hS_ne
    (fun α hα => ?_) (fun α hα β hβ he => ?_)
  · have hc : g.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp (hS_sub hα)
    rwa [Ne, ← AddMonoidAlgebra.leadingCoeff_eq_zero toLex.injective,
      MvPolynomial.leadingCoeff_esymmAlgHomMonomial α (le_refl n)]
  · have hcα : g.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp (hS_sub hα)
    have hcβ : g.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp (hS_sub hβ)
    dsimp only [Function.comp] at he
    have he' := congr_arg DFunLike.coe (congr_arg ofLex he)
    rw [MvPolynomial.supDegree_esymmAlgHomMonomial hcα α (le_refl n),
      MvPolynomial.supDegree_esymmAlgHomMonomial hcβ β (le_refl n)] at he'
    exact DFunLike.ext' (Fin.accumulate_injective (le_refl n) he')

private theorem esymmAlgHom_val_as_sum {R : Type u} [CommRing R] {n : ℕ}
    (g : MvPolynomial (Fin n) R) :
    (MvPolynomial.esymmAlgHom (Fin n) R n g).val =
      ∑ α ∈ g.support, MvPolynomial.esymmAlgHomMonomial (Fin n) α (g.coeff α) := by
  rw [MvPolynomial.esymmAlgHom_apply]
  conv_lhs => rw [g.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← MvPolynomial.esymmAlgHom_apply]
  rfl

/-- Exact isobaric weighted-degree law for `MvPolynomial.esymmAlgHom (Fin n) R n`: every exponent
vector in `g.support` has weighted degree `∑ i, (i.val + 1) * α i ≤ f.totalDegree`, and their
supremum equals `f.totalDegree` over every commutative ring `R`. -/
theorem gauss_symm_weightedDegree_eq {R : Type u} [CommRing R] {n : ℕ}
    {f g : MvPolynomial (Fin n) R}
    (hfg : (MvPolynomial.esymmAlgHom (Fin n) R n g).val = f) :
    (∀ α ∈ g.support, (∑ i : Fin n, (i.val + 1) * α i) ≤ f.totalDegree) ∧
      g.support.sup (fun α => ∑ i : Fin n, (i.val + 1) * α i) = f.totalDegree := by
  subst hfg
  let wdeg : (Fin n →₀ ℕ) → ℕ := fun α => ∑ i : Fin n, (i.val + 1) * α i
  suffices hsup : g.support.sup wdeg =
      (MvPolynomial.esymmAlgHom (Fin n) R n g).val.totalDegree by
    exact ⟨fun α hα => hsup ▸ Finset.le_sup (f := wdeg) hα, hsup⟩
  by_cases hg : g = 0
  · subst hg
    simp only [MvPolynomial.support_zero, Finset.sup_empty, Nat.bot_eq_zero, map_zero,
      ZeroMemClass.coe_zero, MvPolynomial.totalDegree_zero]
  · let p : (Fin n →₀ ℕ) → MvPolynomial (Fin n) R :=
      fun α => MvPolynomial.esymmAlgHomMonomial (Fin n) α (g.coeff α)
    apply le_antisymm
    · set d := g.support.sup wdeg
      let S := g.support.filter (fun α => wdeg α = d)
      let T := g.support.filter (fun α => wdeg α ≠ d)
      have hS_ne : S.Nonempty := by
        obtain ⟨α, hα, hαd⟩ :=
          Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hg) wdeg
        exact ⟨α, Finset.mem_filter.mpr ⟨hα, hαd.symm⟩⟩
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr
        (sum_esymmAlgHomMonomial_ne_zero g hS_ne (Finset.filter_subset _ _))
      have hfS_hom : (∑ α ∈ S, p α).IsHomogeneous d := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
        rw [← (Finset.mem_filter.mp hα).right]
        exact isHomogeneous_esymmAlgHomMonomial_fin R α (g.coeff α)
      have hmd : (m.sum fun _ e => e) = d :=
        (weight_one_eq_sum m).symm.trans (hfS_hom (MvPolynomial.mem_support_iff.mp hm))
      have hfT_zero : (∑ α ∈ T, p α).coeff m = 0 := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun α hα => ?_
        by_contra hne
        have hhom := (weight_one_eq_sum m).symm.trans
          (isHomogeneous_esymmAlgHomMonomial_fin R α (g.coeff α) hne)
        exact (Finset.mem_filter.mp hα).right (hhom.symm.trans hmd)
      have hm_supp : m ∈ (MvPolynomial.esymmAlgHom (Fin n) R n g).val.support := by
        rw [MvPolynomial.mem_support_iff, esymmAlgHom_val_as_sum, MvPolynomial.coeff_sum,
          ← Finset.sum_filter_add_sum_filter_not g.support (fun α => wdeg α = d),
          ← MvPolynomial.coeff_sum, ← MvPolynomial.coeff_sum, hfT_zero, add_zero]
        exact MvPolynomial.mem_support_iff.mp hm
      exact hmd ▸ MvPolynomial.le_totalDegree hm_supp
    · rw [esymmAlgHom_val_as_sum, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨α, hα, hαm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hhom := (weight_one_eq_sum m).symm.trans
        (isHomogeneous_esymmAlgHomMonomial_fin R α (g.coeff α) hαm)
      exact hhom ▸ Finset.le_sup (f := wdeg) hα

/-! ### 2. Girard–Newton recurrences and Brioschi–Trudi lower-Hessenberg determinants -/

private theorem girard_newton_esymm (R : Type u) [CommRing R] (n k : ℕ) :
    (k : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : MvPolynomial (Fin n) R) ^ (j - 1) *
          MvPolynomial.esymm (Fin n) R (k - j) * MvPolynomial.psum (Fin n) R j := by
  rw [MvPolynomial.mul_esymm_eq_sum (Fin n) R k, Finset.mul_sum]
  refine Finset.sum_nbij' Prod.snd (fun j => (k - j, j)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨hant, hlt⟩
    have hsum := Finset.mem_antidiagonal.mp hant
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨by omega, by omega⟩
  · intro a ha
    have hsum := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).left
    ext <;> [dsimp only; rfl]
    omega
  · intro _ _; rfl
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨hant, hlt⟩
    have hsum := Finset.mem_antidiagonal.mp hant
    have ha1 : a.fst = k - a.snd := by omega
    have hsign : (-1 : MvPolynomial (Fin n) R) ^ (k + 1) * (-1) ^ a.fst =
        (-1) ^ (a.snd - 1) := by
      have hexp : k + 1 + a.fst = (a.snd - 1) + 2 * (a.fst + 1) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← mul_assoc, ← mul_assoc, hsign, ha1]

private theorem girard_newton_psum (R : Type u) [CommRing R] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.psum (Fin n) R k =
      (∑ j ∈ Finset.Icc 1 (k - 1),
          (-1 : MvPolynomial (Fin n) R) ^ (j - 1) *
            MvPolynomial.esymm (Fin n) R j * MvPolynomial.psum (Fin n) R (k - j)) +
        (-1 : MvPolynomial (Fin n) R) ^ (k - 1) *
          (k : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k := by
  have hk_eq : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  have h1 := girard_newton_esymm R n k
  rw [hk_eq, Finset.sum_insert hnot, Nat.sub_self, MvPolynomial.esymm_zero, mul_one] at h1
  have hmul := congr_arg ((-1 : MvPolynomial (Fin n) R) ^ (k - 1) * ·) h1
  have hsq : (-1 : MvPolynomial (Fin n) R) ^ (k - 1) *
      ((-1 : MvPolynomial (Fin n) R) ^ (k - 1) * MvPolynomial.psum (Fin n) R k) =
      MvPolynomial.psum (Fin n) R k := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [mul_add, hsq] at hmul
  have hreidx : (-1 : MvPolynomial (Fin n) R) ^ (k - 1) *
      (∑ x ∈ Finset.Icc 1 (k - 1),
        (-1) ^ (x - 1) * MvPolynomial.esymm (Fin n) R (k - x) * MvPolynomial.psum (Fin n) R x) =
      -∑ j ∈ Finset.Icc 1 (k - 1),
        (-1) ^ (j - 1) * MvPolynomial.esymm (Fin n) R j * MvPolynomial.psum (Fin n) R (k - j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun x => k - x) (fun j => k - j)
      (fun x hx => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hx; omega))
      (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun x hx => by have := Finset.mem_Icc.mp hx; omega)
      (fun j hj => by have := Finset.mem_Icc.mp hj; omega)
      (fun x hx => ?_)
    have ⟨hx1, hxk⟩ := Finset.mem_Icc.mp hx
    have hsub : k - (k - x) = x := by omega
    have hsign : (-1 : MvPolynomial (Fin n) R) ^ (k - 1) * (-1) ^ (x - 1) =
        -((-1) ^ (k - x - 1)) := by
      have hexp : (k - 1) + (x - 1) = (k - x - 1) + 1 + 2 * (x - 1) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_succ]
      ring
    rw [hsub, ← mul_assoc, ← mul_assoc, hsign]
    ring
  rw [hreidx] at hmul
  linear_combination -hmul

private theorem hsymm_mul_X_pow (R : Type u) [CommRing R] (n k : ℕ) (i : Fin n) {j : ℕ}
    (hjk : j ≤ k) :
    MvPolynomial.hsymm (Fin n) R (k - j) * MvPolynomial.X i ^ j =
      ∑ t ∈ (Finset.univ : Finset (Sym (Fin n) k)).filter (fun t => j ≤ t.val.count i),
        (t.val.map (MvPolynomial.X (R := R))).prod := by
  have hle_rep : ∀ (t : Sym (Fin n) k), j ≤ t.val.count i → Multiset.replicate j i ≤ t.val :=
    fun _ h => Multiset.le_iff_count.mpr fun a => by
      rw [Multiset.count_replicate]
      split_ifs with hia
      · subst hia; exact h
      · exact Nat.zero_le _
  rw [MvPolynomial.hsymm, Finset.sum_mul]
  refine Finset.sum_bij (fun (s : Sym (Fin n) (k - j)) _ =>
      (⟨s.val + Multiset.replicate j i, by
        rw [Multiset.card_add, s.prop, Multiset.card_replicate]; omega⟩ : Sym (Fin n) k))
    (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change j ≤ (s.val + Multiset.replicate j i).count i
      rw [Multiset.count_add, Multiset.count_replicate_self]
      omega⟩)
    (fun s₁ _ s₂ _ h => Subtype.ext <| add_right_cancel (congr_arg Subtype.val h))
    (fun t ht => by
      have hle := hle_rep t (Finset.mem_filter.mp ht).right
      refine ⟨⟨t.val - Multiset.replicate j i, by
        rw [Multiset.card_sub hle, t.prop, Multiset.card_replicate]⟩, Finset.mem_univ _,
        Subtype.ext (Multiset.sub_add_cancel hle)⟩)
    (fun s _ => by
      simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate])

private theorem girard_newton_hsymm (R : Type u) [CommRing R] (n k : ℕ) :
    (k : MvPolynomial (Fin n) R) * MvPolynomial.hsymm (Fin n) R k =
      ∑ j ∈ Finset.Icc 1 k,
        MvPolynomial.hsymm (Fin n) R (k - j) * MvPolynomial.psum (Fin n) R j := by
  have hrhs : (∑ j ∈ Finset.Icc 1 k,
        MvPolynomial.hsymm (Fin n) R (k - j) * MvPolynomial.psum (Fin n) R j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Icc 1 k,
        MvPolynomial.hsymm (Fin n) R (k - j) * MvPolynomial.X i ^ j := by
    simp only [MvPolynomial.psum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrhs]
  have hinner : ∀ i : Fin n,
      (∑ j ∈ Finset.Icc 1 k, MvPolynomial.hsymm (Fin n) R (k - j) * MvPolynomial.X i ^ j) =
        ∑ t : Sym (Fin n) k,
          (t.val.count i : MvPolynomial (Fin n) R) *
            (t.val.map (MvPolynomial.X (R := R))).prod := by
    intro i
    have h1 : ∀ j ∈ Finset.Icc 1 k,
        MvPolynomial.hsymm (Fin n) R (k - j) * MvPolynomial.X i ^ j =
          ∑ t : Sym (Fin n) k,
            if j ≤ t.val.count i then (t.val.map (MvPolynomial.X (R := R))).prod else 0 :=
      fun j hj => by
        rw [hsymm_mul_X_pow R n k i (Finset.mem_Icc.mp hj).right, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfilt : (Finset.Icc 1 k).filter (fun j => j ≤ t.val.count i) =
        Finset.Icc 1 (t.val.count i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hle : t.val.count i ≤ k := by
        simpa only [t.prop] using Multiset.count_le_card i t.val
      omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel_right, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_comm, MvPolynomial.hsymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  have hcard : ∑ i : Fin n, t.val.count i = k := by
    have hsub : ∑ i ∈ t.val.toFinset, t.val.count i = ∑ i : Fin n, t.val.count i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)
    rw [← hsub, Multiset.toFinset_sum_count_eq, t.prop]
  rw [hcard]

/-- A. Girard (1629) and I. Newton's (1666) power-sum identities (for all `k ≥ 1`, including
`k > n`, together with the dual `MvPolynomial.hsymm` recurrence) over every commutative ring `R`. -/
theorem girard_newton_identities (R : Type u) [CommRing R] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((k : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k =
        ∑ j ∈ Finset.Icc 1 k,
          (-1 : MvPolynomial (Fin n) R) ^ (j - 1) *
            MvPolynomial.esymm (Fin n) R (k - j) * MvPolynomial.psum (Fin n) R j) ∧
      (MvPolynomial.psum (Fin n) R k =
        (∑ j ∈ Finset.Icc 1 (k - 1),
            (-1 : MvPolynomial (Fin n) R) ^ (j - 1) *
              MvPolynomial.esymm (Fin n) R j * MvPolynomial.psum (Fin n) R (k - j)) +
          (-1 : MvPolynomial (Fin n) R) ^ (k - 1) *
            (k : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k) ∧
      ((k : MvPolynomial (Fin n) R) * MvPolynomial.hsymm (Fin n) R k =
        ∑ j ∈ Finset.Icc 1 k,
          MvPolynomial.hsymm (Fin n) R (k - j) * MvPolynomial.psum (Fin n) R j) :=
  ⟨girard_newton_esymm R n k, girard_newton_psum R n hk, girard_newton_hsymm R n k⟩

/-- F. Brioschi's (1854) `k × k` lower-Hessenberg matrix expressing `p_k` in terms of
`e_1..e_k`. -/
@[expose] noncomputable def brioschiElemToPowMatrix (R : Type u) [CommRing R] (n k : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j =>
    if i.val + 1 < j.val then 0
    else if i.val + 1 = j.val then 1
    else if j.val = 0 then
      ((i.val + 1 : ℕ) : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R (i.val + 1)
    else MvPolynomial.esymm (Fin n) R (i.val - j.val + 1)

/-- F. Brioschi's (1854) `k × k` lower-Hessenberg matrix expressing `k! · e_k` in `p_1..p_k`. -/
@[expose] noncomputable def brioschiPowToElemMatrix (R : Type u) [CommRing R] (n k : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j =>
    if i.val + 1 < j.val then 0
    else if i.val + 1 = j.val then ((i.val + 1 : ℕ) : MvPolynomial (Fin n) R)
    else MvPolynomial.psum (Fin n) R (i.val - j.val + 1)

/-- N. Trudi's (1864) `k × k` Toeplitz lower-Hessenberg matrix expressing `h_k` in `e_1..e_k`. -/
@[expose] noncomputable def trudiElemToCompHomMatrix (R : Type u) [CommRing R] (n k : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j =>
    if i.val + 1 < j.val then 0
    else if i.val + 1 = j.val then 1
    else MvPolynomial.esymm (Fin n) R (i.val - j.val + 1)

private def lowerHessenberg {S : Type u} [CommRing S] (d : ℕ → S) (w : ℕ → ℕ → S) (k : ℕ) :
    Matrix (Fin k) (Fin k) S :=
  Matrix.of fun i j =>
    if i.val + 1 < j.val then 0
    else if i.val + 1 = j.val then d i.val
    else w i.val j.val

private theorem det_lowerHessenberg_congr {S : Type u} [CommRing S] (d : ℕ → S) (w : ℕ → ℕ → S)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    (lowerHessenberg d w k₁).det = (lowerHessenberg d w k₂).det := by
  subst hk
  rfl

private theorem det_lowerHessenberg_submatrix {S : Type u} [CommRing S] (d : ℕ → S)
    (w : ℕ → ℕ → S) :
    ∀ (m : ℕ) (j : Fin (m + 1)),
      ((lowerHessenberg d w (m + 1)).submatrix Fin.castSucc (Fin.succAbove j)).det =
        (lowerHessenberg d w j.val).det * ∏ t ∈ Finset.Ico j.val m, d t := by
  intro m
  induction m with
  | zero =>
    intro j
    have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [hj0]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one, Matrix.det_fin_zero]
  | succ m' ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have hsub : (lowerHessenberg d w (m' + 2)).submatrix
          Fin.castSucc (Fin.succAbove (Fin.last (m' + 1))) = lowerHessenberg d w (m' + 1) := by
        ext r c
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, lowerHessenberg, Matrix.of_apply,
          Fin.val_castSucc]
      rw [hsub, Fin.val_last, Finset.Ico_self, Finset.prod_empty, mul_one]
    · set M := (lowerHessenberg d w (m' + 2)).submatrix Fin.castSucc (Fin.succAbove j'.castSucc)
      have hcol : (j'.castSucc.succAbove (Fin.last m')).val = m' + 1 := by
        simp only [Fin.succAbove, Fin.castSucc_lt_castSucc_iff, not_lt_of_ge (Fin.le_last j'),
          ↓reduceIte, Fin.val_succ, Fin.val_last]
      rw [Matrix.det_succ_column M (Fin.last m'), Finset.sum_eq_single (Fin.last m')]
      · have hsign : (-1 : S) ^ ((Fin.last m').val + (Fin.last m').val) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hentry : M (Fin.last m') (Fin.last m') = d m' := by
          simp only [M, Matrix.submatrix_apply, lowerHessenberg, Matrix.of_apply,
            Fin.val_castSucc, Fin.val_last, hcol, lt_self_iff_false, ↓reduceIte]
        have hsub : M.submatrix (Fin.succAbove (Fin.last m')) (Fin.succAbove (Fin.last m')) =
            (lowerHessenberg d w (m' + 1)).submatrix Fin.castSucc (Fin.succAbove j') := by
          ext r c
          simp only [M, Matrix.submatrix_apply, Fin.succAbove_last, lowerHessenberg,
            Matrix.of_apply, Fin.val_castSucc]
          have hc_eq : (j'.castSucc.succAbove c.castSucc).val = (j'.succAbove c).val := by
            simp only [Fin.succAbove, Fin.castSucc_lt_castSucc_iff]
            split_ifs <;> rfl
          rw [hc_eq]
        rw [hsign, one_mul, hentry, hsub, ih j', Fin.val_castSucc, mul_comm (d m'), mul_assoc,
          ← Finset.prod_Ico_succ_top (Nat.le_of_lt_succ j'.isLt)]
      · intro r _ hr_ne
        have hr_lt : r.val < m' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt)
          (Fin.val_ne_of_ne hr_ne)
        have h0 : M r (Fin.last m') = 0 := by
          simp only [M, Matrix.submatrix_apply, lowerHessenberg, Matrix.of_apply,
            Fin.val_castSucc, hcol]
          have hlt : r.val + 1 < m' + 1 := Nat.succ_lt_succ hr_lt
          simp only [hlt, ↓reduceIte]
        rw [h0, mul_zero, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot

private theorem det_lowerHessenberg_succ {S : Type u} [CommRing S] (d : ℕ → S) (w : ℕ → ℕ → S)
    (m : ℕ) :
    (lowerHessenberg d w (m + 1)).det =
      ∑ j : Fin (m + 1),
        (-1 : S) ^ (m + j.val) * w m j.val *
          ((lowerHessenberg d w j.val).det * ∏ t ∈ Finset.Ico j.val m, d t) := by
  rw [Matrix.det_succ_row _ (Fin.last m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hentry : lowerHessenberg d w (m + 1) (Fin.last m) j = w m j.val := by
    simp only [lowerHessenberg, Matrix.of_apply, Fin.val_last]
    have h1 : ¬ m + 1 < j.val := by omega
    have h2 : ¬ m + 1 = j.val := by omega
    simp only [h1, h2, ↓reduceIte]
  have hsub : (lowerHessenberg d w (m + 1)).submatrix (Fin.succAbove (Fin.last m))
      (Fin.succAbove j) =
      (lowerHessenberg d w (m + 1)).submatrix Fin.castSucc (Fin.succAbove j) := by
    rw [Fin.succAbove_last]
  rw [Fin.val_last, hentry, hsub, det_lowerHessenberg_submatrix]

private theorem brioschi_elemToPow_eq (R : Type u) [CommRing R] (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k → MvPolynomial.psum (Fin n) R k = (brioschiElemToPowMatrix R n k).det := by
  let w₁ : ℕ → ℕ → MvPolynomial (Fin n) R := fun i j =>
    if j = 0 then ((i + 1 : ℕ) : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R (i + 1)
    else MvPolynomial.esymm (Fin n) R (i - j + 1)
  have hmat₁ : ∀ k, brioschiElemToPowMatrix R n k = lowerHessenberg (fun _ => 1) w₁ k :=
    fun _ => rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    rw [hmat₁, det_lowerHessenberg_succ, girard_newton_psum R n (Nat.succ_pos m),
      Fin.sum_univ_succ, Fin.val_zero, add_zero, Matrix.det_fin_zero, Finset.prod_const_one,
      one_mul, mul_one]
    have hw0 : w₁ m 0 =
        ((m + 1 : ℕ) : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R (m + 1) := rfl
    rw [hw0, add_comm]
    congr 1
    · rw [show m + 1 - 1 = m from by omega]; ring
    · refine Finset.sum_bij (fun x hx =>
          (⟨m - x, by have := Finset.mem_Icc.mp hx; omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ heq => by
          rw [Finset.mem_Icc] at hx₁ hx₂
          have := congr_arg Fin.val heq; dsimp only at this; omega)
        (fun r _ => ⟨m - r.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩)
        (fun x hx => ?_)
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hxm⟩
      have hval : m - x + 1 = m + 1 - x := by omega
      have hih := ih (m + 1 - x) (by omega) (by omega)
      rw [hmat₁] at hih
      have hsign : (-1 : MvPolynomial (Fin n) R) ^ (m + (m - x + 1)) = (-1) ^ (x - 1) := by
        have hexp : m + (m - x + 1) = (x - 1) + 2 * (m - x + 1) := by omega
        rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      have hw_succ : w₁ m (m - x + 1) = MvPolynomial.esymm (Fin n) R x := by
        simp only [w₁, Nat.succ_ne_zero, ↓reduceIte, show m - (m - x + 1) + 1 = x by omega]
      rw [Fin.val_succ, Finset.prod_const_one, mul_one, hw_succ, hsign,
        det_lowerHessenberg_congr (fun _ => (1 : MvPolynomial (Fin n) R)) w₁ hval, ← hih]

private theorem brioschi_powToElem_eq (R : Type u) [CommRing R] (n k : ℕ) :
    (k.factorial : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k =
      (brioschiPowToElemMatrix R n k).det := by
  let d₂ : ℕ → MvPolynomial (Fin n) R := fun t => ((t + 1 : ℕ) : MvPolynomial (Fin n) R)
  let w₂ : ℕ → ℕ → MvPolynomial (Fin n) R := fun i j => MvPolynomial.psum (Fin n) R (i - j + 1)
  have hmat₂ : ∀ k, brioschiPowToElemMatrix R n k = lowerHessenberg d₂ w₂ k := fun _ => rfl
  rw [hmat₂]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, MvPolynomial.esymm_zero, mul_one,
        Matrix.det_fin_zero]
    | succ m =>
      rw [det_lowerHessenberg_succ]
      have hstep : (∑ j : Fin (m + 1),
          (-1 : MvPolynomial (Fin n) R) ^ (m + j.val) * w₂ m j.val *
            ((lowerHessenberg d₂ w₂ j.val).det * ∏ t ∈ Finset.Ico j.val m, d₂ t)) =
          (m.factorial : MvPolynomial (Fin n) R) *
            ∑ x ∈ Finset.Icc 1 (m + 1),
              (-1 : MvPolynomial (Fin n) R) ^ (x - 1) *
                MvPolynomial.esymm (Fin n) R (m + 1 - x) * MvPolynomial.psum (Fin n) R x := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (j : Fin (m + 1)) _ => m + 1 - j.val)
          (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ heq => Fin.ext (by omega))
          (fun x hx => ⟨⟨m + 1 - x, by have := Finset.mem_Icc.mp hx; omega⟩, Finset.mem_univ _,
            by dsimp only; have := Finset.mem_Icc.mp hx; omega⟩)
          (fun j _ => ?_)
        have hih := ih j.val j.isLt
        have hfact : (j.val.factorial : MvPolynomial (Fin n) R) *
            (∏ t ∈ Finset.Ico j.val m, d₂ t) = (m.factorial : MvPolynomial (Fin n) R) := by
          simp only [d₂, ← Nat.cast_prod, ← Nat.cast_mul]
          congr 1
          rw [Nat.factorial_eq_prod_range_add_one j.val, Nat.factorial_eq_prod_range_add_one m,
            Finset.prod_range_mul_prod_Ico (fun t => t + 1) (Nat.le_of_lt_succ j.isLt)]
        have hsign : (-1 : MvPolynomial (Fin n) R) ^ (m + j.val) =
            (-1) ^ (m + 1 - j.val - 1) := by
          have hexp : m + j.val = (m + 1 - j.val - 1) + 2 * j.val := by omega
          rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hw : w₂ m j.val = MvPolynomial.psum (Fin n) R (m + 1 - j.val) := by
          dsimp only [w₂]; congr 1; omega
        rw [← hih, hsign, hw, show m + 1 - (m + 1 - j.val) = j.val by omega]
        linear_combination
          (-1) ^ (m + 1 - j.val - 1) * MvPolynomial.esymm (Fin n) R j.val *
            MvPolynomial.psum (Fin n) R (m + 1 - j.val) * hfact
      rw [hstep, ← girard_newton_esymm R n (m + 1), Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

private theorem trudi_hsymm_eq (R : Type u) [CommRing R] (n k : ℕ) :
    MvPolynomial.hsymm (Fin n) R k = (trudiElemToCompHomMatrix R n k).det := by
  let w₃ : ℕ → ℕ → MvPolynomial (Fin n) R := fun i j => MvPolynomial.esymm (Fin n) R (i - j + 1)
  have hmat₃ : ∀ k, trudiElemToCompHomMatrix R n k = lowerHessenberg (fun _ => 1) w₃ k :=
    fun _ => rfl
  rw [hmat₃]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      rw [MvPolynomial.hsymm_zero, Matrix.det_fin_zero]
    | succ m =>
      rw [det_lowerHessenberg_succ]
      have hconv := Cslib.Combinatorics.LGV.sum_alt_esymm_mul_hsymm R n (Nat.succ_pos m)
      rw [Finset.sum_range_succ' _ (m + 1), pow_zero, MvPolynomial.esymm_zero,
        one_mul, one_mul, Nat.sub_zero] at hconv
      have hsum_eq : (∑ x ∈ Finset.range (m + 1),
            (-1 : MvPolynomial (Fin n) R) ^ (x + 1) * MvPolynomial.esymm (Fin n) R (x + 1) *
              MvPolynomial.hsymm (Fin n) R (m + 1 - (x + 1))) =
          -∑ j : Fin (m + 1),
            (-1 : MvPolynomial (Fin n) R) ^ (m + j.val) * w₃ m j.val *
              ((lowerHessenberg (fun _ => 1) w₃ j.val).det *
                ∏ _t ∈ Finset.Ico j.val m, (1 : MvPolynomial (Fin n) R)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun x hx =>
            (⟨m - x, by have := Finset.mem_range.mp hx; omega⟩ : Fin (m + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ heq => by
            rw [Finset.mem_range] at hx₁ hx₂
            have := congr_arg Fin.val heq; dsimp only at this; omega)
          (fun j _ => ⟨m - j.val, Finset.mem_range.mpr (by omega), by ext; dsimp; omega⟩)
          (fun x hx => ?_)
        rw [Finset.mem_range] at hx
        have hih := ih (m - x) (by omega)
        have hsign : (-1 : MvPolynomial (Fin n) R) ^ (x + 1) =
            -((-1) ^ (m + (m - x))) := by
          have hexp : m + (m - x) = x + 2 * (m - x) := by omega
          rw [hexp, pow_succ, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
          ring
        dsimp only [w₃]
        rw [show m + 1 - (x + 1) = m - x by omega, show m - (m - x) + 1 = x + 1 by omega,
          Finset.prod_const_one, mul_one, ← hih, hsign]
        ring
      rw [hsum_eq] at hconv
      linear_combination hconv

/-- F. Brioschi (1854) and N. Trudi's (1864) determinantal identities expressing `p_k` (`k ≥ 1`),
`k! · e_k` (`∀ k`), and `h_k` (`∀ k`) over every commutative ring `R`. -/
theorem brioschi_and_trudi_det_identities (R : Type u) [CommRing R] (n : ℕ) :
    (∀ k : ℕ, 1 ≤ k →
        MvPolynomial.psum (Fin n) R k = (brioschiElemToPowMatrix R n k).det) ∧
      (∀ k : ℕ,
        (k.factorial : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k =
          (brioschiPowToElemMatrix R n k).det) ∧
      (∀ k : ℕ,
        MvPolynomial.hsymm (Fin n) R k = (trudiElemToCompHomMatrix R n k).det) :=
  ⟨brioschi_elemToPow_eq R n, brioschi_powToElem_eq R n, trudi_hsymm_eq R n⟩

/-! ### 3. Cauchy alternating polynomials, Sylvester's universal `ℤ`-discriminant, and
Ferrari–Lagrange -/

/-- Alternating Vandermonde product `∏_{i < j} (X_i - X_j)` in `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def altVandermondePoly (R : Type u) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    (MvPolynomial.X i - MvPolynomial.X j)

/-- A polynomial `f` is alternating if every permutation `σ` scales `f` by `Equiv.Perm.sign σ`. -/
@[expose] def IsAltMvPoly {R : Type u} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ f = (Equiv.Perm.sign σ : ℤ) • f

private theorem sum_card_filter_lt_eq (n : ℕ) :
    (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card) = n * (n - 1) / 2 := by
  have hfilt : ∀ i : Fin n,
      (Finset.univ.filter (fun j : Fin n => i < j)).card = n - 1 - i.val := fun i => by
    have heq : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    simp only [heq, Fin.card_Ioi]
  simp only [hfilt, Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_range_reflect (fun k => k) n, Finset.sum_range_id]

private theorem altVandermondePoly_sq_eq_discriminantPoly (R : Type u) [CommRing R] (n : ℕ) :
    altVandermondePoly R n ^ 2 = Cslib.Algebra.InvariantTheory.discriminantPoly R n := by
  rw [altVandermondePoly, Cslib.Algebra.InvariantTheory.discriminantPoly, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow]

private theorem altVandermondePoly_eq_sign_mul_det (R : Type u) [CommRing R] (n : ℕ) :
    altVandermondePoly R n =
      (-1 : MvPolynomial (Fin n) R) ^ (n * (n - 1) / 2) *
        (Matrix.vandermonde
          (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R))).det := by
  rw [Matrix.det_vandermonde, altVandermondePoly, ← sum_card_filter_lt_eq n,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hfilt : (Finset.Ioi i : Finset (Fin n)) = Finset.univ.filter (fun j : Fin n => i < j) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

private theorem isAltMvPoly_altVandermondePoly (R : Type u) [CommRing R] (n : ℕ) :
    IsAltMvPoly (altVandermondePoly R n) := by
  intro σ
  rw [altVandermondePoly_eq_sign_mul_det, map_mul, map_pow, map_neg, map_one]
  let V := Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R))
  have hdet : MvPolynomial.rename σ V.det = (Equiv.Perm.sign σ : ℤ) • V.det := by
    change (MvPolynomial.rename σ).toRingHom V.det = _
    rw [RingHom.map_det]
    have hmap : (MvPolynomial.rename σ).toRingHom.mapMatrix V = V.submatrix σ id := by
      ext i j
      simp only [V, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
        Matrix.submatrix_apply, id_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        MvPolynomial.rename_X]
    rw [hmap, Matrix.det_permute, zsmul_eq_mul]
  change (-1 : MvPolynomial (Fin n) R) ^ (n * (n - 1) / 2) * MvPolynomial.rename σ V.det =
    (Equiv.Perm.sign σ : ℤ) • ((-1) ^ (n * (n - 1) / 2) * V.det)
  rw [hdet, zsmul_eq_mul, zsmul_eq_mul]
  ring

private theorem isAltMvPoly_altVandermondePoly_mul {R : Type u} [CommRing R] {n : ℕ}
    {s : MvPolynomial (Fin n) R} (hs : s.IsSymmetric) :
    IsAltMvPoly (altVandermondePoly R n * s) := by
  intro σ
  rw [map_mul, isAltMvPoly_altVandermondePoly R n σ, hs σ, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]

private noncomputable def varSplitAlgEquiv (R : Type u) [CommRing R] {n : ℕ} (a : Fin n) :
    MvPolynomial (Fin n) R ≃ₐ[R] Polynomial (MvPolynomial {i : Fin n // i ≠ a} R) :=
  (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe a).symm).trans
    (MvPolynomial.optionEquivLeft R {i : Fin n // i ≠ a})

private theorem varSplitAlgEquiv_X_self (R : Type u) [CommRing R] {n : ℕ} (a : Fin n) :
    varSplitAlgEquiv R a (MvPolynomial.X a) = Polynomial.X := by
  simp only [varSplitAlgEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_self, MvPolynomial.optionEquivLeft_X_none]

private theorem varSplitAlgEquiv_X_ne (R : Type u) [CommRing R] {n : ℕ} {a b : Fin n}
    (hba : b ≠ a) :
    varSplitAlgEquiv R a (MvPolynomial.X b) = Polynomial.C (MvPolynomial.X ⟨b, hba⟩) := by
  simp only [varSplitAlgEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_of_ne hba,
    MvPolynomial.optionEquivLeft_X_some]

private theorem mul_X_sub_X_eq_zero {R : Type u} [CommRing R] {n : ℕ} {a b : Fin n}
    (hab : a ≠ b) {q : MvPolynomial (Fin n) R}
    (hq : (MvPolynomial.X a - MvPolynomial.X b) * q = 0) : q = 0 := by
  apply (varSplitAlgEquiv R a).injective
  rw [map_zero]
  have hm := congr_arg (varSplitAlgEquiv R a) hq
  rw [map_mul, map_sub, varSplitAlgEquiv_X_self, varSplitAlgEquiv_X_ne R hab.symm, map_zero] at hm
  exact (Polynomial.monic_X_sub_C _).mul_right_eq_zero_iff.mp hm

private theorem altVandermondePoly_eq_prod_pairs (R : Type u) [CommRing R] (n : ℕ) :
    altVandermondePoly R n =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.fst < p.snd),
        (MvPolynomial.X p.fst - MvPolynomial.X p.snd) := by
  rw [altVandermondePoly, ← Finset.univ_product_univ, Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]

private theorem altVandermondePoly_mul_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    {q : MvPolynomial (Fin n) R} (hq : altVandermondePoly R n * q = 0) : q = 0 := by
  have hprod_reg : ∀ (S : Finset (Fin n × Fin n)),
      (∀ p ∈ S, p.fst ≠ p.snd) →
      ∀ r : MvPolynomial (Fin n) R,
        (∏ p ∈ S, (MvPolynomial.X p.fst - MvPolynomial.X p.snd)) * r = 0 → r = 0 := by
    intro S
    refine Finset.cons_induction (by intro _ r hr; simpa only [Finset.prod_empty, one_mul] using hr)
      (fun p S hp ih hne r hr => ?_) S
    rw [Finset.prod_cons, mul_assoc] at hr
    exact ih (fun x hx => hne x (Finset.mem_cons_of_mem hx)) r
      (mul_X_sub_X_eq_zero (hne p (Finset.mem_cons_self p S)) hr)
  rw [altVandermondePoly_eq_prod_pairs] at hq
  exact hprod_reg _ (fun p hp => ne_of_lt (Finset.mem_filter.mp hp).right) q hq

private theorem dvd_X_sub_X_of_aeval_update_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) {q : MvPolynomial (Fin n) R}
    (hq : MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) a (MvPolynomial.X b)) q =
      0) :
    (MvPolynomial.X a - MvPolynomial.X b) ∣ q := by
  let φ := varSplitAlgEquiv R a
  let b' : {i : Fin n // i ≠ a} := ⟨b, hab.symm⟩
  let ψ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
    (MvPolynomial.rename Subtype.val).toRingHom.comp
      ((Polynomial.evalRingHom (MvPolynomial.X b')).comp φ.toAlgHom.toRingHom)
  have hψ_eq : ψ =
      (MvPolynomial.aeval
        (Function.update (MvPolynomial.X (R := R)) a (MvPolynomial.X b))).toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · ext r
      simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgEquiv.coe_toAlgHom,
        RingHom.coe_coe]
      have hφC : φ (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
        simp only [φ, varSplitAlgEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
      rw [hφC, Polynomial.coe_evalRingHom, Polynomial.eval_C, MvPolynomial.rename_C,
        MvPolynomial.aeval_C]
      rfl
    · intro i
      simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgEquiv.coe_toAlgHom,
        RingHom.coe_coe, Polynomial.coe_evalRingHom, MvPolynomial.aeval_X]
      by_cases hia : i = a
      · subst hia
        rw [varSplitAlgEquiv_X_self, Polynomial.eval_X, MvPolynomial.rename_X,
          Function.update_self]
      · rw [varSplitAlgEquiv_X_ne R hia, Polynomial.eval_C, MvPolynomial.rename_X,
          Function.update_of_ne hia]
  have heval : Polynomial.eval (MvPolynomial.X b') (φ q) = 0 := by
    apply MvPolynomial.rename_injective _ Subtype.val_injective
    rw [map_zero]
    have happ := congr_fun (congr_arg DFunLike.coe hψ_eq) q
    simpa only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgEquiv.coe_toAlgHom,
      RingHom.coe_coe, Polynomial.coe_evalRingHom] using happ.trans hq
  obtain ⟨P, hP⟩ := Polynomial.dvd_iff_isRoot.mpr heval
  refine ⟨φ.symm P, ?_⟩
  apply φ.injective
  rw [map_mul, map_sub, varSplitAlgEquiv_X_self, varSplitAlgEquiv_X_ne R hab.symm,
    AlgEquiv.apply_symm_apply]
  exact hP

private theorem aeval_update_eq_zero_of_isAlt {R : Type u} [CommRing R]
    (h2 : ∀ r : R, 2 * r = 0 → r = 0) {n : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : IsAltMvPoly f) {a b : Fin n} (hab : a < b) :
    MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) a (MvPolynomial.X b)) f = 0 := by
  let ev : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) a (MvPolynomial.X b))
  have hev_swap : ev (MvPolynomial.rename (Equiv.swap a b) f) = ev f := by
    have hcomp : ev.comp (MvPolynomial.rename (Equiv.swap a b)) = ev := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, ev, MvPolynomial.aeval_X]
      by_cases hka : k = a
      · subst hka
        rw [Equiv.swap_apply_left, Function.update_of_ne hab.ne', Function.update_self]
      · by_cases hkb : k = b
        · subst hkb
          rw [Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hab.ne']
        · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
    exact congr_fun (congr_arg DFunLike.coe hcomp) f
  have hsign := hf (Equiv.swap a b)
  rw [Equiv.Perm.sign_swap hab.ne, Units.val_neg, Units.val_one, neg_one_zsmul] at hsign
  have hsum0 : (2 : R) • ev f = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (calc ev f
      _ = ev (MvPolynomial.rename (Equiv.swap a b) f) := hev_swap.symm
      _ = ev (-f) := by rw [hsign]
      _ = -ev f := map_neg ev f)
  ext m
  apply h2
  have hm : MvPolynomial.lcoeff R m ((2 : R) • ev f) = 0 := by rw [hsum0, map_zero]
  simpa only [map_smul, MvPolynomial.lcoeff_apply, smul_eq_mul] using hm

private theorem dvd_prod_lt_pairs {R : Type u} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin n) R}
    (hvanish : ∀ a b : Fin n, a < b →
      MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) a (MvPolynomial.X b)) f = 0)
    (S : Finset (Fin n × Fin n))
    (hS : S ⊆ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.fst < p.snd)) :
    (∏ p ∈ S, (MvPolynomial.X p.fst - MvPolynomial.X p.snd)) ∣ f := by
  refine Finset.cons_induction (by intro _; simp only [Finset.prod_empty]; exact one_dvd f)
    (fun p S hpnot ih hsub => ?_) S hS
  obtain ⟨q, hq⟩ := ih (Finset.Subset.trans (Finset.subset_cons hpnot) hsub)
  have hp_lt : p.fst < p.snd := (Finset.mem_filter.mp (hsub (Finset.mem_cons_self p S))).right
  let u : Fin n → Fin n := Function.update id p.fst p.snd
  let ev : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    MvPolynomial.aeval (Function.update (MvPolynomial.X (R := R)) p.fst (MvPolynomial.X p.snd))
  have hev_f : ev f = 0 := hvanish p.fst p.snd hp_lt
  rw [hq, map_mul, map_prod] at hev_f
  have hreg : ∀ T : Finset (Fin n × Fin n), (∀ x ∈ T, u x.fst ≠ u x.snd) →
      ∀ r : MvPolynomial (Fin n) R,
        (∏ x ∈ T, ev (MvPolynomial.X x.fst - MvPolynomial.X x.snd)) * r = 0 → r = 0 := by
    refine fun T => Finset.cons_induction
      (by intro _ r hr; simpa only [Finset.prod_empty, one_mul] using hr)
      (fun x T _ ihT hne r hr => ?_) T
    rw [Finset.prod_cons, mul_assoc] at hr
    have hx_ev : ev (MvPolynomial.X x.fst - MvPolynomial.X x.snd) =
        MvPolynomial.X (u x.fst) - MvPolynomial.X (u x.snd) := by
      simp only [ev, u, map_sub, MvPolynomial.aeval_X]
      by_cases h1 : x.fst = p.fst <;> by_cases h2 : x.snd = p.fst <;>
        simp only [h1, h2, Function.update_self, ne_eq, not_false_eq_true,
          Function.update_of_ne, id_eq]
    rw [hx_ev] at hr
    exact ihT (fun y hy => hne y (Finset.mem_cons_of_mem hy)) r
      (mul_X_sub_X_eq_zero (hne x (Finset.mem_cons_self x T)) hr)
  have hev_q : ev q = 0 := hreg S (fun x hx hueq => by
    have hx_lt := (Finset.mem_filter.mp (hsub (Finset.mem_cons_of_mem hx))).right
    have hxp : x ≠ p := fun h => hpnot (h ▸ hx)
    dsimp only [u] at hueq
    by_cases h1 : x.fst = p.fst <;> by_cases h2 : x.snd = p.fst
    · exact absurd (h1.trans h2.symm) hx_lt.ne
    · simp only [h1, Function.update_self, Function.update_of_ne h2, id_eq] at hueq
      exact hxp (Prod.ext h1 hueq.symm)
    · simp only [Function.update_of_ne h1, id_eq, h2, Function.update_self] at hueq
      exact lt_asymm (hueq ▸ h2 ▸ hx_lt) hp_lt
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2, id_eq] at hueq
      exact hx_lt.ne hueq) (ev q) hev_f
  obtain ⟨s, hs⟩ := dvd_X_sub_X_of_aeval_update_eq_zero hp_lt.ne hev_q
  exact ⟨s, by rw [Finset.prod_cons, hq, hs]; ring⟩

private theorem isSymmetric_of_altVandermondePoly_mul {R : Type u} [CommRing R] {n : ℕ}
    {f s : MvPolynomial (Fin n) R} (hf : IsAltMvPoly f)
    (hs : f = altVandermondePoly R n * s) : s.IsSymmetric := by
  intro σ
  have hσf := hf σ
  rw [hs, map_mul, isAltMvPoly_altVandermondePoly R n σ, zsmul_eq_mul, zsmul_eq_mul] at hσf
  have hdiff : altVandermondePoly R n *
      (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) R) *
        (MvPolynomial.rename σ s - s)) = 0 := by
    linear_combination hσf
  have hzero := altVandermondePoly_mul_eq_zero hdiff
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, Units.val_one, Int.cast_one, one_mul] at hzero
    exact sub_eq_zero.mp hzero
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      neg_eq_zero] at hzero
    exact sub_eq_zero.mp hzero

/-- A. L. Cauchy's (1815) alternating polynomial theorem: over every commutative ring `R` in which
`2` is not a zero-divisor, `f` is alternating iff `f = altVandermondePoly R n * s` for a unique
symmetric polynomial `s` (`s.IsSymmetric`). -/
theorem cauchy_altMvPoly_iff_of_two_regular {R : Type u} [CommRing R]
    (h2 : ∀ r : R, 2 * r = 0 → r = 0) {n : ℕ} (f : MvPolynomial (Fin n) R) :
    IsAltMvPoly f ↔
      ∃! s : MvPolynomial (Fin n) R, s.IsSymmetric ∧ f = altVandermondePoly R n * s := by
  constructor
  · intro hf
    obtain ⟨s, hs⟩ := dvd_prod_lt_pairs
      (fun a b hab => aeval_update_eq_zero_of_isAlt h2 hf hab)
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.fst < p.snd)
      (Finset.Subset.refl _)
    rw [← altVandermondePoly_eq_prod_pairs] at hs
    refine ⟨s, ⟨isSymmetric_of_altVandermondePoly_mul hf hs, hs⟩, fun s' ⟨_, hs'⟩ => ?_⟩
    exact sub_eq_zero.mp (altVandermondePoly_mul_eq_zero (by rw [mul_sub, ← hs', ← hs, sub_self]))
  · rintro ⟨s, ⟨hs_symm, rfl⟩, -⟩
    exact isAltMvPoly_altVandermondePoly_mul hs_symm

private theorem cauchy_charTwo_counterexample :
    let f2 : MvPolynomial (Fin 2) (ZMod 2) :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
    IsAltMvPoly f2 ∧
      ¬ ∃ s : MvPolynomial (Fin 2) (ZMod 2), f2 = altVandermondePoly (ZMod 2) 2 * s := by
  set f2 : MvPolynomial (Fin 2) (ZMod 2) :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
  refine ⟨fun σ => ?_, fun ⟨s, hs⟩ => ?_⟩
  · have hsymm : MvPolynomial.rename σ f2 = f2 := by
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      simp only [f2, map_add, map_mul, map_pow, MvPolynomial.rename_X]
      rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · rw [h0, h1]
      · rw [h0, h1]; ring
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rw [hsymm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, Units.val_one, one_zsmul]
    · rw [h, Units.val_neg, Units.val_one, neg_one_zsmul]
      symm
      rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) f2, show (2 : ZMod 2) = 0 by decide,
        zero_smul]
  · have hev := congr_arg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2))) hs
    have hlhs : MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2)) f2 = 1 := by
      simp only [f2, map_add, map_mul, map_pow, MvPolynomial.eval_X, one_pow, mul_one]; decide
    have hrhs : MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2))
        (altVandermondePoly (ZMod 2) 2 * s) = 0 := by
      rw [map_mul, altVandermondePoly, map_prod]
      have h0 : (∏ i : Fin 2, MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2))
          (∏ j ∈ Finset.univ.filter (fun j : Fin 2 => i < j),
            (MvPolynomial.X i - MvPolynomial.X j))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_
        rw [map_prod]
        refine Finset.prod_eq_zero (i := (1 : Fin 2)) (by decide) ?_
        simp only [map_sub, MvPolynomial.eval_X, sub_self]
      rw [h0, zero_mul]
    rw [hlhs, hrhs] at hev
    exact absurd hev (by decide)

/-- Exact ring-level converse (`∀ n ≥ 2`, Cauchy's characterization holds for all `f` iff `2` is a
non-zero-divisor in `R`) and explicit homogeneous characteristic-`2` counterexample
`X_0 ^ 2 + X_0 X_1 + X_1 ^ 2` over `ZMod 2`. -/
theorem cauchy_altMvPoly_all_iff_two_regular_and_charTwo (R : Type u) [CommRing R]
    {n : ℕ} (hn : 2 ≤ n) :
    ((∀ f : MvPolynomial (Fin n) R,
        IsAltMvPoly f ↔ ∃ s : MvPolynomial (Fin n) R,
          s.IsSymmetric ∧ f = altVandermondePoly R n * s) ↔
      ∀ r : R, 2 * r = 0 → r = 0) ∧
      (let f2 : MvPolynomial (Fin 2) (ZMod 2) :=
          MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
       IsAltMvPoly f2 ∧
         ¬ ∃ s : MvPolynomial (Fin 2) (ZMod 2), f2 = altVandermondePoly (ZMod 2) 2 * s) := by
  refine ⟨⟨?_, fun h2 f => ?_⟩, cauchy_charTwo_counterexample⟩
  · intro hall r hr
    have halt : IsAltMvPoly (MvPolynomial.C r : MvPolynomial (Fin n) R) := by
      intro σ
      rw [MvPolynomial.rename_C]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, Units.val_one, one_zsmul]
      · rw [h, Units.val_neg, Units.val_one, neg_one_zsmul, ← map_neg]
        exact congrArg MvPolynomial.C (eq_neg_of_add_eq_zero_left (two_mul r ▸ hr))
    obtain ⟨s, -, hs⟩ := (hall (MvPolynomial.C r)).mp halt
    have hev := congr_arg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) hs
    rw [MvPolynomial.eval_C, map_mul] at hev
    have hv0 : MvPolynomial.eval (fun _ : Fin n => (0 : R)) (altVandermondePoly R n) = 0 := by
      rw [altVandermondePoly, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (i := (⟨1, by omega⟩ : Fin n)) ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk_lt_mk, Nat.zero_lt_one]
      · simp only [map_sub, MvPolynomial.eval_X, sub_self]
    rw [hv0, zero_mul] at hev
    exact hev
  · constructor
    · intro hf
      obtain ⟨s, hs, -⟩ := (cauchy_altMvPoly_iff_of_two_regular h2 f).mp hf
      exact ⟨s, hs⟩
    · rintro ⟨s, hs_symm, rfl⟩
      exact isAltMvPoly_altVandermondePoly_mul hs_symm

private theorem existsUnique_esymmAlgHom {R : Type u} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : f.IsSymmetric) :
    ∃! g : MvPolynomial (Fin n) R, (MvPolynomial.esymmAlgHom (Fin n) R n g).val = f := by
  obtain ⟨g, hg⟩ := (MvPolynomial.esymmAlgHom_fin_bijective R n).right ⟨f, hf⟩
  refine ⟨g, congr_arg Subtype.val hg, fun g' hg' => ?_⟩
  apply MvPolynomial.esymmAlgHom_fin_injective R (le_refl n)
  exact Subtype.ext (hg'.trans (congr_arg Subtype.val hg).symm)

private theorem isSymmetric_altVandermondePoly_sq (R : Type u) [CommRing R] (n : ℕ) :
    (altVandermondePoly R n ^ 2).IsSymmetric := by
  rw [altVandermondePoly_sq_eq_discriminantPoly]
  exact (Cslib.Algebra.InvariantTheory.discriminantPoly_mem_symSubalgebra_and_unique_elemSym
    R n).left

/-- J. J. Sylvester's (1840) universal integer discriminant polynomial in `ℤ[e_1, …, e_n]`. -/
noncomputable def univDiscrimPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  (existsUnique_esymmAlgHom (isSymmetric_altVandermondePoly_sq ℤ n)).exists.choose

private theorem esymmAlgHom_univDiscrimPoly_int (n : ℕ) :
    (MvPolynomial.esymmAlgHom (Fin n) ℤ n (univDiscrimPoly n)).val =
      altVandermondePoly ℤ n ^ 2 :=
  (existsUnique_esymmAlgHom (isSymmetric_altVandermondePoly_sq ℤ n)).exists.choose_spec

private theorem esymmAlgHom_map_intCast (R : Type u) [CommRing R] (n : ℕ)
    (g : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.esymmAlgHom (Fin n) R n (MvPolynomial.map (Int.castRingHom R) g)).val =
      MvPolynomial.map (Int.castRingHom R) (MvPolynomial.esymmAlgHom (Fin n) ℤ n g).val := by
  let lhs : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) R :=
    (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i.val + 1))).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom R))
  let rhs : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) R :=
    (MvPolynomial.map (Int.castRingHom R)).comp
      (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1))).toRingHom
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext'
    · ext z
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    · intro i
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.esymm, map_sum, map_prod]
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
  exact congr_fun (congr_arg DFunLike.coe hhom) g

private theorem prod_eval_deriv_vieta (R : Type u) [CommRing R] (n : ℕ) :
    (∏ i : Fin n,
        Polynomial.eval (MvPolynomial.X i)
          (Polynomial.derivative
            (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j))))) =
      (-1 : MvPolynomial (Fin n) R) ^ (n * (n - 1) / 2) * altVandermondePoly R n ^ 2 := by
  have hderiv_at : ∀ i : Fin n,
      Polynomial.eval (MvPolynomial.X i)
        (Polynomial.derivative
          (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j)))) =
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R) := by
    intro i
    rw [Polynomial.derivative_prod_finset, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single i]
    · simp only [Polynomial.coe_evalRingHom, map_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    · intro k _ hki
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
          Polynomial.eval (MvPolynomial.X i)
            (Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) R))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
          (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
      rw [h0, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hsplit : ∀ i : Fin n,
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R)) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (MvPolynomial.X i - MvPolynomial.X j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
          (MvPolynomial.X i - MvPolynomial.X j)) := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
        (Finset.univ.filter (fun j : Fin n => j < i)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hunion : (Finset.univ : Finset (Fin n)).erase i =
        Finset.univ.filter (fun j : Fin n => i < j) ∪
          Finset.univ.filter (fun j : Fin n => j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    rw [hunion, Finset.prod_union hdisj]
  simp only [hderiv_at, hsplit, Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
        (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R)) =
      (-1 : MvPolynomial (Fin n) R) ^ (n * (n - 1) / 2) * altVandermondePoly R n := by
    have hcomm : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
          (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R)) =
        ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          (MvPolynomial.X i - MvPolynomial.X j) := by
      simp only [Finset.prod_filter]; exact Finset.prod_comm
    rw [hcomm, altVandermondePoly, ← sum_card_filter_lt_eq n,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [hswap]
  change altVandermondePoly R n *
      ((-1 : MvPolynomial (Fin n) R) ^ (n * (n - 1) / 2) * altVandermondePoly R n) = _
  ring

/-- Universal base-change uniqueness (`∃!`), Hankel power-sum determinant `det [p_{i + j}]`
(delegated to `NoetherBoundMolienAndRichmanChasm`), and signed Vieta-derivative product identity
for `univDiscrimPoly n` over every `[CommRing R]` (including characteristic `2` and rings with
zero divisors). -/
theorem univDiscrimPoly_spec_and_hankel (R : Type u) [CommRing R] (n : ℕ) :
    (∃! d : MvPolynomial (Fin n) R,
        (MvPolynomial.esymmAlgHom (Fin n) R n d).val = altVandermondePoly R n ^ 2) ∧
      (MvPolynomial.esymmAlgHom (Fin n) R n
          (MvPolynomial.map (Int.castRingHom R) (univDiscrimPoly n))).val =
        altVandermondePoly R n ^ 2 ∧
      altVandermondePoly R n ^ 2 =
        (Matrix.of fun i j : Fin n => MvPolynomial.psum (Fin n) R (i.val + j.val)).det ∧
      (∏ i : Fin n,
          Polynomial.eval (MvPolynomial.X i)
            (Polynomial.derivative
              (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j))))) =
        (-1 : MvPolynomial (Fin n) R) ^ (n * (n - 1) / 2) * altVandermondePoly R n ^ 2 := by
  refine ⟨existsUnique_esymmAlgHom (isSymmetric_altVandermondePoly_sq R n), ?_, ?_,
    prod_eval_deriv_vieta R n⟩
  · have hvand : MvPolynomial.map (Int.castRingHom R) (altVandermondePoly ℤ n) =
        altVandermondePoly R n := by
      simp only [altVandermondePoly, map_prod, map_sub, MvPolynomial.map_X]
    rw [esymmAlgHom_map_intCast, esymmAlgHom_univDiscrimPoly_int, map_pow, hvand]
  · rw [altVandermondePoly_sq_eq_discriminantPoly]
    exact Cslib.Algebra.InvariantTheory.discriminantPoly_eq_det_powerSum R n

private theorem vandermonde_det_signed_split (n : ℕ) :
    let Ssign : ℤˣ → MvPolynomial (Fin n) ℤ := fun u =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = u),
        ∏ i : Fin n, MvPolynomial.X (σ i) ^ i.val
    (∀ (τ : Equiv.Perm (Fin n)) (u : ℤˣ),
        MvPolynomial.rename τ (Ssign u) = Ssign (Equiv.Perm.sign τ * u)) ∧
      (Matrix.vandermonde
        (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).det =
          Ssign 1 - Ssign (-1) := by
  intro Ssign
  refine ⟨fun τ u => ?_, ?_⟩
  · simp only [Ssign, map_sum]
    refine Finset.sum_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ)
      (fun σ hσ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul,
          (Finset.mem_filter.mp hσ).right])
      (fun σ hσ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv,
          (Finset.mem_filter.mp hσ).right, inv_mul_cancel_left])
      (fun σ _ => inv_mul_cancel_left τ σ) (fun σ _ => mul_inv_cancel_left τ σ)
      (fun σ _ => by
        simp only [map_prod, map_pow, MvPolynomial.rename_X, Equiv.Perm.coe_mul,
          Function.comp_apply])
  · rw [Matrix.det_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => Equiv.Perm.sign σ = 1)]
    have hneg_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ Equiv.Perm.sign σ = 1)) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp only [h, not_true_eq_false]; decide
      · simp only [h, iff_true]; decide
    rw [hneg_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun σ hσ => by
        rw [(Finset.mem_filter.mp hσ).right, one_smul]; rfl
    · exact Finset.sum_congr rfl fun σ hσ => by
        rw [(Finset.mem_filter.mp hσ).right, Units.neg_smul, one_smul]; rfl

/-- Universal Stickelberger–Schur `mod 4` identity: for every `n : ℕ`, `univDiscrimPoly n` has the
form `P ^ 2 - 4 * Q` in `MvPolynomial (Fin n) ℤ`. -/
theorem univDiscrimPoly_stickelberger_mod_four (n : ℕ) :
    ∃ P Q : MvPolynomial (Fin n) ℤ, univDiscrimPoly n = P ^ 2 - 4 * Q := by
  set Ssign : ℤˣ → MvPolynomial (Fin n) ℤ := fun u =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = u),
      ∏ i : Fin n, MvPolynomial.X (σ i) ^ i.val
  obtain ⟨hact, hdet⟩ := vandermonde_det_signed_split n
  have horbit : ∀ τ : Equiv.Perm (Fin n),
      (MvPolynomial.rename τ (Ssign 1) = Ssign 1 ∧
          MvPolynomial.rename τ (Ssign (-1)) = Ssign (-1)) ∨
        (MvPolynomial.rename τ (Ssign 1) = Ssign (-1) ∧
          MvPolynomial.rename τ (Ssign (-1)) = Ssign 1) := fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ
    · exact Or.inl ⟨by rw [hact, hτ, one_mul], by rw [hact, hτ, one_mul]⟩
    · exact Or.inr ⟨by rw [hact, hτ, neg_one_mul], by rw [hact, hτ, neg_one_mul, neg_neg]⟩
  have hsymm_add : (Ssign 1 + Ssign (-1)).IsSymmetric := fun τ => by
    rw [map_add]
    rcases horbit τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]
  have hsymm_mul : (Ssign 1 * Ssign (-1)).IsSymmetric := fun τ => by
    rw [map_mul]
    rcases horbit τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, mul_comm]]
  obtain ⟨P, hP, -⟩ := existsUnique_esymmAlgHom hsymm_add
  obtain ⟨Q, hQ, -⟩ := existsUnique_esymmAlgHom hsymm_mul
  refine ⟨P, Q, MvPolynomial.esymmAlgHom_fin_injective ℤ (le_refl n) (Subtype.ext ?_)⟩
  have hsq : altVandermondePoly ℤ n ^ 2 =
      (Matrix.vandermonde
        (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).det ^ 2 := by
    rw [altVandermondePoly_eq_sign_mul_det, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [esymmAlgHom_univDiscrimPoly_int, hsq, hdet, MvPolynomial.esymmAlgHom_apply]
  have hP' : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) P =
      Ssign 1 + Ssign (-1) :=
    (MvPolynomial.esymmAlgHom_apply P).symm.trans hP
  have hQ' : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) Q =
      Ssign 1 * Ssign (-1) :=
    (MvPolynomial.esymmAlgHom_apply Q).symm.trans hQ
  simp only [map_sub, map_pow, map_mul, map_ofNat, hP', hQ']
  ring

private theorem esymm_two_explicit (R : Type u) [CommRing R] :
    MvPolynomial.esymm (Fin 2) R 1 = MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      MvPolynomial.esymm (Fin 2) R 2 = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  ⟨by rw [MvPolynomial.esymm_one, Fin.sum_univ_two],
   by rw [esymm_fin_self, Fin.prod_univ_two]⟩

private theorem esymm_three_explicit (R : Type u) [CommRing R] :
    MvPolynomial.esymm (Fin 3) R 1 = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 ∧
      MvPolynomial.esymm (Fin 3) R 2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 2 ∧
      MvPolynomial.esymm (Fin 3) R 3 = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  refine ⟨by rw [MvPolynomial.esymm_one, Fin.sum_univ_three], ?_,
    by rw [esymm_fin_self, Fin.prod_univ_three]⟩
  have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      insert ({0, 1} : Finset (Fin 3)) (insert {0, 2} {{1, 2}}) := by decide
  rw [MvPolynomial.esymm, hpc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  ring

private theorem esymm_four_explicit (R : Type u) [CommRing R] :
    MvPolynomial.esymm (Fin 4) R 1 =
        MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 ∧
      MvPolynomial.esymm (Fin 4) R 2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
          MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      MvPolynomial.esymm (Fin 4) R 3 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
          MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
          MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      MvPolynomial.esymm (Fin 4) R 4 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
  refine ⟨by rw [MvPolynomial.esymm_one, Fin.sum_univ_four], ?_, ?_,
    by rw [esymm_fin_self, Fin.prod_univ_four]⟩
  · have hpc : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
        ({{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by decide
    rw [MvPolynomial.esymm, hpc,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  · have hpc : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
        ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by decide
    have htrip : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        ∏ i ∈ ({a, b, c} : Finset (Fin 4)), (MvPolynomial.X i : MvPolynomial (Fin 4) R) =
          MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c := fun a b c hab hac hbc => by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
        Finset.prod_pair hbc, mul_assoc]
    rw [MvPolynomial.esymm, hpc,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      htrip 0 1 2 (by decide) (by decide) (by decide),
      htrip 0 1 3 (by decide) (by decide) (by decide),
      htrip 0 2 3 (by decide) (by decide) (by decide),
      htrip 1 2 3 (by decide) (by decide) (by decide)]
    ring

private theorem altVandermondePoly_three_explicit (R : Type u) [CommRing R] :
    altVandermondePoly R 3 =
      (MvPolynomial.X 0 - MvPolynomial.X 1) *
        (MvPolynomial.X 0 - MvPolynomial.X 2) *
        (MvPolynomial.X 1 - MvPolynomial.X 2) := by
  rw [altVandermondePoly, Fin.prod_univ_three]
  have hf0 : Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
  have hf2 : Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
  rw [hf0, hf1, hf2, Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty,
    mul_one]

private theorem altVandermondePoly_four_explicit (R : Type u) [CommRing R] :
    altVandermondePoly R 4 =
      (MvPolynomial.X 0 - MvPolynomial.X 1) *
        (MvPolynomial.X 0 - MvPolynomial.X 2) *
        (MvPolynomial.X 0 - MvPolynomial.X 3) *
        (MvPolynomial.X 1 - MvPolynomial.X 2) *
        (MvPolynomial.X 1 - MvPolynomial.X 3) *
        (MvPolynomial.X 2 - MvPolynomial.X 3) := by
  rw [altVandermondePoly, Fin.prod_univ_four]
  have hf0 : Finset.univ.filter (fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
  have hf2 : Finset.univ.filter (fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
  have hf3 : Finset.univ.filter (fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
  have hpair23 : ∀ g : Fin 4 → MvPolynomial (Fin 4) R,
      (∏ j ∈ ({2, 3} : Finset (Fin 4)), g j) = g 2 * g 3 :=
    fun _ => Finset.prod_pair (by decide)
  rw [hf0, hf1, hf2, hf3, show ({1, 2, 3} : Finset (Fin 4)) = insert 1 {2, 3} from rfl,
    Finset.prod_insert (by decide)]
  simp only [hpair23, Finset.prod_singleton, Finset.prod_empty]
  ring

/-- Exact closed forms of `univDiscrimPoly n` for `n = 0, 1, 2`, and `3` (quadratic `e_1^2 - 4 e_2`
and cubic `e_1^2 e_2^2 - 4 e_2^3 - 4 e_1^3 e_3 + 18 e_1 e_2 e_3 - 27 e_3^2`). -/
theorem univDiscrimPoly_zero_one_two_three :
    univDiscrimPoly 0 = 1 ∧
      univDiscrimPoly 1 = 1 ∧
      univDiscrimPoly 2 = MvPolynomial.X 0 ^ 2 - 4 * MvPolynomial.X 1 ∧
      univDiscrimPoly 3 =
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 -
          4 * MvPolynomial.X 1 ^ 3 -
          4 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 +
          18 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
          27 * MvPolynomial.X 2 ^ 2 := by
  refine ⟨MvPolynomial.esymmAlgHom_fin_injective ℤ (le_refl 0) (Subtype.ext ?_),
    MvPolynomial.esymmAlgHom_fin_injective ℤ (le_refl 1) (Subtype.ext ?_),
    MvPolynomial.esymmAlgHom_fin_injective ℤ (le_refl 2) (Subtype.ext ?_),
    MvPolynomial.esymmAlgHom_fin_injective ℤ (le_refl 3) (Subtype.ext ?_)⟩
  · rw [esymmAlgHom_univDiscrimPoly_int, map_one, altVandermondePoly]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_pow, OneMemClass.coe_one]
  · rw [esymmAlgHom_univDiscrimPoly_int, map_one, altVandermondePoly, Fin.prod_univ_one]
    have hf0 : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by decide
    rw [hf0, Finset.prod_empty, one_pow, OneMemClass.coe_one]
  · rw [esymmAlgHom_univDiscrimPoly_int, altVandermondePoly, Fin.prod_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
    obtain ⟨he1, he2⟩ := esymm_two_explicit ℤ
    rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty, mul_one,
      MvPolynomial.esymmAlgHom_apply]
    simp only [map_sub, map_pow, map_mul, map_ofNat, MvPolynomial.aeval_X,
      Fin.val_zero, Fin.val_one]
    change _ = MvPolynomial.esymm (Fin 2) ℤ 1 ^ 2 - 4 * MvPolynomial.esymm (Fin 2) ℤ 2
    rw [he1, he2]; ring
  · rw [esymmAlgHom_univDiscrimPoly_int, altVandermondePoly_three_explicit,
      MvPolynomial.esymmAlgHom_apply]
    obtain ⟨he1, he2, he3⟩ := esymm_three_explicit ℤ
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, MvPolynomial.aeval_X,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    change _ =
      MvPolynomial.esymm (Fin 3) ℤ 1 ^ 2 * MvPolynomial.esymm (Fin 3) ℤ 2 ^ 2 -
        4 * MvPolynomial.esymm (Fin 3) ℤ 2 ^ 3 -
        4 * MvPolynomial.esymm (Fin 3) ℤ 1 ^ 3 * MvPolynomial.esymm (Fin 3) ℤ 3 +
        18 * MvPolynomial.esymm (Fin 3) ℤ 1 * MvPolynomial.esymm (Fin 3) ℤ 2 *
          MvPolynomial.esymm (Fin 3) ℤ 3 -
        27 * MvPolynomial.esymm (Fin 3) ℤ 3 ^ 2
    rw [he1, he2, he3]; ring

/-- The three Ferrari–Lagrange resolvent roots `X_0 X_1 + X_2 X_3`, `X_0 X_2 + X_1 X_3`, and
`X_0 X_3 + X_1 X_2` in `MvPolynomial (Fin 4) R`. -/
@[expose] noncomputable def ferrariResolventRoots (R : Type u) [CommRing R] :
    Fin 3 → MvPolynomial (Fin 4) R :=
  ![MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3,
    MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3,
    MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2]

/-- Elementary symmetric coordinates `(e_2, e_1 e_3 - 4 e_4, e_1^2 e_4 - 4 e_2 e_4 + e_3^2)` of the
Ferrari–Lagrange quartic resolvent cubic in `MvPolynomial (Fin 4) R`. -/
@[expose] noncomputable def ferrariResolventCoeffs (R : Type u) [CommRing R] :
    Fin 3 → MvPolynomial (Fin 4) R :=
  ![MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 2 - 4 * MvPolynomial.X 3,
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 -
      4 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2]

private theorem ferrariResolventRoots_esymm_and_diff (R : Type u) [CommRing R] :
    (ferrariResolventRoots R 0 + ferrariResolventRoots R 1 + ferrariResolventRoots R 2 =
        MvPolynomial.esymm (Fin 4) R 2 ∧
      (ferrariResolventRoots R 0 * ferrariResolventRoots R 1 +
          ferrariResolventRoots R 0 * ferrariResolventRoots R 2 +
          ferrariResolventRoots R 1 * ferrariResolventRoots R 2) =
        MvPolynomial.esymm (Fin 4) R 1 * MvPolynomial.esymm (Fin 4) R 3 -
          4 * MvPolynomial.esymm (Fin 4) R 4 ∧
      ferrariResolventRoots R 0 * ferrariResolventRoots R 1 * ferrariResolventRoots R 2 =
        MvPolynomial.esymm (Fin 4) R 1 ^ 2 * MvPolynomial.esymm (Fin 4) R 4 -
          4 * MvPolynomial.esymm (Fin 4) R 2 * MvPolynomial.esymm (Fin 4) R 4 +
          MvPolynomial.esymm (Fin 4) R 3 ^ 2) ∧
    (ferrariResolventRoots R 0 - ferrariResolventRoots R 1) *
        (ferrariResolventRoots R 0 - ferrariResolventRoots R 2) *
        (ferrariResolventRoots R 1 - ferrariResolventRoots R 2) =
      altVandermondePoly R 4 := by
  obtain ⟨he1, he2, he3, he4⟩ := esymm_four_explicit R
  rw [he1, he2, he3, he4, altVandermondePoly_four_explicit,
    show ferrariResolventRoots R 0 =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 from rfl,
    show ferrariResolventRoots R 1 =
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3 from rfl,
    show ferrariResolventRoots R 2 =
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2 from rfl]
  exact ⟨⟨by ring, by ring, by ring⟩, by ring⟩

private theorem aeval_ferrariResolventCoeffs_univDiscrimPoly_three :
    MvPolynomial.aeval (ferrariResolventCoeffs ℤ) (univDiscrimPoly 3) = univDiscrimPoly 4 := by
  apply MvPolynomial.esymmAlgHom_fin_injective ℤ (le_refl 4)
  apply Subtype.ext
  rw [esymmAlgHom_univDiscrimPoly_int]
  obtain ⟨⟨hs1, hs2, hs3⟩, hdiff⟩ := ferrariResolventRoots_esymm_and_diff ℤ
  let ev4 : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.aeval (fun i : Fin 4 => MvPolynomial.esymm (Fin 4) ℤ (i.val + 1))
  let ev3 : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℤ (i.val + 1))
  have halg : ev4.comp (MvPolynomial.aeval (ferrariResolventCoeffs ℤ)) =
      (MvPolynomial.aeval (ferrariResolventRoots ℤ)).comp ev3 := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨he31, he32, he33⟩ := esymm_three_explicit ℤ
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ev3]
    fin_cases i
    · change ev4 (MvPolynomial.X 1) =
        MvPolynomial.aeval (ferrariResolventRoots ℤ) (MvPolynomial.esymm (Fin 3) ℤ 1)
      rw [he31]; simp only [ev4, map_add, MvPolynomial.aeval_X, Fin.val_one]; exact hs1.symm
    · change ev4 (MvPolynomial.X 0 * MvPolynomial.X 2 - 4 * MvPolynomial.X 3) =
        MvPolynomial.aeval (ferrariResolventRoots ℤ) (MvPolynomial.esymm (Fin 3) ℤ 2)
      rw [he32]
      simp only [ev4, map_sub, map_add, map_mul, map_ofNat, MvPolynomial.aeval_X, Fin.val_zero,
        Fin.val_two, show (3 : Fin 4).val + 1 = 4 from rfl]
      exact hs2.symm
    · change ev4 (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 -
          4 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2) =
        MvPolynomial.aeval (ferrariResolventRoots ℤ) (MvPolynomial.esymm (Fin 3) ℤ 3)
      rw [he33]
      simp only [ev4, map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val + 1 = 4 from rfl]
      exact hs3.symm
  have hcomp : ev4 (MvPolynomial.aeval (ferrariResolventCoeffs ℤ) (univDiscrimPoly 3)) =
      MvPolynomial.aeval (ferrariResolventRoots ℤ) (ev3 (univDiscrimPoly 3)) :=
    congr_fun (congr_arg DFunLike.coe halg) (univDiscrimPoly 3)
  rw [MvPolynomial.esymmAlgHom_apply]
  change ev4 (MvPolynomial.aeval (ferrariResolventCoeffs ℤ) (univDiscrimPoly 3)) = _
  rw [hcomp]
  rw [show ev3 (univDiscrimPoly 3) =
      (MvPolynomial.esymmAlgHom (Fin 3) ℤ 3 (univDiscrimPoly 3)).val from
    (MvPolynomial.esymmAlgHom_apply (univDiscrimPoly 3)).symm,
    esymmAlgHom_univDiscrimPoly_int, map_pow, altVandermondePoly_three_explicit]
  simp only [map_mul, map_sub, MvPolynomial.aeval_X, hdiff]

/-- Exact `16`-term closed form of the universal quartic discriminant `univDiscrimPoly 4` in
`e_1 = X 0`, `e_2 = X 1`, `e_3 = X 2`, `e_4 = X 3`. -/
theorem univDiscrimPoly_four :
    univDiscrimPoly 4 =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 -
        4 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 2 -
        4 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 ^ 3 +
        18 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 -
        27 * MvPolynomial.X 2 ^ 4 -
        4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 3 +
        16 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 3 +
        18 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 -
        80 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 * MvPolynomial.X 3 -
        6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 +
        144 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 -
        27 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 3 ^ 2 +
        144 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 -
        128 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 ^ 2 -
        192 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2 +
        256 * MvPolynomial.X 3 ^ 3 := by
  rw [← aeval_ferrariResolventCoeffs_univDiscrimPoly_three,
    univDiscrimPoly_zero_one_two_three.right.right.right]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
  rw [show ferrariResolventCoeffs ℤ 0 = MvPolynomial.X 1 from rfl,
    show ferrariResolventCoeffs ℤ 1 = MvPolynomial.X 0 * MvPolynomial.X 2 - 4 * MvPolynomial.X 3
      from rfl,
    show ferrariResolventCoeffs ℤ 2 =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 -
        4 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2 from rfl]
  ring

private theorem map_ferrariResolventCoeffs (R : Type u) [CommRing R] (i : Fin 3) :
    MvPolynomial.map (Int.castRingHom R) (ferrariResolventCoeffs ℤ i) =
      ferrariResolventCoeffs R i := by
  fin_cases i
  · change MvPolynomial.map (Int.castRingHom R) (MvPolynomial.X 1) = MvPolynomial.X 1
    simp only [MvPolynomial.map_X]
  · change MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.X 0 * MvPolynomial.X 2 - 4 * MvPolynomial.X 3) =
      MvPolynomial.X 0 * MvPolynomial.X 2 - 4 * MvPolynomial.X 3
    simp only [map_sub, map_mul, map_ofNat, MvPolynomial.map_X]
  · change MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 -
          4 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 -
        4 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.map_X]

/-- L. Ferrari (1545) and J.-L. Lagrange's (1770) quartic resolvent cubic theorem: over every
commutative ring `R`, the monic cubic with roots `ferrariResolventRoots R` is
`Y^3 - e_2 Y^2 + (e_1 e_3 - 4 e_4) Y - (e_1^2 e_4 - 4 e_2 e_4 + e_3^2)`, its ordered root
difference product equals `altVandermondePoly R 4`, and its cubic discriminant matches the
base-changed universal quartic discriminant `univDiscrimPoly 4` in `MvPolynomial (Fin 4) R`. -/
theorem ferrari_lagrange_quartic_resolvent (R : Type u) [CommRing R] :
    (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ferrariResolventRoots R i))) =
        Polynomial.X ^ 3 -
          Polynomial.C (MvPolynomial.esymm (Fin 4) R 2) * Polynomial.X ^ 2 +
          Polynomial.C (MvPolynomial.esymm (Fin 4) R 1 * MvPolynomial.esymm (Fin 4) R 3 -
            4 * MvPolynomial.esymm (Fin 4) R 4) * Polynomial.X -
          Polynomial.C
            (MvPolynomial.esymm (Fin 4) R 1 ^ 2 * MvPolynomial.esymm (Fin 4) R 4 -
              4 * MvPolynomial.esymm (Fin 4) R 2 * MvPolynomial.esymm (Fin 4) R 4 +
              MvPolynomial.esymm (Fin 4) R 3 ^ 2) ∧
      (ferrariResolventRoots R 0 - ferrariResolventRoots R 1) *
          (ferrariResolventRoots R 0 - ferrariResolventRoots R 2) *
          (ferrariResolventRoots R 1 - ferrariResolventRoots R 2) =
        altVandermondePoly R 4 ∧
      MvPolynomial.aeval (ferrariResolventCoeffs R)
          (MvPolynomial.map (Int.castRingHom R) (univDiscrimPoly 3)) =
        MvPolynomial.map (Int.castRingHom R) (univDiscrimPoly 4) := by
  obtain ⟨⟨hs1, hs2, hs3⟩, hdiff⟩ := ferrariResolventRoots_esymm_and_diff R
  refine ⟨?_, hdiff, ?_⟩
  · rw [Fin.prod_univ_three, ← hs3, ← hs2, ← hs1]
    simp only [map_add, map_mul]
    ring
  · rw [← aeval_ferrariResolventCoeffs_univDiscrimPoly_three]
    have hcomm :
        (MvPolynomial.aeval (ferrariResolventCoeffs R)).toRingHom.comp
            (MvPolynomial.map (Int.castRingHom R)) =
          (MvPolynomial.map (Int.castRingHom R)).comp
            (MvPolynomial.aeval (ferrariResolventCoeffs ℤ)).toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · ext z
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, MvPolynomial.aeval_X, map_ferrariResolventCoeffs]
    exact congr_fun (congr_arg DFunLike.coe hcomm) (univDiscrimPoly 3)

end Cslib.Algebra.SymmetricAndDiscriminant
