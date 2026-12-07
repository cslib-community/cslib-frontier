/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.WeightSubstitution
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Faithfulness of Algebra Homomorphisms and Mixed-Radix Kronecker Substitution

This module provides two domain-general algebraic foundations for black-box polynomial identity
testing:

1. **Beecken–Mittmann–Saxena (BMS) faithfulness**: over any field `F`, an `F`-algebra homomorphism
   `Φ : R →ₐ[F] A` from an integral domain `R` preserves nonvanishing of every polynomial expression
   `MvPolynomial.aeval g P` in a finite family `g : ι → R` whenever `Φ` preserves the algebraic
   independence of a maximum-cardinality algebraically independent subfamily `g|_B`
   (`MvPolynomial.aeval_map_eq_zero_iff_of_max_algebraicIndependent`). Combining this with an
   *a-posteriori* rank bound on the image gives `(R_max + 1)`-bounded transfer
   (`MvPolynomial.aeval_map_ne_zero_of_bounded_algebraicIndependent`): preserving independence of
   all subsets of size at most `R_max + 1` suffices when every independent subset of `Φ ∘ g` has
   size at most `R_max`.
2. **Mixed-radix Kronecker substitution**: for radices `rad : Fin k → ℕ`, the cumulative-product
   weight `MvPolynomial.mixedRadixWeight rad i = ∏ j < i, rad j` injects all exponent vectors
   bounded coordinatewise by `rad` into `{0, …, (∏ i, rad i) - 1}`. Over any commutative semiring,
   substituting `X ^ mixedRadixWeight rad i` recovers every coefficient verbatim, preserves
   nonvanishing, and bounds the univariate degree by `(∏ i, rad i) - 1`. We also specialize this
   to the three-block variable layout `Fin r ⊕ Fin r ⊕ Fin r` with uniform block radices
   `(B₁, B₂, B₃)` (`MvPolynomial.threeBlockWeight`), yielding degree at most
   `(B₁ * B₂ * B₃) ^ r - 1`.

## Main definitions

* `MvPolynomial.mixedRadixWeight`: cumulative-product mixed-radix weights on `Fin k`.
* `MvPolynomial.threeBlockWeight`: explicit mixed-radix weights on `Fin r ⊕ Fin r ⊕ Fin r` for
  three blocks of `r` variables with block radices `B₁`, `B₂`, `B₃`.

## Main results

* `MvPolynomial.aeval_map_eq_zero_iff_of_max_algebraicIndependent`: exact BMS faithfulness over
  any field `F`.
* `MvPolynomial.aeval_map_ne_zero_of_bounded_algebraicIndependent`: `(R_max + 1)`-bounded
  faithfulness transfer from an image-side algebraic-independence bound.
* `MvPolynomial.weight_mixedRadixWeight_lt_prod`, `MvPolynomial.weight_mixedRadixWeight_injOn`:
  bound and injectivity of mixed-radix monomial weights.
* `MvPolynomial.coeff_aeval_mixedRadixWeight`, `MvPolynomial.aeval_mixedRadixWeight_ne_zero`,
  `MvPolynomial.natDegree_aeval_mixedRadixWeight_le`: coefficient recovery, nonvanishing, and
  degree bound for mixed-radix Kronecker substitution.
* `MvPolynomial.aeval_threeBlockWeight_ne_zero`,
  `MvPolynomial.natDegree_aeval_threeBlockWeight_le`: three-block specialization.

## References

* **Faithfulness of algebra homomorphisms:** After [M. Beecken, J. Mittmann, and N. Saxena,
  *Algebraic independence and blackbox identity testing*][BeeckenMittmannSaxena2013] (exact
  theorem locator not verified against PDF).
-/

public section

namespace MvPolynomial

open Finset

/-! ## §1. Beecken–Mittmann–Saxena (BMS) Faithfulness -/

section BMSFaithfulness

variable {F R A ι : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [CommRing A] [Algebra F A]

omit [IsDomain R] in
/-- If `Φ ∘ g` is algebraically independent over `F`, then so is `g`. -/
private theorem algebraicIndependent_of_comp_algHom {κ : Type*} (g : κ → R) (Φ : R →ₐ[F] A)
    (hΦ : AlgebraicIndependent F (fun i => Φ (g i))) :
    AlgebraicIndependent F g := by
  rw [algebraicIndependent_iff] at hΦ ⊢
  intro Q hQ
  apply hΦ Q
  have hcomp : aeval (fun i => Φ (g i)) Q = Φ (aeval g Q) :=
    (comp_aeval_apply g Φ Q).symm
  rw [hcomp, hQ, map_zero]

/-- **Faithfulness of algebra homomorphisms (exact form, after [BeeckenMittmannSaxena2013], exact
theorem locator not verified against PDF):** Let `F` be any field, `R` a commutative `F`-algebra
that is an integral domain, `A` any commutative `F`-algebra, `g : ι → R` a family, and
`Φ : R →ₐ[F] A`. If `B : Finset ι` achieves the maximum cardinality among `F`-algebraically
independent subfamilies of `g` and `Φ ∘ g|_B` remains algebraically independent over `F`, then for
every `P : MvPolynomial ι F`, `Φ (aeval g P) = 0 ↔ aeval g P = 0`. -/
theorem aeval_map_eq_zero_iff_of_max_algebraicIndependent
    (g : ι → R) (Φ : R →ₐ[F] A) (B : Finset ι)
    (hB_max : ∀ S : Finset ι, AlgebraicIndependent F (fun b : S => g b.val) → S.card ≤ B.card)
    (hΦB_ind : AlgebraicIndependent F (fun b : B => Φ (g b.val)))
    (P : MvPolynomial ι F) :
    Φ (aeval g P) = 0 ↔ aeval g P = 0 := by
  classical
  constructor
  · intro hΦf
    by_contra hf
    have hB_ind : AlgebraicIndependent F (fun b : B => g b.val) :=
      algebraicIndependent_of_comp_algHom (fun b : B => g b.val) Φ hΦB_ind
    let RB : Subalgebra F R := Algebra.adjoin F (Set.range fun b : B => g b.val)
    -- Every `g i` is algebraic over `RB` by maximality of `B.card`.
    have hg_alg : ∀ i : ι, IsAlgebraic RB (g i) := by
      intro i
      by_cases hi : i ∈ B
      · exact isAlgebraic_algebraMap
          (⟨g i, Algebra.subset_adjoin ⟨⟨i, hi⟩, rfl⟩⟩ : RB)
      · have hnot_ins : ¬ AlgebraicIndependent F (fun b : (insert i B : Finset ι) => g b.val) := by
          intro hins
          have hle := hB_max (insert i B) hins
          rw [Finset.card_insert_of_notMem hi] at hle
          omega
        let eOpt : Option B ≃ (insert i B : Finset ι) :=
          { toFun := Option.elim' ⟨i, Finset.mem_insert_self i B⟩
              (fun b => ⟨b.val, Finset.mem_insert_of_mem b.property⟩)
            invFun := fun y =>
              if h : y.val = i then none
              else some ⟨y.val, (Finset.mem_insert.mp y.property).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some b =>
                have hne : b.val ≠ i := fun h => hi (h ▸ b.property)
                simp [hne]
            right_inv := fun y => by
              by_cases h : y.val = i <;> ext <;> simp [h] }
        have hnot_opt :
            ¬ AlgebraicIndependent F (fun o : Option B => o.elim (g i) (fun b : B => g b.val)) := by
          intro hopt
          apply hnot_ins
          have hcomp : (fun b : (insert i B : Finset ι) => g b.val) =
              (fun o : Option B => o.elim (g i) (fun b : B => g b.val)) ∘ eOpt.symm := by
            funext y
            by_cases h : y.val = i <;> simp [eOpt, h]
          rw [hcomp]
          exact hopt.comp eOpt.symm eOpt.symm.injective
        exact not_not.mp fun htr =>
          hnot_opt ((hB_ind.option_iff_transcendental (g i)).mpr htr)
    -- Therefore `f := aeval g P` lies in `Subalgebra.algebraicClosure RB R`.
    have hf_alg : IsAlgebraic RB (aeval g P) := by
      let algSub : Subalgebra F R := (Subalgebra.algebraicClosure RB R).restrictScalars F
      have hrange : Set.range g ⊆ (algSub : Set R) := by
        rintro _ ⟨i, rfl⟩
        exact hg_alg i
      have hadj : Algebra.adjoin F (Set.range g) ≤ algSub := Algebra.adjoin_le hrange
      have hmem : aeval g P ∈ Algebra.adjoin F (Set.range g) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨P, rfl⟩
      exact hadj hmem
    -- Extract a nonzero multiple of `f` lying in `RB` (constant-term minimal relation).
    obtain ⟨r, hr0, c, hrc⟩ := hf_alg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hf)
    have hΦr : Φ (r : R) = 0 := by
      have hval : (r : R) = aeval g P * c := hrc
      rw [hval, map_mul, hΦf, zero_mul]
    -- Represent `r ∈ RB` as `aeval (g|_B) Q` with `Q ≠ 0`, contradicting `hΦB_ind`.
    let Q : MvPolynomial B F := hB_ind.aevalEquiv.symm r
    have hQ0 : Q ≠ 0 := by
      intro h0
      apply hr0
      have := congrArg hB_ind.aevalEquiv h0
      simpa [Q] using this
    have hQr : aeval (fun b : B => g b.val) Q = (r : R) := by
      have h1 : hB_ind.aevalEquiv Q = r := hB_ind.aevalEquiv.apply_symm_apply r
      exact congrArg (Subtype.val : RB → R) h1
    have hΦQ : aeval (fun b : B => Φ (g b.val)) Q = 0 := by
      rw [← comp_aeval_apply (fun b : B => g b.val) Φ Q, hQr, hΦr]
    exact hQ0 (algebraicIndependent_iff.mp hΦB_ind Q hΦQ)
  · intro hf
    rw [hf, map_zero]

/-- **BMS Faithfulness (`(R_max + 1)`-Bounded Transfer):** If `Φ : R →ₐ[F] A` preserves algebraic
independence of every subset of `g` of cardinality at most `R_max + 1`, and every algebraically
independent subset of `Φ ∘ g` has cardinality at most `R_max`, then `Φ` preserves nonvanishing of
every polynomial expression `aeval g P`. -/
theorem aeval_map_ne_zero_of_bounded_algebraicIndependent [Finite ι]
    (g : ι → R) (Φ : R →ₐ[F] A) (R_max : ℕ)
    (hPres : ∀ S : Finset ι, S.card ≤ R_max + 1 →
      AlgebraicIndependent F (fun b : S => g b.val) →
      AlgebraicIndependent F (fun b : S => Φ (g b.val)))
    (hBound : ∀ S : Finset ι,
      AlgebraicIndependent F (fun b : S => Φ (g b.val)) → S.card ≤ R_max)
    {P : MvPolynomial ι F} (hNe : aeval g P ≠ 0) :
    Φ (aeval g P) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let indSets : Finset (Finset ι) :=
    Finset.univ.filter fun S => AlgebraicIndependent F (fun b : S => g b.val)
  have hEmptyMem : (∅ : Finset ι) ∈ indSets := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hInj : Function.Injective (algebraMap F R) := FaithfulSMul.algebraMap_injective F R
    let fEmpty : (∅ : Finset ι) → (∅ : Set R) := fun b =>
      False.elim (Finset.notMem_empty b.val b.property)
    have hEq : (fun b : (∅ : Finset ι) => g b.val) = Subtype.val ∘ fEmpty :=
      funext fun b => False.elim (Finset.notMem_empty b.val b.property)
    rw [hEq]
    exact ((algebraicIndependent_empty_iff F R).mpr hInj).comp fEmpty
      (fun b => False.elim (Finset.notMem_empty b.val b.property))
  obtain ⟨B, hBMem, hBMax⟩ := Finset.exists_max_image indSets Finset.card ⟨∅, hEmptyMem⟩
  have hBInd : AlgebraicIndependent F (fun b : B => g b.val) := (Finset.mem_filter.mp hBMem).2
  have hBCardLe : B.card ≤ R_max := by
    by_contra hgt
    have hge : R_max + 1 ≤ B.card := by omega
    obtain ⟨S, hSB, hSCard⟩ := Finset.exists_subset_card_eq hge
    let incl : S → B := fun s => ⟨s.val, hSB s.property⟩
    have hincl_inj : Function.Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val : B → ι) h)
    have hSInd : AlgebraicIndependent F (fun s : S => g s.val) := hBInd.comp incl hincl_inj
    have hSΦInd := hPres S (le_of_eq hSCard) hSInd
    have hSLe := hBound S hSΦInd
    omega
  have hΦBInd : AlgebraicIndependent F (fun b : B => Φ (g b.val)) :=
    hPres B (Nat.le_succ_of_le hBCardLe) hBInd
  have hBMaxAll : ∀ S : Finset ι, AlgebraicIndependent F (fun b : S => g b.val) → S.card ≤ B.card :=
    fun S hS => hBMax S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
  intro h0
  exact hNe ((aeval_map_eq_zero_iff_of_max_algebraicIndependent g Φ B hBMaxAll hΦBInd P).mp h0)

end BMSFaithfulness

/-! ## §2. Mixed-Radix Kronecker Substitution -/

section MixedRadixKronecker

/-- Cumulative-product mixed-radix weights for radices `rad : Fin k → ℕ`:
`mixedRadixWeight rad i = ∏ j < i, rad j`. -/
@[expose] def mixedRadixWeight {k : ℕ} (rad : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∏ j ∈ Finset.univ.filter (· < i), rad j

/-- Prefix sum bound: if `∀ i, m i < rad i`, then for every prefix length `b ≤ k`,
`∑_{i < b} m i * mixedRadixWeight rad i < ∏_{i < b} rad i`. -/
private theorem sum_prefix_mixedRadixWeight_lt {k : ℕ} (rad : Fin k → ℕ) (m : Fin k →₀ ℕ)
    (hm : ∀ i, m i < rad i) :
    ∀ b : ℕ, b ≤ k →
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val < b), m i * mixedRadixWeight rad i <
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < b), rad j := by
  intro b
  induction b with
  | zero =>
    intro _
    simp
  | succ b ih =>
    intro hbk
    let i₀ : Fin k := ⟨b, hbk⟩
    have hfilt : Finset.univ.filter (fun j : Fin k => j.val < b + 1) =
        insert i₀ (Finset.univ.filter (fun j : Fin k => j.val < b)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]
      omega
    have hi₀_not : i₀ ∉ Finset.univ.filter (fun j : Fin k => j.val < b) := by
      simp [i₀]
    have hwi₀ : mixedRadixWeight rad i₀ =
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < b), rad j := rfl
    rw [hfilt, Finset.sum_insert hi₀_not, Finset.prod_insert hi₀_not]
    have hlt := ih (Nat.le_of_succ_le hbk)
    rw [← hwi₀] at hlt ⊢
    have hstep : m i₀ * mixedRadixWeight rad i₀ + mixedRadixWeight rad i₀ =
        (m i₀ + 1) * mixedRadixWeight rad i₀ := by ring
    have hle : (m i₀ + 1) * mixedRadixWeight rad i₀ ≤ rad i₀ * mixedRadixWeight rad i₀ :=
      Nat.mul_le_mul_right _ (hm i₀)
    omega

/-- Strict upper bound on the mixed-radix weight of any exponent vector bounded by `rad`. -/
theorem weight_mixedRadixWeight_lt_prod {k : ℕ} (rad : Fin k → ℕ) (m : Fin k →₀ ℕ)
    (hm : ∀ i, m i < rad i) :
    Finsupp.weight (mixedRadixWeight rad) m < ∏ i : Fin k, rad i := by
  have h := sum_prefix_mixedRadixWeight_lt rad m hm k (le_refl k)
  have hall : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by
    ext j; simp
  rw [hall] at h
  have hw : Finsupp.weight (mixedRadixWeight rad) m =
      ∑ i : Fin k, m i * mixedRadixWeight rad i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => by simp
  rwa [hw]

/-- Helper: strict monotonicity of mixed-radix weights in the largest differing coordinate. -/
private theorem weight_mixedRadixWeight_lt_of_max_diff {k : ℕ} (rad : Fin k → ℕ)
    {m₁ m₂ : Fin k →₀ ℕ} (hm₁ : ∀ i, m₁ i < rad i)
    {i₀ : Fin k} (hlt : m₁ i₀ < m₂ i₀) (heq : ∀ i : Fin k, i₀ < i → m₁ i = m₂ i) :
    Finsupp.weight (mixedRadixWeight rad) m₁ < Finsupp.weight (mixedRadixWeight rad) m₂ := by
  have hw (m : Fin k →₀ ℕ) : Finsupp.weight (mixedRadixWeight rad) m =
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val < i₀.val), m i * mixedRadixWeight rad i +
      m i₀ * mixedRadixWeight rad i₀ +
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), m i * mixedRadixWeight rad i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hsplit : (Finset.univ : Finset (Fin k)) =
        insert i₀ (Finset.univ.filter (fun j : Fin k => j.val < i₀.val) ∪
          Finset.univ.filter (fun j : Fin k => i₀ < j)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy j.val i₀.val with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr h)
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < i₀.val))
        (Finset.univ.filter (fun j : Fin k => i₀ < j)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      have h2' : i₀.val < j.val := h2
      omega
    have hi₀_not : i₀ ∉ Finset.univ.filter (fun j : Fin k => j.val < i₀.val) ∪
        Finset.univ.filter (fun j : Fin k => i₀ < j) := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl,
        or_self, not_false_eq_true]
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hi₀_not, Finset.sum_union hdisj]
    have hterm : ∀ x : Fin k, m x • mixedRadixWeight rad x = m x * mixedRadixWeight rad x :=
      fun _ => smul_eq_mul _ _
    simp only [hterm]
    ring
  rw [hw m₁, hw m₂]
  have hupper : ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), m₁ i * mixedRadixWeight rad i =
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), m₂ i * mixedRadixWeight rad i :=
    Finset.sum_congr rfl fun i hi => by rw [heq i (Finset.mem_filter.mp hi).2]
  have hlow := sum_prefix_mixedRadixWeight_lt rad m₁ hm₁ i₀.val (le_of_lt i₀.isLt)
  have hwi₀ : mixedRadixWeight rad i₀ =
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i₀.val), rad j := rfl
  rw [← hwi₀] at hlow
  have hmid : (m₁ i₀ + 1) * mixedRadixWeight rad i₀ ≤ m₂ i₀ * mixedRadixWeight rad i₀ :=
    Nat.mul_le_mul_right _ hlt
  have hstep : mixedRadixWeight rad i₀ + m₁ i₀ * mixedRadixWeight rad i₀ =
      (m₁ i₀ + 1) * mixedRadixWeight rad i₀ := by ring
  omega

/-- Mixed-radix weight is injective on exponent vectors bounded coordinatewise by `rad`. -/
theorem weight_mixedRadixWeight_injOn {k : ℕ} (rad : Fin k → ℕ)
    {m₁ m₂ : Fin k →₀ ℕ} (hm₁ : ∀ i, m₁ i < rad i) (hm₂ : ∀ i, m₂ i < rad i)
    (heq : Finsupp.weight (mixedRadixWeight rad) m₁ = Finsupp.weight (mixedRadixWeight rad) m₂) :
    m₁ = m₂ := by
  by_contra hne
  have hdiff : (Finset.univ.filter fun i : Fin k => m₁ i ≠ m₂ i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hne (Finsupp.ext fun i => not_not.mp (hemp (Finset.mem_univ i)))
  let i₀ := (Finset.univ.filter fun i : Fin k => m₁ i ≠ m₂ i).max' hdiff
  have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin k => m₁ i ≠ m₂ i := Finset.max'_mem _ hdiff
  have hi₀_ne : m₁ i₀ ≠ m₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hgt_eq : ∀ i : Fin k, i₀ < i → m₁ i = m₂ i := by
    intro i hi
    by_contra hneq
    have hle := Finset.le_max' (Finset.univ.filter fun j : Fin k => m₁ j ≠ m₂ j) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
    exact (not_le_of_gt hi) hle
  rcases Nat.lt_or_gt_of_ne hi₀_ne with hlt | hgt
  · exact (ne_of_lt (weight_mixedRadixWeight_lt_of_max_diff rad hm₁ hlt hgt_eq)) heq
  · exact (ne_of_gt (weight_mixedRadixWeight_lt_of_max_diff rad hm₂ hgt
      fun i hi => (hgt_eq i hi).symm)) heq

/-- **Coefficient recovery for mixed-radix Kronecker substitution:** over any commutative semiring,
if `∀ i, f.degreeOf i < rad i`, then for every exponent vector `m` with `∀ i, m i < rad i`, the
coefficient of `X ^ (Finsupp.weight (mixedRadixWeight rad) m)` in `f(X ^ w_0, …, X ^ w_{k-1})`
equals `f.coeff m`. -/
theorem coeff_aeval_mixedRadixWeight {R : Type*} [CommSemiring R] {k : ℕ} (rad : Fin k → ℕ)
    {f : MvPolynomial (Fin k) R} (hf : ∀ i, f.degreeOf i < rad i)
    {m : Fin k →₀ ℕ} (hm : ∀ i, m i < rad i) :
    (aeval (fun i => (Polynomial.X : Polynomial R) ^ mixedRadixWeight rad i) f).coeff
        (Finsupp.weight (mixedRadixWeight rad) m) = f.coeff m := by
  classical
  rw [coeff_aeval_X_pow]
  by_cases hmem : m ∈ f.support
  · refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.mpr ⟨hmem, rfl⟩) fun m' hm' hne => ?_
    rw [Finset.mem_filter] at hm'
    have hm'_lt : ∀ i, m' i < rad i := fun i =>
      lt_of_le_of_lt (monomial_le_degreeOf i hm'.1) (hf i)
    exact absurd (weight_mixedRadixWeight_injOn rad hm'_lt hm hm'.2) hne
  · rw [notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [Finset.mem_filter] at hm'
    have hm'_lt : ∀ i, m' i < rad i := fun i =>
      lt_of_le_of_lt (monomial_le_degreeOf i hm'.1) (hf i)
    have hmeq : m' = m := weight_mixedRadixWeight_injOn rad hm'_lt hm hm'.2
    exact absurd (hmeq ▸ hm'.1) hmem

/-- **Mixed-radix Kronecker nonvanishing:** over any commutative semiring, if `f ≠ 0` and
`∀ i, f.degreeOf i < rad i`, then the mixed-radix Kronecker specialization of `f` is nonzero. -/
theorem aeval_mixedRadixWeight_ne_zero {R : Type*} [CommSemiring R] {k : ℕ} (rad : Fin k → ℕ)
    {f : MvPolynomial (Fin k) R} (hf0 : f ≠ 0) (hf : ∀ i, f.degreeOf i < rad i) :
    aeval (fun i => (Polynomial.X : Polynomial R) ^ mixedRadixWeight rad i) f ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := support_nonempty.mpr hf0
  have hm_lt : ∀ i, m i < rad i := fun i => lt_of_le_of_lt (monomial_le_degreeOf i hm) (hf i)
  intro h0
  have hc := coeff_aeval_mixedRadixWeight rad hf hm_lt
  rw [h0, Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hm hc.symm

/-- **Mixed-radix Kronecker degree bound:** over any commutative semiring, if
`∀ i, f.degreeOf i < rad i`, then the univariate specialization has `natDegree ≤ (∏ i, rad i) - 1`.
-/
theorem natDegree_aeval_mixedRadixWeight_le {R : Type*} [CommSemiring R] {k : ℕ} (rad : Fin k → ℕ)
    {f : MvPolynomial (Fin k) R} (hf : ∀ i, f.degreeOf i < rad i) :
    (aeval (fun i => (Polynomial.X : Polynomial R) ^ mixedRadixWeight rad i) f).natDegree ≤
      (∏ i : Fin k, rad i) - 1 := by
  refine natDegree_aeval_le_of_support
    (w := mixedRadixWeight rad)
    (fun i => Polynomial.natDegree_X_pow_le _) ?_
  intro s hs
  have hs_lt : ∀ i, s i < rad i := fun i => lt_of_le_of_lt (monomial_le_degreeOf i hs) (hf i)
  have hlt := weight_mixedRadixWeight_lt_prod rad s hs_lt
  have hw : s.sum (fun i e => e * mixedRadixWeight rad i) =
      Finsupp.weight (mixedRadixWeight rad) s := by
    rw [Finsupp.weight_apply]
    rfl
  rw [hw]
  omega

/-! ### Three-Block Mixed-Radix Kronecker Specialization -/

/-- Index equivalence between three blocks `Fin r ⊕ Fin r ⊕ Fin r` and `Fin (r + r + r)`. -/
private def threeBlockEquiv (r : ℕ) : (Fin r ⊕ Fin r ⊕ Fin r) ≃ Fin (r + r + r) :=
  ((Equiv.sumAssoc (Fin r) (Fin r) (Fin r)).symm.trans
    ((finSumFinEquiv (m := r) (n := r)).sumCongr (Equiv.refl (Fin r)))).trans
      (finSumFinEquiv (m := r + r) (n := r))

/-- Explicit mixed-radix weights on three blocks `Fin r ⊕ Fin r ⊕ Fin r` with block radices
`(B₁, B₂, B₃)`:
- block 1 (`j : Fin r`): `B₁ ^ j.1`,
- block 2 (`ℓ : Fin r`): `B₁ ^ r * B₂ ^ ℓ.1`,
- block 3 (`ℓ : Fin r`): `B₁ ^ r * B₂ ^ r * B₃ ^ ℓ.1`. -/
@[expose] def threeBlockWeight (B₁ B₂ B₃ r : ℕ) : (Fin r ⊕ Fin r ⊕ Fin r) → ℕ
  | Sum.inl j => B₁ ^ j.val
  | Sum.inr (Sum.inl ℓ) => B₁ ^ r * B₂ ^ ℓ.val
  | Sum.inr (Sum.inr ℓ) => B₁ ^ r * B₂ ^ r * B₃ ^ ℓ.val

/-- The block radix function on `Fin (r + r + r)` corresponding to `(B₁, B₂, B₃)`. -/
private def threeBlockRadix (B₁ B₂ B₃ r : ℕ) (i : Fin (r + r + r)) : ℕ :=
  if i.val < r then B₁ else if i.val < r + r then B₂ else B₃

private theorem threeBlockEquiv_inl_val (r : ℕ) (j : Fin r) :
    (threeBlockEquiv r (Sum.inl j)).val = j.val := by
  simp [threeBlockEquiv, finSumFinEquiv_apply_left]

private theorem threeBlockEquiv_inr_inl_val (r : ℕ) (ℓ : Fin r) :
    (threeBlockEquiv r (Sum.inr (Sum.inl ℓ))).val = r + ℓ.val := by
  simp [threeBlockEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Nat.add_comm]

private theorem threeBlockEquiv_inr_inr_val (r : ℕ) (ℓ : Fin r) :
    (threeBlockEquiv r (Sum.inr (Sum.inr ℓ))).val = r + r + ℓ.val := by
  simp [threeBlockEquiv, finSumFinEquiv_apply_right]

/-- Helper: product of `threeBlockRadix` over `{j : Fin (r + r + r) | j.1 < m}`. -/
private theorem prod_threeBlockRadix_prefix (B₁ B₂ B₃ r : ℕ) :
    ∀ m : ℕ, m ≤ r + r + r →
      ∏ j ∈ Finset.univ.filter (fun j : Fin (r + r + r) => j.val < m),
        threeBlockRadix B₁ B₂ B₃ r j =
      if m ≤ r then B₁ ^ m
      else if m ≤ r + r then B₁ ^ r * B₂ ^ (m - r)
      else B₁ ^ r * B₂ ^ r * B₃ ^ (m - (r + r)) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    let i₀ : Fin (r + r + r) := ⟨m, hm⟩
    have hfilt : Finset.univ.filter (fun j : Fin (r + r + r) => j.val < m + 1) =
        insert i₀ (Finset.univ.filter (fun j : Fin (r + r + r) => j.val < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]
      omega
    have hi₀_not : i₀ ∉ Finset.univ.filter (fun j : Fin (r + r + r) => j.val < m) := by
      simp [i₀]
    rw [hfilt, Finset.prod_insert hi₀_not, ih (Nat.le_of_succ_le hm)]
    unfold threeBlockRadix
    dsimp only [i₀]
    by_cases h1 : m < r
    · have h1a : m ≤ r := le_of_lt h1
      have h1b : m + 1 ≤ r := h1
      simp only [h1, h1a, h1b, ↓reduceIte, pow_succ']
    · by_cases h2 : m < r + r
      · have h2a : ¬ m + 1 ≤ r := by omega
        have h2b : m + 1 ≤ r + r := h2
        by_cases hmr : m = r
        · subst hmr
          simp only [lt_irrefl, ↓reduceIte, h2, le_refl, h2a, h2b, Nat.add_sub_cancel_left,
            pow_one]
          ring
        · have hmr' : ¬ m ≤ r := by omega
          have h2c : m ≤ r + r := le_of_lt h2
          have hsub : m + 1 - r = (m - r) + 1 := by omega
          simp only [h1, h2, hmr', h2c, h2a, h2b, ↓reduceIte, hsub, pow_succ]
          ring
      · have h3a : ¬ m ≤ r := by omega
        have h3b : ¬ m + 1 ≤ r := by omega
        have h3c : ¬ m + 1 ≤ r + r := by omega
        by_cases hm2 : m = r + r
        · subst hm2
          simp only [h1, lt_irrefl, ↓reduceIte, h3a, le_refl, h3b, h3c,
            Nat.add_sub_cancel_left, pow_one]
          ring
        · have h3d : ¬ m ≤ r + r := by omega
          have hsub : m + 1 - (r + r) = (m - (r + r)) + 1 := by omega
          simp only [h1, h2, h3a, h3d, h3b, h3c, ↓reduceIte, hsub, pow_succ]
          ring

private theorem mixedRadixWeight_threeBlockEquiv (B₁ B₂ B₃ r : ℕ)
    (x : Fin r ⊕ Fin r ⊕ Fin r) :
    mixedRadixWeight (threeBlockRadix B₁ B₂ B₃ r) (threeBlockEquiv r x) =
      threeBlockWeight B₁ B₂ B₃ r x := by
  have hprod : mixedRadixWeight (threeBlockRadix B₁ B₂ B₃ r) (threeBlockEquiv r x) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (r + r + r) => j.val < (threeBlockEquiv r x).val),
        threeBlockRadix B₁ B₂ B₃ r j := rfl
  rw [hprod, prod_threeBlockRadix_prefix B₁ B₂ B₃ r _ (le_of_lt (threeBlockEquiv r x).isLt)]
  rcases x with j | (ℓ | ℓ)
  · rw [threeBlockEquiv_inl_val]
    have hle : j.val ≤ r := le_of_lt j.isLt
    simp [threeBlockWeight, hle]
  · rw [threeBlockEquiv_inr_inl_val]
    by_cases h0 : ℓ.val = 0
    · simp [threeBlockWeight, h0]
    · have h1 : ¬ r + ℓ.val ≤ r := by omega
      have h2 : r + ℓ.val ≤ r + r := by omega
      simp [threeBlockWeight, h1, h2]
  · rw [threeBlockEquiv_inr_inr_val]
    by_cases h0 : ℓ.val = 0
    · by_cases hr0 : r = 0
      · exact absurd ℓ.isLt (by omega)
      · have h1 : ¬ r + r ≤ r := by omega
        simp [threeBlockWeight, h0, h1]
    · have h1 : ¬ r + r + ℓ.val ≤ r := by omega
      have h2 : ¬ r + r + ℓ.val ≤ r + r := by omega
      simp [threeBlockWeight, h1, h2]

private theorem prod_threeBlockRadix (B₁ B₂ B₃ r : ℕ) :
    ∏ i : Fin (r + r + r), threeBlockRadix B₁ B₂ B₃ r i = (B₁ * B₂ * B₃) ^ r := by
  have hall : (Finset.univ : Finset (Fin (r + r + r))) =
      Finset.univ.filter (fun j : Fin (r + r + r) => j.val < r + r + r) := by
    ext j; simp
  rw [hall, prod_threeBlockRadix_prefix B₁ B₂ B₃ r (r + r + r) (le_refl _)]
  by_cases hr : r = 0
  · subst hr; simp
  · have h1 : ¬ r + r + r ≤ r := by omega
    have h2 : ¬ r + r + r ≤ r + r := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    ring

/-- Transport per-block degree bounds (`< B₁, B₂, B₃`) along `threeBlockEquiv r` into
`threeBlockRadix B₁ B₂ B₃ r`. -/
private theorem degreeOf_rename_threeBlockEquiv_lt {R : Type*} [CommSemiring R] {B₁ B₂ B₃ r : ℕ}
    {f : MvPolynomial (Fin r ⊕ Fin r ⊕ Fin r) R}
    (hB₁ : ∀ j : Fin r, f.degreeOf (Sum.inl j) < B₁)
    (hB₂ : ∀ ℓ : Fin r, f.degreeOf (Sum.inr (Sum.inl ℓ)) < B₂)
    (hB₃ : ∀ ℓ : Fin r, f.degreeOf (Sum.inr (Sum.inr ℓ)) < B₃)
    (i : Fin (r + r + r)) :
    (rename (threeBlockEquiv r) f).degreeOf i < threeBlockRadix B₁ B₂ B₃ r i := by
  let e := threeBlockEquiv r
  have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
  have hdeg_eq : (rename e f).degreeOf i = f.degreeOf (e.symm i) := by
    conv_lhs => rw [hi]
    exact degreeOf_rename_of_injective (p := f) e.injective (e.symm i)
  rw [hdeg_eq, hi]
  rcases h : e.symm i with j | (ℓ | ℓ)
  · have hval : (e (Sum.inl j)).val = j.val := threeBlockEquiv_inl_val r j
    have hlt : (e (Sum.inl j)).val < r := hval ▸ j.isLt
    simp only [threeBlockRadix, hlt, ↓reduceIte, e.symm_apply_apply]
    exact hB₁ j
  · have hval : (e (Sum.inr (Sum.inl ℓ))).val = r + ℓ.val := threeBlockEquiv_inr_inl_val r ℓ
    have h1 : ¬ (e (Sum.inr (Sum.inl ℓ))).val < r := by omega
    have h2 : (e (Sum.inr (Sum.inl ℓ))).val < r + r := by omega
    simp only [threeBlockRadix, h1, h2, ↓reduceIte, e.symm_apply_apply]
    exact hB₂ ℓ
  · have hval : (e (Sum.inr (Sum.inr ℓ))).val = r + r + ℓ.val := threeBlockEquiv_inr_inr_val r ℓ
    have h1 : ¬ (e (Sum.inr (Sum.inr ℓ))).val < r := by omega
    have h2 : ¬ (e (Sum.inr (Sum.inr ℓ))).val < r + r := by omega
    simp only [threeBlockRadix, h1, h2, ↓reduceIte, e.symm_apply_apply]
    exact hB₃ ℓ

/-- Evaluating `rename (threeBlockEquiv r) f` at `X ^ mixedRadixWeight (threeBlockRadix ...)` agrees
with evaluating `f` at `X ^ threeBlockWeight`. -/
private theorem aeval_mixedRadixWeight_rename_threeBlockEquiv {R : Type*} [CommSemiring R]
    (B₁ B₂ B₃ r : ℕ) (f : MvPolynomial (Fin r ⊕ Fin r ⊕ Fin r) R) :
    aeval (fun i => (Polynomial.X : Polynomial R) ^
        mixedRadixWeight (threeBlockRadix B₁ B₂ B₃ r) i) (rename (threeBlockEquiv r) f) =
      aeval (fun x => (Polynomial.X : Polynomial R) ^ threeBlockWeight B₁ B₂ B₃ r x) f := by
  simp only [aeval_rename]
  congr 2
  funext x
  rw [Function.comp_apply, mixedRadixWeight_threeBlockEquiv]

/-- **Three-block mixed-radix Kronecker nonvanishing:** over any commutative semiring, if
`f : MvPolynomial (Fin r ⊕ Fin r ⊕ Fin r) R` is nonzero with individual degrees strictly below
`B₁`, `B₂`, `B₃` in the three blocks respectively, then substituting
`X ^ threeBlockWeight B₁ B₂ B₃ r` produces a nonzero univariate polynomial. -/
theorem aeval_threeBlockWeight_ne_zero {R : Type*} [CommSemiring R] {B₁ B₂ B₃ r : ℕ}
    {f : MvPolynomial (Fin r ⊕ Fin r ⊕ Fin r) R} (hf0 : f ≠ 0)
    (hB₁ : ∀ j : Fin r, f.degreeOf (Sum.inl j) < B₁)
    (hB₂ : ∀ ℓ : Fin r, f.degreeOf (Sum.inr (Sum.inl ℓ)) < B₂)
    (hB₃ : ∀ ℓ : Fin r, f.degreeOf (Sum.inr (Sum.inr ℓ)) < B₃) :
    aeval (fun x => (Polynomial.X : Polynomial R) ^ threeBlockWeight B₁ B₂ B₃ r x) f ≠ 0 := by
  have hf'0 : rename (threeBlockEquiv r) f ≠ 0 := fun h0 =>
    hf0 (rename_injective _ (threeBlockEquiv r).injective (h0.trans (map_zero _).symm))
  rw [← aeval_mixedRadixWeight_rename_threeBlockEquiv B₁ B₂ B₃ r f]
  exact aeval_mixedRadixWeight_ne_zero (threeBlockRadix B₁ B₂ B₃ r) hf'0
    (degreeOf_rename_threeBlockEquiv_lt hB₁ hB₂ hB₃)

/-- **Three-block mixed-radix Kronecker degree bound:** under the block degree bounds
`degreeOf < B₁, B₂, B₃`, the univariate specialization has `natDegree ≤ (B₁ * B₂ * B₃) ^ r - 1`. -/
theorem natDegree_aeval_threeBlockWeight_le {R : Type*} [CommSemiring R] {B₁ B₂ B₃ r : ℕ}
    {f : MvPolynomial (Fin r ⊕ Fin r ⊕ Fin r) R}
    (hB₁ : ∀ j : Fin r, f.degreeOf (Sum.inl j) < B₁)
    (hB₂ : ∀ ℓ : Fin r, f.degreeOf (Sum.inr (Sum.inl ℓ)) < B₂)
    (hB₃ : ∀ ℓ : Fin r, f.degreeOf (Sum.inr (Sum.inr ℓ)) < B₃) :
    (aeval (fun x => (Polynomial.X : Polynomial R) ^ threeBlockWeight B₁ B₂ B₃ r x) f).natDegree ≤
      (B₁ * B₂ * B₃) ^ r - 1 := by
  rw [← aeval_mixedRadixWeight_rename_threeBlockEquiv B₁ B₂ B₃ r f,
    ← prod_threeBlockRadix B₁ B₂ B₃ r]
  exact natDegree_aeval_mixedRadixWeight_le (threeBlockRadix B₁ B₂ B₃ r)
    (degreeOf_rename_threeBlockEquiv_lt hB₁ hB₂ hB₃)

end MixedRadixKronecker

end MvPolynomial
