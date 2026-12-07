/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Faithfulness of Algebra Homomorphisms

This module formalizes Beecken–Mittmann–Saxena (BMS) faithfulness for black-box polynomial identity
testing: over any field `F`, an `F`-algebra homomorphism `Φ : R →ₐ[F] A` from an integral domain
`R` preserves nonvanishing of every polynomial expression `MvPolynomial.aeval g P` in a family
`g : ι → R` whenever `Φ` preserves the algebraic independence of a maximum-cardinality
algebraically independent subfamily `g|_B`
(`MvPolynomial.aeval_map_eq_zero_iff_of_max_algebraicIndependent`). Combining this with an
*a-posteriori* rank bound on the image gives `(R_max + 1)`-bounded transfer for arbitrary index
types `ι` (`MvPolynomial.aeval_map_ne_zero_of_bounded_algebraicIndependent`): preserving
independence of all finite subsets of size at most `R_max + 1` suffices when every independent
subset of `Φ ∘ g` has size at most `R_max`.

## Main results

* `MvPolynomial.aeval_map_eq_zero_iff_of_max_algebraicIndependent`: exact BMS faithfulness over
  any field `F`.
* `MvPolynomial.aeval_map_ne_zero_of_bounded_algebraicIndependent`: `(R_max + 1)`-bounded
  faithfulness transfer from an image-side algebraic-independence bound.

## References

* **Faithfulness of algebra homomorphisms:** [M. Beecken, J. Mittmann, and N. Saxena,
  *Algebraic independence and blackbox identity testing*][BeeckenMittmannSaxena2013],
  Theorem 11 ("Faithful is useful", *Inf. Comput.* 222, 2013; generalized from polynomial rings to
  arbitrary integral-domain `F`-algebras `R` and arbitrary commutative `F`-algebras `A`).
-/

public section

namespace MvPolynomial

open Finset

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

/-- **Faithfulness of algebra homomorphisms (exact form, Theorem 11 "Faithful is useful" in
[BeeckenMittmannSaxena2013]):** Let `F` be any field, `R` a commutative `F`-algebra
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
independence of every finite subset of `g` of cardinality at most `R_max + 1`, and every
algebraically independent finite subset of `Φ ∘ g` has cardinality at most `R_max`, then `Φ`
preserves nonvanishing of every polynomial expression `aeval g P`. -/
theorem aeval_map_ne_zero_of_bounded_algebraicIndependent
    (g : ι → R) (Φ : R →ₐ[F] A) (R_max : ℕ)
    (hPres : ∀ S : Finset ι, S.card ≤ R_max + 1 →
      AlgebraicIndependent F (fun b : S => g b.val) →
      AlgebraicIndependent F (fun b : S => Φ (g b.val)))
    (hBound : ∀ S : Finset ι,
      AlgebraicIndependent F (fun b : S => Φ (g b.val)) → S.card ≤ R_max)
    {P : MvPolynomial ι F} (hNe : aeval g P ≠ 0) :
    Φ (aeval g P) ≠ 0 := by
  classical
  have hCardLe : ∀ S : Finset ι,
      AlgebraicIndependent F (fun b : S => g b.val) → S.card ≤ R_max := by
    intro S hS
    by_contra hgt
    have hge : R_max + 1 ≤ S.card := by omega
    obtain ⟨T, hTS, hTCard⟩ := Finset.exists_subset_card_eq hge
    let incl : T → S := fun t => ⟨t.val, hTS t.property⟩
    have hincl_inj : Function.Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val : S → ι) h)
    have hTInd : AlgebraicIndependent F (fun t : T => g t.val) := hS.comp incl hincl_inj
    have hTLe := hBound T (hPres T (le_of_eq hTCard) hTInd)
    omega
  let hasInd (k : ℕ) : Prop :=
    ∃ S : Finset ι, S.card = k ∧ AlgebraicIndependent F (fun b : S => g b.val)
  have hZero : hasInd 0 := by
    refine ⟨∅, Finset.card_empty, ?_⟩
    have hInj : Function.Injective (algebraMap F R) := FaithfulSMul.algebraMap_injective F R
    let fEmpty : (∅ : Finset ι) → (∅ : Set R) := fun b =>
      False.elim (Finset.notMem_empty b.val b.property)
    have hEq : (fun b : (∅ : Finset ι) => g b.val) = Subtype.val ∘ fEmpty :=
      funext fun b => False.elim (Finset.notMem_empty b.val b.property)
    rw [hEq]
    exact ((algebraicIndependent_empty_iff F R).mpr hInj).comp fEmpty
      (fun b => False.elim (Finset.notMem_empty b.val b.property))
  let kMax := Nat.findGreatest hasInd R_max
  obtain ⟨B, hBCard, hBInd⟩ := Nat.findGreatest_spec (Nat.zero_le R_max) hZero
  have hBCardLe : B.card ≤ R_max := hBCard.trans_le (Nat.findGreatest_le R_max)
  have hΦBInd : AlgebraicIndependent F (fun b : B => Φ (g b.val)) :=
    hPres B (Nat.le_succ_of_le hBCardLe) hBInd
  have hBMaxAll : ∀ S : Finset ι,
      AlgebraicIndependent F (fun b : S => g b.val) → S.card ≤ B.card := fun S hS => by
    rw [hBCard]
    exact Nat.le_findGreatest (hCardLe S hS) ⟨S, rfl, hS⟩
  intro h0
  exact hNe ((aeval_map_eq_zero_iff_of_max_algebraicIndependent g Φ B hBMaxAll hΦBInd P).mp h0)

end BMSFaithfulness

end MvPolynomial
