/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageProjection
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageParameters
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHypersurface
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHeight
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Bounded-degree separation of a polynomial image

Over an infinite field, a point outside the affine closure of a polynomial
image in finitely many coordinates is separated by an equation of degree at most
`d ^ h`, where the map has `h` parameters and coordinate degrees at most
`d ≥ 1`. Independent parameter coordinates complete the image to full
dimension. Successive projections
preserve the exterior point and the algebraic dimension, giving a hypersurface
whose equation is bounded by filtered dimension comparison.

This gives the bounded-relation criterion used at the start of the proof
of prime descent in [OpenAI2026HamiltonianPermanent, Section 17]. Here the
maps are polynomial and the field need not be algebraically closed.

## Main results

* `MvPolynomial.exists_bounded_image_separator` replaces any separating relation
  by one of bounded degree.
* `MvPolynomial.mem_imageClosure_iff_bounded_relations` characterizes membership
  in the affine closure using only those bounded relations.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace MvPolynomial

open Algebra Set

variable {K : Type*} [Field K] [Infinite K]

private theorem exists_separator_of_spanning {m h d : ℕ} (Y : Fin m → MvPolynomial (Fin h) K)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    [Algebra.IsAlgebraic (adjoin K (range Y)) (MvPolynomial (Fin h) K)]
    (F : MvPolynomial (Fin m) K) (hF : aeval Y F = 0) (hc : eval 0 F ≠ 0) :
    ∃ Q : MvPolynomial (Fin m) K, Q.totalDegree ≤ d ^ h ∧ aeval Y Q = 0 ∧ eval 0 Q ≠ 0 := by
  have hm : h + 1 ≤ m := by
    by_contra! hh
    have hcard : m ≤ h := by omega
    have hi := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K Y
      (by simpa only [Cardinal.mk_fin, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_natCast,
        Nat.cast_le] using hcard)
    exact hc (hi.1.eq_zero_of_aeval_eq_zero F hF ▸ map_zero _)
  obtain ⟨L, P, hL, hL0, -, hP, hP0, hs⟩ :=
    exists_projection_to_succ_of_separator_preserving_span hm Y F hF hc
  have := hs inferInstance
  refine exists_separator_of_hypersurface_projection Y hY L hL 0
    (height_ker_aeval_eq_one_of_spanning _) ?_
  rw [_root_.funext hL0]
  intro hmem
  have hvan := hmem P (by
    rw [← ker_aeval_eq_vanishingIdeal_range]
    exact hP)
  exact hP0 hvan

private theorem exists_separator_of_finite_spanning {ι : Type*} [Finite ι] {h d : ℕ}
    (Y : ι → MvPolynomial (Fin h) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    [Algebra.IsAlgebraic (adjoin K (range Y)) (MvPolynomial (Fin h) K)]
    (F : MvPolynomial ι K) (hF : aeval Y F = 0) (hc : eval 0 F ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ d ^ h ∧ aeval Y Q = 0 ∧ eval 0 Q ≠ 0 := by
  classical
  let e := Finite.equivFin ι
  let Z := Y ∘ e.symm
  have : Algebra.IsAlgebraic (adjoin K (range Z)) (MvPolynomial (Fin h) K) := by
    rw [show range Z = range Y from e.symm.surjective.range_comp Y]
    infer_instance
  have hz : aeval Z (rename e F) = 0 := by
    rw [aeval_rename, show Z ∘ e = Y by funext j; simp [Z]]
    exact hF
  have h0 : eval 0 (rename e F) ≠ 0 := by simpa [eval_rename] using hc
  obtain ⟨Q, hQ, hr, hQ0⟩ := exists_separator_of_spanning Z (fun i => hY (e.symm i)) _ hz h0
  refine ⟨rename e.symm Q, (totalDegree_rename_le _ _).trans hQ, ?_, ?_⟩
  · rwa [aeval_rename]
  · simpa [eval_rename] using hQ0

/-- Any equation separating the origin from a finite polynomial image can be
replaced by one of degree at most `d ^ h`, independent of the output dimension. -/
private theorem exists_bounded_separator_at_zero {ι : Type*} [Finite ι] {h d : ℕ} (hd : 1 ≤ d)
    (Y : ι → MvPolynomial (Fin h) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (F : MvPolynomial ι K) (hF : aeval Y F = 0) (hc : eval 0 F ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ d ^ h ∧ aeval Y Q = 0 ∧ eval 0 Q ≠ 0 := by
  classical
  obtain ⟨s, hs, hi, hspan⟩ := exists_independent_image_parameters Y
  have := ((finite_range (X : Fin h → MvPolynomial (Fin h) K)).subset hs).to_subtype
  let Z := Sum.elim ((↑) : s → MvPolynomial (Fin h) K) Y
  have hZ (i) : (Z i).totalDegree ≤ d := by
    cases i with
    | inl z =>
      obtain ⟨j, hj⟩ := hs z.property
      change z.val.totalDegree ≤ d
      rw [← hj, totalDegree_X]
      exact hd
    | inr j => exact hY j
  have hz : aeval Z (rename Sum.inr F) = 0 := by rwa [aeval_rename]
  have h0 : eval 0 (rename (Sum.inr (α := s)) F) ≠ 0 := by simpa [eval_rename] using hc
  obtain ⟨P, hP, hp, hp0⟩ := exists_separator_of_finite_spanning Z hZ _ hz h0
  obtain ⟨Q, hQ, hr, hQ0⟩ := exists_separator_of_independent_parameters Y _ hi 0 0 P hp
    (by simpa [show Sum.elim (fun _ : s => (0 : K)) (0 : ι → K) = 0 by
          funext i; cases i <;> rfl] using hp0)
  exact ⟨Q, hQ.trans hP, hr, hQ0⟩

/-- A polynomial equation separating a point from a parametric image may be
replaced by one of degree at most `d ^ (Nat.card σ)`. -/
theorem exists_bounded_image_separator {σ ι : Type*} [Finite σ] [Finite ι] {d : ℕ} (hd : 1 ≤ d)
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K)
    (F : MvPolynomial ι K) (hF : aeval Y F = 0) (hc : eval c F ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ d ^ Nat.card σ ∧ aeval Y Q = 0 ∧ eval c Q ≠ 0 := by
  classical
  let e := Finite.equivFin σ
  let Z (i : ι) := rename e (Y i) - C (c i)
  let L (i : ι) : MvPolynomial ι K := X i + C (c i)
  let M (i : ι) : MvPolynomial ι K := X i - C (c i)
  have hZ i : (Z i).totalDegree ≤ d :=
    (totalDegree_sub_C_le ..).trans ((totalDegree_rename_le _ _).trans (hY i))
  have hz : aeval Z (aeval L F) = 0 := by
    rw [comp_aeval_apply, show (fun i => aeval Z (L i)) = (fun i => rename e (Y i)) by
      funext i; simp [Z, L], ← rename_aeval, hF, map_zero]
  have h0 : eval 0 (aeval L F) ≠ 0 := by
    change aeval (0 : ι → K) (aeval L F) ≠ 0
    rw [comp_aeval_apply, show (fun i => aeval (0 : ι → K) (L i)) = c by funext i; simp [L]]
    exact hc
  obtain ⟨Q, hQ, hr, hQ0⟩ := exists_bounded_separator_at_zero hd Z hZ _ hz h0
  refine ⟨aeval M Q, (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun i =>
    (totalDegree_sub_C_le ..).trans (by simp)) Q).trans hQ, ?_, ?_⟩
  · apply (rename_injective (R := K) e e.injective)
    rw [map_zero, rename_aeval, comp_aeval_apply,
      show (fun i => aeval (fun j => rename e (Y j)) (M i)) = Z by funext i; simp [M, Z]]
    exact hr
  · change aeval c (aeval M Q) ≠ 0
    rw [comp_aeval_apply, show (fun i => aeval c (M i)) = 0 by funext i; simp [M]]
    exact hQ0

/-- Membership in the affine closure of a polynomial image over an infinite field
is detected by its equations of degree at most `d ^ (Nat.card σ)`. -/
theorem mem_imageClosure_iff_bounded_relations {σ ι : Type*} [Finite σ] [Finite ι] {d : ℕ}
    (hd : 1 ≤ d) (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K) :
    c ∈ zeroLocus K (vanishingIdeal K (range fun x : σ → K => fun i => eval x (Y i))) ↔
      ∀ F : MvPolynomial ι K, F.totalDegree ≤ d ^ Nat.card σ →
        F ∈ vanishingIdeal K (range fun x : σ → K => fun i => eval x (Y i)) → eval c F = 0 := by
  rw [← ker_aeval_eq_vanishingIdeal_range]
  constructor
  · exact fun hc F _ hF => hc F hF
  · intro hb F hF
    by_contra hn
    obtain ⟨Q, hQ, hr, hc⟩ := exists_bounded_image_separator hd Y hY c F hF hn
    exact hc (hb Q hQ hr)

end MvPolynomial
