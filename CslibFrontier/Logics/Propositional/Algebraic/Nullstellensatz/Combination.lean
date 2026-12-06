/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
import CslibFrontier.Foundations.Data.MvPolynomial.Support

/-!
# Nullstellensatz certificates from finite combinations

A Nullstellensatz proof (`Cslib.Logic.PL.NS.IsProof`) assigns one multiplier to each position of
the input list. Certificates are often easier to write as a finite sum `∑ t ∈ s, f t * g t` with
every `f t` an input, where the same input may occur for several `t`.
`Cslib.Logic.PL.NS.exists_isProof_of_sum` turns such a sum into a certificate. If every term with
a nonzero multiplier has `deg (f t) + deg (g t) ≤ d`, the certificate has degree at most `d`
(`Cslib.Logic.PL.NS.degree`). Each multiplier `g t` is added at one position holding `f t`.
When every multiplier is `1`, `Cslib.Logic.PL.NS.exists_isProof_of_unit_sum` additionally bounds
`Cslib.Logic.PL.NS.size` by `∑ i, (F.get i).support.card`.
In particular, refutability in degree `d` is monotone in the input list
(`Cslib.Logic.PL.NS.RefutableInDegree.mono`).

## Main results

* `Cslib.Logic.PL.NS.exists_isProof_of_sum`: a certificate from a finite combination of inputs.
* `Cslib.Logic.PL.NS.exists_isProof_of_unit_sum`: a size- and degree-bounded certificate from a
  unit-multiplier sum of inputs.
* `Cslib.Logic.PL.NS.RefutableInDegree.mono`: monotonicity in the inputs and the degree.
-/

public section

namespace Cslib.Logic.PL.NS

open MvPolynomial

variable {V R : Type*} [CommSemiring R]

private theorem sum_fiber_mul {κ : Type*} {F : List (MvPolynomial V R)} {s : Finset κ}
    (u : Finset s) (f g : κ → MvPolynomial V R) (index : s → Fin F.length)
    (hindex : ∀ t : s, F.get (index t) = f t.val) :
    ∑ i : Fin F.length, F.get i * (∑ t ∈ u.filter fun t => index t = i, g t.val) =
      ∑ t ∈ u, f t.val * g t.val := by
  calc
    _ = ∑ i, ∑ t ∈ u.filter fun t => index t = i, f t.val * g t.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by
        rw [← (Finset.mem_filter.mp ht).2, hindex t]
    _ = ∑ t ∈ u, f t.val * g t.val := Finset.sum_fiberwise _ _ _

/-- **A certificate from a finite combination.** If `q = ∑ t ∈ s, f t * g t` with every `f t` in
`F`, and every term with `g t ≠ 0` has `deg (f t) + deg (g t) ≤ d`, then `q` has a
Nullstellensatz proof from `F` of degree at most `d`. -/
theorem exists_isProof_of_sum {κ : Type*} {F : List (MvPolynomial V R)} (s : Finset κ)
    (f g : κ → MvPolynomial V R) (hf : ∀ t ∈ s, f t ∈ F) {d : ℕ}
    (hd : ∀ t ∈ s, g t ≠ 0 → (f t).totalDegree + (g t).totalDegree ≤ d) :
    ∃ P, IsProof F P (∑ t ∈ s, f t * g t) ∧ degree F P ≤ d := by
  classical
  choose index hindex using fun t : s => List.get_of_mem (hf t.val t.property)
  let supported := s.attach.filter fun t => g t.val ≠ 0
  let fiber (i : Fin F.length) := supported.filter fun t => index t = i
  let P (i : Fin F.length) := ∑ t ∈ fiber i, g t.val
  refine ⟨P, ?_, degree_le_iff.2 ?_⟩
  · change ∑ i, F.get i * P i = _
    calc
      _ = ∑ t ∈ supported, f t.val * g t.val := sum_fiber_mul supported f g index hindex
      _ = ∑ t ∈ s.attach, f t.val * g t.val := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
        have hz : g t.val = 0 := Classical.not_not.mp fun h => hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
        rw [hz, mul_zero]
      _ = _ := Finset.sum_attach s (fun t => f t * g t)
  · intro i hi
    have hb (t) (ht : t ∈ fiber i) : (F.get i).totalDegree + (g t.val).totalDegree ≤ d := by
      obtain ⟨ht', rfl⟩ := Finset.mem_filter.mp ht
      rw [hindex t]
      exact hd t.val t.property (Finset.mem_filter.mp ht').2
    have hn : (fiber i).Nonempty := Finset.nonempty_of_ne_empty fun h => hi (by simp [P, h])
    obtain ⟨t, ht, hmax⟩ := (fiber i).exists_mem_eq_sup hn (fun u => (g u.val).totalDegree)
    have hP := (totalDegree_finsetSum (fiber i) (fun u => g u.val)).trans_eq hmax
    exact (Nat.add_le_add_left hP _).trans (hb t ht)

/-- **A unit-multiplier certificate.** A finite sum `∑ t ∈ s, f t` of inputs in `F` of degree at
most `d` admits a Nullstellensatz certificate whose multipliers are scalar multiples of `1`,
bounding both `NS.size` and `NS.degree`. -/
theorem exists_isProof_of_unit_sum {κ : Type*} {F : List (MvPolynomial V R)} (s : Finset κ)
    (f : κ → MvPolynomial V R) (hf : ∀ t ∈ s, f t ∈ F) {d : ℕ}
    (hd : ∀ t ∈ s, (f t).totalDegree ≤ d) :
    ∃ P, IsProof F P (∑ t ∈ s, f t) ∧
      size F P ≤ ∑ i : Fin F.length, (F.get i).support.card ∧ degree F P ≤ d := by
  classical
  choose index hindex using fun t : s => List.get_of_mem (hf t.val t.property)
  let fiber (i : Fin F.length) := s.attach.filter fun t => index t = i
  let P (i : Fin F.length) : MvPolynomial V R := ∑ _ ∈ fiber i, 1
  have hP_eq (i : Fin F.length) : P i = C ((fiber i).card : R) := by
    simp only [P, Finset.sum_const, nsmul_eq_mul, mul_one, map_natCast]
  refine ⟨P, ?_, ?_, degree_le_iff.2 ?_⟩
  · change ∑ i, F.get i * P i = _
    simpa only [mul_one, Finset.sum_attach s f] using
      sum_fiber_mul s.attach f (fun _ => 1) index hindex
  · refine Finset.sum_le_sum fun i _ => ?_
    have hcard : (P i).support.card ≤ 1 := by
      rw [hP_eq, C_apply]
      exact (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)
    simpa only [mul_one] using Nat.mul_le_mul_left (F.get i).support.card hcard
  · intro i hi
    have hne : (fiber i).Nonempty := Finset.nonempty_of_ne_empty fun h =>
      hi (by simp only [P, h, Finset.sum_empty])
    obtain ⟨t, ht⟩ := hne
    rw [hP_eq, totalDegree_C, add_zero, ← (Finset.mem_filter.mp ht).2, hindex t]
    exact hd t.val t.property

/-- Nullstellensatz refutability in degree `d` is monotone in the input list and in `d`. -/
theorem RefutableInDegree.mono {F G : List (MvPolynomial V R)} {d e : ℕ}
    (h : RefutableInDegree F d) (hFG : F ⊆ G) (hde : d ≤ e) : RefutableInDegree G e := by
  obtain ⟨P, hP, hd⟩ := h
  rw [degree_le_iff] at hd
  obtain ⟨Q, hQ, hQd⟩ := exists_isProof_of_sum (F := G) Finset.univ (fun i => F.get i) P
    (fun i _ => hFG (List.get_mem F i)) (fun i _ hi => (hd i hi).trans hde)
  exact ⟨Q, hQ.trans hP, hQd⟩

end Cslib.Logic.PL.NS
