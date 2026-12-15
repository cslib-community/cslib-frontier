/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedVandermonde
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Compress
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact

/-!
# Compressing the packed tensor to the retained alphabet

The first excluded row loses the tail mass at the unit radius. This yields upper and lower
weighted price bounds on the small alphabet [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main results

* `weightedPrice_restrictLetters_eq` identifies zero padding with alphabet restriction.
* `weightedPrice_retained_le` and `le_weightedPrice_retained` bound the retained price.
* `packedVandermonde_witness_at_scales` combines these bounds for the packed witness.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.PartyTensor.PricedSpace

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : Type*} [PseudoMetricSpace X]
    (P : PricedSpace K X)

/-- Passing from a zero-padded restriction to the smaller alphabets preserves weighted price. -/
theorem weightedPrice_restrictLetters_eq (x : I → X) (t : PartyTensor K I)
    (wt : ∀ i, t.Index i → ℝ) (V : ∀ i, Finset (t.Index i)) (hV : ∀ i, (V i).Nonempty) :
    P.weightedPrice x (t.restrictLetters V) wt =
      P.weightedPrice x (t.restrictIndex V) (fun i v => wt i v.val) := by
  classical
  let g (i : I) (v : t.Index i) : V i :=
    if h : v ∈ V i then ⟨v, h⟩ else ⟨(hV i).choose, (hV i).choose_spec⟩
  let w (i : I) (v : t.Index i) : K := if v ∈ V i then 1 else 0
  apply le_antisymm
  · apply P.weightedPrice_mono (s := t.restrictLetters V) (t := t.restrictIndex V) _ _ _
      (.select w g)
    · funext y
      change (∀ i, t.Index i) at y
      erw [LocalMap.eval_select]
      by_cases h : ∀ i, y i ∈ V i
      · simp [restrictLetters, restrictIndex, h, w, g]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [prod_eq_zero (mem_univ i) (show w i (y i) = 0 by simp [w, hi]), zero_mul]
        simp [restrictLetters, h]
    · intro i a v hv
      simp only [LocalMap.select, Matrix.of_apply] at hv
      by_cases ha : a ∈ V i
      · have he : v = g i a := by_contra fun hn => hv (by simp [hn])
        rw [he, show g i a = ⟨a, ha⟩ from dite_eq_left ha]
      · exact False.elim (hv (by rw [show w i a = 0 from ite_eq_right ha]; simp))
  · apply P.weightedPrice_mono (s := t.restrictIndex V) (t := t.restrictLetters V) _ _ _
      (.select (fun _ _ => 1) (fun _ v => v.val))
    · funext y
      erw [LocalMap.eval_select]
      have h : ∀ i, (y i).val ∈ V i := fun i => (y i).property
      simp [restrictLetters, restrictIndex, h]
    · intro i v a hv
      simp only [LocalMap.select, Matrix.of_apply] at hv
      have he : a = v.val := by_contra fun hn => hv (by simp [hn])
      rw [he]

end Cslib.PartyTensor.PricedSpace

namespace Cslib.Circuits

open Matrix Cslib.PartyTensor RowLetters

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] {d q b k : ℕ}

private theorem legBound_one_le (θ : Fin q → ℝ) (V : Finset (Fin q → Fin b → Bool))
    (hV : V.Nonempty) : PricedSpace.legBound 1 V hV (weight θ) ≤ budget θ b 1 := by
  rw [PricedSpace.legBound, ite_eq_left zero_lt_one, one_mul, ← mul_log_sum_exp_weight θ b 1]
  simp only [one_mul, div_one]
  exact Real.log_le_log (sum_pos (fun _ _ => Real.exp_pos _) hV)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le)

private theorem legBound_one_excluded (θ : Fin q → ℝ) (a : ℝ)
    (hV : (retained θ b a)ᶜ.Nonempty) :
    PricedSpace.legBound 1 _ hV (weight θ) ≤ -a / 2 + budget θ b 2 / 2 := by
  rw [PricedSpace.legBound, ite_eq_left zero_lt_one, one_mul]
  simp only [div_one]
  apply Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) hV) |>.2
  simpa only [compl_eq_univ_sdiff] using sum_exp_excluded_le (b := b) θ a

private theorem sum_legBound_excluded (θ : Fin q → ℝ) (a : ℝ)
    (i : Fin d) (hi : (retained θ b a)ᶜ.Nonempty) :
    let V := retained θ b a
    let A := fun p : Fin d => if p < i then V else if p = i then Vᶜ else univ
    ∀ hA : ∀ p, (A p).Nonempty,
      ∑ p, PricedSpace.legBound 1 (A p) (hA p) (weight θ) ≤
        d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2)) := by
  intro V A hA
  calc _ ≤ ∑ p : Fin d, (if p = i then -a / 2 + budget θ b 2 / 2 else budget θ b 1) := by
            refine sum_le_sum fun p _ => ?_
            by_cases hp : p = i
            · subst p
              simpa [A, V] using legBound_one_excluded θ a hi
            · simpa only [ite_eq_right hp] using legBound_one_le θ (A p) (hA p)
       _ = _ := by
            rw [show (fun p : Fin d => if p = i then -a / 2 + budget θ b 2 / 2 else budget θ b 1) =
              (fun p => budget θ b 1 + (if p = i then
                -a / 2 + budget θ b 2 / 2 - budget θ b 1 else 0)) by
                  funext p; split <;> ring]
            simp [sum_add_distrib]
            ring

/-- The price on the retained alphabet has its full unit-radius upper bound. -/
theorem weightedPrice_retained_le (P : PricedSpace K X)
    (C : Matrix (Fin k) (Fin (d * q)) K) (u : Fin d → X) (o : X)
    (hu : ∀ i, dist (u i) o = 1) (θ : Fin q → ℝ)
    (a : ℝ) (ha : 0 ≤ a) :
    P.weightedPrice u ((packedExterior C b).restrictIndex fun _ => retained θ b a)
        (fun _ v => weight θ v.val) ≤ ((d * budget θ b 1 : ℝ) : EReal) := by
  let U := packedExterior C b
  let V := retained θ b a
  have hV := retained_nonempty θ b ha
  rw [← P.weightedPrice_restrictLetters_eq u U (fun _ => weight θ) (fun _ => V) (fun _ => hV)]
  have hzero : P.price (fun _ : Fin d => o) (U.restrictLetters fun _ => V) ≤ 0 := by
    by_cases hz : ∀ x, (U.restrictLetters fun _ => V).entry x = 0
    · rw [PricedSpace.price, (P.point _).toUpperFunctional.eq_zero hz, Real.log_zero, mul_zero]
    · obtain ⟨_, hx⟩ := not_forall.mp hz
      exact (P.price_const o hx).le
  refine (P.weightedPrice_le u (fun _ => o) (U.restrictLetters (fun _ => V))
    (fun _ => weight θ) (fun _ => V) (fun _ => hV) ?_
    hzero).trans (EReal.coe_le_coe_iff.2 ?_)
  · intro z hz
    by_contra h
    exact hz (ite_eq_right h)
  · simp only [zero_add, hu]
    calc _ ≤ ∑ _ : Fin d, budget θ b 1 := sum_le_sum fun _ _ => legBound_one_le θ V hV
         _ = _ := by simp

/-- Compression costs the logarithmic sum-rule term once the first-excluded-row bound is
strictly below the desired retained price. -/
theorem le_weightedPrice_retained (P : PricedSpace K X) (C : Matrix (Fin k) (Fin (d * q)) K)
    (u : Fin d → X) (o : X) (hu : ∀ i, dist (u i) o = 1) (θ : Fin q → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (β : ℝ)
    (hexc : d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2)) < β)
    (hfull : ((β + P.scale u * Real.log (d + 1) : ℝ) : EReal) ≤
      P.weightedPrice u (packedExterior C b) (fun _ => weight θ)) :
    (β : EReal) ≤ P.weightedPrice u ((packedExterior C b).restrictIndex fun _ => retained θ b a)
        (fun _ v => weight θ v.val) := by
  let U := packedExterior C b
  let V := retained θ b a
  have hV := retained_nonempty θ b ha
  rw [← P.weightedPrice_restrictLetters_eq u U (fun _ => weight θ) (fun _ => V) (fun _ => hV)]
  by_contra! h
  obtain ⟨γ, hγ, hγβ⟩ := EReal.exists_between_coe_real h
  apply not_lt_of_ge hfull
  refine lt_of_le_of_lt (P.weightedPrice_le_of_restrictLetters
    (β' := d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2)))
    u o U (fun _ => weight θ) (fun _ => V) hγ.le (fun i hA => ?_))
    (EReal.coe_lt_coe_iff.2 ?_)
  · have hi : Vᶜ.Nonempty := by
      have h := hA i
      simp only [lt_self_iff_false, ↓reduceIte] at h
      exact h
    simp only [hu]
    exact sum_legBound_excluded θ a i hi hA
  · exact add_lt_add_left (max_lt (EReal.coe_lt_coe_iff.1 hγβ) hexc) _

/-- The packed witness at fixed scales. Its input is a lower bound on the matrix exterior
value together with the scalar tail inequality. Its output is a restriction of one binary
tensor with the asserted two-sided weighted price on the retained alphabet. -/
theorem packedVandermonde_witness_at_scales [Infinite K] [DecidableEq X]
    (S : SpectralSpace K X) (i₀ : Fin d) (ξ : Fin (d * q) → K) (u : Fin d → X) (o : X)
    (hu : ∀ i, dist (u i) o = 1) (θ : Fin q → ℝ) (hb : 0 < b) (a : ℝ) (ha : 0 ≤ a)
    (β : ℝ) (hexc : d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2)) < β)
    (hext : ((β + S.toPricedSpace.scale u * Real.log (d + 1) + d * Real.log 2 : ℝ) : EReal) ≤
      (b : EReal) * (exteriorValue S.toPricedSpace
        (rectVandermonde ξ 1 (d * q / 2)).transpose (u ∘ siteOf)
        (fun l => θ (finProdFinEquiv.symm l).2) - ((d * ∑ j, max (θ j) 0 : ℝ) : EReal))) :
    let V := fun _ : Fin d => retained θ b a
    let U := (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose b).restrictIndex V
    U ≤ packedVandermondeBinary i₀ V ∧
      (β : EReal) ≤ S.toPricedSpace.weightedPrice u U (fun _ v => weight θ v.val) ∧
      S.toPricedSpace.weightedPrice u U (fun _ v => weight θ v.val) ≤
        ((d * budget θ b 1 : ℝ) : EReal) := by
  refine ⟨packedVandermonde_le_binary i₀ ξ _, ?_, weightedPrice_retained_le _ _ u o hu θ a ha⟩
  apply le_weightedPrice_retained _ _ u o hu θ a ha β hexc
  apply (EReal.addLECancellable_coe (d * Real.log 2)).add_le_add_iff_right.1
  rw [← EReal.coe_add]
  exact hext.trans (exteriorValue_le_packed S.toPricedSpace _ u o (fun i => (hu i).le) θ hb)

end Cslib.Circuits
