/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformImage

/-!
# Marginal tables and low-degree energies

On a Boolean cube the marginal tables of order at most `k` are equivalent to the
expectations of multilinear monomials of degree at most `k`. In one direction
a monomial depends only on its own variables. In the other each entry of a table
is the expectation of a product of literals.

## Main results

* `Cslib.BitString.sameMarginals_iff_monomials` describes the marginal fiber by moments.
* `Cslib.BitString.isKLocal_uniformOfFinset_of_energy` turns nonnegative polynomial
  penalties into local uniform laws, including penalties with interactions of both signs.
* `Cslib.BitString.localizationComplexity_uniform_le_of_graph` turns a nonnegative
  degree-`k` energy whose zero set is the graph of a witness map over `s` into an upper
  bound on `localizationComplexity`.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], lines 473–476 of `main.tex` (at revision
  `692eb639f66fabe12b3fac5b697db8b930d4a225`), equivalence of order-`k` marginals and
  monomial moments, and Theorem `thm:face-gibbs`, lines 554–572, uniform sufficiency
  direction of the face–Gibbs characterization.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {ι : Type*} {k : ℕ} {p q : PMF (ι → Bool)}

private theorem pattern_mem_lowDegree [Finite ι] (s : Set ι) [DecidableEq (s → Bool)]
    (hs : s.encard ≤ k) (u : s → Bool) :
    (fun x : ι → Bool => if u = s.domRestrict x then (1 : ℝ) else 0) ∈ lowDegree ℝ ι k := by
  classical
  let := Fintype.ofFinite s
  let f (i : s) (x : ι → Bool) : ℝ := if u i = x i then 1 else 0
  have hf (i : s) : f i ∈ lowDegree ℝ ι 1 := by
    cases hi : u i
    · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (i : ι)) using 1
      funext x
      cases hx : x i <;> simp [f, hi, hx]
    · convert bitVal_mem_lowDegree (R := ℝ) (i : ι) using 1
      funext x
      cases hx : x i <;> simp [f, hi, hx]
  have he : (fun x : ι → Bool => if u = s.domRestrict x then (1 : ℝ) else 0) =
      ∏ i : s, f i := by
    funext x
    simp only [Finset.prod_apply, f, Fintype.prod_boole, funext_iff, Set.domRestrict_apply]
  rw [he]
  apply lowDegree_mono _ (prod_mem_lowDegree Finset.univ fun i _ => hf i)
  rw [Finset.card_univ, Nat.mul_one, ← Nat.card_eq_fintype_card]
  rw [← Set.coe_ncard_eq_encard] at hs
  exact Nat.cast_le.mp hs

section Moments

variable [Fintype ι] [DecidableEq ι]

private theorem sum_eq_of_monomials
    (h : ∀ s : Finset ι, s.card ≤ k →
      ∑ x, (p x).toReal * monomial ℝ s x = ∑ x, (q x).toReal * monomial ℝ s x)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) :
    ∑ x, (p x).toReal * f x = ∑ x, (q x).toReal * f x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    exact h s hs
  | zero => simp
  | add f g _ _ ih ig =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih, ig]
  | smul r f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, ih]

/-- Matching all low-degree monomial moments suffices to match every marginal table. -/
theorem sameMarginals_iff_monomials :
    SameMarginals k p q ↔ ∀ s : Finset ι, s.card ≤ k →
      ∑ x, (p x).toReal * monomial ℝ s x = ∑ x, (q x).toReal * monomial ℝ s x := by
  classical
  constructor
  · intro h s hs
    refine h.sum_eq (s := (s : Set ι)) (by simpa using hs) ?_
    intro x y hxy
    exact Finset.prod_congr rfl fun i hi => congrArg _ (hxy i hi)
  · intro h s hs
    ext u
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    simpa only [map_apply_toReal, mul_ite, mul_one, mul_zero] using
      sum_eq_of_monomials h (pattern_mem_lowDegree s hs u)

/-- Marginal agreement fixes the mean of every degree-`k` polynomial, even one involving
many different sets of coordinates. -/
theorem SameMarginals.sum_eq_of_mem_lowDegree (h : SameMarginals k p q)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) :
    ∑ x, (p x).toReal * f x = ∑ x, (q x).toReal * f x :=
  sum_eq_of_monomials (sameMarginals_iff_monomials.mp h) hf

end Moments

/-- A uniform law on the zeros of a nonnegative low-degree polynomial is local.
A competitor has the same zero expected penalty, so it is supported on those zeros. -/
theorem isKLocal_uniformOfFinset_of_energy [Finite ι]
    (s : Finset (ι → Bool)) (hs : s.Nonempty) {E : (ι → Bool) → ℝ}
    (hE : E ∈ lowDegree ℝ ι k) (hn : ∀ x, 0 ≤ E x) (hz : ∀ x, E x = 0 ↔ x ∈ s) :
    IsKLocal k (uniformOfFinset s hs) := by
  classical
  let := Fintype.ofFinite ι
  intro q h
  rw [entropy_uniformOfFinset]
  refine entropy_le_logb_card_of_support_subset q fun x hx => ?_
  have hzero : ∑ y, (q y).toReal * E y = 0 := by
    rw [← h.sum_eq_of_mem_lowDegree hE]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ s
    · rw [(hz y).mpr hy, mul_zero]
    simp [hy]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (hn y)).mp hzero x (Finset.mem_univ x)
  exact (hz x).mp ((mul_eq_zero.mp hterm).resolve_left
    (ENNReal.toReal_pos hx (q.apply_ne_top x)).ne')

/-- A nonnegative degree-`k` energy whose zeros form the graph of a witness function
over `s` gives an exact lift of the uniform law, with one extension per visible word. -/
theorem localizationComplexity_uniform_le_of_graph [Finite ι] {m : ℕ}
    (s : Finset (ι → Bool)) (hs : s.Nonempty) (w : (ι → Bool) → BitString m)
    {E : ((ι ⊕ Fin m) → Bool) → ℝ} (hE : E ∈ lowDegree ℝ (ι ⊕ Fin m) k)
    (hn : ∀ z, 0 ≤ E z) (hz : ∀ x y, E (Sum.elim x y) = 0 ↔ x ∈ s ∧ w x = y) :
    localizationComplexity k (uniformOfFinset s hs) ≤ m := by
  classical
  let F (x : ι → Bool) := Sum.elim x (w x)
  have hinj : Function.Injective F := fun _ _ h => funext fun i => congrFun h (Sum.inl i)
  refine localizationComplexity_le_iff.mpr ⟨m, le_rfl, (uniformOfFinset s hs).map F, ?_, ?_⟩
  · rw [map_uniformOfFinset_of_injOn s hs hinj.injOn]
    apply isKLocal_uniformOfFinset_of_energy _ _ hE hn
    intro z
    rw [Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hx, hy⟩ :=
        (hz (z ∘ Sum.inl) (z ∘ Sum.inr)).mp ((Sum.elim_comp_inl_inr z).symm ▸ h)
      refine ⟨_, hx, ?_⟩
      unfold F
      rw [hy, Sum.elim_comp_inl_inr]
    · rintro ⟨x, hx, rfl⟩
      exact (hz x (w x)).mpr ⟨hx, rfl⟩
  rw [PMF.map_comp]
  exact PMF.map_id _

end Cslib.BitString
