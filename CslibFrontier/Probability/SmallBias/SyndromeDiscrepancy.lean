/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.RegularSyndrome.Concentration
public import CslibFrontier.Probability.SmallBias.ShiftMixing
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Foundations.Probability.ProductDensity
import CslibFrontier.Foundations.Probability.TwoStage
import CslibFrontier.Probability.SmallBias.Random
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy of XOR sums with a regular syndrome

Choose one entry independently and uniformly from each of `a` lists of binary words.
Add their XOR to the syndrome of a uniform member of a nonempty family `A` of regular
words. For a test set `E`, compare the probability of landing in `E` with its uniform density.
The inner density counts index tuples, including multiplicities when list entries repeat.

Fix lists of bias at most `τ`. Fourier mixing bounds the density of shifts for which the
test error reaches `δ / 2`. If the overall discrepancy reaches `δ`, reverse averaging puts
at least a `δ / 2` fraction of the syndromes among those shifts. Counting independent
tuples of regular words bounds the probability of that event over the random matrix.

For random lists we pay for excessive bias just once. Conditional on the lists we can
then take a union bound over a family of tests chosen before drawing the matrix.
This is an original combination of the library estimates for this application.

## Main results

* `Cslib.Code.dens_many_regularSyndrome_hits_le` converts the integer counting bound
  to a fractional threshold without assuming that the threshold times the family size
  is integral.
* `Cslib.Code.dens_xor_syndrome_discrepancy_le_of_smallBias` bounds the failure
  probability for fixed lists and a single test.
* `Cslib.Code.dens_exists_xor_syndrome_discrepancy_le` handles random lists and a
  family of tests.
-/

public section

namespace Cslib.Code

open Finset BitString Probability
open scoped BigOperators

variable {k b n d cap a : ℕ} {δ τ : ℝ}

/-- If spaces of dimension below `d` capture at most half the hit threshold, the fraction
of matrices sending a `δ` fraction of the family into `E` is at most `(2 * E.dens / δ)^d`. -/
theorem dens_many_regularSyndrome_hits_le
    (A : Finset (Fin k × Fin b → Bool)) (hne : A.Nonempty)
    (hA : ∀ x ∈ A, IsRegularWord x) (E : Finset (Fin n → Bool))
    (hcap : ∀ i < d, (i + k) ^ k < (cap + 1) * k ^ k)
    (hδ : 0 < δ) (hsize : 2 * (cap : ℝ) ≤ δ * #A) :
    (dens {H : Matrix (Fin n) (Fin k × Fin b) Bool |
      δ * #A ≤ (#{x ∈ A | syndrome H x ∈ E} : ℝ)} : ℝ) ≤
        (2 * (E.dens : ℝ) / δ) ^ d := by
  let t := ⌈δ * #A / 2⌉₊
  let bad := univ.filter fun H : Matrix (Fin n) (Fin k × Fin b) Bool =>
    cap + t ≤ #{x ∈ A | syndrome H x ∈ E}
  refine le_trans (b := (bad.dens : ℝ)) (NNRat.cast_le.mpr (dens_le_dens ?_)) ?_
  · intro H h
    have hh := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [t]
    rw [add_comm, ← Nat.ceil_add_natCast (by positivity), Nat.ceil_le]
    linarith
  have hpos : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr hne
  have ht : δ * #A / 2 ≤ (t : ℝ) := Nat.le_ceil _
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have hc : (#bad : ℝ) * ((t : ℝ) * 2 ^ n) ^ d ≤
      ((#A : ℝ) * #E) ^ d * Fintype.card (Matrix (Fin n) (Fin k × Fin b) Bool) := by
    exact_mod_cast card_many_regularSyndrome_hits_le A hA E hcap t
  rw [nnratCast_dens, nnratCast_dens, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := ((#A : ℝ) * #E / (t * 2 ^ n)) ^ d) ?_ ?_
  · rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hc
  · apply pow_le_pow_left₀ (by positivity)
    rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ (#E : ℝ) * 2 ^ n by positivity)]

/-- For fixed small-bias lists, choose a uniform binary matrix. Except on a fraction at most
`(4 * (τ ^ a)^2 / δ^3)^d` of matrices, averaging a fixed test over both the list choices and
a uniform regular word differs from its uniform density by less than `δ`. -/
theorem dens_xor_syndrome_discrepancy_le_of_smallBias
    (A : Finset (Fin k × Fin b → Bool)) (hne : A.Nonempty)
    (hA : ∀ x ∈ A, IsRegularWord x)
    (hcap : ∀ i < d, (i + k) ^ k < (cap + 1) * k ^ k)
    (hδ : 0 < δ) (hsize : 4 * (cap : ℝ) ≤ δ * #A)
    {σ : Type*} [Fintype σ] [Nonempty σ] (g : Fin a → σ → Fin n → Bool)
    (hg : ∀ i, IsSmallBias τ ((PMF.uniformOfFintype σ).map (g i)))
    (E : Finset (Fin n → Bool)) :
    (dens {H : Matrix (Fin n) (Fin k × Fin b) Bool |
      δ ≤ |(𝔼 x : A, (dens {s : Fin a → σ | syndrome H x.val + ∑ i, g i (s i) ∈ E} : ℝ)) -
        E.dens|} : ℝ) ≤ (4 * (τ ^ a) ^ 2 / δ ^ 3) ^ d := by
  let f := fun u : Fin n → Bool => (dens {s : Fin a → σ | u + ∑ i, g i (s i) ∈ E} : ℝ)
  -- These shifts depend on the lists and the test, independently of the matrix.
  let B := univ.filter fun u => δ / 2 ≤ |f u - E.dens|
  have hB : (δ / 2) ^ 2 * (B.dens : ℝ) ≤ (τ ^ a) ^ 2 / 4 := by
    have hm := sq_mul_dens_bad_xor_shifts_le g (ε := fun _ => τ) hg E (δ := δ / 2)
      (by positivity)
    rw [prod_const, card_univ, Fintype.card_fin] at hm
    refine hm.trans ?_
    have hp : (E.dens : ℝ) * (1 - E.dens) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((E.dens : ℝ) - 1 / 2)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hp (sq_nonneg (τ ^ a))
  have hs := dens_many_regularSyndrome_hits_le A hne hA B hcap
    (δ := δ / 2) (by positivity) (by linarith)
  refine le_trans (NNRat.cast_le.mpr (dens_le_dens ?_)) (hs.trans ?_)
  · intro H hH
    have : Nonempty A := hne.to_subtype
    let D := fun x => f (syndrome H x) - E.dens
    have hmean : δ ≤ |𝔼 x : A, D x.val| := by
      simpa only [D, expect_sub_distrib, Fintype.expect_const] using (mem_filter.mp hH).2
    have hunit (x : A) : |D x.val| ≤ 1 := by
      have hf : f (syndrome H x.val) ≤ 1 := by
        unfold f
        exact_mod_cast dens_le_one
      have he : (E.dens : ℝ) ≤ 1 := by exact_mod_cast dens_le_one
      apply abs_sub_le_iff.mpr
      have hf₀ : 0 ≤ f (syndrome H x.val) := NNRat.cast_nonneg _
      exact ⟨(sub_le_self _ (by positivity)).trans hf, (sub_le_self _ hf₀).trans he⟩
    have hrev := Fintype.expect_sub_le_dens_filter hunit (θ := δ / 2) (by positivity)
    have htail : δ / 2 ≤ (dens {x : A | δ / 2 ≤ |D x.val|} : ℝ) :=
      le_trans (by linarith [hmean.trans (abs_expect_le _ _)]) hrev
    rw [nnratCast_dens, Fintype.card_coe, univ_eq_attach,
      filter_attach (fun x => δ / 2 ≤ |D x|) A, card_map, card_attach] at htail
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [B, mem_filter, mem_univ, true_and, D] using
      (le_div_iff₀ (by exact_mod_cast card_pos.mpr hne : (0 : ℝ) < #A)).mp htail
  · apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hB hδ.le]

open Classical in
private theorem dens_bad_lists_le {B : ℕ} [NeZero B] (hτ : 0 ≤ τ) :
    (dens {g : Fin a → Fin B → Fin n → Bool |
      ¬ ∀ i, IsSmallBias τ ((PMF.uniformOfFintype (Fin B)).map (g i))} : ℝ) ≤
      a * 2 ^ n * (2 * Real.exp (-(τ ^ 2 * B / 2))) := by
  -- Union over list positions and nonempty characters at once.
  let pairs := (univ : Finset (Fin a)) ×ˢ (univ.filter fun S : Finset (Fin n) => S.Nonempty)
  let bad := fun (S : Finset (Fin n)) (s : Fin B → Fin n → Bool) =>
    τ * B ≤ |∑ j, chi ℝ S (s j)|
  let event := fun p : Fin a × Finset (Fin n) =>
    univ.filter fun g : Fin a → Fin B → Fin n → Bool => bad p.2 (g p.1)
  have sub : (univ.filter fun g : Fin a → Fin B → Fin n → Bool =>
      ¬ ∀ i, IsSmallBias τ ((PMF.uniformOfFintype (Fin B)).map (g i))) ⊆ pairs.biUnion event := by
    intro g hg
    obtain ⟨i, hi⟩ := not_forall.mp (mem_filter.mp hg).2
    obtain ⟨S, hS, h⟩ := not_forall₂.mp hi
    refine mem_biUnion.mpr ⟨(i, S), mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_univ _, hS⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hB : 0 < (B : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
    rw [bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      abs_div, abs_of_pos hB, div_le_iff₀ hB] at h
    exact (lt_of_not_ge h).le
  have one (p) (hp : p ∈ pairs) :
      ((event p).dens : ℝ) ≤ 2 * Real.exp (-(τ ^ 2 * B / 2)) := by
    dsimp only [event]
    rw [dens_filter_pi_eval p.1 (bad p.2), nnratCast_dens, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    refine (card_biased_le (d := B) (mem_filter.mp (mem_product.mp hp).2).2 hτ).trans_eq ?_
    rw [Fintype.card_fin, Nat.mul_comm B, pow_mul]
    ring
  refine (NNRat.cast_le.mpr ((dens_le_dens sub).trans dens_biUnion_le)).trans ?_
  refine le_trans (le_of_eq (map_sum (NNRat.castHom ℝ) (fun p => (event p).dens) pairs)) ?_
  refine (sum_le_sum one).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show #pairs = a * #{S : Finset (Fin n) | S.Nonempty} by simp [pairs]]
  push_cast
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_filter_le _ _)).trans_eq
    (by simp)) (by positivity)

/-- Joint discrepancy bound for a uniform collection of `a` lists and an independent uniform
binary matrix. The family of at most `M` tests can depend on the lists. The first term pays
for any list failing its bias bound, once for the whole family. Only the conditional tail
for the matrix is multiplied by the number of tests. -/
theorem dens_exists_xor_syndrome_discrepancy_le {B M : ℕ} [NeZero B]
    (A : Finset (Fin k × Fin b → Bool)) (hne : A.Nonempty)
    (hA : ∀ x ∈ A, IsRegularWord x)
    (hcap : ∀ i < d, (i + k) ^ k < (cap + 1) * k ^ k)
    (hδ : 0 < δ) (hsize : 4 * (cap : ℝ) ≤ δ * #A) (hτ : 0 ≤ τ)
    (tests : (Fin a → Fin B → Fin n → Bool) → Finset (Finset (Fin n → Bool)))
    (hM : ∀ g, #(tests g) ≤ M) :
    (dens {p : (Fin a → Fin B → Fin n → Bool) × Matrix (Fin n) (Fin k × Fin b) Bool |
      ∃ E ∈ tests p.1, δ ≤ |(𝔼 x : A, (dens {s : Fin a → Fin B |
        syndrome p.2 x.val + ∑ i, p.1 i (s i) ∈ E} : ℝ)) - E.dens|} : ℝ) ≤
      a * 2 ^ n * (2 * Real.exp (-(τ ^ 2 * B / 2))) +
        M * (4 * (τ ^ a) ^ 2 / δ ^ 3) ^ d := by
  classical
  let good := fun g : Fin a → Fin B → Fin n → Bool =>
    ∀ i, IsSmallBias τ ((PMF.uniformOfFintype (Fin B)).map (g i))
  refine dens_prod_le_add_of_good good _ (dens_bad_lists_le hτ) (by positivity) ?_
  intro g hg
  let event := fun E : Finset (Fin n → Bool) =>
    univ.filter fun H : Matrix (Fin n) (Fin k × Fin b) Bool =>
      δ ≤ |(𝔼 x : A, (dens {s : Fin a → Fin B | syndrome H x.val + ∑ i, g i (s i) ∈ E} : ℝ)) -
        E.dens|
  have sub : (univ.filter fun H => ∃ E ∈ tests g, H ∈ event E) ⊆ (tests g).biUnion event :=
    fun _ h => mem_biUnion.mpr (mem_filter.mp h).2
  simp only [event, mem_filter, mem_univ, true_and] at sub
  refine (NNRat.cast_le.mpr ((dens_le_dens sub).trans dens_biUnion_le)).trans ?_
  refine le_trans (le_of_eq (map_sum (NNRat.castHom ℝ) (fun E => (event E).dens) (tests g))) ?_
  refine (sum_le_sum fun E _ =>
    dens_xor_syndrome_discrepancy_le_of_smallBias A hne hA hcap hδ hsize g hg E).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM g)) (by positivity)

end Cslib.Code
