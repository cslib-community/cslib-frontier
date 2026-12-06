/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.LampChart.Reports
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Probability.HashChainLaw

/-!
# Comparing hash-chain and independent batches in a chart

At each stage of a fixed chart, extend the batch's report with zeros to a common length. For a
test `Φ` taking values in `[0, B]` and depending only on the reports before stage `a` and on its
current batch, the hash-chain expectation is at most the independent-batch expectation plus
`B * ∑ j < a, e j`, where `e j` bounds the `L¹` error of step `j`. This supplies the bounded-test
hypothesis of `Cslib.Probability.LampChart.separation_le` with the sum of the preceding errors.

## Main definitions

* `Cslib.Probability.LampChart.Rch`: the reports of a fixed chart extended to a common length.

## Main results

* `Cslib.Probability.LampChart.expect_le_of_steps`: the bounded-test comparison from one-step
  `L¹` error bounds.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2,
  Sections 7.1 (property 1) and 7.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Probability.LampChart

/-- A test of a function of the image, as a sum over the fibers. -/
private theorem expect_comp_eq_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (π : X → Y)
    (F : Y → ℝ) :
    𝔼 x, F (π x) = ∑ y, (#{x | π x = y} : ℝ) / Fintype.card X * F y := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_fiberwise univ π (fun x => F (π x)),
    Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
  ring

variable {n : ℕ} {r : ℕ → ℕ} {ι : Type} {P : ℕ} (b : ι → Fin n → Bool) (cut : ℕ → ι → ℕ)
  (N : ℕ)

/-- The report of a chart stage extended to `N` bits, with zero for stages outside the chart. -/
@[expose] def Rch (θ : Fin P → ι) (a : ℕ) (w : Batch n r a) : Fin N → Bool :=
  if ha : a < P then BitString.zeroExtend (readRep b cut a (θ ⟨a, ha⟩) w) else fun _ => false

/-- At a stage of the chart, the common-length report is the zero-extension of its report. -/
theorem Rch_of_lt (θ : Fin P → ι) (c : Fin P) (w : Batch n r c) :
    Rch b cut N θ c w = BitString.zeroExtend (readRep b cut c (θ c) w) := by
  simp [Rch, c.isLt]

/-- The fraction of independent uniform batches with the prescribed history and current batch
is the comparison law. -/
private theorem card_fiber_div_eq_lawQ [NeZero n] (θ : Fin P → ι) (a : Fin P)
    (h : Fin a → (Fin N → Bool)) (z : Batch n r a) :
    (#{y : Batches n r P | ((fun j : Fin a => Rch b cut N θ j (y ⟨j, j.isLt.trans a.isLt⟩)), y a) =
        (h, z)} : ℝ) / Fintype.card (Batches n r P) =
      HashChain.lawQ (A := fun a => Batch n r a) (Rch b cut N θ) a h z := by
  classical
  let S (c : Fin P) : Finset (Batch n r c) :=
    if hc : (c : ℕ) < a then univ.filter (fun w => Rch b cut N θ c w = h ⟨c, hc⟩)
    else if hc : c = a then {hc ▸ z} else univ
  have hset : (univ.filter fun y : Batches n r P =>
      ((fun j : Fin a => Rch b cut N θ j (y ⟨j, j.isLt.trans a.isLt⟩)), y a) = (h, z)) =
      Fintype.piFinset S := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, hz⟩ c
      by_cases hc : (c : ℕ) < a
      · simpa only [S, hc, ↓reduceDIte, mem_filter, mem_univ, true_and] using congrFun hy ⟨c, hc⟩
      · by_cases he : c = a
        · subst c
          simpa [S] using hz
        · simp only [S, hc, he, ↓reduceDIte, mem_univ]
    · intro hy
      refine ⟨funext fun j => ?_, ?_⟩
      · simpa only [S, j.isLt, ↓reduceDIte, mem_filter, mem_univ, true_and] using
          hy ⟨j, j.isLt.trans a.isLt⟩
      · simpa [S] using hy a
  let G (j : ℕ) : ℝ :=
    if hj : j < a then HashChain.repQ (A := fun a => Batch n r a) (Rch b cut N θ) j (h ⟨j, hj⟩)
    else if j = a then 1 / Fintype.card (Batch n r a) else 1
  have hterm (c : Fin P) : (#(S c) : ℝ) / Fintype.card (Batch n r c) = G c := by
    by_cases hc : (c : ℕ) < a
    · simp only [S, G, hc, ↓reduceDIte, HashChain.repQ]
    · by_cases he : c = a
      · subst c
        simp [S, G]
      · have hne : (c : ℕ) ≠ a := he ∘ Fin.ext
        have hcard : (Fintype.card (Batch n r c) : ℝ) ≠ 0 :=
          (Nat.cast_pos.2 Fintype.card_pos).ne'
        simp only [S, G, hc, he, hne, ↓reduceDIte, ↓reduceIte, card_univ, div_self hcard]
  rw [hset, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib, Fintype.prod_congr _ _ hterm, Fin.prod_univ_eq_prod_range G P,
    ← prod_range_mul_prod_Ico G (show (a : ℕ) + 1 ≤ P from a.isLt), prod_range_succ]
  have hIco : ∏ j ∈ Ico ((a : ℕ) + 1) P, G j = 1 := prod_eq_one fun j hj => by
    have := (mem_Ico.1 hj).1
    simp only [G, show ¬j < a by omega, ↓reduceDIte, show j ≠ a by omega, ↓reduceIte]
  have hlow : ∏ j ∈ range a, G j = ∏ j : Fin a,
      HashChain.repQ (A := fun a => Batch n r a) (Rch b cut N θ) j (h j) := by
    rw [← Fin.prod_univ_eq_prod_range G a]
    exact Fintype.prod_congr _ _ fun j => by simp [G, j.isLt]
  rw [hIco, hlow, mul_one, HashChain.lawQ]
  simp only [G, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  ring

variable (σ : ∀ a, Batch n r a → Batch n r (a + 1))

open Classical in
/-- A step in the proof of Lemma 7.2 [OpenAI2026HamiltonianPermanent, Section 7.3]. If each
hash step has `L¹` error at most `e j`, the chain expectation of a test taking values in `[0, B]`
is at most its independent-batch expectation plus `B * ∑ j < a, e j`. The test may inspect the
reports before `a` and the batch at `a`. -/
theorem expect_le_of_steps [NeZero n] (hN : ∀ a < P, r a ≤ N) (θ : Fin P → ι) (e : ℕ → ℝ)
    (he : ∀ a, ∑ ω, ∑ z, |((univ.filter fun x : Batch n r a =>
      Rch b cut N θ a x = ω ∧ σ a x = z).card : ℝ) / Fintype.card (Batch n r a) -
        ((univ.filter fun x : Batch n r a => Rch b cut N θ a x = ω).card : ℝ) /
        Fintype.card (Batch n r a) * (1 / Fintype.card (Batch n r (a + 1)))| ≤ e a)
    (a : Fin P) (Φ : Reports r P → Batch n r a → ℝ) (B : ℝ)
    (h0 : ∀ H w, 0 ≤ Φ H w) (hB : ∀ H w, Φ H w ≤ B)
    (hpre : ∀ H H' w, (∀ c : Fin P, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) :
    𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
      𝔼 y : Batches n r P, Φ (repOf b cut θ y) (y a) + B * ∑ j ∈ range a, e j := by
  set R := Rch (n := n) (r := r) b cut N θ
  let dec : (Fin a → (Fin N → Bool)) → Reports r P := fun h c =>
    if hc : (c : ℕ) < a then BitString.restrictBitsAddHom (hN c c.isLt) (h ⟨c, hc⟩)
    else fun _ => false
  set F : (Fin a → (Fin N → Bool)) × Batch n r a → ℝ := fun hz => Φ (dec hz.1) hz.2 with hF
  have hdec_eq (H : Reports r P) (h : Fin a → (Fin N → Bool))
      (hh : ∀ j : Fin a, h j = BitString.zeroExtend (H ⟨j, j.isLt.trans a.isLt⟩))
      (c : Fin P) (hc : (c : ℕ) < a) : H c = dec h c := by
    simp only [dec, hc, ↓reduceDIte, hh, BitString.restrictBitsAddHom_zeroExtend]
  -- the chain side
  have s1 : 𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) =
      ∑ h, ∑ z, HashChain.lawP σ R a h z * F (h, z) := by
    have hpt : ∀ x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) =
        F (HashChain.hist σ R x a, HashChain.chain σ x a) := fun x =>
      hpre _ _ _ (hdec_eq _ _ (fun j => by
        simp only [HashChain.hist, R]
        rw [Rch_of_lt b cut N θ ⟨j, j.isLt.trans a.isLt⟩]
        rfl))
    simp only [hpt]
    rw [expect_comp_eq_sum (fun x => (HashChain.hist σ R x a, HashChain.chain σ x a)) F,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun h _ => sum_congr rfl fun z _ => ?_
    simp only [HashChain.lawP, Prod.mk.injEq]
  -- the independent side
  have s2 : 𝔼 y : Batches n r P, Φ (repOf b cut θ y) (y a) =
      ∑ h, ∑ z, HashChain.lawQ (A := fun a => Batch n r a) R a h z * F (h, z) := by
    have hpt : ∀ y : Batches n r P, Φ (repOf b cut θ y) (y a) =
        F ((fun j : Fin a => R j (y ⟨j, j.isLt.trans a.isLt⟩)), y a) := fun y =>
      hpre _ _ _ (hdec_eq _ _ (fun j => by
        simp only [R]
        rw [Rch_of_lt b cut N θ ⟨j, j.isLt.trans a.isLt⟩]
        rfl))
    simp only [hpt]
    rw [expect_comp_eq_sum (fun y : Batches n r P =>
      ((fun j : Fin a => R j (y ⟨j, j.isLt.trans a.isLt⟩)), y a)) F, Fintype.sum_prod_type]
    refine sum_congr rfl fun h _ => sum_congr rfl fun z _ => ?_
    rw [card_fiber_div_eq_lawQ]
  -- the comparison
  have hB0 : 0 ≤ B := by
    have w : Batch n r a := fun _ => 0
    exact (h0 (fun _ _ => false) w).trans (hB _ w)
  have hlaw := HashChain.sum_abs_lawP_sub_lawQ_le (A := fun a => Batch n r a) σ R e he a
  rw [s1, s2]
  have key : ∑ h, ∑ z, HashChain.lawP σ R a h z * F (h, z) -
      ∑ h, ∑ z, HashChain.lawQ (A := fun a => Batch n r a) R a h z * F (h, z) ≤
      B * ∑ h, ∑ z,
        |HashChain.lawP σ R a h z - HashChain.lawQ (A := fun a => Batch n r a) R a h z| := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun h _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← sub_mul]
    have hF0 := h0 (dec h) z
    have hF1 := hB (dec h) z
    calc (HashChain.lawP σ R a h z - HashChain.lawQ R a h z) * F (h, z)
        ≤ |HashChain.lawP σ R a h z - HashChain.lawQ R a h z| * F (h, z) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hF0
      _ ≤ |HashChain.lawP σ R a h z - HashChain.lawQ R a h z| * B :=
          mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)
      _ = B * |HashChain.lawP σ R a h z - HashChain.lawQ R a h z| := mul_comm _ _
  have := mul_le_mul_of_nonneg_left hlaw hB0
  linarith

end Cslib.Probability.LampChart
