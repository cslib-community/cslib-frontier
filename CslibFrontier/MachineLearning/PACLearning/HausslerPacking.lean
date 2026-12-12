/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
public import CslibFrontier.MachineLearning.PACLearning.HypercubeEdgeDensity
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.MachineLearning.PACLearning.DualVCDimension
import CslibFrontier.MachineLearning.PACLearning.Packing
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Haussler's Sphere-Packing Lemma for VC Classes

Subsampling alone bounds an `ε`-separated set of labelings of VC dimension `d` by Dudley's
`O((1 / ε) ^ (2 d))` (`card_le_div_pow_of_le_hammingDist` in
`CslibFrontier/MachineLearning/PACLearning/Packing.lean`), losing a factor of `2` in the exponent.
Haussler [Haussler1995] sharpened the exponent to the optimal `d`, proving that every `ε`-separated
subset `P ⊆ {0, 1}^m` whose shattered sets have size at most `d` satisfies

`|P| ≤ e (d + 1) (2 e / ε) ^ d`.

This module formalizes Haussler's sphere-packing bound and its Hamming covering-net corollary on
top of the weighted edge-density and harmonic-mean inequalities in `HypercubeEdgeDensity.lean`:

1. **Random-projection fiber gap** (`mul_sub_expect_card_image_le`): applying
   `sum_harmonic_update_le_two_mul_sum` to fiber multiplicities of `P` on uniform `(r + 1)`-tuples
   `t : Fin (r + 1) → Fin m` (sampled *with replacement*, so `r = ⌊2 (d + 1) / ε⌋₊` works even when
   `r ≥ m`) and counting within-fiber disagreements across the `(r + 1)`-st coordinate yields
   `((r + 1) ε - 2 d) |P| ≤ (r + 1) ε · 𝔼_s [|P|_s|]`.
2. **Haussler's Boolean `n`-cube sphere-packing theorem**
   (`card_le_exp_mul_add_one_mul_pow_of_setShatters`, `card_le_exp_mul_add_one_mul_pow`,
   [Haussler1995]): choosing `r = ⌊2 (d + 1) / ε⌋₊` and bounding `|P|_s|` by
   `growthFunction_le_exp_mul_pow` at `T = 2 / ε` gives `|P| ≤ e (d + 1) (2 e / ε) ^ d` for
   `0 < ε ≤ 1`, along with the `vcDim` form and the maximal-packing covering-net bound
   (`exists_covering_haussler`). The 1995 *J. Combin. Theory Ser. A* PDF has not been inspected
   firsthand here, so internal lemma/theorem numbers are omitted; the general `L¹(P)` probability-
   measure extension remains open under #4920.

## Main results

* `mul_sub_expect_card_image_le`: `((r + 1) ε - 2 d) |P| ≤ (r + 1) ε · 𝔼_s [|P|_s|]`.
* `card_le_exp_mul_add_one_mul_pow_of_setShatters`, `card_le_exp_mul_add_one_mul_pow`,
  `card_le_exp_mul_vcDim_add_one_mul_pow`: Haussler's `e (d + 1) (2 e / ε) ^ d` packing bound.
* `exists_covering_haussler`: `ε m`-Hamming covering net of size at most `e (d + 1) (2 e / ε) ^ d`.

## References

* [D. Haussler, *Sphere Packing Numbers for Subsets of the Boolean `n`-Cube with Bounded
  Vapnik-Chervonenkis Dimension*][Haussler1995]
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Section 8.3
-/

public section

open Finset

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*}

private theorem filter_ne_false_eq_true {β : Type*} (Q : Finset β) (p : β → Bool) :
    (Q.filter fun u => ¬ p u = false) = Q.filter fun u => p u = true := by
  congr 1; ext u; cases p u <;> simp

private def fiberCount {m n : ℕ} (P : Finset (Fin m → Bool)) (t : Fin n → Fin m)
    (f : Fin n → Bool) : ℝ :=
  ((P.filter fun u => u ∘ t = f).card : ℝ)

private noncomputable def coordHarmonic {m n : ℕ} (P : Finset (Fin m → Bool)) (t : Fin n → Fin m)
    (i : Fin n) : ℝ :=
  ∑ f : Fin n → Bool,
    if f i = false then
      2 * fiberCount P t f * fiberCount P t (Function.update f i true) /
        (fiberCount P t f + fiberCount P t (Function.update f i true))
    else 0

private theorem sum_fiberCount_eq_card {m n : ℕ} (P : Finset (Fin m → Bool))
    (t : Fin n → Fin m) :
    (∑ f : Fin n → Bool, fiberCount P t f) = P.card := by
  unfold fiberCount
  rw [← Nat.cast_sum]
  congr 1
  exact (card_eq_sum_card_fiberwise (f := fun u : Fin m → Bool => u ∘ t)
    (t := Finset.univ) fun _ _ => mem_univ _).symm

private theorem sum_coordHarmonic_eq_zero {m r : ℕ} (P : Finset (Fin m → Bool))
    (k : Fin (r + 1)) :
    (∑ t : Fin (r + 1) → Fin m, coordHarmonic P t k) =
      ∑ t : Fin (r + 1) → Fin m, coordHarmonic P t 0 := by
  let σ : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap 0 k
  let et : (Fin (r + 1) → Fin m) ≃ (Fin (r + 1) → Fin m) :=
    Equiv.arrowCongr σ (Equiv.refl (Fin m))
  let ef : (Fin (r + 1) → Bool) ≃ (Fin (r + 1) → Bool) :=
    Equiv.arrowCongr σ (Equiv.refl Bool)
  rw [← et.sum_comp]
  refine sum_congr rfl fun t _ => ?_
  unfold coordHarmonic
  rw [← ef.sum_comp]
  refine sum_congr rfl fun f _ => ?_
  have hfk : (ef f) k = f 0 := by change f (σ.symm k) = f 0; simp [σ]
  have hfib : ∀ g : Fin (r + 1) → Bool, fiberCount P (et t) (ef g) = fiberCount P t g := by
    intro g
    unfold fiberCount
    congr 2; ext u
    simp only [mem_filter, and_congr_right_iff]
    refine fun _ => ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
    · simpa [et, ef, Equiv.arrowCongr] using congrFun h (σ j)
    · simpa [et, ef, Equiv.arrowCongr] using congrFun h (σ.symm j)
  have hupd : Function.update (ef f) k true = ef (Function.update f 0 true) := by
    simpa [ef, σ] using (arrowCongr_refl_update σ f 0 true).symm
  rw [hfk, hupd, hfib f, hfib (Function.update f 0 true)]

private theorem two_mul_card_false_mul_card_true_eq_sum_ne {m : ℕ}
    (Q : Finset (Fin m → Bool)) (i : Fin m) :
    2 * (Q.filter fun u => u i = false).card * (Q.filter fun u => u i = true).card =
      ∑ u ∈ Q, ∑ v ∈ Q, if u i ≠ v i then 1 else 0 := by
  have hinner : ∀ u : Fin m → Bool,
      (∑ v ∈ Q, if u i ≠ v i then 1 else 0) = (Q.filter fun v => v i = !u i).card := fun u => by
    rw [← card_filter]; congr 1; ext v; cases u i <;> cases v i <;> simp
  simp_rw [hinner]
  rw [← sum_filter_add_sum_filter_not Q (fun u => u i = false), filter_ne_false_eq_true]
  have hf : ∀ u ∈ Q.filter (fun u => u i = false),
      (Q.filter fun v => v i = !u i).card = (Q.filter fun v => v i = true).card :=
    fun u hu => by rw [(mem_filter.mp hu).2]; rfl
  have ht : ∀ u ∈ Q.filter (fun u => u i = true),
      (Q.filter fun v => v i = !u i).card = (Q.filter fun v => v i = false).card :=
    fun u hu => by rw [(mem_filter.mp hu).2]; rfl
  rw [sum_congr rfl hf, sum_congr rfl ht, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  ring

private theorem fiberCount_cons {m r : ℕ} (P : Finset (Fin m → Bool)) (s : Fin r → Fin m)
    (w : Fin r → Bool) (i : Fin m) (b : Bool) :
    fiberCount P (Fin.cons i s) (Fin.cons b w) =
      (((P.filter fun u => u ∘ s = w).filter fun u => u i = b).card : ℝ) := by
  unfold fiberCount
  congr 2; ext u
  simp only [mem_filter, and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨funext fun j => ?_, ?_⟩
    · simpa using congrFun h j.succ
    · simpa using congrFun h 0
  · rintro ⟨hus, hui⟩
    ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · simpa using hui
    · simpa using congrFun hus j

private theorem sum_two_mul_card_false_mul_card_true_eq_offDiag_hammingDist {m : ℕ}
    (Q : Finset (Fin m → Bool)) :
    (∑ i : Fin m, 2 * (Q.filter fun u => u i = false).card *
        (Q.filter fun u => u i = true).card) =
      ∑ p ∈ Q.offDiag, hammingDist p.1 p.2 := by
  simp_rw [two_mul_card_false_mul_card_true_eq_sum_ne]
  rw [sum_comm]
  calc (∑ u ∈ Q, ∑ i : Fin m, ∑ v ∈ Q, if u i ≠ v i then 1 else 0)
      = ∑ u ∈ Q, ∑ v ∈ Q, ∑ i : Fin m, if u i ≠ v i then 1 else 0 :=
        sum_congr rfl fun u _ => sum_comm
    _ = ∑ u ∈ Q, ∑ v ∈ Q, hammingDist u v :=
        sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hammingDist, card_filter]
    _ = ∑ p ∈ Q ×ˢ Q, hammingDist p.1 p.2 := (sum_product' _ _ _).symm
    _ = ∑ p ∈ Q.offDiag, hammingDist p.1 p.2 := by
        have hsub_off : Q.offDiag ⊆ Q ×ˢ Q := fun p hp =>
          mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩
        refine (sum_subset hsub_off fun p hp hnot => ?_).symm
        rcases mem_product.mp hp with ⟨h1, h2⟩
        have heq : p.1 = p.2 := not_not.mp fun hne => hnot (mem_offDiag.mpr ⟨h1, h2, hne⟩)
        simp [heq]

private theorem sum_fiber_harmonic_le_sum_coordHarmonic {m r : ℕ} (P : Finset (Fin m → Bool))
    (s : Fin r → Fin m) :
    (∑ i : Fin m, ∑ w ∈ P.image (fun u => u ∘ s),
      2 * fiberCount P (Fin.cons i s) (Fin.cons false w) *
        fiberCount P (Fin.cons i s) (Fin.cons true w) /
        (fiberCount P (Fin.cons i s) (Fin.cons false w) +
          fiberCount P (Fin.cons i s) (Fin.cons true w))) ≤
      ∑ i : Fin m, coordHarmonic P (Fin.cons i s) 0 := by
  refine sum_le_sum fun i _ => ?_
  unfold coordHarmonic
  rw [sum_fin_succ_bool]
  have hterm : ∀ w : Fin r → Bool,
      (if (Fin.cons false w : Fin (r + 1) → Bool) 0 = false then
        2 * fiberCount P (Fin.cons i s) (Fin.cons false w) *
          fiberCount P (Fin.cons i s) (Function.update (Fin.cons false w) 0 true) /
          (fiberCount P (Fin.cons i s) (Fin.cons false w) +
            fiberCount P (Fin.cons i s) (Function.update (Fin.cons false w) 0 true))
      else 0) +
      (if (Fin.cons true w : Fin (r + 1) → Bool) 0 = false then
        2 * fiberCount P (Fin.cons i s) (Fin.cons true w) *
          fiberCount P (Fin.cons i s) (Function.update (Fin.cons true w) 0 true) /
          (fiberCount P (Fin.cons i s) (Fin.cons true w) +
            fiberCount P (Fin.cons i s) (Function.update (Fin.cons true w) 0 true))
      else 0) =
      2 * fiberCount P (Fin.cons i s) (Fin.cons false w) *
        fiberCount P (Fin.cons i s) (Fin.cons true w) /
        (fiberCount P (Fin.cons i s) (Fin.cons false w) +
          fiberCount P (Fin.cons i s) (Fin.cons true w)) := fun w => by
    simp only [Fin.cons_zero, Fin.update_cons_zero, ↓reduceIte, Bool.true_eq_false, add_zero]
  simp_rw [hterm]
  exact sum_le_univ_sum_of_nonneg fun w => by unfold fiberCount; positivity

private theorem coordHarmonic_zero_fiber_ge {m r : ℕ} (P : Finset (Fin m → Bool)) {ε : ℝ}
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) (s : Fin r → Fin m)
    {w : Fin r → Bool} (hw : w ∈ P.image (fun u => u ∘ s)) :
    ε * m * (((P.filter fun u => u ∘ s = w).card : ℝ) - 1) ≤
      ∑ i : Fin m,
        2 * fiberCount P (Fin.cons i s) (Fin.cons false w) *
          fiberCount P (Fin.cons i s) (Fin.cons true w) /
          (fiberCount P (Fin.cons i s) (Fin.cons false w) +
            fiberCount P (Fin.cons i s) (Fin.cons true w)) := by
  let Q := P.filter fun u => u ∘ s = w
  obtain ⟨u₀, hu₀P, hu₀w⟩ := mem_image.mp hw
  have hQ_pos : (0 : ℝ) < Q.card := by
    exact_mod_cast card_pos.mpr ⟨u₀, mem_filter.mpr ⟨hu₀P, hu₀w⟩⟩
  have hden_eq : ∀ i : Fin m,
      fiberCount P (Fin.cons i s) (Fin.cons false w) +
        fiberCount P (Fin.cons i s) (Fin.cons true w) = (Q.card : ℝ) := fun i => by
    rw [fiberCount_cons P s w i false, fiberCount_cons P s w i true, ← Nat.cast_add]
    congr 1
    rw [← filter_ne_false_eq_true Q (fun u => u i)]
    exact card_filter_add_card_filter_not _
  simp_rw [hden_eq, fiberCount_cons P s w _ false, fiberCount_cons P s w _ true,
    div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv]
  rw [le_div_iff₀ hQ_pos]
  have hnum_real : (∑ i : Fin m,
      2 * ((Q.filter fun u => u i = false).card : ℝ) *
        ((Q.filter fun u => u i = true).card : ℝ)) =
      ∑ p ∈ Q.offDiag, (hammingDist p.1 p.2 : ℝ) := by
    exact_mod_cast sum_two_mul_card_false_mul_card_true_eq_offDiag_hammingDist Q
  rw [hnum_real]
  calc ε * m * ((Q.card : ℝ) - 1) * Q.card
      = (Q.offDiag.card : ℝ) * (ε * m) := by
          rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self Q.card), Nat.cast_mul]; ring
    _ = ∑ _ ∈ Q.offDiag, ε * m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ Q.offDiag, (hammingDist p.1 p.2 : ℝ) := sum_le_sum fun p hp => by
        rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
        exact hP p.1 (mem_filter.mp hp1).1 p.2 (mem_filter.mp hp2).1 hne

private theorem sum_coordHarmonic_zero_ge {m r : ℕ} (P : Finset (Fin m → Bool)) {ε : ℝ}
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) (s : Fin r → Fin m) :
    ε * m * ((P.card : ℝ) - (P.image (fun u => u ∘ s)).card) ≤
      ∑ i : Fin m, coordHarmonic P (Fin.cons i s) 0 := by
  classical
  let V := P.image fun u => u ∘ s
  refine le_trans ?_ (sum_fiber_harmonic_le_sum_coordHarmonic P s)
  rw [sum_comm]
  have hfib_sum : (∑ w ∈ V, ((P.filter fun u => u ∘ s = w).card : ℝ)) = P.card := by
    rw [← Nat.cast_sum]
    congr 1
    exact (card_eq_sum_card_fiberwise (f := fun u : Fin m → Bool => u ∘ s) (t := V)
      fun u hu => mem_image_of_mem _ hu).symm
  have h_lhs : ε * m * ((P.card : ℝ) - V.card) =
      ∑ w ∈ V, ε * m * (((P.filter fun u => u ∘ s = w).card : ℝ) - 1) := by
    rw [← mul_sum, sum_sub_distrib, hfib_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [h_lhs]
  exact sum_le_sum fun w hw => coordHarmonic_zero_fiber_ge P hP s hw

private theorem sum_coordHarmonic_le_two_mul {m d r : ℕ} {P : Finset (Fin m → Bool)}
    (hsh : ∀ W : Finset (Fin m), SetShatters (P : Set (Fin m → Bool)) ↑W → W.card ≤ d)
    (t : Fin (r + 1) → Fin m) :
    (∑ k : Fin (r + 1), coordHarmonic P t k) ≤ 2 * d * P.card := by
  have hsh_t : ∀ W : Finset (Fin (r + 1)),
      SetShatters {f : Fin (r + 1) → Bool | 0 < fiberCount P t f} ↑W → W.card ≤ d := by
    intro W hW
    have hsub : {f : Fin (r + 1) → Bool | 0 < fiberCount P t f} ⊆
        (fun u : Fin m → Bool => u ∘ t) '' (P : Set (Fin m → Bool)) := by
      intro f hf
      have hf' : 0 < ((P.filter fun u => u ∘ t = f).card : ℝ) := hf
      have hpos : 0 < (P.filter fun u => u ∘ t = f).card := Nat.cast_pos.mp hf'
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
    exact (hW.superset hsub).card_le_of_comp hsh
  have hharm := sum_harmonic_update_le_two_mul_sum (fun f => by unfold fiberCount; positivity) hsh_t
  rwa [sum_fiberCount_eq_card] at hharm

/-- **Random-projection fiber gap** [Haussler1995]: for an `ε`-separated subset `P` of `{0, 1}^m`
(`0 < m`) whose shattered sets have size at most `d`, and any `r : ℕ`,
`((r + 1) ε - 2 d) |P| ≤ (r + 1) ε · (∑ s : Fin r → Fin m, |P|_s|) / m ^ r`. -/
theorem mul_sub_expect_card_image_le {m d : ℕ} (hm : 0 < m) {P : Finset (Fin m → Bool)}
    (hsh : ∀ W : Finset (Fin m), SetShatters (P : Set (Fin m → Bool)) ↑W → W.card ≤ d)
    {ε : ℝ} (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) (r : ℕ) :
    (((r : ℝ) + 1) * ε - 2 * d) * P.card ≤
      ((r : ℝ) + 1) * ε *
        ((∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) / (m : ℝ) ^ r) := by
  have hm_pow : (0 : ℝ) < (m : ℝ) ^ r := by positivity
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hub_total : (∑ t : Fin (r + 1) → Fin m, ∑ k : Fin (r + 1), coordHarmonic P t k) ≤
      ((m : ℝ) ^ (r + 1)) * (2 * d * P.card) := by
    calc (∑ t : Fin (r + 1) → Fin m, ∑ k : Fin (r + 1), coordHarmonic P t k)
        ≤ ∑ _ : Fin (r + 1) → Fin m, (2 * d * (P.card : ℝ)) :=
          sum_le_sum fun t _ => sum_coordHarmonic_le_two_mul hsh t
      _ = ((m : ℝ) ^ (r + 1)) * (2 * d * P.card) := by
          rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, Nat.cast_pow]
  have hsym : (∑ t : Fin (r + 1) → Fin m, ∑ k : Fin (r + 1), coordHarmonic P t k) =
      ((r : ℝ) + 1) * ∑ s : Fin r → Fin m, ∑ i : Fin m, coordHarmonic P (Fin.cons i s) 0 := by
    rw [sum_comm]
    simp_rw [sum_coordHarmonic_eq_zero]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Fin m)).sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl
  have hlb_eval : (∑ s : Fin r → Fin m,
      ε * m * ((P.card : ℝ) - (P.image (fun u => u ∘ s)).card)) =
      ε * m * ((m : ℝ) ^ r * P.card -
        ∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hcomb : ((r : ℝ) + 1) * (ε * m *
      ((m : ℝ) ^ r * P.card - ∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ))) ≤
      ((m : ℝ) ^ (r + 1)) * (2 * d * P.card) := by
    have h1 := mul_le_mul_of_nonneg_left
      (sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin r → Fin m))) =>
        sum_coordHarmonic_zero_ge P hP s) (by positivity : (0 : ℝ) ≤ r + 1)
    rw [hlb_eval] at h1
    linarith [hsym, hub_total]
  set S_avg := (∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) / (m : ℝ) ^ r
  have hS_mul : S_avg * (m : ℝ) ^ r =
      ∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ) := div_mul_cancel₀ _ hm_pow.ne'
  rw [← hS_mul, pow_succ'] at hcomb
  have hfactor : ((r : ℝ) + 1) * (ε * m * ((m : ℝ) ^ r * P.card - S_avg * (m : ℝ) ^ r)) =
      ((m : ℝ) * (m : ℝ) ^ r) * (((r : ℝ) + 1) * ε * (P.card - S_avg)) := by ring
  rw [hfactor] at hcomb
  have hdiv := le_of_mul_le_mul_left hcomb (mul_pos hm_pos hm_pow)
  linarith

private theorem card_image_comp_le_exp_mul_pow {m d r : ℕ} {P : Finset (Fin m → Bool)}
    (hsh : ∀ W : Finset (Fin m), SetShatters (P : Set (Fin m → Bool)) ↑W → W.card ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr_le : (r : ℝ) ≤ 2 * ((d : ℝ) + 1) / ε)
    (s : Fin r → Fin m) :
    ((P.image (fun u => u ∘ s)).card : ℝ) ≤ Real.exp 1 * (2 * Real.exp 1 / ε) ^ d := by
  set T : ℝ := 2 / ε
  have hT1 : 1 ≤ T := by rw [le_div_iff₀ hε]; linarith
  have hcard_ncard : (P.image (fun u => u ∘ s)).card =
      (restriction (P : Set (Fin m → Bool)) s).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext w
    simp only [Finset.mem_coe, Finset.mem_image, mem_restriction]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, congrFun h⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, funext h⟩⟩
  have hgf : ((P.image (fun u => u ∘ s)).card : ℝ) ≤ Real.exp (r / T) * T ^ d := by
    have h1 : (P.image (fun u => u ∘ s)).card ≤ growthFunction (P : Set (Fin m → Bool)) r :=
      hcard_ncard.trans_le (ncard_restriction_le_growthFunction _ s)
    exact (by exact_mod_cast h1 : ((P.image (fun u => u ∘ s)).card : ℝ) ≤ _).trans
      (growthFunction_le_exp_mul_pow hsh r hT1)
  have hrT : (r : ℝ) / T ≤ (d : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hr_le hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    rw [show (r : ℝ) / T = ε * r / 2 by simp only [T, div_div_eq_mul_div, mul_comm]]
    linarith
  calc ((P.image (fun u => u ∘ s)).card : ℝ)
      ≤ Real.exp (r / T) * T ^ d := hgf
    _ ≤ Real.exp ((d : ℝ) + 1) * T ^ d := by gcongr
    _ = Real.exp 1 * (Real.exp 1 ^ d * T ^ d) := by
        rw [add_comm, Real.exp_add, show (d : ℝ) = (d : ℕ) * (1 : ℝ) by simp,
          Real.exp_natCast_mul]
        ring
    _ = Real.exp 1 * (2 * Real.exp 1 / ε) ^ d := by
        rw [← mul_pow]; congr 2; simp only [T]; ring

/-- **Haussler's Sphere-Packing Theorem** for a Boolean subset [Haussler1995]: if
`P : Finset (Fin m → Bool)` shatters no finite set of more than `d` coordinates and its members
pairwise have Hamming distance at least `ε m` (`0 < ε ≤ 1`), then
`P.card ≤ e (d + 1) (2 e / ε) ^ d`. -/
theorem card_le_exp_mul_add_one_mul_pow_of_setShatters {m d : ℕ} {P : Finset (Fin m → Bool)}
    (hsh : ∀ W : Finset (Fin m), SetShatters (P : Set (Fin m → Bool)) ↑W → W.card ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) :
    (P.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d := by
  have hone : (1 : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hd1 : (1 : ℝ) ≤ d + 1 := by cast_linarith
    have hpow : (1 : ℝ) ≤ (2 * Real.exp 1 / ε) ^ d :=
      one_le_pow₀ (by rw [le_div_iff₀ hε]; linarith)
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d :=
        mul_le_mul (mul_le_mul he1 hd1 zero_le_one (by positivity)) hpow zero_le_one (by positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (by exact_mod_cast (card_le_univ P).trans (by simp) : (P.card : ℝ) ≤ 1).trans hone
  set r : ℕ := ⌊2 * ((d : ℝ) + 1) / ε⌋₊
  have hr_gt : 2 * ((d : ℝ) + 1) < ((r : ℝ) + 1) * ε :=
    (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
  have hr_le : (r : ℝ) ≤ 2 * ((d : ℝ) + 1) / ε := Nat.floor_le (by positivity)
  have havg_le : (∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) / (m : ℝ) ^ r ≤
      Real.exp 1 * (2 * Real.exp 1 / ε) ^ d := by
    rw [div_le_iff₀ (by positivity)]
    calc (∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ))
        ≤ ∑ _ : Fin r → Fin m, Real.exp 1 * (2 * Real.exp 1 / ε) ^ d :=
          sum_le_sum fun s _ => card_image_comp_le_exp_mul_pow hsh hε hε1 hr_le s
      _ = Real.exp 1 * (2 * Real.exp 1 / ε) ^ d * (m : ℝ) ^ r := by
          rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, Nat.cast_pow, mul_comm]
  set x : ℝ := ((r : ℝ) + 1) * ε
  have hx_sub_pos : 0 < x - 2 * d := by linarith
  have hx_ratio : x ≤ ((d : ℝ) + 1) * (x - 2 * d) := by cast_nlinarith
  have hP_mul : (x - 2 * d) * P.card ≤ x * (Real.exp 1 * (2 * Real.exp 1 / ε) ^ d) :=
    (mul_sub_expect_card_image_le hm hsh hP r).trans
      (mul_le_mul_of_nonneg_left havg_le (by positivity))
  have hfinal : (x - 2 * d) * P.card ≤
      (x - 2 * d) * (Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d) :=
    calc (x - 2 * d) * P.card
        ≤ x * (Real.exp 1 * (2 * Real.exp 1 / ε) ^ d) := hP_mul
      _ ≤ (((d : ℝ) + 1) * (x - 2 * d)) * (Real.exp 1 * (2 * Real.exp 1 / ε) ^ d) :=
          mul_le_mul_of_nonneg_right hx_ratio (by positivity)
      _ = (x - 2 * d) * (Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d) := by ring
  exact le_of_mul_le_mul_left hfinal hx_sub_pos

/-- **Haussler's Sphere-Packing Theorem** for concept classes on a sample [Haussler1995]: if every
finite set shattered by `C : ConceptClass α Bool` has at most `d` points, then any `ε`-separated set
`P ⊆ restriction C x` of labelings on `m` sample points (`0 < ε ≤ 1`) has at most
`e (d + 1) (2 e / ε) ^ d` elements, sharpening Dudley's `(8 / ε) ^ (2 d)` bound in
`card_le_div_pow_of_le_hammingDist`. -/
theorem card_le_exp_mul_add_one_mul_pow {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {x : Fin m → α}
    {P : Finset (Fin m → Bool)} (hPC : ∀ u ∈ P, u ∈ restriction C x) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) :
    (P.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d := by
  have hsh : ∀ W : Finset (Fin m), SetShatters (P : Set (Fin m → Bool)) ↑W → W.card ≤ d := by
    intro W hW
    have hsub : (P : Set (Fin m → Bool)) ⊆ (fun c : α → Bool => c ∘ x) '' C := by
      intro u hu
      obtain ⟨c, hc, hcu⟩ := mem_restriction.mp (hPC u hu)
      exact ⟨c, hc, funext hcu⟩
    exact (hW.superset hsub).card_le_of_comp hC
  exact card_le_exp_mul_add_one_mul_pow_of_setShatters hsh hε hε1 hP

/-- Haussler's packing bound stated in terms of `vcDim` for a class of finite VC dimension. -/
theorem card_le_exp_mul_vcDim_add_one_mul_pow {C : ConceptClass α Bool} (hC : HasFiniteVCDim C)
    {m : ℕ} {x : Fin m → α} {P : Finset (Fin m → Bool)} (hPC : ∀ u ∈ P, u ∈ restriction C x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) :
    (P.card : ℝ) ≤ Real.exp 1 * (vcDim C + 1) * (2 * Real.exp 1 / ε) ^ vcDim C :=
  card_le_exp_mul_add_one_mul_pow (fun _ hW => hW.card_le_vcDim hC) hPC hε hε1 hP

/-- **Haussler Hamming covering-number bound:** if every finite set shattered by `C` has size at
most `d`, then for any `m` sample points `x` and `0 < ε ≤ 1`, `restriction C x` admits an
`ε m`-Hamming net `N ⊆ restriction C x` of size at most `e (d + 1) (2 e / ε) ^ d`. -/
theorem exists_covering_haussler {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} (x : Fin m → α) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (Fin m → Bool), (∀ u ∈ N, u ∈ restriction C x) ∧
      (N.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d ∧
      ∀ u ∈ restriction C x, ∃ v ∈ N, (hammingDist v u : ℝ) ≤ ε * m := by
  classical
  let V : Finset (Fin m → Bool) := (Set.toFinite (restriction C x)).toFinset
  obtain ⟨N, hNV, hsep, hcov⟩ := exists_subset_separated_and_covering V hε.le
  have hNC : ∀ u ∈ N, u ∈ restriction C x :=
    fun u hu => (Set.Finite.mem_toFinset _).mp (hNV hu)
  exact ⟨N, hNC, card_le_exp_mul_add_one_mul_pow hC hNC hε hε1 hsep,
    fun u hu => hcov u ((Set.Finite.mem_toFinset _).mpr hu)⟩

end Cslib.MachineLearning.PACLearning
