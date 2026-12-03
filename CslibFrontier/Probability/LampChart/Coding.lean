/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.LampChart.Graph
public import CslibFrontier.Probability.MarkovChain.PathLaw
import CslibFrontier.Probability.MarkovChain.CodedEntropy

/-!
# Block entropy of the lamp arrays

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "The lamp graph and its placement"].**
Along a stationary walk on the lamp graph whose steps are edges or holds, the arrays of lamp
values have block entropy at most `log₂ |states| + m (1 + (C + 1) 𝔼 cost)` for `m` steps.
Holds have zero cost. The theorem takes explicit description-length budgets for the reset and
lamp moves as hypotheses. It supplies the coding estimate used for the padded walk in the
proof of Lemma 7.2. The choice of parameters yielding an absolute constant and the placement
argument of Lemma 7.3 are further steps.

As in the paper, the description keeps a stale copy of the reports: the decoder knows the array
and the chart exactly, and refreshes reports when a lamp changes or a batch is reset. A single
report bit flip has the same one-bit description as a hold. The discrepancy it leaves is paid at
the next lamp move by a Bernoulli code with rate `ε = 2^{-cf}`, using `cf` bits per discrepant bit.
The weights of the moves form a sub-probability kernel:

* a hold or a flip: `1/2`;
* a reset of the batch `a` to a layout and report: `1/(8 P |ι| 2^{r_a})`;
* a reset of everything: `1/(8 |ι|^P 2^R)` with `R = ∑ₐ rₐ`;
* a lamp `j` moved by `d`, with the reports corrected to `h'`:
  `(8 M)⁻¹ ∏ (1 - ε or ε) · (1/(2 |words|) + [d or -d on the typical list] / (4 |list|))`.

The discrepancy count, times `cf`, is the potential of
`Cslib.Probability.MarkovChain.blockEntropy_le_of_tracker`.

## Main definitions

* `Cslib.Probability.LampChart.nbits`: the total number of report bits in a chart.
* `Cslib.Probability.LampChart.charge`: the coding budget charged to each step.

## Main results

* `Cslib.Probability.LampChart.blockEntropy_lamps_le`: the block entropy bound for lamp arrays.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent], at source revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

public section

open Finset Real

namespace Cslib.Probability.LampChart

section Tracker

variable {n : ℕ} [NeZero n] {r : ℕ → ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P M : ℕ}

/-- The number of report bits, `R = ∑ₐ rₐ`. -/
@[expose] def nbits (r : ℕ → ℕ) (P : ℕ) : ℕ := ∑ a : Fin P, r a

/-- The number of report bits on which two reports differ. -/
private noncomputable def disc (h h' : Reports r P) : ℝ :=
  ∑ a : Fin P, ((univ.filter fun k => h a k ≠ h' a k).card : ℝ)

/-- The Bernoulli weight of a correction: `1 - ε` per agreeing bit, `ε` per discrepant bit. -/
private noncomputable def bern (ε : ℝ) (h h' : Reports r P) : ℝ :=
  ∏ a : Fin P, ∏ k : Fin (r a), if h a k = h' a k then 1 - ε else ε

/-- Refresh the batches whose layout or report changed. -/
private def refresh (θ θ' : Fin P → ι) (h h' hz : Reports r P) : Reports r P := fun a =>
  if θ a = θ' a ∧ h a = h' a then hz a else h' a

open Classical in
/-- **The update of the stale copy** along a step from `u` to `v`: a lamp move copies the new
state; a single bit flip keeps the copy; any other change of the chart and reports takes the new
chart and refreshes the changed batches. -/
private noncomputable def upd (z u v : State n r ι P M) : State n r ι P M :=
  if u.lamps = v.lamps then
    if OneBit u.chart v.chart u.reports v.reports then z
    else { z with
      chart := v.chart
      reports := refresh u.chart v.chart u.reports v.reports z.reports }
  else v

/-- The state after resetting the batch `a` of the stale copy. -/
private def batchSet (z : State n r ι P M) (a : Fin P) (ℓ : ι) (ρ : Fin (r a) → Bool) :
    State n r ι P M :=
  { z with chart := Function.update z.chart a ℓ, reports := Function.update z.reports a ρ }

/-- Add the increment to one lamp and replace the reports with their corrected values. -/
private def lampSet (z : State n r ι P M) (j : Fin M) (d : Batch n r 0)
    (h' : Reports r P) : State n r ι P M :=
  { z with lamps := Function.update z.lamps j (z.lamps j + d), reports := h' }

section Weight

variable (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (rep : ∀ a, ι → Batch n r a → Fin (r a) → Bool)
  (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop) (ε : ℝ)

open Classical in
/-- The weight of a lamp increment `d` for the chart `θ` and reports `h`. -/
private noncomputable def winc (θ : Fin P → ι) (h : Reports r P) (d : Batch n r 0) : ℝ :=
  1 / (2 * Fintype.card (Batch n r 0)) +
    if Typical typ θ h ∧ (d ∈ list σ rep θ h ∨ -d ∈ list σ rep θ h) then
      1 / (4 * ((list σ rep θ h).card : ℝ)) else 0

open Classical in
/-- **The weights of the description**, a sub-probability kernel on the states of the stale
copy. -/
private noncomputable def weight (z z' : State n r ι P M) : ℝ :=
  (if z' = z then 1 / 2 else 0) +
  ∑ a : Fin P, ∑ ℓ : ι, ∑ ρ : Fin (r a) → Bool,
    (if z' = batchSet z a ℓ ρ then (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a) else 0) +
  ∑ θ' : Fin P → ι, ∑ h' : Reports r P,
    (if z' = { z with chart := θ', reports := h' } then
      (1 : ℝ) / (8 * Fintype.card ι ^ P * 2 ^ nbits r P) else 0) +
  ∑ j : Fin M, ∑ d : Batch n r 0, ∑ h' : Reports r P,
    (if z' = lampSet z j d h' then
      1 / (8 * M) * bern ε z.reports h' * winc σ rep typ z.chart h' d else 0)

omit [NeZero n] [Fintype ι] [DecidableEq ι] in
/-- The Bernoulli weights of the corrections sum to one. -/
private theorem sum_bern (h : Reports r P) : ∑ h' : Reports r P, bern ε h h' = 1 := by
  classical
  simp only [bern]
  have e1 := Fintype.prod_sum fun (a : Fin P) (x : Fin (r a) → Bool) =>
    ∏ k, if h a k = x k then 1 - ε else ε
  rw [← e1]
  refine Finset.prod_eq_one fun a _ => ?_
  have e2 := Fintype.prod_sum fun k (b : Bool) => if h a k = b then 1 - ε else ε
  rw [← e2]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [Fintype.sum_bool]
  cases h a k <;> simp

private theorem card_reports : Fintype.card (Reports r P) = 2 ^ nbits r P := by
  simp [Reports, Fintype.card_pi, nbits, Finset.prod_pow_eq_pow_sum]

private theorem bern_nonneg (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h h' : Reports r P) : 0 ≤ bern ε h h' :=
  Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun k _ => by split_ifs <;> linarith

omit [Fintype ι] [DecidableEq ι] in
open Classical in
/-- The increments of one lamp have weights summing to at most one. -/
private theorem sum_winc_le (θ : Fin P → ι) (h : Reports r P) :
    ∑ d : Batch n r 0, winc σ rep typ θ h d ≤ 1 := by
  set L := list σ rep θ h
  have hW : (0 : ℝ) < Fintype.card (Batch n r 0) := by exact_mod_cast Fintype.card_pos
  simp only [winc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card (Batch n r 0) : ℝ) * (1 / (2 * Fintype.card (Batch n r 0))) = 1 / 2 := by
    field_simp
  rw [h1]
  have h2 : ∑ d : Batch n r 0, (if Typical typ θ h ∧ (d ∈ L ∨ -d ∈ L) then
      1 / (4 * (L.card : ℝ)) else 0) ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos L.card with hL | hL
    · have : L = ∅ := Finset.card_eq_zero.1 hL
      simp [this]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc : (univ.filter fun d : Batch n r 0 => Typical typ θ h ∧ (d ∈ L ∨ -d ∈ L)).card ≤
        2 * L.card := by
      calc (univ.filter fun d : Batch n r 0 => Typical typ θ h ∧ (d ∈ L ∨ -d ∈ L)).card
          ≤ (L ∪ L.image fun d : Batch n r 0 => -d).card := Finset.card_le_card fun d hd => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
            rcases hd.2 with hd | hd
            · exact Finset.mem_union_left _ hd
            · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨-d, hd, neg_neg d⟩)
        _ ≤ L.card + (L.image fun d : Batch n r 0 => -d).card := Finset.card_union_le _ _
        _ ≤ L.card + L.card := by
          have := Finset.card_image_le (s := L) (f := fun d : Batch n r 0 => -d)
          omega
        _ = 2 * L.card := by ring
    have hL' : (0 : ℝ) < L.card := by exact_mod_cast hL
    calc ((univ.filter fun d : Batch n r 0 => Typical typ θ h ∧ (d ∈ L ∨ -d ∈ L)).card : ℝ) *
          (1 / (4 * (L.card : ℝ))) ≤ (2 * L.card : ℝ) * (1 / (4 * (L.card : ℝ))) := by
          gcongr; exact_mod_cast hc
      _ = 1 / 2 := by field_simp; ring
  linarith

open Classical in
/-- **The weights form a sub-probability kernel.** -/
private theorem sum_weight_le (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : State n r ι P M) :
    ∑ z', weight σ rep typ ε z z' ≤ 1 := by
  simp only [weight, Finset.sum_add_distrib]
  -- the four kinds of moves
  have hT0 : ∑ x : State n r ι P M, (if x = z then (1 : ℝ) / 2 else 0) = 1 / 2 := by simp
  have hT1 : ∑ x : State n r ι P M, ∑ a : Fin P, ∑ ℓ : ι, ∑ ρ : Fin (r a) → Bool,
      (if x = batchSet z a ℓ ρ then (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a) else 0) ≤
        1 / 8 := by
    rw [Finset.sum_comm]
    have e (a : Fin P) : ∑ x : State n r ι P M, ∑ ℓ : ι, ∑ ρ : Fin (r a) → Bool,
        (if x = batchSet z a ℓ ρ then (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a) else 0) =
        Fintype.card ι * 2 ^ r a * (1 / (8 * P * Fintype.card ι * 2 ^ r a)) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := (univ : Finset (State n r ι P M))),
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    simp only [e]
    have hle (a : Fin P) : (Fintype.card ι : ℝ) * 2 ^ r a *
        (1 / (8 * P * Fintype.card ι * 2 ^ r a)) ≤ 1 / (8 * P) := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have hP : (0 : ℝ) < P := by exact_mod_cast a.pos
        rw [le_div_iff₀ (by positivity)]
        field_simp
        rfl
    calc ∑ a : Fin P, (Fintype.card ι : ℝ) * 2 ^ r a * (1 / (8 * P * Fintype.card ι * 2 ^ r a))
        ≤ ∑ _a : Fin P, (1 : ℝ) / (8 * P) := Finset.sum_le_sum fun a _ => hle a
      _ ≤ 1 / 8 := by
        rcases Nat.eq_zero_or_pos P with hP | hP
        · subst hP; simp
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (0 : ℝ) < P := by exact_mod_cast hP
          field_simp
          rfl
  have hT2 : ∑ x : State n r ι P M, ∑ θ' : Fin P → ι, ∑ h' : Reports r P,
      (if x = { z with chart := θ', reports := h' } then
      (1 : ℝ) / (8 * Fintype.card ι ^ P * 2 ^ nbits r P) else 0) ≤
        1 / 8 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (univ : Finset (State n r ι P M))),
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_reports, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h0 | h0
    · rw [← h0]
      rcases Nat.eq_zero_or_pos P with hP | hP
      · subst hP; simp
      · simp [zero_pow hP.ne']
    · field_simp
      rfl
  have hT3 : ∑ x : State n r ι P M, ∑ j : Fin M, ∑ d : Batch n r 0, ∑ h' : Reports r P,
      (if x = lampSet z j d h' then
        1 / (8 * (M : ℝ)) * bern ε z.reports h' * winc σ rep typ z.chart h' d else 0) ≤ 1 / 8 := by
    rw [Finset.sum_comm]
    have e (j : Fin M) : ∑ x : State n r ι P M, ∑ d : Batch n r 0, ∑ h' : Reports r P,
        (if x = lampSet z j d h' then
          1 / (8 * (M : ℝ)) * bern ε z.reports h' * winc σ rep typ z.chart h' d else 0) =
        ∑ h' : Reports r P, 1 / (8 * (M : ℝ)) * bern ε z.reports h' *
          ∑ d : Batch n r 0, winc σ rep typ z.chart h' d := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := (univ : Finset (State n r ι P M))),
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_comm
    simp only [e]
    have hb : ∀ h' : Reports r P, 0 ≤ 1 / (8 * (M : ℝ)) * bern ε z.reports h' := fun h' =>
      mul_nonneg (by positivity) (bern_nonneg ε hε0 hε1 _ _)
    calc ∑ j : Fin M, ∑ h' : Reports r P, 1 / (8 * (M : ℝ)) * bern ε z.reports h' *
          ∑ d : Batch n r 0, winc σ rep typ z.chart h' d
        ≤ ∑ _j : Fin M, ∑ h' : Reports r P, 1 / (8 * (M : ℝ)) * bern ε z.reports h' * 1 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun h' _ =>
            mul_le_mul_of_nonneg_left (sum_winc_le σ rep typ _ _) (hb h')
      _ ≤ 1 / 8 := by
        simp only [mul_one, ← Finset.mul_sum, sum_bern, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos M with hM | hM
        · subst hM; simp
        · have : (0 : ℝ) < M := by exact_mod_cast hM
          field_simp
          rfl
  linarith

/-! ### Lower bounds for the weights -/

omit [Fintype ι] [DecidableEq ι] in
private theorem winc_nonneg (θ : Fin P → ι) (h : Reports r P) (d : Batch n r 0) :
    0 ≤ winc σ rep typ θ h d := by
  unfold winc
  have : (0 : ℝ) ≤ 1 / (2 * Fintype.card (Batch n r 0)) := by positivity
  split_ifs <;> [exact add_nonneg this (by positivity); linarith]

/-- The four parts of the weight are nonnegative. -/
private theorem parts_nonneg (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z z' : State n r ι P M) :
    0 ≤ (∑ a : Fin P, ∑ ℓ : ι, ∑ ρ : Fin (r a) → Bool,
      (if z' = batchSet z a ℓ ρ then (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a) else 0)) ∧
    0 ≤ (∑ θ' : Fin P → ι, ∑ h' : Reports r P,
      (if z' = { z with chart := θ', reports := h' } then
      (1 : ℝ) / (8 * Fintype.card ι ^ P * 2 ^ nbits r P) else 0)) ∧
    0 ≤ (∑ j : Fin M, ∑ d : Batch n r 0, ∑ h' : Reports r P,
      (if z' = lampSet z j d h' then
        1 / (8 * (M : ℝ)) * bern ε z.reports h' * winc σ rep typ z.chart h' d else 0)) := by
  refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    by split_ifs <;> positivity, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    by split_ifs <;> positivity, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ?_⟩
  split_ifs
  · exact mul_nonneg (mul_nonneg (by positivity) (bern_nonneg ε hε0 hε1 _ _))
      (winc_nonneg σ rep typ _ _ _)
  · exact le_rfl

private theorem weight_ge_hold (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : State n r ι P M) :
    1 / 2 ≤ weight σ rep typ ε z z := by
  obtain ⟨h1, h2, h3⟩ := parts_nonneg σ rep typ ε hε0 hε1 z z
  simp only [weight, ↓reduceIte]
  linarith

private theorem weight_ge_batch (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : State n r ι P M)
    (a : Fin P) (ℓ : ι) (ρ : Fin (r a) → Bool) :
    (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a) ≤ weight σ rep typ ε z (batchSet z a ℓ ρ) := by
  obtain ⟨h1, h2, h3⟩ := parts_nonneg σ rep typ ε hε0 hε1 z (batchSet z a ℓ ρ)
  have h0 : 0 ≤ (if batchSet z a ℓ ρ = z then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
  have hs : (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a) ≤ ∑ a' : Fin P, ∑ ℓ' : ι,
      ∑ ρ' : Fin (r a') → Bool, (if batchSet z a ℓ ρ = batchSet z a' ℓ' ρ' then
        (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a') else 0) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun (a' : Fin P) => ∑ ℓ' : ι,
      ∑ ρ' : Fin (r a') → Bool, (if batchSet z a ℓ ρ = batchSet z a' ℓ' ρ' then
        (1 : ℝ) / (8 * P * Fintype.card ι * 2 ^ r a') else 0)) (fun a' _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ a))
    refine le_trans ?_ (Finset.single_le_sum (fun ℓ' _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity) (Finset.mem_univ ℓ))
    refine le_trans ?_ (Finset.single_le_sum (fun ρ' _ => by split_ifs <;> positivity)
      (Finset.mem_univ ρ))
    simp
  unfold weight
  linarith

private theorem weight_ge_full (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z z' : State n r ι P M)
    (h : z'.lamps = z.lamps) :
    (1 : ℝ) / (8 * Fintype.card ι ^ P * 2 ^ nbits r P) ≤ weight σ rep typ ε z z' := by
  obtain ⟨h1, h2, h3⟩ := parts_nonneg σ rep typ ε hε0 hε1 z z'
  have h0 : 0 ≤ (if z' = z then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
  have hs : (1 : ℝ) / (8 * Fintype.card ι ^ P * 2 ^ nbits r P) ≤ ∑ θ' : Fin P → ι,
      ∑ h' : Reports r P, (if z' = { z with chart := θ', reports := h' } then
        (1 : ℝ) / (8 * Fintype.card ι ^ P * 2 ^ nbits r P) else 0) := by
    refine le_trans ?_ (Finset.single_le_sum (fun θ' _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity) (Finset.mem_univ z'.chart))
    refine le_trans ?_ (Finset.single_le_sum (fun h' _ => by split_ifs <;> positivity)
      (Finset.mem_univ z'.reports))
    have e : z' = { z with chart := z'.chart, reports := z'.reports } := State.ext h rfl rfl
    exact (ite_eq_left_of_eq_true _ _ (eq_true e)).ge
  unfold weight
  linarith

private theorem weight_ge_lamp (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : State n r ι P M) (j : Fin M)
    (d : Batch n r 0) (h' : Reports r P) :
    1 / (8 * (M : ℝ)) * bern ε z.reports h' * winc σ rep typ z.chart h' d ≤
      weight σ rep typ ε z (lampSet z j d h') := by
  set z' : State n r ι P M := lampSet z j d h'
  obtain ⟨h1, h2, h3⟩ := parts_nonneg σ rep typ ε hε0 hε1 z z'
  have h0 : 0 ≤ (if z' = z then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
  have hterm : ∀ j' d' h'', 0 ≤ (if z' = lampSet z j' d' h'' then
      1 / (8 * (M : ℝ)) * bern ε z.reports h'' * winc σ rep typ z.chart h'' d' else 0) :=
      fun _ _ _ => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) (bern_nonneg ε hε0 hε1 _ _))
        (winc_nonneg σ rep typ _ _ _)
    · exact le_rfl
  have hs : 1 / (8 * (M : ℝ)) * bern ε z.reports h' * winc σ rep typ z.chart h' d ≤
      ∑ j' : Fin M, ∑ d' : Batch n r 0, ∑ h'' : Reports r P,
        (if z' = lampSet z j' d' h'' then
          1 / (8 * (M : ℝ)) * bern ε z.reports h'' * winc σ rep typ z.chart h'' d' else 0) := by
    refine le_trans ?_ (Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun d' _ =>
      Finset.sum_nonneg fun h'' _ => hterm j' d' h'') (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (fun d' _ => Finset.sum_nonneg fun h'' _ =>
      hterm j d' h'') (Finset.mem_univ d))
    refine le_trans ?_ (Finset.single_le_sum (fun h'' _ => hterm j d h'') (Finset.mem_univ h'))
    simp [z']
  unfold weight
  linarith

private theorem weight_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z z' : State n r ι P M) :
    0 ≤ weight σ rep typ ε z z' := by
  obtain ⟨h1, h2, h3⟩ := parts_nonneg σ rep typ ε hε0 hε1 z z'
  have h0 : 0 ≤ (if z' = z then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
  unfold weight
  linarith

end Weight

/-! ### Description lengths -/

section Bits

private theorem neg_logb_le_of_le {t w : ℝ} (ht : 0 < t) (hw : t ≤ w) : -logb 2 w ≤ -logb 2 t := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) ht hw
  linarith

private theorem neg_logb_one_div (x : ℝ) : -logb 2 (1 / x) = logb 2 x := by
  rw [one_div, Real.logb_inv, neg_neg]

/-- `-log₂ (1 - ε) ≤ 4 ε` for `0 ≤ ε ≤ 1/2`. -/
private theorem neg_logb_one_sub_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    -logb 2 (1 - ε) ≤ 4 * ε := by
  have hpos : 0 < 1 - ε := by linarith
  have hl : Real.log (1 / (1 - ε)) ≤ 1 / (1 - ε) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hl2 : 1 / (1 - ε) - 1 ≤ 2 * ε := by
    rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this
    linarith
  rw [Real.logb, ← neg_div, ← Real.log_inv, inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith

private theorem correctionRate_le_half {cf : ℝ} (hcf : 1 ≤ cf) :
    (2 : ℝ) ^ (-cf) ≤ 1 / 2 := by
  rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) by norm_num]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

variable {r : ℕ → ℕ} {P : ℕ}

/-- **The length of a correction**: with `ε = 2^{-cf}`, the Bernoulli code spends `cf` bits per
discrepant bit and at most `4 ε` per agreeing bit. -/
private theorem neg_logb_bern_le {cf : ℝ} (hcf : 1 ≤ cf) (h h' : Reports r P) :
    -logb 2 (bern ((2 : ℝ) ^ (-cf)) h h') ≤
      4 * (2 : ℝ) ^ (-cf) * nbits r P + cf * disc h h' := by
  set ε := (2 : ℝ) ^ (-cf) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := correctionRate_le_half hcf
  have hpos : ∀ (a : Fin P) (k : Fin (r a)), 0 < (if h a k = h' a k then 1 - ε else ε) :=
    fun a k => by
    split_ifs <;> linarith
  rw [bern, Real.logb_prod _ _ fun a _ => (Finset.prod_pos fun k _ => hpos a k).ne',
    ← Finset.sum_neg_distrib]
  simp only [Real.logb_prod _ _ fun k _ => (hpos _ k).ne', ← Finset.sum_neg_distrib]
  have hterm (a : Fin P) (k : Fin (r a)) : -logb 2 (if h a k = h' a k then 1 - ε else ε) ≤
      4 * ε + if h a k ≠ h' a k then cf else 0 := by
    by_cases he : h a k = h' a k
    · simp only [he, ↓reduceIte, ne_eq, not_true_eq_false]
      have := neg_logb_one_sub_le hε0.le hε1
      linarith
    · simp only [he, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [hε, Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
  calc ∑ a : Fin P, ∑ k : Fin (r a), -logb 2 (if h a k = h' a k then 1 - ε else ε)
      ≤ ∑ a : Fin P, ∑ k : Fin (r a), (4 * ε + if h a k ≠ h' a k then cf else 0) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => hterm a k
    _ = 4 * ε * nbits r P + cf * disc h h' := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_filter, disc, Finset.mul_sum, nbits]
        push_cast
        rw [Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring

end Bits

/-! ### The potential -/

section Potential

variable {r : ℕ → ℕ} {P : ℕ} {ι : Type}

private theorem disc_self (h : Reports r P) : disc h h = 0 := by simp [disc]

private theorem disc_nonneg (h h' : Reports r P) : 0 ≤ disc h h' :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Flipping one bit of the true reports adds at most one discrepancy. -/
private theorem disc_flip_le (hz h : Reports r P) (a : Fin P) (k : Fin (r a)) :
    disc hz (Function.update h a (Function.update (h a) k (!h a k))) ≤ disc hz h + 1 := by
  classical
  unfold disc
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have hrest : ∑ b ∈ univ.erase a, ((univ.filter fun k' => hz b k' ≠
      Function.update h a (Function.update (h a) k (!h a k)) b k').card : ℝ) =
      ∑ b ∈ univ.erase a, ((univ.filter fun k' => hz b k' ≠ h b k').card : ℝ) :=
    Finset.sum_congr rfl fun b hb => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [hrest, Function.update_self]
  have hc : (univ.filter fun k' => hz a k' ≠ Function.update (h a) k (!h a k) k').card ≤
      (univ.filter fun k' => hz a k' ≠ h a k').card + 1 := by
    calc (univ.filter fun k' => hz a k' ≠ Function.update (h a) k (!h a k) k').card
        ≤ (insert k (univ.filter fun k' => hz a k' ≠ h a k')).card :=
          Finset.card_le_card fun k' hk' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
            by_cases hkk : k' = k
            · exact hkk ▸ Finset.mem_insert_self _ _
            · rw [Function.update_of_ne hkk] at hk'
              exact Finset.mem_insert_of_mem (by simpa using hk')
      _ ≤ _ := Finset.card_insert_le _ _
  have : ((univ.filter fun k' => hz a k' ≠ Function.update (h a) k (!h a k) k').card : ℝ) ≤
      (univ.filter fun k' => hz a k' ≠ h a k').card + 1 := by exact_mod_cast hc
  linarith

/-- Refreshing the changed batches does not add discrepancies. -/
private theorem disc_refresh_le [DecidableEq ι] (θ θ' : Fin P → ι) (h h' hz : Reports r P) :
    disc (refresh θ θ' h h' hz) h' ≤ disc hz h := by
  unfold disc refresh
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with hb
  · rw [hb.2]
  · simp

end Potential

/-! ### One step of the description -/

section Step

variable (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (rep : ∀ a, ι → Batch n r a → Fin (r a) → Bool)
  (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop) {cf cb cS cl C ε : ℝ}

omit [NeZero n] [Fintype ι] [DecidableEq ι] in
private theorem not_oneBit_self (θ : Fin P → ι) (h : Reports r P) : ¬OneBit θ θ h h := by
  rintro ⟨-, a, k, hk⟩
  have := congrFun (congrFun hk a) k
  simp at this

omit [NeZero n] [Fintype ι] in
private theorem refresh_self (θ : Fin P → ι) (h hz : Reports r P) : refresh θ θ h h hz = hz := by
  funext b; simp [refresh]

variable {σ rep typ}

private theorem logb_nat_nonneg (k : ℕ) : 0 ≤ logb 2 (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- **A hold or a flip** keeps the stale copy and costs one bit. -/
private theorem step_same (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {z u v : State n r ι P M}
    (hz1 : z.lamps = u.lamps) (hz2 : z.chart = u.chart) (hg : u.lamps = v.lamps)
    (hob : OneBit u.chart v.chart u.reports v.reports ∨ u = v) :
    upd z u v = z ∧ ((upd z u v).lamps = v.lamps ∧ (upd z u v).chart = v.chart) ∧
      0 < weight σ rep typ ε z (upd z u v) ∧ -logb 2 (weight σ rep typ ε z (upd z u v)) ≤ 1 := by
  have hupd : upd z u v = z := by
    rcases hob with hob | rfl
    · simp only [upd, hg, hob, ↓reduceIte]
    · simp only [upd, not_oneBit_self, refresh_self, ↓reduceIte, ← hz2]
  have hθ : u.chart = v.chart := by
    rcases hob with hob | rfl
    · exact hob.1
    · rfl
  have hw := weight_ge_hold σ rep typ ε hε0 hε1 z
  refine ⟨hupd, ⟨by rw [hupd, hz1, hg], by rw [hupd, hz2, hθ]⟩, ?_, ?_⟩
  · rw [hupd]; linarith
  · rw [hupd]
    have := neg_logb_le_of_le (by norm_num) hw
    rw [neg_logb_one_div] at this
    simpa using this

/-- **A reset of one batch** refreshes that batch of the copy and costs
`3 + log₂ P + log₂ |ι| + r_a` bits. -/
private theorem step_batch (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {z u v : State n r ι P M}
    (hz1 : z.lamps = u.lamps) (hz2 : z.chart = u.chart) (hg : u.lamps = v.lamps)
    (hob : ¬OneBit u.chart v.chart u.reports v.reports) (huv : u ≠ v)
    {a : Fin P} (ha : AgreeOff a u.chart v.chart u.reports v.reports) :
    ((upd z u v).lamps = v.lamps ∧ (upd z u v).chart = v.chart) ∧
      0 < weight σ rep typ ε z (upd z u v) ∧
      -logb 2 (weight σ rep typ ε z (upd z u v)) ≤
        3 + logb 2 P + logb 2 (Fintype.card ι) + r a := by
  have hchanged : ¬(u.chart a = v.chart a ∧ u.reports a = v.reports a) := by
    rintro ⟨h1, h2⟩
    apply huv
    refine State.ext hg (funext fun b => ?_) (funext fun b => ?_)
    · by_cases hb : b = a
      · subst hb; exact h1
      · exact (ha b hb).1
    · by_cases hb : b = a
      · subst hb; exact h2
      · exact (ha b hb).2
  have hupd : upd z u v = batchSet z a (v.chart a) (v.reports a) := by
    simp only [upd, hg, hob, ↓reduceIte, batchSet]
    refine State.ext rfl (funext fun b => ?_) (funext fun b => ?_)
    · by_cases hb : b = a
      · subst hb; simp
      · simp only [Function.update_of_ne hb, hz2]; exact ((ha b hb).1).symm
    · by_cases hb : b = a
      · subst hb; simp [refresh, hchanged]
      · simp only [refresh, Function.update_of_ne hb]
        exact ite_eq_left_of_eq_true _ _ (eq_true (ha b hb))
  have hP : (0 : ℝ) < P := by exact_mod_cast a.pos
  have hι : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨u.chart a⟩
    exact_mod_cast Fintype.card_pos
  have hw := weight_ge_batch σ rep typ ε hε0 hε1 z a (v.chart a) (v.reports a)
  have hpos : (0 : ℝ) < 1 / (8 * P * Fintype.card ι * 2 ^ r a) := by positivity
  refine ⟨⟨by rw [hupd, batchSet, hz1, hg], ?_⟩, by rw [hupd]; linarith, ?_⟩
  · rw [hupd, batchSet]
    change Function.update z.chart a (v.chart a) = v.chart
    funext b
    by_cases hb : b = a
    · subst hb; simp
    · simp only [Function.update_of_ne hb, hz2]; exact (ha b hb).1
  · rw [hupd]
    refine (neg_logb_le_of_le hpos hw).trans (le_of_eq ?_)
    rw [neg_logb_one_div, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) hι.ne', Real.logb_mul (by norm_num) hP.ne',
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one
        (by norm_num)]
    push_cast
    ring

/-- **A full reset** encodes the new chart and the refreshed reports outright:
`3 + P log₂ |ι| + R` bits. -/
private theorem step_full (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {z u v : State n r ι P M}
    (hz1 : z.lamps = u.lamps) (hg : u.lamps = v.lamps)
    (hob : ¬OneBit u.chart v.chart u.reports v.reports) (huv : u ≠ v) :
    ((upd z u v).lamps = v.lamps ∧ (upd z u v).chart = v.chart) ∧
      0 < weight σ rep typ ε z (upd z u v) ∧
      -logb 2 (weight σ rep typ ε z (upd z u v)) ≤
        3 + P * logb 2 (Fintype.card ι) + nbits r P := by
  have hupd : upd z u v =
      { z with
        chart := v.chart
        reports := refresh u.chart v.chart u.reports v.reports z.reports } := by
    simp only [upd, hg, hob, ↓reduceIte]
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · subst h
      exact absurd (State.ext hg (Subsingleton.elim _ _) (Subsingleton.elim _ _)) huv
    · exact h
  have hι : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨u.chart ⟨0, hP⟩⟩
    exact_mod_cast Fintype.card_pos
  have hw := weight_ge_full σ rep typ ε hε0 hε1 z (upd z u v) (by rw [hupd])
  have hpos : (0 : ℝ) < 1 / (8 * Fintype.card ι ^ P * 2 ^ nbits r P) := by positivity
  refine ⟨⟨by rw [hupd, hz1, hg], by rw [hupd]⟩, by linarith, ?_⟩
  refine (neg_logb_le_of_le hpos hw).trans (le_of_eq ?_)
  rw [neg_logb_one_div, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

open Classical in
/-- **A lamp move** copies the new state; its description is the lamp, the corrections and the
increment, with the increment from the list when the reports are typical. -/
private theorem step_lamp (hcf : 1 ≤ cf) {z u v : State n r ι P M}
    (hz1 : z.lamps = u.lamps) (hz2 : z.chart = u.chart)
    (hg : u.lamps ≠ v.lamps) (huv : Adj u v) :
    upd z u v = v ∧ 0 < weight σ rep typ ((2 : ℝ) ^ (-cf)) z (upd z u v) ∧
      -logb 2 (weight σ rep typ ((2 : ℝ) ^ (-cf)) z (upd z u v)) ≤
        3 + logb 2 M + 4 * (2 : ℝ) ^ (-cf) * nbits r P + cf * disc z.reports u.reports +
          (if ListedMove σ rep typ u v then
            2 + logb 2 (list σ rep u.chart u.reports).card
          else 1 + logb 2 (Fintype.card (Batch n r 0))) := by
  set ε := (2 : ℝ) ^ (-cf)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := correctionRate_le_half hcf
  have hupd : upd z u v = v := by simp only [upd, hg, ↓reduceIte]
  obtain ⟨-, h | ⟨hθ, hr, j, hj⟩⟩ := huv
  · exact absurd h hg
  let d := v.lamps j - u.lamps j
  have hd : d = v.lamps j - u.lamps j := rfl
  have hv : v = lampSet z j d v.reports := by
    refine State.ext (funext fun i => ?_) (hz2.trans hθ).symm rfl
    change v.lamps i = Function.update z.lamps j (z.lamps j + d) i
    by_cases hi : i = j
    · subst hi; rw [Function.update_self, hz1, hd, add_sub_cancel]
    · rw [Function.update_of_ne hi, hz1]; exact (hj i hi).symm
  have hM : (0 : ℝ) < M := by exact_mod_cast j.pos
  have hW : (0 : ℝ) < Fintype.card (Batch n r 0) := by exact_mod_cast Fintype.card_pos
  have hvh : v.reports = u.reports := hr.symm
  have hw := weight_ge_lamp σ rep typ ε hε0.le (by linarith) z j d v.reports
  rw [← hv] at hw
  clear hv
  have hbpos : 0 < bern ε z.reports v.reports := Finset.prod_pos fun a _ =>
    Finset.prod_pos fun k _ => by
    split_ifs <;> linarith
  -- the weight of the increment
  set L := list σ rep z.chart v.reports with hLdef
  have hwinc : 0 < winc σ rep typ z.chart v.reports d ∧
      -logb 2 (winc σ rep typ z.chart v.reports d) ≤
      (if ListedMove σ rep typ u v then
        2 + logb 2 (list σ rep u.chart u.reports).card
      else 1 + logb 2 (Fintype.card (Batch n r 0))) := by
    have hbase : (1 : ℝ) / (2 * Fintype.card (Batch n r 0)) ≤
        winc σ rep typ z.chart v.reports d := by
      unfold winc
      have : (0 : ℝ) ≤ if Typical typ z.chart v.reports ∧ (d ∈ L ∨ -d ∈ L) then
          1 / (4 * (L.card : ℝ)) else 0 := by split_ifs <;> positivity
      linarith
    have hpos : (0 : ℝ) < 1 / (2 * Fintype.card (Batch n r 0)) := by positivity
    refine ⟨hpos.trans_le hbase, ?_⟩
    have hgen : -logb 2 (winc σ rep typ z.chart v.reports d) ≤
        1 + logb 2 (Fintype.card (Batch n r 0)) := by
      refine (neg_logb_le_of_le hpos hbase).trans (le_of_eq ?_)
      rw [neg_logb_one_div, Real.logb_mul (by norm_num) hW.ne', Real.logb_self_eq_one
        (by norm_num)]
    split_ifs with hc
    · -- the list case
      obtain ⟨-, -, ht, j', hj', hl'⟩ := hc
      have hjj : j' = j := by
        by_contra hne
        apply hg
        funext i
        by_cases hi : i = j
        · subst hi; exact hj' i (Ne.symm hne)
        · exact hj i hi
      subst hjj
      have hT : Typical typ z.chart v.reports ∧ (d ∈ L ∨ -d ∈ L) := by
        rw [hLdef, hz2, hvh, hd, neg_sub]
        exact ⟨ht, hl'⟩
      have hL : (0 : ℝ) < L.card := by
        rcases hT.2 with hd' | hd' <;> exact_mod_cast Finset.card_pos.2 ⟨_, hd'⟩
      have hlist : (1 : ℝ) / (4 * L.card) ≤ winc σ rep typ z.chart v.reports d := by
        unfold winc
        rw [ite_eq_left_of_eq_true _ _ (eq_true hT)]
        have : (0 : ℝ) ≤ 1 / (2 * Fintype.card (Batch n r 0)) := by positivity
        linarith
      refine (neg_logb_le_of_le (by positivity) hlist).trans (le_of_eq ?_)
      rw [neg_logb_one_div, Real.logb_mul (by norm_num) hL.ne',
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one
          (by norm_num), hLdef, hz2, hvh]
      push_cast
      ring
    · exact hgen
  -- the length of the description
  have hterm : 0 < 1 / (8 * (M : ℝ)) * bern ε z.reports v.reports *
      winc σ rep typ z.chart v.reports d :=
    mul_pos (mul_pos (by positivity) hbpos) hwinc.1
  rw [hupd]
  refine ⟨rfl, hterm.trans_le hw, (neg_logb_le_of_le hterm hw).trans ?_⟩
  rw [Real.logb_mul (by positivity) hwinc.1.ne', Real.logb_mul (by positivity) hbpos.ne',
    one_div, Real.logb_inv, Real.logb_mul (by norm_num) hM.ne',
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  have hb := neg_logb_bern_le hcf z.reports v.reports
  rw [hvh] at hb ⊢
  have hw2 := hwinc.2
  rw [hvh] at hw2
  push_cast
  linarith

end Step

/-! ### The entropy rate of the arrays -/

end Tracker

section Rate

variable {n : ℕ} [NeZero n] {r : ℕ → ℕ} {ι : Type} [Fintype ι] {P M : ℕ}
  (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (rep : ∀ a, ι → Batch n r a → Fin (r a) → Bool)
  (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop) {cf cb cS cl C : ℝ}

open Classical in
/-- One bit for every step, plus `(C + 1)` times the cost for a move. -/
@[expose] noncomputable def charge (u v : State n r ι P M) : ℝ :=
  (C + 1) * (if u = v then 0 else cost σ rep typ cf cb cS cl u v) + 1

/-- **Block entropy of the lamp arrays.** Let a stationary walk on the states move along
edges or hold, and let every kind of move be described in at most `C` times its cost:
`3 + log₂ P + log₂ |ι| + rₐ ≤ C cb`, `3 + P log₂ |ι| + R ≤ C cS`,
`4 + log₂ M + 4 · 2^{-cf} R + log₂ |words| ≤ C cS`, and
`5 + log₂ M + 4 · 2^{-cf} R + log₂ |list| ≤ C cl` for typical reports, with `cf ≥ 1`. Then the
arrays of the first `m + 1` states have entropy at most `log₂ |states|` plus `m` times the mean
of `(C + 1) cost + 1` over a step. -/
theorem blockEntropy_lamps_le (hcf : 1 ≤ cf) (hC : 0 ≤ C)
    (hb : ∀ a : Fin P, 3 + logb 2 P + logb 2 (Fintype.card ι) + r a ≤ C * cb)
    (hF : 3 + P * logb 2 (Fintype.card ι) + nbits r P ≤ C * cS)
    (hL : 4 + logb 2 M + 4 * (2 : ℝ) ^ (-cf) * nbits r P + logb 2 (Fintype.card (Batch n r 0)) ≤
      C * cS)
    (hl : ∀ (θ : Fin P → ι) (h : Reports r P), Typical typ θ h →
      5 + logb 2 M + 4 * (2 : ℝ) ^ (-cf) * nbits r P + logb 2 (list σ rep θ h).card ≤ C * cl)
    (ρ : PMF (State n r ι P M)) (K : State n r ι P M → PMF (State n r ι P M))
    (hK : ρ.bind K = ρ) (hKadj : ∀ u v, ρ u ≠ 0 → K u v ≠ 0 → u = v ∨ Adj u v) (m : ℕ) :
    MarkovChain.blockEntropy ρ K State.lamps m ≤ logb 2 (Fintype.card (State n r ι P M)) +
      m * ∑ u, (ρ u).toReal * ∑ v, (K u v).toReal *
        charge σ rep typ (cf := cf) (cb := cb) (cS := cS) (cl := cl) (C := C) u v := by
  classical
  let _ : DecidableEq ι := Classical.decEq ι
  set ε := (2 : ℝ) ^ (-cf)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (correctionRate_le_half hcf).trans (by norm_num)
  have hcf0 : 0 ≤ cf := by linarith
  refine MarkovChain.blockEntropy_le_of_tracker ρ K hK State.lamps State.lamps id upd
    (fun (z u : State n r ι P M) => z.lamps = u.lamps ∧ z.chart = u.chart) (weight σ rep typ ε)
    (weight_nonneg σ rep typ hε0.le hε1)
    (sum_weight_le σ rep typ ε hε0.le hε1) _
    (fun (z u : State n r ι P M) => cf * disc z.reports u.reports)
    (fun v => ⟨⟨rfl, rfl⟩, rfl, by simp [disc_self]⟩)
    (fun z v => mul_nonneg hcf0 (disc_nonneg _ _)) ?_ m
  intro z u v ⟨hz1, hz2⟩ hρu hKuv
  change State n r ι P M at z
  have hadj := hKadj u v hρu hKuv
  have hlb2 := logb_nat_nonneg (Fintype.card ι)
  have hlbP := logb_nat_nonneg P
  have hlbM := logb_nat_nonneg M
  have hR : (0 : ℝ) ≤ 4 * ε * nbits r P := by positivity
  by_cases hg : u.lamps = v.lamps
  · by_cases hob : OneBit u.chart v.chart u.reports v.reports ∨ u = v
    · obtain ⟨hupd, hinv, hpos, hbits⟩ := step_same (σ := σ) (rep := rep) (typ := typ)
        hε0.le hε1 hz1 hz2 hg hob
      refine ⟨hinv, hinv.1, hpos, hbits.trans ?_⟩
      rw [hupd]
      rcases hob with hob | rfl
      · have huv : u ≠ v := by rintro rfl; exact not_oneBit_self _ _ hob
        obtain ⟨hθ, a, k, hk⟩ := hob
        have hd := disc_flip_le z.reports u.reports a k
        rw [← hk] at hd
        have hc : cost σ rep typ cf cb cS cl u v = cf :=
          cost_of_oneBit hg ⟨hθ, a, k, hk⟩
        simp only [charge, huv, ↓reduceIte, hc]
        nlinarith
      · simp only [charge, ↓reduceIte]
        linarith
    · push Not at hob
      obtain ⟨hob, huv⟩ := hob
      have hdisc : disc (upd z u v).reports v.reports ≤ disc z.reports u.reports := by
        have e : (upd z u v).reports = refresh u.chart v.chart u.reports v.reports z.reports := by
          simp only [upd, hg, hob, ↓reduceIte]
        rw [e]
        exact disc_refresh_le _ _ _ _ _
      by_cases ha : ∃ a, AgreeOff a u.chart v.chart u.reports v.reports
      · obtain ⟨a, ha⟩ := ha
        obtain ⟨hinv, hpos, hbits⟩ := step_batch (σ := σ) (rep := rep) (typ := typ)
          hε0.le hε1 hz1 hz2 hg hob huv ha
        refine ⟨hinv, hinv.1, hpos, hbits.trans ?_⟩
        have hc : cost σ rep typ cf cb cS cl u v = cb := by
          unfold cost
          simp only [hg, hob, ↓reduceIte,
            show ∃ a, AgreeOff a u.chart v.chart u.reports v.reports from ⟨a, ha⟩]
        simp only [charge, huv, ↓reduceIte, hc]
        have h1 := hb a
        have : (0 : ℝ) ≤ r a := Nat.cast_nonneg _
        have hcb : 0 < cb := by
          by_contra h
          push Not at h
          nlinarith
        have := mul_le_mul_of_nonneg_left hdisc hcf0
        nlinarith
      · obtain ⟨hinv, hpos, hbits⟩ := step_full (σ := σ) (rep := rep) (typ := typ)
          hε0.le hε1 hz1 hg hob huv
        refine ⟨hinv, hinv.1, hpos, hbits.trans ?_⟩
        have hc : cost σ rep typ cf cb cS cl u v = cS := by
          unfold cost
          simp only [hg, hob, ha, ↓reduceIte]
        simp only [charge, huv, ↓reduceIte, hc]
        have : (0 : ℝ) ≤ P * logb 2 (Fintype.card ι) := mul_nonneg (Nat.cast_nonneg _) hlb2
        have : (0 : ℝ) ≤ nbits r P := Nat.cast_nonneg _
        have hcS : 0 < cS := by
          by_contra h
          push Not at h
          nlinarith
        have := mul_le_mul_of_nonneg_left hdisc hcf0
        nlinarith
  · have huv : Adj u v := hadj.resolve_left fun h => hg (h ▸ rfl)
    have huv' : u ≠ v := fun h => hg (h ▸ rfl)
    obtain ⟨hupd, hpos, hbits⟩ := step_lamp (σ := σ) (rep := rep) (typ := typ)
      hcf hz1 hz2 hg huv
    refine ⟨by rw [hupd]; exact ⟨rfl, rfl⟩, by rw [hupd], hpos, hbits.trans ?_⟩
    rw [hupd, disc_self, mul_zero, sub_zero]
    have hW := logb_nat_nonneg (Fintype.card (Batch n r 0))
    simp only [charge, huv', ↓reduceIte]
    unfold cost
    simp only [hg, ↓reduceIte]
    split_ifs with hc
    · have := hl _ _ hc.2.2.1
      have := logb_nat_nonneg (list σ rep u.chart u.reports).card
      nlinarith
    · nlinarith

end Rate

end Cslib.Probability.LampChart
