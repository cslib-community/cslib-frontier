/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short Point-List Decomposition of Bounded-Width CNFs

This module formalizes the short-description CNF point-list decomposition of
[Li and Zhong][LiZhong2026AC0] (`TR26-261` / `arXiv:2610.27127`):

> For every `m ≥ 1`, `b ≥ 1`, and integer parameter `C ≥ 2`, every width-`b` CNF `H` on `m`
> variables can be written as an exact disjoint union of at most
> `∑_{j ≤ ⌊m / C⌋} C(m, j) · 2 ^ j` sets of the form `cl_b(A_i)`, where each list `A_i` consists
> of satisfying assignments of `H` with `1 ≤ |A_i| ≤ 2 ^ (C * b) * (b * (log₂(2m + 1) + 1) + 1)`.
> In particular, for every `ε > 0`, there is `K > 0` depending only on `ε` such that every
> width-`b` CNF on `m ≥ 1` variables is an exact disjoint union of at most `2 ^ (ε * m)` sets
> `cl_b(A_i)` with `|A_i| ≤ 2 ^ (K * b) * log(m + 2)`.

## Proof overview

1. **Width-`b` CNF closure** (`widthClosure`): for `A : Finset (BitString m)`, `widthClosure b A`
   (`cl_b(A)`) consists of all strings `x : BitString m` whose projection to every set `U` of at
   most `b` coordinates agrees with some `a ∈ A`. Every width-`b` CNF `H` satisfies
   `A ⊆ Sat(H) → cl_b(A) ⊆ Sat(H)`.
2. **Splitting tree (`splitLeaves`)**: starting at `(Sat(H), empty)`, while there exists a
   partial assignment `ρ` of support size `≤ b` with `0 < |S ∩ [ρ]| < 2 ^ (-C * b) * |S|`, split
   `S` into the *true child* `(S ∩ [ρ], merge τ ρ)` and the *false child* `(S \ [ρ], τ)`. Both
   children remain width-`b` CNFs strictly smaller than `S`.
3. **Leaf-count injection**: every true branch shrinks `|S|` by more than `2 ^ (C * b)` while
   fixing at most `b` coordinates in `τ`, so every leaf `τ` has `|τ.support| ≤ ⌊m / C⌋`. Moreover,
   distinct leaves receive distinct partial assignments `τ`: at their lowest common split `ρ`, the
   true-branch leaf extends `ρ` whereas every assignment in the false-branch leaf disagrees with
   `ρ`. Hence the leaf count is bounded by `∑_{j ≤ ⌊m / C⌋} C(m, j) · 2 ^ j ≤ (8 * C) ^ (m / C)`.
4. **Short point list at each leaf**: at a leaf `S`, every satisfiable width-`≤ b` partial
   assignment `ρ` satisfies `|S ∩ [ρ]| / |S| ≥ 2 ^ (-C * b)`. Averaging over all `t`-tuples in
   `Fin t → S` with `t = 2 ^ (C * b) * (b * (Nat.log 2 (2 * m + 1) + 1) + 1)` yields a list
   `A ⊆ S` of size `1 ≤ |A| ≤ t` hitting every satisfiable width-`≤ b` pattern, so `cl_b(A) = S`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.widthClosure`: width-`b` CNF closure `cl_b(A)` of a
  finite set of assignments `A : Finset (BitString m)`.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.widthClosure_subset_of_cnf`: `A ⊆ Sat(H)` implies
  `cl_b(A) ⊆ Sat(H)` for every width-`b` CNF `H`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_pointList_partition`: quantitative exact
  disjoint point-list partition ([Li and Zhong][LiZhong2026AC0]).
* `Cslib.Circuits.Boolean.AC0ShortPointList.sum_choose_mul_two_pow_le`: elementary binomial bound
  `∑_{j ≤ ⌊m / C⌋} C(m, j) · 2 ^ j ≤ (8 * C) ^ (m / C)`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_pointList_partition_eps`: fixed-`ε` exact
  disjoint point-list partition ([Li and Zhong][LiZhong2026AC0]).

## References

* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026AC0]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Cslib.Logic.PL Finset

/-! ### Width-`b` CNF closure `cl_b(A)` -/

/-- The **width-`b` CNF closure** `cl_b(A)` of a finite set of assignments
`A : Finset (BitString m)` ([Li and Zhong][LiZhong2026AC0]): `x ∈ widthClosure b A`
iff every restriction of `x` to at most `b` coordinates matches some point `a ∈ A`. -/
@[expose] def widthClosure {m : ℕ} (b : ℕ) (A : Finset (BitString m)) : Finset (BitString m) :=
  univ.filter fun x => ∀ U : Finset (Fin m), #U ≤ b → ∃ a ∈ A, ∀ i ∈ U, x i = a i

theorem mem_widthClosure_iff {m b : ℕ} {A : Finset (BitString m)} {x : BitString m} :
    x ∈ widthClosure b A ↔ ∀ U : Finset (Fin m), #U ≤ b → ∃ a ∈ A, ∀ i ∈ U, x i = a i := by
  simp only [widthClosure, mem_filter, mem_univ, true_and]

theorem subset_widthClosure {m : ℕ} (b : ℕ) (A : Finset (BitString m)) :
    A ⊆ widthClosure b A := by
  intro a ha
  rw [mem_widthClosure_iff]
  exact fun _ _ => ⟨a, ha, fun _ _ => rfl⟩

theorem mem_widthClosure_iff_partialAssignment {m b : ℕ} {A : Finset (BitString m)}
    {x : BitString m} :
    x ∈ widthClosure b A ↔
      ∀ ρ : PartialAssignment (Fin m), #ρ.support ≤ b → ρ.Agrees x → ∃ a ∈ A, ρ.Agrees a := by
  rw [mem_widthClosure_iff]
  constructor
  · intro h ρ hcard hag
    obtain ⟨a, haA, haeq⟩ := h ρ.support hcard
    refine ⟨a, haA, fun i v hiv => ?_⟩
    have hi : i ∈ ρ.support := PartialAssignment.mem_support.2 (by simp [hiv])
    rw [← haeq i hi]
    exact hag i v hiv
  · intro h U hU
    let ρ : PartialAssignment (Fin m) := fun i => if i ∈ U then some (x i) else none
    have hsupp : ρ.support = U := by
      ext i
      by_cases hi : i ∈ U <;> simp [ρ, hi]
    have hag : ρ.Agrees x := by
      intro i v hiv
      by_cases hi : i ∈ U
      · simp only [ρ, hi, ↓reduceIte, Option.some.injEq] at hiv
        exact hiv
      · simp [ρ, hi] at hiv
    obtain ⟨a, haA, haag⟩ := h ρ (hsupp ▸ hU) hag
    refine ⟨a, haA, fun i hi => ?_⟩
    exact (haag i (x i) (by simp [ρ, hi])).symm

/-- If `H` is a width-`b` CNF and every point of `A` satisfies `H`, then every point of
`widthClosure b A` satisfies `H`. -/
theorem widthClosure_subset_of_cnf {m b : ℕ} {H : CNF (Fin m)} (hH : ∀ c ∈ H, c.length ≤ b)
    {A : Finset (BitString m)} (hA : ∀ a ∈ A, H.eval a = true) {x : BitString m}
    (hx : x ∈ widthClosure b A) : H.eval x = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rw [Clause.eval_eq_true_iff]
  let U : Finset (Fin m) := (c.map Prod.fst).toFinset
  have hU : #U ≤ b :=
    (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hH c hc)
  obtain ⟨a, haA, haeq⟩ := (mem_widthClosure_iff.1 hx) U hU
  have hac : c.eval a = true := (CNF.eval_eq_true_iff a H).1 (hA a haA) c hc
  obtain ⟨l, hlc, hal⟩ := (Clause.eval_eq_true_iff a c).1 hac
  refine ⟨l, hlc, ?_⟩
  have hlU : l.1 ∈ U := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hlc, rfl⟩)
  rw [haeq l.1 hlU, hal]

/-! ### Internal CNF-set closure properties under partial assignments -/

private def IsWidthCNF {m : ℕ} (b : ℕ) (S : Finset (BitString m)) : Prop :=
  ∃ H : CNF (Fin m), (∀ c ∈ H, c.length ≤ b) ∧ ∀ x : BitString m, x ∈ S ↔ H.eval x = true

private theorem isWidthCNF_satSet {m b : ℕ} {H : CNF (Fin m)} (hH : ∀ c ∈ H, c.length ≤ b) :
    IsWidthCNF b (univ.filter fun x => H.eval x = true) :=
  ⟨H, hH, fun x => by simp only [mem_filter, mem_univ, true_and]⟩

private theorem agrees_iff_forall_mem_support {m : ℕ} {ρ : PartialAssignment (Fin m)}
    {x : BitString m} :
    ρ.Agrees x ↔ ∀ i ∈ ρ.support, x i = (ρ i).getD false := by
  refine ⟨fun hag i hi => ?_, fun h i v hiv => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (PartialAssignment.mem_support.1 hi)
    simpa only [hv, Option.getD_some] using hag i v hv
  · simpa only [hiv, Option.getD_some] using
      h i (PartialAssignment.mem_support.2 (by simp [hiv]))

private theorem isWidthCNF_filter_agrees {m b : ℕ} (hb : 1 ≤ b) {S : Finset (BitString m)}
    (hS : IsWidthCNF b S) (ρ : PartialAssignment (Fin m)) :
    IsWidthCNF b (S.filter fun x => ρ.Agrees x) := by
  obtain ⟨H, hH, hmem⟩ := hS
  refine ⟨H ++ ρ.support.toList.map (fun i => [(i, (ρ i).getD false)]), fun c hc => ?_,
    fun x => ?_⟩
  · rcases List.mem_append.1 hc with hcH | hcU
    · exact hH c hcH
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hcU
      simpa using hb
  · simp only [mem_filter, hmem, agrees_iff_forall_mem_support, CNF.eval_append, Bool.and_eq_true,
      CNF.eval_map_eq_true_iff, mem_toList, Clause.eval_eq_true_iff, List.mem_singleton,
      exists_eq_left]

private theorem isWidthCNF_filter_not_agrees {m b : ℕ} {S : Finset (BitString m)}
    (hS : IsWidthCNF b S) {ρ : PartialAssignment (Fin m)} (hρ : #ρ.support ≤ b) :
    IsWidthCNF b (S.filter fun x => ¬ ρ.Agrees x) := by
  obtain ⟨H, hH, hmem⟩ := hS
  refine ⟨(ρ.support.toList.map fun i => (i, !((ρ i).getD false))) :: H, fun c hc => ?_,
    fun x => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hcH
    · simpa only [List.length_map, Finset.length_toList] using hρ
    · exact hH c hcH
  · rw [mem_filter, hmem, CNF.eval_cons, Bool.and_eq_true, and_comm]
    refine and_congr_left fun _ => ?_
    simp only [agrees_iff_forall_mem_support, not_forall, Clause.eval_eq_true_iff, List.mem_map,
      mem_toList]
    constructor
    · rintro ⟨i, hi, hne⟩
      refine ⟨(i, !((ρ i).getD false)), ⟨i, hi, rfl⟩, ?_⟩
      cases hx : x i <;> cases hget : (ρ i).getD false <;> simp_all
    · rintro ⟨_, ⟨i, hi, rfl⟩, hxl⟩
      refine ⟨i, hi, ?_⟩
      cases hx : x i <;> cases hget : (ρ i).getD false <;> simp_all

private theorem widthClosure_eq_of_hits {m b : ℕ} {S A : Finset (BitString m)}
    (hS : IsWidthCNF b S) (hAS : A ⊆ S)
    (hhit : ∀ ρ : PartialAssignment (Fin m), #ρ.support ≤ b →
      (∃ x ∈ S, ρ.Agrees x) → ∃ a ∈ A, ρ.Agrees a) :
    widthClosure b A = S := by
  obtain ⟨H, hH, hmem⟩ := hS
  ext x
  constructor
  · intro hx
    exact (hmem x).2 (widthClosure_subset_of_cnf hH (fun a ha => (hmem a).1 (hAS ha)) hx)
  · intro hx
    rw [mem_widthClosure_iff_partialAssignment]
    exact fun ρ hρ hag => hhit ρ hρ ⟨x, hx, hag⟩

/-! ### Counting partial assignments by support size -/

private theorem choose_le_pow_self (m j : ℕ) : m.choose j ≤ m ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_succ_right_eq m j
    have h2 : (m - j) * m.choose j ≤ m * m ^ j :=
      Nat.mul_le_mul (Nat.sub_le m j) ih
    have h3 : m.choose (j + 1) * (j + 1) ≤ m ^ (j + 1) := by
      rw [h1, pow_succ', mul_comm]
      exact h2
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans h3

private theorem card_partialAssignment_support_eq {m : ℕ} (j : ℕ) :
    #(univ.filter fun ρ : PartialAssignment (Fin m) => #ρ.support = j) = m.choose j * 2 ^ j := by
  by_cases hj : j ≤ m
  · have heq : (univ.filter fun ρ : PartialAssignment (Fin m) => #ρ.support = j) =
        PartialAssignment.withFree (Fin m) (m - j) := by
      ext ρ
      simp only [mem_filter, mem_univ, true_and, PartialAssignment.mem_withFree]
      have hcomp : #ρ.support + #ρ.free = m := by
        rw [← PartialAssignment.compl_support, card_add_card_compl, Fintype.card_fin]
      omega
    rw [heq, PartialAssignment.card_withFree, Fintype.card_fin, Nat.choose_symm hj,
      Nat.sub_sub_self hj]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, card_eq_zero, eq_empty_iff_forall_notMem]
    intro ρ hρ
    have h1 : #ρ.support ≤ m := (card_le_univ _).trans (by rw [Fintype.card_fin])
    have h2 : #ρ.support = j := (mem_filter.1 hρ).2
    omega

private theorem card_partialAssignment_support_le {m : ℕ} (k : ℕ) :
    #(univ.filter fun ρ : PartialAssignment (Fin m) => #ρ.support ≤ k) =
      ∑ j ∈ range (k + 1), m.choose j * 2 ^ j := by
  rw [card_eq_sum_card_fiberwise (f := fun ρ : PartialAssignment (Fin m) => #ρ.support)
    (t := range (k + 1)) (fun ρ hρ => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hρ).2))]
  refine sum_congr rfl fun j hj => ?_
  have hfilt : ((univ.filter fun ρ : PartialAssignment (Fin m) => #ρ.support ≤ k).filter
      fun ρ => #ρ.support = j) =
      (univ.filter fun ρ : PartialAssignment (Fin m) => #ρ.support = j) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [hfilt, card_partialAssignment_support_eq j]

private theorem card_partialAssignment_support_le_pow {m b : ℕ} :
    #(univ.filter fun ρ : PartialAssignment (Fin m) => #ρ.support ≤ b) ≤ (2 * m + 1) ^ b := by
  rw [card_partialAssignment_support_le b]
  calc ∑ j ∈ range (b + 1), m.choose j * 2 ^ j
      ≤ ∑ j ∈ range (b + 1), (2 * m) ^ j * 1 ^ (b - j) * b.choose j := by
        refine sum_le_sum fun j hj => ?_
        have hjb : j ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have hch : m.choose j ≤ m ^ j := choose_le_pow_self m j
        have hbc : 1 ≤ b.choose j := Nat.choose_pos hjb
        rw [one_pow, mul_one, mul_pow]
        calc m.choose j * 2 ^ j
            ≤ m ^ j * 2 ^ j := Nat.mul_le_mul_right _ hch
          _ = 2 ^ j * m ^ j := mul_comm _ _
          _ ≤ 2 ^ j * m ^ j * b.choose j := Nat.le_mul_of_pos_right _ hbc
    _ = (2 * m + 1) ^ b := (add_pow (2 * m) 1 b).symm

/-! ### Probabilistic existence of a short point list at a leaf -/

private theorem card_bad_miss_le {m t M : ℕ} (hM : 1 ≤ M)
    {S : Finset (BitString m)} {ρ : PartialAssignment (Fin m)}
    (hdense : S.card ≤ (S.filter fun x => ρ.Agrees x).card * M) :
    (#(univ.filter fun f : Fin t → S => ∀ r : Fin t, ¬ ρ.Agrees (f r).val) : ℝ) ≤
      (1 - (M : ℝ)⁻¹) ^ t * ((S.card : ℝ) ^ t) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let miss : Finset S := univ.filter fun x : S => ¬ ρ.Agrees x.val
  have hbad_eq : (univ.filter fun f : Fin t → S => ∀ r : Fin t, ¬ ρ.Agrees (f r).val) =
      Fintype.piFinset fun _ : Fin t => miss := by
    ext f
    simp only [miss, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  have hcard_bad : #(univ.filter fun f : Fin t → S => ∀ r : Fin t, ¬ ρ.Agrees (f r).val) =
      (#miss) ^ t := by
    rw [hbad_eq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hmiss_card : #miss + #(S.filter fun x => ρ.Agrees x) = S.card := by
    have h1 : #(univ.filter fun x : S => ρ.Agrees x.val) =
        #(S.filter fun x => ρ.Agrees x) := by
      refine card_bij (fun x _ => x.val) (fun x hx => mem_filter.2 ⟨x.property,
          (mem_filter.1 hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
      exact ⟨⟨x, (mem_filter.1 hx).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩, rfl⟩
    rw [← h1]
    have hadd := card_filter_add_card_filter_not (s := (univ : Finset S))
      (fun x : S => ρ.Agrees x.val)
    rw [card_univ, Fintype.card_coe] at hadd
    linarith
  have hdensR : (S.card : ℝ) ≤ ((S.filter fun x => ρ.Agrees x).card : ℝ) * (M : ℝ) := by
    exact_mod_cast hdense
  have hmiss_le : (#miss : ℝ) ≤ (1 - (M : ℝ)⁻¹) * (S.card : ℝ) := by
    have hmissR : (#miss : ℝ) + ((S.filter fun x => ρ.Agrees x).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hmiss_card
    have hhit_ge : (M : ℝ)⁻¹ * (S.card : ℝ) ≤ ((S.filter fun x => ρ.Agrees x).card : ℝ) := by
      rw [inv_mul_le_iff₀ hMpos, mul_comm]
      exact hdensR
    linarith
  have hmiss_nn : (0 : ℝ) ≤ #miss := Nat.cast_nonneg _
  rw [hcard_bad, Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ hmiss_nn hmiss_le t

private theorem pow_mul_one_sub_inv_pow_lt_one {m b M : ℕ} (hM : 1 ≤ M) :
    ((2 * m + 1 : ℕ) : ℝ) ^ b *
      (1 - (M : ℝ)⁻¹) ^ (M * (b * (Nat.log 2 (2 * m + 1) + 1) + 1)) < 1 := by
  let t : ℕ := M * (b * (Nat.log 2 (2 * m + 1) + 1) + 1)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have h1m_nn : (0 : ℝ) ≤ 1 - (M : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM))
  have h1m_exp : (1 - (M : ℝ)⁻¹) ^ t ≤ Real.exp (-(t : ℝ) / (M : ℝ)) := by
    have hle : 1 - (M : ℝ)⁻¹ ≤ Real.exp (-(M : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp (-(M : ℝ)⁻¹)]
    calc (1 - (M : ℝ)⁻¹) ^ t
        ≤ (Real.exp (-(M : ℝ)⁻¹)) ^ t := pow_le_pow_left₀ h1m_nn hle t
      _ = Real.exp ((t : ℝ) * (-(M : ℝ)⁻¹)) := (Real.exp_natCast_mul t _).symm
      _ = Real.exp (-(t : ℝ) / (M : ℝ)) := by congr 1; ring
  have hdiv : (t : ℝ) / (M : ℝ) = (b : ℝ) * ((Nat.log 2 (2 * m + 1) : ℝ) + 1) + 1 := by
    dsimp only [t]
    push_cast
    field_simp [hMpos.ne']
  have hlog_lt : Real.log ((2 * m + 1 : ℕ) : ℝ) < (Nat.log 2 (2 * m + 1) : ℝ) + 1 := by
    have hlt_nat : 2 * m + 1 < 2 ^ (Nat.log 2 (2 * m + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (2 * m + 1)
    have hlt_real : ((2 * m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (2 * m + 1) + 1) := by
      exact_mod_cast hlt_nat
    have hpos_m : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    calc Real.log ((2 * m + 1 : ℕ) : ℝ)
        < Real.log ((2 : ℝ) ^ (Nat.log 2 (2 * m + 1) + 1)) := Real.log_lt_log hpos_m hlt_real
      _ = ((Nat.log 2 (2 * m + 1) : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]
          push_cast
          rfl
      _ < ((Nat.log 2 (2 * m + 1) : ℝ) + 1) * 1 :=
          mul_lt_mul_of_pos_left hlog2 (by positivity)
      _ = (Nat.log 2 (2 * m + 1) : ℝ) + 1 := mul_one _
  have hexp_lt : (b : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ) < (t : ℝ) / (M : ℝ) := by
    rw [hdiv]
    nlinarith
  have hpow_eq : ((2 * m + 1 : ℕ) : ℝ) ^ b =
      Real.exp ((b : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ)) := by
    have hpos_m : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.exp_natCast_mul, Real.exp_log hpos_m]
  calc ((2 * m + 1 : ℕ) : ℝ) ^ b * (1 - (M : ℝ)⁻¹) ^ t
      ≤ Real.exp ((b : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ)) * Real.exp (-(t : ℝ) / (M : ℝ)) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left h1m_exp (by positivity)
    _ = Real.exp ((b : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ) - (t : ℝ) / (M : ℝ)) := by
        rw [← Real.exp_add]
        ring_nf
    _ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

private theorem exists_short_pointList_of_dense {m b M : ℕ} (hM : 1 ≤ M)
    {S : Finset (BitString m)} (hSne : S.Nonempty) (hS : IsWidthCNF b S)
    (hdense : ∀ ρ : PartialAssignment (Fin m), #ρ.support ≤ b →
      (S.filter fun x => ρ.Agrees x).Nonempty → S.card ≤ (S.filter fun x => ρ.Agrees x).card * M) :
    ∃ A : Finset (BitString m),
      A ⊆ S ∧ 1 ≤ #A ∧ #A ≤ M * (b * (Nat.log 2 (2 * m + 1) + 1) + 1) ∧ widthClosure b A = S := by
  let t : ℕ := M * (b * (Nat.log 2 (2 * m + 1) + 1) + 1)
  have ht_pos : 0 < t := Nat.mul_pos hM (Nat.succ_pos _)
  let P : Finset (PartialAssignment (Fin m)) :=
    univ.filter fun ρ => #ρ.support ≤ b ∧ (S.filter fun x => ρ.Agrees x).Nonempty
  have hP_card : #P ≤ (2 * m + 1) ^ b :=
    (card_le_card fun ρ hρ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρ).2.1⟩).trans
      card_partialAssignment_support_le_pow
  let bad (ρ : PartialAssignment (Fin m)) : Finset (Fin t → S) :=
    univ.filter fun f => ∀ r : Fin t, ¬ ρ.Agrees (f r).val
  have hbad_card (ρ : PartialAssignment (Fin m)) (hρ : ρ ∈ P) :
      (#(bad ρ) : ℝ) ≤ (1 - (M : ℝ)⁻¹) ^ t * ((S.card : ℝ) ^ t) :=
    card_bad_miss_le hM (hdense ρ (mem_filter.1 hρ).2.1 (mem_filter.1 hρ).2.2)
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hSne.card_pos
  have hpow_lt : ((2 * m + 1 : ℕ) : ℝ) ^ b * (1 - (M : ℝ)⁻¹) ^ t < 1 :=
    pow_mul_one_sub_inv_pow_lt_one hM
  have h1m_nn : (0 : ℝ) ≤ 1 - (M : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM))
  have hlt_total : #(P.biUnion bad) < #(univ : Finset (Fin t → S)) := by
    have hR : (#(P.biUnion bad) : ℝ) < (#(univ : Finset (Fin t → S)) : ℝ) := by
      have htot : (#(univ : Finset (Fin t → S)) : ℝ) = (S.card : ℝ) ^ t := by
        rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
      rw [htot]
      calc (#(P.biUnion bad) : ℝ)
          ≤ (∑ ρ ∈ P, #(bad ρ) : ℕ) := by exact_mod_cast card_biUnion_le
        _ = ∑ ρ ∈ P, (#(bad ρ) : ℝ) := by push_cast; rfl
        _ ≤ ∑ _ρ ∈ P, (1 - (M : ℝ)⁻¹) ^ t * (S.card : ℝ) ^ t := sum_le_sum hbad_card
        _ = (#P : ℝ) * ((1 - (M : ℝ)⁻¹) ^ t * (S.card : ℝ) ^ t) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 * m + 1 : ℕ) : ℝ) ^ b * ((1 - (M : ℝ)⁻¹) ^ t * (S.card : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card) (by positivity)
        _ = (((2 * m + 1 : ℕ) : ℝ) ^ b * (1 - (M : ℝ)⁻¹) ^ t) * (S.card : ℝ) ^ t := by ring
        _ < 1 * (S.card : ℝ) ^ t := mul_lt_mul_of_pos_right hpow_lt (by positivity)
        _ = (S.card : ℝ) ^ t := one_mul _
    exact_mod_cast hR
  obtain ⟨f, -, hf_not⟩ := exists_mem_notMem_of_card_lt_card hlt_total
  let A : Finset (BitString m) := univ.image fun r : Fin t => (f r).val
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, -, rfl⟩ := mem_image.1 ha
    exact (f r).property
  · exact Finset.card_pos.2 ⟨(f ⟨0, ht_pos⟩).val, mem_image.2 ⟨⟨0, ht_pos⟩, mem_univ _, rfl⟩⟩
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  · refine widthClosure_eq_of_hits hS (fun a ha => ?_) (fun ρ hρ ⟨x, hxS, hxag⟩ => ?_)
    · obtain ⟨r, -, rfl⟩ := mem_image.1 ha
      exact (f r).property
    · have hρP : ρ ∈ P := mem_filter.2 ⟨mem_univ _, hρ, ⟨x, mem_filter.2 ⟨hxS, hxag⟩⟩⟩
      have hnot_bad : f ∉ bad ρ := fun h => hf_not (mem_biUnion.2 ⟨ρ, hρP, h⟩)
      simp only [bad, mem_filter, mem_univ, true_and] at hnot_bad
      push Not at hnot_bad
      obtain ⟨r, hr⟩ := hnot_bad
      exact ⟨(f r).val, mem_image.2 ⟨r, mem_univ _, rfl⟩, hr⟩

/-! ### Splitting tree and LCA injectivity of `τ` -/

/-- Merge two partial assignments, keeping fixed values of `τ` and adding fixed values of `ρ`. -/
@[expose] def mergePA {m : ℕ} (τ ρ : PartialAssignment (Fin m)) : PartialAssignment (Fin m) :=
  fun i => match τ i with
    | some v => some v
    | none => ρ i

private theorem mergePA_extends_left {m : ℕ} (τ ρ : PartialAssignment (Fin m)) :
    (mergePA τ ρ).Extends τ := by
  intro i v hv
  simp [mergePA, hv]

private theorem mergePA_extends_right {m : ℕ} {τ ρ : PartialAssignment (Fin m)}
    {x : BitString m} (hτ : τ.Agrees x) (hρ : ρ.Agrees x) :
    (mergePA τ ρ).Extends ρ := by
  intro i v hv
  cases hτi : τ i with
  | none => simp [mergePA, hτi, hv]
  | some w =>
    have hwx : x i = w := hτ i w hτi
    have hvx : x i = v := hρ i v hv
    simp [mergePA, hτi, hwx.symm.trans hvx]

private theorem agrees_mergePA {m : ℕ} {τ ρ : PartialAssignment (Fin m)} {x : BitString m}
    (hτ : τ.Agrees x) (hρ : ρ.Agrees x) : (mergePA τ ρ).Agrees x := by
  intro i v hv
  cases hτi : τ i with
  | none =>
    simp only [mergePA, hτi] at hv
    exact hρ i v hv
  | some w =>
    simp only [mergePA, hτi, Option.some.injEq] at hv
    exact (hτ i w hτi).trans hv

private theorem support_mergePA_subset {m : ℕ} (τ ρ : PartialAssignment (Fin m)) :
    (mergePA τ ρ).support ⊆ τ.support ∪ ρ.support := by
  intro i hi
  rw [PartialAssignment.mem_support] at hi
  rw [mem_union, PartialAssignment.mem_support, PartialAssignment.mem_support]
  cases hτi : τ i with
  | none =>
    simp only [mergePA, hτi] at hi
    exact Or.inr hi
  | some w => exact Or.inl (by simp)

private theorem agrees_of_extends {m : ℕ} {τ' τ : PartialAssignment (Fin m)} {x : BitString m}
    (hext : τ'.Extends τ) (hag : τ'.Agrees x) : τ.Agrees x :=
  fun i v hv => hag i v (hext i v hv)

private theorem extends_trans {m : ℕ} {τ₂ τ₁ τ₀ : PartialAssignment (Fin m)}
    (h21 : τ₂.Extends τ₁) (h10 : τ₁.Extends τ₀) : τ₂.Extends τ₀ :=
  fun i v hv => h21 i v (h10 i v hv)

private theorem extends_refl {m : ℕ} (τ : PartialAssignment (Fin m)) : τ.Extends τ :=
  fun _ _ hv => hv

private theorem merge_dense_leaves {m b C : ℕ} {S : Finset (BitString m)}
    {τ ρ : PartialAssignment (Fin m)} (hτ_ag : ∀ x ∈ S, τ.Agrees x)
    {x0 : BitString m} (hx0 : x0 ∈ S.filter fun x => ρ.Agrees x)
    {LT LF : List (Finset (BitString m) × PartialAssignment (Fin m))}
    (hLT_inv : ∀ p ∈ LT, p.1.Nonempty ∧ IsWidthCNF b p.1 ∧ (∀ x ∈ p.1, p.2.Agrees x) ∧
      p.2.Extends (mergePA τ ρ) ∧ #p.2.support ≤ m / C ∧
      ∀ ρ' : PartialAssignment (Fin m), #ρ'.support ≤ b →
        (p.1.filter fun x => ρ'.Agrees x).Nonempty →
        p.1.card ≤ (p.1.filter fun x => ρ'.Agrees x).card * 2 ^ (C * b))
    (hLT_nodup : (LT.map Prod.snd).Nodup)
    (hLT_disj : LT.Pairwise (fun p q => Disjoint p.1 q.1))
    (hLT_cov : ∀ x : BitString m, x ∈ S.filter (fun x => ρ.Agrees x) ↔ ∃ p ∈ LT, x ∈ p.1)
    (hLF_inv : ∀ p ∈ LF, p.1.Nonempty ∧ IsWidthCNF b p.1 ∧ (∀ x ∈ p.1, p.2.Agrees x) ∧
      p.2.Extends τ ∧ #p.2.support ≤ m / C ∧
      ∀ ρ' : PartialAssignment (Fin m), #ρ'.support ≤ b →
        (p.1.filter fun x => ρ'.Agrees x).Nonempty →
        p.1.card ≤ (p.1.filter fun x => ρ'.Agrees x).card * 2 ^ (C * b))
    (hLF_nodup : (LF.map Prod.snd).Nodup)
    (hLF_disj : LF.Pairwise (fun p q => Disjoint p.1 q.1))
    (hLF_cov : ∀ x : BitString m, x ∈ S.filter (fun x => ¬ ρ.Agrees x) ↔ ∃ p ∈ LF, x ∈ p.1) :
    (∀ p ∈ LT ++ LF, p.1.Nonempty ∧ IsWidthCNF b p.1 ∧ (∀ x ∈ p.1, p.2.Agrees x) ∧
      p.2.Extends τ ∧ #p.2.support ≤ m / C ∧
      ∀ ρ' : PartialAssignment (Fin m), #ρ'.support ≤ b →
        (p.1.filter fun x => ρ'.Agrees x).Nonempty →
        p.1.card ≤ (p.1.filter fun x => ρ'.Agrees x).card * 2 ^ (C * b)) ∧
    ((LT ++ LF).map Prod.snd).Nodup ∧
    (LT ++ LF).Pairwise (fun p q => Disjoint p.1 q.1) ∧
    ∀ x : BitString m, x ∈ S ↔ ∃ p ∈ LT ++ LF, x ∈ p.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hpT | hpF
    · obtain ⟨hne, hcnf, hag, hext, hsupp, hden⟩ := hLT_inv p hpT
      exact ⟨hne, hcnf, hag, extends_trans hext (mergePA_extends_left τ ρ), hsupp, hden⟩
    · exact hLF_inv p hpF
  · rw [List.map_append, List.nodup_append]
    refine ⟨hLT_nodup, hLF_nodup, fun τ₁ hτ₁ τ₂ hτ₂ hEq => ?_⟩
    obtain ⟨p, hpT, rfl⟩ := List.mem_map.1 hτ₁
    obtain ⟨q, hqF, rfl⟩ := List.mem_map.1 hτ₂
    have hp_ext_ρ : p.2.Extends ρ :=
      extends_trans (hLT_inv p hpT).2.2.2.1
        (mergePA_extends_right (hτ_ag x0 (mem_filter.1 hx0).1) (mem_filter.1 hx0).2)
    obtain ⟨y, hyq⟩ := (hLF_inv q hqF).1
    have hySF : y ∈ S.filter (fun x => ¬ ρ.Agrees x) := (hLF_cov y).2 ⟨q, hqF, hyq⟩
    have hy_p2 : p.2.Agrees y := hEq.symm ▸ (hLF_inv q hqF).2.2.1 y hyq
    exact (mem_filter.1 hySF).2 (agrees_of_extends hp_ext_ρ hy_p2)
  · rw [List.pairwise_append]
    refine ⟨hLT_disj, hLF_disj, fun p hpT q hqF => Finset.disjoint_left.2 fun x hxP hxQ => ?_⟩
    have hxST := (hLT_cov x).2 ⟨p, hpT, hxP⟩
    have hxSF := (hLF_cov x).2 ⟨q, hqF, hxQ⟩
    exact (mem_filter.1 hxSF).2 (mem_filter.1 hxST).2
  · intro x
    constructor
    · intro hxS
      by_cases hxρ : ρ.Agrees x
      · obtain ⟨p, hpT, hxp⟩ := (hLT_cov x).1 (mem_filter.2 ⟨hxS, hxρ⟩)
        exact ⟨p, List.mem_append_left LF hpT, hxp⟩
      · obtain ⟨q, hqF, hxq⟩ := (hLF_cov x).1 (mem_filter.2 ⟨hxS, hxρ⟩)
        exact ⟨q, List.mem_append_right LT hqF, hxq⟩
    · rintro ⟨p, hp, hxp⟩
      rcases List.mem_append.1 hp with hpT | hpF
      · exact (mem_filter.1 ((hLT_cov x).2 ⟨p, hpT, hxp⟩)).1
      · exact (mem_filter.1 ((hLF_cov x).2 ⟨p, hpF, hxp⟩)).1

/-- Recursive splitting tree of [Li and Zhong][LiZhong2026AC0]: splits any width-`b`
CNF `S` into pairwise-disjoint dense leaves paired with distinct partial assignments `τ` of support
size at most `⌊m / C⌋`. -/
private theorem exists_dense_leaves {m b C : ℕ} (hb : 1 ≤ b) (hC : 1 ≤ C) :
    ∀ (N : ℕ) (S : Finset (BitString m)) (τ : PartialAssignment (Fin m)) (k : ℕ),
      S.card ≤ N →
      IsWidthCNF b S →
      (∀ x ∈ S, τ.Agrees x) →
      #τ.support ≤ k * b →
      S.card * 2 ^ (C * b * k) ≤ 2 ^ m →
      ∃ L : List (Finset (BitString m) × PartialAssignment (Fin m)),
        (∀ p ∈ L, p.1.Nonempty ∧ IsWidthCNF b p.1 ∧ (∀ x ∈ p.1, p.2.Agrees x) ∧
          p.2.Extends τ ∧ #p.2.support ≤ m / C ∧
          ∀ ρ : PartialAssignment (Fin m), #ρ.support ≤ b →
            (p.1.filter fun x => ρ.Agrees x).Nonempty →
            p.1.card ≤ (p.1.filter fun x => ρ.Agrees x).card * 2 ^ (C * b)) ∧
        (L.map Prod.snd).Nodup ∧
        L.Pairwise (fun p q => Disjoint p.1 q.1) ∧
        ∀ x : BitString m, x ∈ S ↔ ∃ p ∈ L, x ∈ p.1 := by
  intro N
  induction N with
  | zero =>
    intro S τ k hSN _ _ _ _
    have hS0 : S = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hSN)
    refine ⟨[], by simp, List.nodup_nil, List.Pairwise.nil, fun x => by simp [hS0]⟩
  | succ N ih =>
    intro S τ k hSN hS hτ_ag hτ_card hvol
    by_cases hSne : S.Nonempty
    · by_cases hsplit : ∃ ρ : PartialAssignment (Fin m), #ρ.support ≤ b ∧
          0 < (S.filter fun x => ρ.Agrees x).card ∧
          (S.filter fun x => ρ.Agrees x).card * 2 ^ (C * b) < S.card
      · obtain ⟨ρ, hρb, hpos, hlt⟩ := hsplit
        let ST : Finset (BitString m) := S.filter fun x => ρ.Agrees x
        let SF : Finset (BitString m) := S.filter fun x => ¬ ρ.Agrees x
        have hST_pos : 0 < ST.card := hpos
        obtain ⟨x0, hx0⟩ := card_pos.1 hST_pos
        have hST_lt : ST.card < S.card := by
          have h1 : 1 ≤ 2 ^ (C * b) := Nat.one_le_pow _ _ (by norm_num)
          exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h1) hlt
        have hSF_card : ST.card + SF.card = S.card :=
          card_filter_add_card_filter_not (s := S) (fun x => ρ.Agrees x)
        let τT : PartialAssignment (Fin m) := mergePA τ ρ
        have hτT_card : #τT.support ≤ (k + 1) * b := by
          calc #τT.support
              ≤ #(τ.support ∪ ρ.support) := card_le_card (support_mergePA_subset τ ρ)
            _ ≤ #τ.support + #ρ.support := card_union_le _ _
            _ ≤ k * b + b := Nat.add_le_add hτ_card hρb
            _ = (k + 1) * b := by ring
        have hvolT : ST.card * 2 ^ (C * b * (k + 1)) ≤ 2 ^ m := by
          have hpow : 2 ^ (C * b * (k + 1)) = 2 ^ (C * b) * 2 ^ (C * b * k) := by
            rw [Nat.mul_add, mul_one, add_comm, pow_add]
          rw [hpow, ← mul_assoc]
          exact (Nat.mul_le_mul_right _ hlt.le).trans hvol
        have hvolF : SF.card * 2 ^ (C * b * k) ≤ 2 ^ m :=
          (Nat.mul_le_mul_right _ (by omega : SF.card ≤ S.card)).trans hvol
        obtain ⟨LT, hLT_inv, hLT_nodup, hLT_disj, hLT_cov⟩ := ih ST τT (k + 1) (by omega)
          (isWidthCNF_filter_agrees hb hS ρ)
          (fun x hx => agrees_mergePA (hτ_ag x (mem_filter.1 hx).1) (mem_filter.1 hx).2)
          hτT_card hvolT
        obtain ⟨LF, hLF_inv, hLF_nodup, hLF_disj, hLF_cov⟩ := ih SF τ k (by omega)
          (isWidthCNF_filter_not_agrees hS hρb)
          (fun x hx => hτ_ag x (mem_filter.1 hx).1)
          hτ_card hvolF
        exact ⟨LT ++ LF, merge_dense_leaves hτ_ag hx0 hLT_inv hLT_nodup hLT_disj hLT_cov
          hLF_inv hLF_nodup hLF_disj hLF_cov⟩
      · push Not at hsplit
        have hkb_le : k * b ≤ m / C := by
          have hpow_le : 2 ^ (C * b * k) ≤ 2 ^ m :=
            (Nat.le_mul_of_pos_left _ hSne.card_pos).trans hvol
          have hmul : C * (k * b) ≤ m := by
            have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hpow_le
            linarith
          exact (Nat.le_div_iff_mul_le hC).2 (by linarith)
        refine ⟨[(S, τ)], ?_, List.nodup_singleton _, List.pairwise_singleton _ _, ?_⟩
        · intro p hp
          rw [List.mem_singleton] at hp
          subst hp
          refine ⟨hSne, hS, hτ_ag, extends_refl τ, hτ_card.trans hkb_le, fun ρ hρb hρne => ?_⟩
          exact hsplit ρ hρb hρne.card_pos
        · intro x
          simp only [List.mem_singleton, exists_eq_left]
    · have hS0 : S = ∅ := not_nonempty_iff_eq_empty.1 hSne
      refine ⟨[], by simp, List.nodup_nil, List.Pairwise.nil, fun x => by simp [hS0]⟩

/-! ### Quantitative point-list partition -/

/-- **Quantitative point-list partition** ([Li and Zhong][LiZhong2026AC0]):
for every `m ≥ 1`, `b ≥ 1`, `C ≥ 1`, and every width-`b` CNF `H` on `Fin m`, the satisfying
assignments of `H` partition into a finite family of pairwise-disjoint closures `widthClosure b Aᵢ`
such that:
* the number of pieces is at most `∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j`,
* every point list `Aᵢ` satisfies `1 ≤ #Aᵢ ≤ 2 ^ (C * b) * (b * (Nat.log 2 (2 * m + 1) + 1) + 1)`
  and consists of satisfying assignments of `H`. -/
theorem exists_pointList_partition {m b C : ℕ} (hb : 1 ≤ b) (hC : 1 ≤ C)
    (H : CNF (Fin m)) (hH : ∀ c ∈ H, c.length ≤ b) :
    ∃ (R : ℕ) (A : Fin R → Finset (BitString m)),
      R ≤ ∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j ∧
      (∀ i : Fin R, 1 ≤ #(A i) ∧
        #(A i) ≤ 2 ^ (C * b) * (b * (Nat.log 2 (2 * m + 1) + 1) + 1) ∧
        ∀ a ∈ A i, H.eval a = true) ∧
      (∀ i j : Fin R, i ≠ j → Disjoint (widthClosure b (A i)) (widthClosure b (A j))) ∧
      ∀ x : BitString m, H.eval x = true ↔ ∃ i : Fin R, x ∈ widthClosure b (A i) := by
  let S : Finset (BitString m) := univ.filter fun x => H.eval x = true
  have hScard : S.card ≤ 2 ^ m :=
    (card_le_univ S).trans (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  obtain ⟨L, hL_inv, hL_nodup, hL_disj, hL_cov⟩ :=
    exists_dense_leaves (m := m) (b := b) (C := C) hb hC (2 ^ m) S PartialAssignment.empty 0
      hScard (isWidthCNF_satSet hH) (fun x _ => PartialAssignment.agrees_empty x)
      (by simp) (by simpa using hScard)
  -- Bound `L.length` by the injection `p ↦ p.2` into partial assignments of support `≤ m / C`.
  have hL_len : L.length ≤ ∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j := by
    have hsub : (L.map Prod.snd).toFinset ⊆
        (univ.filter fun τ : PartialAssignment (Fin m) => #τ.support ≤ m / C) := by
      intro τ hτ
      obtain ⟨p, hpL, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hτ)
      exact mem_filter.2 ⟨mem_univ _, (hL_inv p hpL).2.2.2.2.1⟩
    calc L.length
        = (L.map Prod.snd).length := (List.length_map _).symm
      _ = #(L.map Prod.snd).toFinset := (List.toFinset_card_of_nodup hL_nodup).symm
      _ ≤ #(univ.filter fun τ : PartialAssignment (Fin m) => #τ.support ≤ m / C) :=
          card_le_card hsub
      _ = ∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j :=
          card_partialAssignment_support_le (m / C)
  -- At each leaf `i : Fin L.length`, extract a short point list `A i`.
  have hleaf (i : Fin L.length) :
      ∃ A : Finset (BitString m),
        A ⊆ (L.get i).1 ∧ 1 ≤ #A ∧
        #A ≤ 2 ^ (C * b) * (b * (Nat.log 2 (2 * m + 1) + 1) + 1) ∧
        widthClosure b A = (L.get i).1 := by
    have hmem : L.get i ∈ L := List.get_mem L i
    obtain ⟨hne, hcnf, -, -, -, hden⟩ := hL_inv (L.get i) hmem
    exact exists_short_pointList_of_dense (Nat.one_le_pow _ _ (by norm_num)) hne hcnf hden
  choose A hAS hA1 hAcard hAcl using hleaf
  refine ⟨L.length, A, hL_len, fun i => ⟨hA1 i, hAcard i, fun a ha => ?_⟩, ?_, ?_⟩
  · have haS : a ∈ S := (hL_cov a).2 ⟨L.get i, List.get_mem L i, hAS i ha⟩
    exact (mem_filter.1 haS).2
  · intro i j hij
    rw [hAcl i, hAcl j]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_get.1 hL_disj i j hlt
    · exact (List.pairwise_iff_get.1 hL_disj j i hgt).symm
  · intro x
    have hxS : H.eval x = true ↔ x ∈ S := by simp only [S, mem_filter, mem_univ, true_and]
    rw [hxS, hL_cov x]
    constructor
    · rintro ⟨p, hpL, hxp⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hpL
      exact ⟨i, (hAcl i).symm ▸ hxp⟩
    · rintro ⟨i, hxi⟩
      exact ⟨L.get i, List.get_mem L i, (hAcl i) ▸ hxi⟩

/-! ### Elementary exponential bound and `ε`-form point-list decomposition -/

/-- Elementary binomial-theorem upper bound on the number of partial assignments of support at most
`⌊m / C⌋`: `∑_{j ≤ ⌊m / C⌋} C(m, j) · 2 ^ j ≤ ((8 * C : ℝ) ^ (1 / C)) ^ m`. -/
theorem sum_choose_mul_two_pow_le {m C : ℕ} (hC : 1 ≤ C) :
    ((∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j : ℕ) : ℝ) ≤
      ((8 * C : ℝ) ^ ((C : ℝ)⁻¹)) ^ m := by
  have hCpos : (0 : ℝ) < C := Nat.cast_pos.2 hC
  let α : ℝ := (2 * (C : ℝ))⁻¹
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := by
    dsimp only [α]
    rw [inv_le_one_iff₀]
    right
    linarith [show (1 : ℝ) ≤ C by exact_mod_cast hC]
  have hpow_le : ∀ j ∈ range (m / C + 1),
      α ^ ((m : ℝ) / (C : ℝ)) ≤ α ^ j := by
    intro j hj
    have hjle : (j : ℝ) ≤ (m : ℝ) / (C : ℝ) := by
      have hjnat : j ≤ m / C := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hmul : j * C ≤ m := (Nat.le_div_iff_mul_le hC).1 hjnat
      rw [le_div_iff₀ hCpos]
      exact_mod_cast hmul
    rw [← Real.rpow_natCast α j]
    exact Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le hjle
  have hsum_weighted :
      α ^ ((m : ℝ) / (C : ℝ)) * ((∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j : ℕ) : ℝ) ≤
        (1 + 2 * α) ^ m := by
    rw [Nat.cast_sum, Finset.mul_sum]
    calc ∑ j ∈ range (m / C + 1), α ^ ((m : ℝ) / (C : ℝ)) * ((m.choose j * 2 ^ j : ℕ) : ℝ)
        ≤ ∑ j ∈ range (m / C + 1), α ^ j * ((m.choose j * 2 ^ j : ℕ) : ℝ) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hpow_le j hj) (Nat.cast_nonneg _)
      _ = ∑ j ∈ range (m / C + 1), (2 * α) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ) := by
          refine sum_congr rfl fun j _ => ?_
          push_cast
          rw [one_pow, mul_one, mul_pow]
          ring
      _ ≤ ∑ j ∈ range (m + 1), (2 * α) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (Nat.div_le_self m C)))
            fun _ _ _ => by positivity
      _ = (2 * α + 1) ^ m := (add_pow (2 * α) 1 m).symm
      _ = (1 + 2 * α) ^ m := by ring
  have hbase : (1 + 2 * α) * α⁻¹ ^ ((C : ℝ)⁻¹) ≤ (8 * C : ℝ) ^ ((C : ℝ)⁻¹) := by
    have h12 : 1 + 2 * α = 1 + (C : ℝ)⁻¹ := by
      dsimp only [α]
      field_simp [hCpos.ne']
    have hinv : α⁻¹ = 2 * (C : ℝ) := by
      dsimp only [α]
      rw [inv_inv]
    rw [h12, hinv]
    have hexp : 1 + (C : ℝ)⁻¹ ≤ (4 : ℝ) ^ ((C : ℝ)⁻¹) := by
      have h1 : 1 + (C : ℝ)⁻¹ ≤ Real.exp ((C : ℝ)⁻¹) := by
        linarith [Real.add_one_le_exp ((C : ℝ)⁻¹)]
      have he4 : Real.exp 1 ≤ (4 : ℝ) :=
        le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2 : Real.exp ((C : ℝ)⁻¹) ≤ (4 : ℝ) ^ ((C : ℝ)⁻¹) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        refine Real.exp_le_exp.2 ?_
        have hlog4 : 1 ≤ Real.log 4 := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) he4
        nlinarith [inv_pos.2 hCpos]
      exact h1.trans h2
    calc (1 + (C : ℝ)⁻¹) * (2 * (C : ℝ)) ^ ((C : ℝ)⁻¹)
        ≤ (4 : ℝ) ^ ((C : ℝ)⁻¹) * (2 * (C : ℝ)) ^ ((C : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = (4 * (2 * (C : ℝ))) ^ ((C : ℝ)⁻¹) := (Real.mul_rpow (by norm_num) (by positivity)).symm
      _ = (8 * C : ℝ) ^ ((C : ℝ)⁻¹) := by ring_nf
  have hαm_pos : 0 < α ^ ((m : ℝ) / (C : ℝ)) := Real.rpow_pos_of_pos hα_pos _
  have hmul_inv : ((∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j : ℕ) : ℝ) ≤
      (1 + 2 * α) ^ m * (α ^ ((m : ℝ) / (C : ℝ)))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hαm_pos, mul_comm]
    exact hsum_weighted
  have hinv_pow : (α ^ ((m : ℝ) / (C : ℝ)))⁻¹ = (α⁻¹ ^ ((C : ℝ)⁻¹)) ^ m := by
    rw [← Real.inv_rpow hα_pos.le, div_eq_mul_inv, mul_comm, Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  rw [hinv_pow, ← mul_pow] at hmul_inv
  exact hmul_inv.trans (pow_le_pow_left₀ (by positivity) hbase m)

/-- **Point-list decomposition (`ε`-form)** ([Li and Zhong][LiZhong2026AC0]):
for every `ε > 0`, there exists `K > 0` (depending only on `ε`) such that for all `m ≥ 1`,
`b ≥ 1`, and every width-`b` CNF `H` on `Fin m`, the satisfying assignments of `H` are an exact
disjoint union of at most `2 ^ (ε * m)` sets `widthClosure b (A i)`, where each list `A i`
consists of satisfying assignments of `H` with `1 ≤ #A i ≤ 2 ^ (K * b) * log(m + 2)`. -/
theorem exists_pointList_partition_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m b : ℕ}, 1 ≤ m → 1 ≤ b →
      ∀ (H : CNF (Fin m)), (∀ c ∈ H, c.length ≤ b) →
      ∃ (R : ℕ) (A : Fin R → Finset (BitString m)),
        (R : ℝ) ≤ (2 : ℝ) ^ (ε * (m : ℝ)) ∧
        (∀ i : Fin R, 1 ≤ #(A i) ∧
          (#(A i) : ℝ) ≤ (2 : ℝ) ^ (K * (b : ℝ)) * Real.log ((m : ℝ) + 2) ∧
          ∀ a ∈ A i, H.eval a = true) ∧
        (∀ i j : Fin R, i ≠ j → Disjoint (widthClosure b (A i)) (widthClosure b (A j))) ∧
        ∀ x : BitString m, H.eval x = true ↔ ∃ i : Fin R, x ∈ widthClosure b (A i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Pick `C : ℕ` large enough that `log (8 * C) ≤ ε * C * log 2` (using `log x ≤ √x`).
  let C : ℕ := max 8 (Nat.ceil (64 / (ε * Real.log 2) ^ 2))
  have hC8 : 8 ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC8
  have hCpos : (0 : ℝ) < C := Nat.cast_pos.2 hC1
  have hbase_le : (8 * C : ℝ) ^ ((C : ℝ)⁻¹) ≤ (2 : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm, inv_mul_le_iff₀ hCpos]
    -- Show `Real.log (8 * C) ≤ 2 * √(8 * C) ≤ ε * Real.log 2 * C`.
    have hlog_sqrt : Real.log (8 * (C : ℝ)) ≤ 2 * √(8 * (C : ℝ)) := by
      have hs : 0 < √(8 * (C : ℝ)) := Real.sqrt_pos.2 (by positivity)
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (8 * (C : ℝ)) = 2 * Real.log (√(8 * (C : ℝ))) := by
        have hsq' : (√(8 * (C : ℝ))) ^ 2 = 8 * (C : ℝ) := Real.sq_sqrt (by positivity)
        rw [← hsq', Real.log_pow]
        norm_num
      linarith
    have hC_ge : 64 / (ε * Real.log 2) ^ 2 ≤ (C : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 8 _)
    have hsq : (2 * √(8 * (C : ℝ))) ^ 2 ≤ (ε * Real.log 2 * (C : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      have hmul : 64 ≤ (C : ℝ) * (ε * Real.log 2) ^ 2 :=
        (div_le_iff₀ (by positivity)).1 hC_ge
      nlinarith
    have hsqrt_le : 2 * √(8 * (C : ℝ)) ≤ ε * Real.log 2 * (C : ℝ) :=
      le_of_sq_le_sq hsq (by positivity)
    linarith
  refine ⟨(C : ℝ) + 4, by positivity, fun {m b} hm hb H hH => ?_⟩
  obtain ⟨R, A, hR, hA, hdisj, hcov⟩ := exists_pointList_partition hb hC1 H hH
  refine ⟨R, A, ?_, fun i => ⟨(hA i).1, ?_, (hA i).2.2⟩, hdisj, hcov⟩
  · calc (R : ℝ)
        ≤ ((∑ j ∈ range (m / C + 1), m.choose j * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hR
      _ ≤ ((8 * C : ℝ) ^ ((C : ℝ)⁻¹)) ^ m := sum_choose_mul_two_pow_le hC1
      _ ≤ ((2 : ℝ) ^ ε) ^ m := pow_le_pow_left₀ (by positivity) hbase_le m
      _ = (2 : ℝ) ^ (ε * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  · -- Bound `2 ^ (C * b) * (b * (log₂ (2m + 1) + 1) + 1) ≤ 2 ^ ((C + 4) * b) * log (m + 2)`.
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hlog3 : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
      have h3 : Real.exp 1 ≤ (m : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3
    have hnatlog : (Nat.log 2 (2 * m + 1) : ℝ) ≤ 4 * Real.log ((m : ℝ) + 2) := by
      have hpow_le : (2 : ℝ) ^ Nat.log 2 (2 * m + 1) ≤ (2 * m + 1 : ℕ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * m + 1 ≠ 0)
      have hlog_le : (Nat.log 2 (2 * m + 1) : ℝ) * Real.log 2 ≤ Real.log (2 * (m : ℝ) + 1) := by
        have := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow] at this
        simpa [Nat.cast_add, Nat.cast_mul] using this
      have h2m_le : 2 * (m : ℝ) + 1 ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
      have hlog2m : Real.log (2 * (m : ℝ) + 1) ≤ 2 * Real.log ((m : ℝ) + 2) := by
        calc Real.log (2 * (m : ℝ) + 1)
            ≤ Real.log (((m : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) h2m_le
          _ = 2 * Real.log ((m : ℝ) + 2) := by rw [Real.log_pow]; norm_num
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hlin : (b : ℝ) * ((Nat.log 2 (2 * m + 1) : ℝ) + 1) + 1 ≤
        (16 : ℝ) ^ b * Real.log ((m : ℝ) + 2) := by
      have h6b : 6 * (b : ℝ) ≤ (16 : ℝ) ^ b := by
        have h16 : ∀ k : ℕ, 1 ≤ k → 6 * k ≤ 16 ^ k := by
          intro k
          induction k with
          | zero => intro h0; omega
          | succ n ih =>
            intro _
            rcases n with _ | n
            · norm_num
            · rw [pow_succ]
              calc 6 * (n + 1 + 1) ≤ 6 * (n + 1) * 16 := by omega
                _ ≤ 16 ^ (n + 1) * 16 := Nat.mul_le_mul_right 16 (ih (by omega))
        exact_mod_cast h16 b hb
      have hinner : (b : ℝ) * ((Nat.log 2 (2 * m + 1) : ℝ) + 1) + 1 ≤
          6 * (b : ℝ) * Real.log ((m : ℝ) + 2) := by
        nlinarith
      exact hinner.trans (mul_le_mul_of_nonneg_right h6b (by linarith))
    have hA_le : (#(A i) : ℝ) ≤
        (2 : ℝ) ^ (C * b) * ((b : ℝ) * ((Nat.log 2 (2 * m + 1) : ℝ) + 1) + 1) := by
      exact_mod_cast (hA i).2.1
    calc (#(A i) : ℝ)
        ≤ (2 : ℝ) ^ (C * b) * ((16 : ℝ) ^ b * Real.log ((m : ℝ) + 2)) :=
          hA_le.trans (mul_le_mul_of_nonneg_left hlin (by positivity))
      _ = ((2 : ℝ) ^ (C * b) * ((2 : ℝ) ^ 4) ^ b) * Real.log ((m : ℝ) + 2) := by
          norm_num; ring
      _ = (2 : ℝ) ^ (((C : ℝ) + 4) * (b : ℝ)) * Real.log ((m : ℝ) + 2) := by
          congr 1
          rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]
          congr 1
          push_cast
          ring

end Cslib.Circuits.Boolean.AC0ShortPointList
