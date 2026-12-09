/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fiber Clauses, Critical-Input Counting, and PPZ Tail Collapse

Helper definitions and elementary analytic/combinatorial inequalities supporting the unconditional
`r = 3` zero-error `PARITY_n` transcript-entropy lower bound
(`Cslib.Communication.threeRound_parity_transcriptEntropy_gt`, [PPZ1997, KarchmerRazWigderson1995,
BravermanRao2011]):

1. **Enclosing-subcube negation clause (`fiberClause`):** Given a Bob fiber
   `B : Finset (BitString n)`, `fiberClause B` is the CNF clause negating the smallest subcube
   containing `B`. It evaluates to `false` on every `y ∈ B`, evaluates to `true` on every `x`
   uniformly separated from `B` at some coordinate (`fiberClause_eval`), and has pairwise distinct
   variables (`fiberClause_map_fst_nodup`).
2. **Long-clause critical-input bound (`longClause_crit_card_le`):** Any `fiberClause B` of length
   `w ≥ w₀ + 1` admits at most `(w₀ + 1) * 2 ^ n / 2 ^ (w₀ + 1)` critical satisfying inputs.
3. **Real-analytic PPZ tail collapse (`ppz_tail_collapse`):** From the combined PPZ short-clause
   and long-clause cardinality bound at `L = ⌈2 * C⌉₊`, deduces
   `Real.sqrt n / (4 * Real.sqrt 2) - 9 / 4 < C`, together with exact positivity threshold
   sharpness at `n = 162` (`= 0`) and `n = 163` (`> 0`).

## Main definitions

* `Cslib.Communication.fiberClause`: clause negating the minimal enclosing subcube of a Bob fiber.

## Main results

* `Cslib.Communication.fiberClause_eval_false`, `Cslib.Communication.fiberClause_eval_true`:
  evaluation of `fiberClause B` on `B` and on uniformly separated inputs.
* `Cslib.Communication.longClause_crit_card_le`: critical-input cardinality bound for long
  `fiberClause B`.
* `Cslib.Communication.ppz_tail_collapse`: elementary real-analytic tail collapse to
  `Real.sqrt n / (4 * Real.sqrt 2) - 9 / 4 < C`.
* `Cslib.Communication.threshold_zero_at_162`, `Cslib.Communication.threshold_pos_at_163`:
  exact positivity threshold of the lower bound.

## References

* [R. Paturi, P. Pudlák, and F. Zane, *Satisfiability Coding Lemma*][PPZ1997]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [M. Braverman and A. Rao, *Information equals amortized communication*][BravermanRao2011]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Communication

open Cslib.Logic.PL Finset

/-! ### Section 1: Fiber Clauses and Distinct Variables -/

/-- Clause negating the smallest enclosing subcube of a Bob fiber `B` (`false` on every `y ∈ B`,
`true` outside the subcube). -/
@[expose] def fiberClause {n : ℕ} (B : Finset (BitString n)) : Clause (Fin n) :=
  (List.finRange n).filterMap fun j =>
    if ∀ y ∈ B, y j = false then some (j, true)
    else if ∀ y ∈ B, y j = true then some (j, false)
    else none

/-- Every input `y ∈ B` falsifies `fiberClause B`. -/
theorem fiberClause_eval_false {n : ℕ} {B : Finset (BitString n)} {y : BitString n} (hy : y ∈ B) :
    (fiberClause B).eval y = false :=
  List.any_eq_false.mpr fun ⟨j, b⟩ hl => by
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hl
    split_ifs at h with h0 h1 <;> (cases h; simp [Literal.eval, *])

/-- Any `x` separated from a nonempty fiber `B` at a single coordinate `j` satisfies
`fiberClause B`. -/
theorem fiberClause_eval_true {n : ℕ} {B : Finset (BitString n)} (hB : B.Nonempty)
    {x : BitString n} (j : Fin n) (hd : ∀ y ∈ B, DiffersAt x y j) :
    (fiberClause B).eval x = true := by
  obtain ⟨y₀, hy₀⟩ := hB
  refine List.any_eq_true.mpr ⟨(j, x j), List.mem_filterMap.mpr ⟨j, List.mem_finRange _, ?_⟩,
    by simp [Literal.eval]⟩
  have hb : ∀ y ∈ B, y j = !x j := fun y hy => by
    have := hd y hy
    cases hx : x j <;> cases hyj : y j <;> simp_all [differsAt_iff]
  cases hx : x j <;> simp only [hx, Bool.not_true, Bool.not_false] at hb
  · rw [ite_eq_right fun h => by simpa [hb y₀ hy₀] using h y₀ hy₀, ite_eq_left hb]
  · rw [ite_eq_left hb]

private theorem fiberClause_map_fst_sublist {n : ℕ} (B : Finset (BitString n)) :
    ((fiberClause B).map Prod.fst).Sublist (List.finRange n) := by
  unfold fiberClause
  generalize List.finRange n = l
  induction l with
  | nil => exact List.Sublist.slnil
  | cons j js ih =>
    simp only [List.filterMap_cons]
    split_ifs
    · simpa using List.Sublist.cons_cons j ih
    · simpa using List.Sublist.cons_cons j ih
    · exact List.Sublist.cons j ih

private theorem fiberClause_map_fst_nodup {n : ℕ} (B : Finset (BitString n)) :
    ((fiberClause B).map Prod.fst).Nodup :=
  (List.nodup_finRange n).sublist (fiberClause_map_fst_sublist B)

/-! ### Section 2: Long-Clause Critical-Input Counting -/

private theorem nat_div_two_pow_antitone :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → (b : ℝ) / (2 : ℝ) ^ b ≤ (a : ℝ) / (2 : ℝ) ^ a := by
  intro a b ha hab
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    have hm1 : 1 ≤ m := le_trans ha hm
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    rw [hpow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    push_cast
    nlinarith

private theorem fiberClause_crit_unique_var {n : ℕ} (B : Finset (BitString n)) (x : BitString n)
    (ht : (fiberClause B).eval x = true)
    (hf : ∃ z : Fin n, (fiberClause B).eval (Function.update x z (!x z)) = false) :
    ∃ z ∈ ((fiberClause B).map Prod.fst).toFinset,
      (∀ l ∈ fiberClause B, l.fst ≠ z → l.eval x = false) ∧
      (∀ l ∈ fiberClause B, l.fst = z → l.eval x = true) := by
  set c := fiberClause B
  have hnodup : (c.map Prod.fst).Nodup := fiberClause_map_fst_nodup B
  obtain ⟨z, hfz⟩ := hf
  have hne : ∀ l ∈ c, l.fst ≠ z → l.eval x = false := fun l hl hne => by
    have hfl := List.any_eq_false.mp hfz l hl
    simpa [Literal.eval, Function.update_of_ne hne] using hfl
  obtain ⟨l₀, hl₀, hl₀t⟩ := List.any_eq_true.mp ht
  have hz_eq : l₀.fst = z := by
    by_contra hne'
    exact Bool.false_ne_true ((hne l₀ hl₀ hne').symm.trans hl₀t)
  refine ⟨z, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l₀, hl₀, hz_eq⟩), hne, fun l hl hfl => ?_⟩
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hl
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hl₀
  have hij : i = j := by
    have hnd := List.nodup_iff_injective_getElem.mp hnodup
    have hval := hnd (a₁ := ⟨i, by simpa using hi'⟩) (a₂ := ⟨j, by simpa using hj'⟩)
      (by simpa using hfl.trans hz_eq.symm)
    exact congrArg Fin.val hval
  subst hij
  exact hl₀t

private theorem fiberClause_crit_card_le_nat {n : ℕ} (B : Finset (BitString n))
    (hw : 1 ≤ (fiberClause B).length) :
    (univ.filter fun x : BitString n =>
      (fiberClause B).eval x = true ∧
      ∃ z : Fin n, (fiberClause B).eval (Function.update x z (!x z)) = false).card ≤
    (fiberClause B).length * 2 ^ (n - (fiberClause B).length) := by
  classical
  set c := fiberClause B
  set w := c.length
  set S : Finset (Fin n) := (c.map Prod.fst).toFinset
  have hScard : S.card = w := by
    rw [List.toFinset_card_of_nodup (fiberClause_map_fst_nodup B), List.length_map]
  have hw_le_n : w ≤ n := by
    rw [← hScard]; exact (card_le_univ S).trans_eq (Fintype.card_fin n)
  let crit := univ.filter fun x : BitString n =>
    c.eval x = true ∧ ∃ z : Fin n, c.eval (Function.update x z (!x z)) = false
  have huniq : ∀ x ∈ crit, ∃ z ∈ S,
      (∀ l ∈ c, l.fst ≠ z → l.eval x = false) ∧ (∀ l ∈ c, l.fst = z → l.eval x = true) :=
    fun x hx => fiberClause_crit_unique_var B x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
  let chooseZ (x : BitString n) : Fin n :=
    if hx : x ∈ crit then (huniq x hx).choose else ⟨0, by omega⟩
  let f (x : BitString n) : Fin n × ({j : Fin n // j ∉ S} → Bool) := (chooseZ x, fun j => x j.val)
  have hle : crit.card ≤ (S ×ˢ (univ : Finset ({j : Fin n // j ∉ S} → Bool))).card := by
    refine card_le_card_of_injOn f (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
    · simp only [Finset.mem_coe, f, mem_product, mem_univ, and_true, chooseZ]
      rw [dite_eq_left (Finset.mem_coe.mp hx)]
      exact (huniq x hx).choose_spec.1
    · have hzeq : (huniq x₁ hx₁).choose = (huniq x₂ hx₂).choose := by
        have h12 : chooseZ x₁ = chooseZ x₂ := congrArg Prod.fst heq
        have hz1 : chooseZ x₁ = (huniq x₁ hx₁).choose := dite_eq_left hx₁
        have hz2 : chooseZ x₂ = (huniq x₂ hx₂).choose := dite_eq_left hx₂
        exact hz1.symm.trans (h12.trans hz2)
      have hout := congrFun (congrArg Prod.snd heq)
      have hsp1 := (huniq x₁ hx₁).choose_spec
      have hsp2 := (huniq x₂ hx₂).choose_spec
      funext j
      by_cases hj : j ∈ S
      · obtain ⟨l, hl, hlj⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
        by_cases hjeq : j = (huniq x₁ hx₁).choose
        · have h1 := hsp1.2.2 l hl (hlj.trans hjeq)
          have h2 := hsp2.2.2 l hl (hlj.trans (hjeq.trans hzeq))
          simp only [Literal.eval, beq_iff_eq] at h1 h2
          rw [← hlj]; exact h1.trans h2.symm
        · have h1 := hsp1.2.1 l hl (hlj.symm ▸ hjeq)
          have h2 := hsp2.2.1 l hl (hlj.symm ▸ (hzeq ▸ hjeq))
          simp only [Literal.eval, beq_eq_false_iff_ne] at h1 h2
          rw [← hlj]; exact (Bool.eq_not_of_ne h1).trans (Bool.eq_not_of_ne h2).symm
      · exact hout ⟨j, hj⟩
  refine hle.trans_eq ?_
  rw [card_product, hScard, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]

/-- **Long-clause critical-input bound:** if `fiberClause B` has length at least `w₀ + 1`, then
the number of inputs satisfying `fiberClause B` with a critical coordinate is at most
`(w₀ + 1) * 2 ^ n / 2 ^ (w₀ + 1)`. -/
theorem longClause_crit_card_le {n w₀ : ℕ} (B : Finset (BitString n))
    (hw : w₀ + 1 ≤ (fiberClause B).length) :
    ((univ.filter fun x : BitString n =>
      (fiberClause B).eval x = true ∧
      ∃ z : Fin n, (fiberClause B).eval (Function.update x z (!x z)) = false).card : ℝ) ≤
    ((w₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ (w₀ + 1) := by
  classical
  set w := (fiberClause B).length
  have hw_le_n : w ≤ n := by
    have hcard : ((fiberClause B).map Prod.fst).toFinset.card = w := by
      rw [List.toFinset_card_of_nodup (fiberClause_map_fst_nodup B), List.length_map]
    rw [← hcard]; exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hcard_le := fiberClause_crit_card_le_nat B (Nat.le_trans (Nat.succ_pos w₀) hw)
  have hreal_eq : ((w * 2 ^ (n - w) : ℕ) : ℝ) = (w : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ w := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - w) * (2 : ℝ) ^ w := by
      rw [← pow_add, Nat.sub_add_cancel hw_le_n]
    push_cast
    rw [hpow, mul_div_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hmono : (w : ℝ) / (2 : ℝ) ^ w ≤ ((w₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (w₀ + 1) :=
    nat_div_two_pow_antitone (Nat.succ_pos w₀) hw
  calc _ ≤ ((w * 2 ^ (n - w) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (w : ℝ) / (2 : ℝ) ^ w * (2 : ℝ) ^ n := by rw [hreal_eq]; ring
    _ ≤ ((w₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (w₀ + 1) * (2 : ℝ) ^ n := by gcongr
    _ = ((w₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ (w₀ + 1) := by ring

/-! ### Section 3: Real-Analytic PPZ Tail Collapse & Threshold Sharpness -/

private theorem twelve_mul_lt_two_pow : ∀ m : ℕ, 12 * (2 * m + 7) < 2 ^ (m + 7)
  | 0 => by decide
  | m + 1 => by
      have ih := twelve_mul_lt_two_pow m
      have hpow : 2 ^ (m + 1 + 7) = 2 * 2 ^ (m + 7) := by ring
      omega

private theorem ppz_long_tail_lt (n L : ℕ) :
    (2 : ℝ) ^ L * (((2 * L + 7 : ℕ) : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ (2 * L + 7)) <
      (2 : ℝ) ^ n / 12 := by
  have h2pow : (2 : ℝ) ^ (2 * L + 7) = (2 : ℝ) ^ L * (2 : ℝ) ^ (L + 7) := by
    rw [← pow_add]; congr 1; omega
  have h12 : (12 : ℝ) * ((2 * L + 7 : ℕ) : ℝ) < (2 : ℝ) ^ (L + 7) := by
    have hnat : ((12 * (2 * L + 7) : ℕ) : ℝ) < ((2 ^ (L + 7) : ℕ) : ℝ) := by
      exact_mod_cast twelve_mul_lt_two_pow L
    simpa [Nat.cast_mul, Nat.cast_pow] using hnat
  rw [h2pow]
  have hLpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hL7pos : (0 : ℝ) < (2 : ℝ) ^ (L + 7) := by positivity
  have hnpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsimp :
      (2 : ℝ) ^ L * (((2 * L + 7 : ℕ) : ℝ) * (2 : ℝ) ^ n /
        ((2 : ℝ) ^ L * (2 : ℝ) ^ (L + 7))) =
      ((2 * L + 7 : ℕ) : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ (L + 7) := by
    field_simp
  rw [hsimp, div_lt_div_iff₀ hL7pos (by norm_num)]
  nlinarith

private theorem ppz_short_exp_lt {n L : ℕ}
    (hmain : (2 : ℝ) ^ n / 12 <
      (2 : ℝ) ^ L * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (4 * ((2 * L + 6 : ℕ) : ℝ)))) :
    (n : ℝ) < 4 * ((2 * L + 6 : ℕ) : ℝ) * ((L : ℝ) + 4) := by
  have hpow_lhs : (2 : ℝ) ^ ((n : ℝ) - 4) < (2 : ℝ) ^ n / 12 := by
    have h2m4 : (2 : ℝ) ^ ((n : ℝ) - 4) = (2 : ℝ) ^ n * (2 : ℝ) ^ (-4 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast]
    have h16 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        Real.rpow_natCast]
      norm_num
    rw [h2m4, h16]
    have hnpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  have hpow_rhs :
      (2 : ℝ) ^ L * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (4 * ((2 * L + 6 : ℕ) : ℝ))) =
        (2 : ℝ) ^ ((L : ℝ) + ((n : ℝ) - (n : ℝ) / (4 * ((2 * L + 6 : ℕ) : ℝ)))) := by
    rw [Real.rpow_add two_pos, Real.rpow_natCast]
  have hlt_pow :
      (2 : ℝ) ^ ((n : ℝ) - 4) <
        (2 : ℝ) ^ ((L : ℝ) + ((n : ℝ) - (n : ℝ) / (4 * ((2 * L + 6 : ℕ) : ℝ)))) := by
    rw [← hpow_rhs]; exact hpow_lhs.trans hmain
  have hexp : (n : ℝ) - 4 < (L : ℝ) + ((n : ℝ) - (n : ℝ) / (4 * ((2 * L + 6 : ℕ) : ℝ))) :=
    (Real.rpow_lt_rpow_left_iff one_lt_two).mp hlt_pow
  have hw0_pos : (0 : ℝ) < 4 * ((2 * L + 6 : ℕ) : ℝ) := by positivity
  have hdiv : (n : ℝ) / (4 * ((2 * L + 6 : ℕ) : ℝ)) < (L : ℝ) + 4 := by linarith
  linarith [(div_lt_iff₀ hw0_pos).mp hdiv]

/-- **Real-analytic PPZ tail collapse:** converts the short-clause + long-clause cardinality bound
at `L = ⌈2 * C⌉₊` into `Real.sqrt n / (4 * Real.sqrt 2) - 9 / 4 < C`. -/
theorem ppz_tail_collapse {n : ℕ} {C : ℝ} (hCpos : 0 < C)
    (hsum : (2 : ℝ) ^ n / 6 ≤
      (2 : ℝ) ^ ⌈2 * C⌉₊ * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (4 * ((2 * ⌈2 * C⌉₊ + 6 : ℕ) : ℝ))) +
      (2 : ℝ) ^ ⌈2 * C⌉₊ *
        (((2 * ⌈2 * C⌉₊ + 7 : ℕ) : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ (2 * ⌈2 * C⌉₊ + 7))) :
    Real.sqrt n / (4 * Real.sqrt 2) - 9 / 4 < C := by
  set L := ⌈2 * C⌉₊
  have hmain : (2 : ℝ) ^ n / 12 <
      (2 : ℝ) ^ L * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (4 * ((2 * L + 6 : ℕ) : ℝ))) := by
    linarith [ppz_long_tail_lt n L]
  have hn_lt := ppz_short_exp_lt hmain
  have hL_lt : (L : ℝ) < 2 * C + 1 := Nat.ceil_lt_add_one (by linarith)
  have hsq_lt : (n : ℝ) < (4 * Real.sqrt 2 * (C + 9 / 4)) ^ 2 := by
    have h2 : (4 * Real.sqrt 2 * (C + 9 / 4)) ^ 2 = 32 * (C + 9 / 4) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [h2]
    have hcast : ((2 * L + 6 : ℕ) : ℝ) = 2 * (L : ℝ) + 6 := by push_cast; ring
    rw [hcast] at hn_lt
    have hquad : 4 * (2 * (L : ℝ) + 6) * ((L : ℝ) + 4) < 8 * ((L : ℝ) + 7 / 2) ^ 2 := by nlinarith
    have hpos1 : (0 : ℝ) ≤ (L : ℝ) + 7 / 2 := by positivity
    have hlt1 : (L : ℝ) + 7 / 2 < 2 * (C + 9 / 4) := by linarith
    have hstep : 8 * ((L : ℝ) + 7 / 2) ^ 2 < 32 * (C + 9 / 4) ^ 2 := by nlinarith
    exact hn_lt.trans (hquad.trans hstep)
  have hsqrt_lt : Real.sqrt n < 4 * Real.sqrt 2 * (C + 9 / 4) :=
    (Real.sqrt_lt' (by positivity)).mpr hsq_lt
  have hdiv_lt : Real.sqrt n / (4 * Real.sqrt 2) < C + 9 / 4 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- Exact positivity threshold sharpness: the lower bound vanishes at `n = 162`. -/
theorem threshold_zero_at_162 :
    Real.sqrt 162 / (4 * Real.sqrt 2) - 9 / 4 = 0 := by
  have h : Real.sqrt 162 = 9 * Real.sqrt 2 := by
    rw [show (162 : ℝ) = 9 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
  ring

/-- Exact positivity threshold sharpness: the lower bound is strictly positive at `n = 163`. -/
theorem threshold_pos_at_163 :
    0 < Real.sqrt 163 / (4 * Real.sqrt 2) - 9 / 4 := by
  have hden : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
  have hsq : (9 * Real.sqrt 2) ^ 2 < 163 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hlt : 9 * Real.sqrt 2 < Real.sqrt 163 := (Real.lt_sqrt (by positivity)).mpr hsq
  have hdiv : 9 / 4 < Real.sqrt 163 / (4 * Real.sqrt 2) := by
    rw [lt_div_iff₀ hden]; linarith
  linarith

end Cslib.Communication
