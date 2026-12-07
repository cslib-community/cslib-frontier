/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.KaneWilliamsB
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Probability.SmallBias.Correlation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Komargodski–Raz exponentially small correlation for De Morgan formulas

This module formalizes the Komargodski–Raz exponentially small average-case correlation lower bound
for De Morgan formulas [KomargodskiRaz2013] on the Kane–Williams parity-block function
`kaneWilliamsB` [KaneWilliams2016], using purely finite combinatorics and two elementary finite-tree
supermartingales (without `MeasureTheory` or Azuma–Hoeffding filtrations):

1. **Computable sibling cleaning (`DMFormula.siblingClean`, `DMFormula.IsSiblingClean`):**
   bottom-up elimination of constant nodes and redundant sibling-literal occurrences
   (`v ∧ G(v) ↦ v ∧ G(1)` and dual `v ∨ G(v) ↦ v ∨ G(0)`), preserving evaluation and never
   increasing `leafSize` or any variable occurrence count `occ v`.
2. **Pointwise truncated Subbotovskaya drop lemma (`DMFormula.min_drop_false_add_true_ge`):**
   for every sibling-clean De Morgan formula `F : DMFormula m` with `2 ≤ F.leafSize` and every
   variable `v`,
   `min (L - L(F ↾ v=0)) (2 * occ v F) + min (L - L(F ↾ v=1)) (2 * occ v F) ≥ 3 * occ v F`
   [Subbotovskaya1961].
3. **Prefix-free Polish formula counting (`card_dmFormula_eval_le`):** at most
   `2 ^ (L * (4 + Nat.clog 2 k) + 2)` distinct `k`-bit Boolean functions are computed by a
   `DMFormula k` of leaf size at most `L`.
4. **Adaptive heavy-variable restriction tree & two finite-tree supermartingales:**
   fixing a message `x`, the adaptive tree greedily restricts `M`-heavy variables (whose occurrence
   count is at least `L / M`) with fair coins and otherwise picks a uniformly random live variable,
   freezing shrinkage once `L ≤ 1` while continuing uniform draws to `2 * K_live` live variables.
   - Exact uniformity: finishing the remaining `2 * K_live` variables uniformly induces the exact
     uniform distribution on `BitString (k * ℓ)`.
   - Shrinkage supermartingale: `L_t ^ (ε₀ M) * (n_t + 1) ^ (-γ)` with
     `γ = (3 / 2) * (1 - ε₀) * ε₀ * M` bounds the probability that `L_T > L_T_bound`.
   - Block-survival convexity supermartingale: `2 ^ (H_max - H_t) * (1 - K_live / n_t) ^ A_t`
     bounds the probability that any parity block loses all its live variables.
5. **Exponentially small correlation (`card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr`):**
   combining the two supermartingales, Polish counting, and the small-bias Johnson list-decoding
   bound yields that for every `β ∈ (0, 1 / 2)` and `δ > 0`, for all sufficiently large `n`
   (with `r = ⌊n ^ β⌋₊`, `k = 16 * r`, `ℓ = n / k`, `N = n + k * ℓ`), every De Morgan formula of
   leaf size `< N ^ (5 / 2 - 3 * β - δ)` agrees with `kaneWilliamsB r_rows ℓ` on strictly fewer
   than a `1 / 2 + 2 ^ (-3 * r)` fraction of uniform inputs. Instantiating `r_rows` via
   `exists_isSmallBias_kaneWilliamsRows` [AlonGoldreichHastadPeralta1992] gives the existential
   `Formula signature` statement
   `exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr`.

## Main definitions

* `Cslib.Circuits.Formula.Hastad.DMFormula.occ`: number of literal leaves labelled by a variable.
* `Cslib.Circuits.Formula.Hastad.DMFormula.restrictSimplify`: single-variable restriction with
  constant propagation.
* `Cslib.Circuits.Formula.Hastad.DMFormula.IsSiblingClean`: sibling-variable cleanliness predicate
  on `DMFormula`.
* `Cslib.Circuits.Formula.Hastad.DMFormula.siblingClean`: computable sibling-variable cleaner on
  `DMFormula`.

## Main results

* `Cslib.Circuits.Formula.Hastad.DMFormula.min_drop_false_add_true_ge`: pointwise truncated
  Subbotovskaya drop bound on sibling-clean De Morgan formulas [Subbotovskaya1961].
* `Cslib.Circuits.Boolean.card_dmFormula_eval_le`: prefix-free Polish counting bound for
  `k`-variable `DMFormula` formulas of leaf size at most `L`.
* `Cslib.Circuits.Boolean.card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`: finite-parameter
  adaptive-shrinkage correlation bound on `kaneWilliamsB` [KomargodskiRaz2013].
* `Cslib.Circuits.Boolean.card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr`: Komargodski–Raz
  asymptotic `1 / 2 + 2 ^ (-Ω(N ^ β))` correlation bound at leaf size `< N ^ (5 / 2 - 3 * β - δ)`
  for canonical `Formula signature`, universally over every `2 ^ (-7 * r)`-biased row family
  [KomargodskiRaz2013].
* `Cslib.Circuits.Boolean.exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr`:
  instantiated canonical `Formula signature` theorem witnessing `r_rows` together with its
  `IsSmallBias` guarantee via `exists_isSmallBias_kaneWilliamsRows`
  [KomargodskiRaz2013], [AlonGoldreichHastadPeralta1992].

## References

* [KomargodskiRaz2013]
* [KaneWilliams2016]
* [Subbotovskaya1961]
* [AlonGoldreichHastadPeralta1992]
-/

public section

namespace Cslib.Circuits.Formula.Hastad.DMFormula

open Cslib.BitString Finset Function

/-! ### Part 1: Occurrences, single-variable restriction, and computable sibling cleaning -/

variable {m : ℕ}

/-- Number of literal leaves of `F` labelled by variable `v`. -/
@[expose] def occ (v : Fin m) : DMFormula m → ℕ
  | const _ => 0
  | lit i _ => if i = v then 1 else 0
  | and A B => occ v A + occ v B
  | or A B => occ v A + occ v B

@[simp] theorem occ_const (v : Fin m) (c : Bool) : (const c : DMFormula m).occ v = 0 := rfl

@[simp] theorem occ_lit (v i : Fin m) (pos : Bool) :
    (lit i pos).occ v = if i = v then 1 else 0 := rfl

@[simp] theorem occ_and (v : Fin m) (A B : DMFormula m) :
    (and A B).occ v = A.occ v + B.occ v := rfl

@[simp] theorem occ_or (v : Fin m) (A B : DMFormula m) :
    (or A B).occ v = A.occ v + B.occ v := rfl

/-- The sum of variable occurrence counts across all variables equals `leafSize`. -/
theorem sum_occ_eq_leafSize (F : DMFormula m) : ∑ v : Fin m, F.occ v = F.leafSize := by
  induction F with
  | const _ => simp
  | lit i pos => simp [occ_lit]
  | and A B ihA ihB => simp [sum_add_distrib, ihA, ihB]
  | or A B ihA ihB => simp [sum_add_distrib, ihA, ihB]

/-- Constant-propagating conjunction for single-variable restriction and cleaning. -/
private def cleanMkAnd : DMFormula m → DMFormula m → DMFormula m
  | const false, _ => const false
  | const true, B => B
  | _, const false => const false
  | A, const true => A
  | A, B => and A B

/-- Constant-propagating disjunction for single-variable restriction and cleaning. -/
private def cleanMkOr : DMFormula m → DMFormula m → DMFormula m
  | const true, _ => const true
  | const false, B => B
  | _, const true => const true
  | A, const false => A
  | A, B => or A B

private theorem eval_cleanMkAnd (A B : DMFormula m) (x : BitString m) :
    (cleanMkAnd A B).eval x = (A.eval x && B.eval x) := by
  unfold cleanMkAnd; split <;> simp

private theorem eval_cleanMkOr (A B : DMFormula m) (x : BitString m) :
    (cleanMkOr A B).eval x = (A.eval x || B.eval x) := by
  unfold cleanMkOr; split <;> simp

private theorem leafSize_cleanMkAnd_le (A B : DMFormula m) :
    (cleanMkAnd A B).leafSize ≤ A.leafSize + B.leafSize := by
  unfold cleanMkAnd; split <;> simp

private theorem leafSize_cleanMkOr_le (A B : DMFormula m) :
    (cleanMkOr A B).leafSize ≤ A.leafSize + B.leafSize := by
  unfold cleanMkOr; split <;> simp

private theorem occ_cleanMkAnd_le (v : Fin m) (A B : DMFormula m) :
    (cleanMkAnd A B).occ v ≤ A.occ v + B.occ v := by
  unfold cleanMkAnd; split <;> simp

private theorem occ_cleanMkOr_le (v : Fin m) (A B : DMFormula m) :
    (cleanMkOr A B).occ v ≤ A.occ v + B.occ v := by
  unfold cleanMkOr; split <;> simp

/-- Restrict a single variable `v` to `val` and propagate constants bottom-up. -/
@[expose] def restrictSimplify (F : DMFormula m) (v : Fin m) (val : Bool) : DMFormula m :=
  match F with
  | const c => const c
  | lit i neg => if i = v then const (val != neg) else lit i neg
  | and A B =>
      match A.restrictSimplify v val, B.restrictSimplify v val with
      | const false, _ => const false
      | const true, B' => B'
      | _, const false => const false
      | A', const true => A'
      | A', B' => and A' B'
  | or A B =>
      match A.restrictSimplify v val, B.restrictSimplify v val with
      | const true, _ => const true
      | const false, B' => B'
      | _, const true => const true
      | A', const false => A'
      | A', B' => or A' B'

private theorem restrictSimplify_and (A B : DMFormula m) (v : Fin m) (val : Bool) :
    (and A B).restrictSimplify v val =
      cleanMkAnd (A.restrictSimplify v val) (B.restrictSimplify v val) := rfl

private theorem restrictSimplify_or (A B : DMFormula m) (v : Fin m) (val : Bool) :
    (or A B).restrictSimplify v val =
      cleanMkOr (A.restrictSimplify v val) (B.restrictSimplify v val) := rfl

/-- Evaluating `F.restrictSimplify v val` at `x` equals evaluating `F` at `update x v val`. -/
@[simp] theorem eval_restrictSimplify (F : DMFormula m) (v : Fin m) (val : Bool)
    (x : BitString m) :
    (F.restrictSimplify v val).eval x = F.eval (Function.update x v val) := by
  induction F with
  | const c => simp [restrictSimplify]
  | lit i pos =>
    simp only [restrictSimplify]
    split_ifs with h
    · subst h; simp
    · simp [Function.update_of_ne h]
  | and A B ihA ihB =>
    simp only [restrictSimplify_and, eval_cleanMkAnd, eval_and, ihA, ihB]
  | or A B ihA ihB =>
    simp only [restrictSimplify_or, eval_cleanMkOr, eval_or, ihA, ihB]

/-- Restricting `v` removes every leaf labelled by `v`, decreasing `leafSize` by at least
`occ v`. -/
theorem leafSize_restrictSimplify_add_occ_le (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).leafSize + F.occ v ≤ F.leafSize := by
  induction F with
  | const _ => simp [restrictSimplify]
  | lit i pos =>
    simp only [restrictSimplify, occ_lit, leafSize_lit]
    split_ifs <;> simp
  | and A B ihA ihB =>
    have hmk := leafSize_cleanMkAnd_le (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_and, occ_and, leafSize_and]
    omega
  | or A B ihA ihB =>
    have hmk := leafSize_cleanMkOr_le (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_or, occ_or, leafSize_or]
    omega

/-- Restricting `v` never increases `leafSize`. -/
private theorem leafSize_restrictSimplify_le (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).leafSize ≤ F.leafSize := by
  have := leafSize_restrictSimplify_add_occ_le F v val
  omega

/-- Restricting `v` eliminates all occurrences of `v`. -/
@[simp] theorem occ_restrictSimplify_self (F : DMFormula m) (v : Fin m) (val : Bool) :
    (F.restrictSimplify v val).occ v = 0 := by
  induction F with
  | const _ => rfl
  | lit i pos =>
    simp only [restrictSimplify]
    split_ifs with h
    · rfl
    · simp [occ_lit, h]
  | and A B ihA ihB =>
    have hmk := occ_cleanMkAnd_le v (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_and]
    omega
  | or A B ihA ihB =>
    have hmk := occ_cleanMkOr_le v (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_or]
    omega

/-- Restricting `v` never increases the occurrence count of any variable `w`. -/
theorem occ_restrictSimplify_le (F : DMFormula m) (v w : Fin m) (val : Bool) :
    (F.restrictSimplify v val).occ w ≤ F.occ w := by
  induction F with
  | const _ => simp [restrictSimplify]
  | lit i pos =>
    simp only [restrictSimplify]
    split_ifs <;> simp [occ_lit]
  | and A B ihA ihB =>
    have hmk := occ_cleanMkAnd_le w (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_and, occ_and]
    omega
  | or A B ihA ihB =>
    have hmk := occ_cleanMkOr_le w (A.restrictSimplify v val) (B.restrictSimplify v val)
    simp only [restrictSimplify_or, occ_or]
    omega

/-- A node-count measure used only for lexicographic termination of `siblingClean`. -/
private def nodeSize : DMFormula m → ℕ
  | const _ => 1
  | lit _ _ => 1
  | and A B => 1 + A.nodeSize + B.nodeSize
  | or A B => 1 + A.nodeSize + B.nodeSize

/-- An NNF formula is *sibling-clean* when no internal gate has a constant child and whenever one
child of an internal gate is a literal `lit v p`, variable `v` does not occur in the sibling. -/
@[expose] def IsSiblingClean : DMFormula m → Prop
  | const _ => True
  | lit _ _ => True
  | and A B =>
      A.IsSiblingClean ∧ B.IsSiblingClean ∧ (∀ c, A ≠ const c) ∧ (∀ c, B ≠ const c) ∧
        (∀ v p, A = lit v p → B.occ v = 0) ∧ (∀ v p, B = lit v p → A.occ v = 0)
  | or A B =>
      A.IsSiblingClean ∧ B.IsSiblingClean ∧ (∀ c, A ≠ const c) ∧ (∀ c, B ≠ const c) ∧
        (∀ v p, A = lit v p → B.occ v = 0) ∧ (∀ v p, B = lit v p → A.occ v = 0)

private theorem one_le_leafSize_of_isSiblingClean {F : DMFormula m}
    (hc : F.IsSiblingClean) (hnc : ∀ c, F ≠ const c) : 1 ≤ F.leafSize := by
  cases F with
  | const c => exact (hnc c rfl).elim
  | lit _ _ => simp
  | and A B =>
    have := one_le_leafSize_of_isSiblingClean hc.1 hc.2.2.1
    simp only [leafSize_and]; omega
  | or A B =>
    have := one_le_leafSize_of_isSiblingClean hc.1 hc.2.2.1
    simp only [leafSize_or]; omega

private abbrev mkGate (isOr : Bool) (A B : DMFormula m) : DMFormula m :=
  if isOr then or A B else and A B

private abbrev cleanMkGate (isOr : Bool) (A B : DMFormula m) : DMFormula m :=
  if isOr then cleanMkOr A B else cleanMkAnd A B

private theorem leafSize_mkGate (isOr : Bool) (A B : DMFormula m) :
    (mkGate isOr A B).leafSize = A.leafSize + B.leafSize := by
  cases isOr <;> simp [mkGate]

private theorem occ_mkGate (isOr : Bool) (v : Fin m) (A B : DMFormula m) :
    (mkGate isOr A B).occ v = A.occ v + B.occ v := by
  cases isOr <;> rfl

private theorem eval_mkGate_comm (isOr : Bool) (A B : DMFormula m) (x : BitString m) :
    (mkGate isOr A B).eval x = (mkGate isOr B A).eval x := by
  cases isOr
  · simp [mkGate, Bool.and_comm]
  · simp [mkGate, Bool.or_comm]

private theorem two_le_leafSize_of_gate_isSiblingClean {isOr : Bool} {A B : DMFormula m}
    (hc : (mkGate isOr A B).IsSiblingClean) : 2 ≤ (mkGate isOr A B).leafSize := by
  cases isOr
  · have hA := one_le_leafSize_of_isSiblingClean hc.1 hc.2.2.1
    have hB := one_le_leafSize_of_isSiblingClean hc.2.1 hc.2.2.2.1
    simp only [mkGate, Bool.false_eq_true, ↓reduceIte, leafSize_and]; omega
  · have hA := one_le_leafSize_of_isSiblingClean hc.1 hc.2.2.1
    have hB := one_le_leafSize_of_isSiblingClean hc.2.1 hc.2.2.2.1
    simp only [mkGate, ↓reduceIte, leafSize_or]; omega

private theorem eval_gate_lit_restrictSimplify (isOr : Bool) (v : Fin m) (p : Bool)
    (B : DMFormula m) (x : BitString m) :
    (mkGate isOr (lit v p) (B.restrictSimplify v ((p == isOr)))).eval x =
      (mkGate isOr (lit v p) B).eval x := by
  by_cases h : x v = ((p == isOr))
  · have hupd : Function.update x v ((p == isOr)) = x := by
      funext i; by_cases hi : i = v
      · subst hi; simp [h]
      · simp [Function.update_of_ne hi]
    cases isOr
    · simp only [mkGate, Bool.false_eq_true, ↓reduceIte, eval_and, eval_restrictSimplify, hupd]
    · simp only [mkGate, ↓reduceIte, eval_or, eval_restrictSimplify, hupd]
  · cases isOr <;> cases hx : x v <;> cases p <;> simp_all [mkGate]

private theorem occ_eq_zero_symm_lit {v u : Fin m} {p q : Bool} (h : (lit u q).occ v = 0) :
    (lit v p).occ u = 0 := by
  simp only [occ_lit] at h ⊢
  by_cases huv : v = u
  · subst huv; simp at h
  · simp [huv]

private structure CleanRes (F : DMFormula m) where
  val : DMFormula m
  leaf_le : val.leafSize ≤ F.leafSize
  eval_eq : ∀ x, val.eval x = F.eval x
  occ_le : ∀ v, val.occ v ≤ F.occ v
  clean : val.IsSiblingClean

private def CleanRes.of_gate_annih_left (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (hA : rA.val = const isOr) : CleanRes (mkGate isOr A B) :=
  ⟨const isOr, by simp, fun x => by cases isOr <;> simp [mkGate, ← rA.eval_eq, hA],
    fun _ => Nat.zero_le _, trivial⟩

private def CleanRes.of_gate_id_left (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (rB : CleanRes B) (hA : rA.val = const (!isOr)) : CleanRes (mkGate isOr A B) :=
  ⟨rB.val, by have := rB.leaf_le; rw [leafSize_mkGate]; omega,
    fun x => by cases isOr <;> simp [mkGate, ← rA.eval_eq, ← rB.eval_eq, hA],
    fun v => by have := rB.occ_le v; rw [occ_mkGate]; omega, rB.clean⟩

private def CleanRes.of_gate_annih_right (isOr : Bool) {A B : DMFormula m} (rB : CleanRes B)
    (hB : rB.val = const isOr) : CleanRes (mkGate isOr A B) :=
  ⟨const isOr, by simp, fun x => by cases isOr <;> simp [mkGate, ← rB.eval_eq, hB],
    fun _ => Nat.zero_le _, trivial⟩

private def CleanRes.of_gate_id_right (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (rB : CleanRes B) (hB : rB.val = const (!isOr)) : CleanRes (mkGate isOr A B) :=
  ⟨rA.val, by have := rA.leaf_le; rw [leafSize_mkGate]; omega,
    fun x => by cases isOr <;> simp [mkGate, ← rA.eval_eq, ← rB.eval_eq, hB],
    fun v => by have := rA.occ_le v; rw [occ_mkGate]; omega, rA.clean⟩

private def CleanRes.of_gate_clean (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (rB : CleanRes B) (hncA : ∀ c, rA.val ≠ const c) (hncB : ∀ c, rB.val ≠ const c)
    (hdA : ∀ v p, rA.val = lit v p → rB.val.occ v = 0)
    (hdB : ∀ v p, rB.val = lit v p → rA.val.occ v = 0) : CleanRes (mkGate isOr A B) :=
  ⟨mkGate isOr rA.val rB.val,
    by have := rA.leaf_le; have := rB.leaf_le; rw [leafSize_mkGate, leafSize_mkGate]; omega,
    fun x => by cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq],
    fun v => by have := rA.occ_le v; have := rB.occ_le v; rw [occ_mkGate, occ_mkGate]; omega,
    by cases isOr <;> exact ⟨rA.clean, rB.clean, hncA, hncB, hdA, hdB⟩⟩

private def CleanRes.lift_gate_left_lit (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (rB : CleanRes B) {v : Fin m} {p : Bool} (hA : rA.val = lit v p)
    (rR : CleanRes (mkGate isOr (lit v p) (rB.val.restrictSimplify v ((p == isOr))))) :
    CleanRes (mkGate isOr A B) :=
  ⟨rR.val,
    by
      have h1 := rR.leaf_le; have h2 := leafSize_restrictSimplify_le rB.val v ((p == isOr))
      have h3 := rA.leaf_le; have h4 := rB.leaf_le
      rw [hA] at h3; simp only [leafSize_mkGate] at h1 ⊢; omega,
    fun x => by
      rw [rR.eval_eq x, eval_gate_lit_restrictSimplify, ← hA]
      cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq],
    fun w => by
      have h1 := rR.occ_le w; have h2 := occ_restrictSimplify_le rB.val v w ((p == isOr))
      have h3 := rA.occ_le w; have h4 := rB.occ_le w
      rw [hA] at h3; simp only [occ_mkGate] at h1 ⊢; omega,
    rR.clean⟩

private def CleanRes.lift_gate_right_lit (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (rB : CleanRes B) {v : Fin m} {p : Bool} (hB : rB.val = lit v p)
    (rR : CleanRes (mkGate isOr (rA.val.restrictSimplify v ((p == isOr))) (lit v p))) :
    CleanRes (mkGate isOr A B) :=
  ⟨rR.val,
    by
      have h1 := rR.leaf_le; have h2 := leafSize_restrictSimplify_le rA.val v ((p == isOr))
      have h3 := rA.leaf_le; have h4 := rB.leaf_le
      rw [hB] at h4; simp only [leafSize_mkGate] at h1 ⊢; omega,
    fun x => by
      rw [rR.eval_eq x, eval_mkGate_comm, eval_gate_lit_restrictSimplify, eval_mkGate_comm, ← hB]
      cases isOr <;> simp [mkGate, rA.eval_eq, rB.eval_eq],
    fun w => by
      have h1 := rR.occ_le w; have h2 := occ_restrictSimplify_le rA.val v w ((p == isOr))
      have h3 := rA.occ_le w; have h4 := rB.occ_le w
      rw [hB] at h4; simp only [occ_mkGate] at h1 ⊢; omega,
    rR.clean⟩

private def CleanRes.combineNonConst (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (rB : CleanRes B) (hncA : ∀ c, rA.val ≠ const c) (hncB : ∀ c, rB.val ≠ const c)
    (rec : ∀ G : DMFormula m, G.leafSize < (mkGate isOr A B).leafSize → CleanRes G) :
    CleanRes (mkGate isOr A B) :=
  match hA : rA.val with
  | const c => (hncA c hA).elim
  | lit v p =>
    if hv : 0 < rB.val.occ v then
      have hdec : (mkGate isOr (lit v p) (rB.val.restrictSimplify v ((p == isOr)))).leafSize <
          (mkGate isOr A B).leafSize := by
        have := leafSize_restrictSimplify_add_occ_le rB.val v ((p == isOr))
        have h1 := rA.leaf_le; have h2 := rB.leaf_le
        rw [hA] at h1; simp only [leafSize_mkGate, leafSize_lit] at h1 ⊢; omega
      CleanRes.lift_gate_left_lit isOr rA rB hA (rec _ hdec)
    else
      have hB0 : rB.val.occ v = 0 := by omega
      CleanRes.of_gate_clean isOr rA rB hncA hncB
        (fun w _ h => by rw [hA] at h; cases h; exact hB0)
        (fun u q h => by rw [hA]; exact occ_eq_zero_symm_lit (h ▸ hB0))
  | and _ _ | or _ _ =>
    match hB : rB.val with
    | const c => (hncB c hB).elim
    | lit v p =>
      if hv : 0 < rA.val.occ v then
        have hdec : (mkGate isOr (rA.val.restrictSimplify v ((p == isOr))) (lit v p)).leafSize <
            (mkGate isOr A B).leafSize := by
          have := leafSize_restrictSimplify_add_occ_le rA.val v ((p == isOr))
          have h1 := rA.leaf_le; have h2 := rB.leaf_le
          rw [hB] at h2; simp only [leafSize_mkGate, leafSize_lit] at h2 ⊢; omega
        CleanRes.lift_gate_right_lit isOr rA rB hB (rec _ hdec)
      else
        have hA0 : rA.val.occ v = 0 := by omega
        CleanRes.of_gate_clean isOr rA rB hncA hncB
          (fun _ _ h => by rw [hA] at h; cases h)
          (fun w _ h => by rw [hB] at h; cases h; exact hA0)
    | and _ _ | or _ _ =>
      CleanRes.of_gate_clean isOr rA rB hncA hncB
        (fun _ _ h => by rw [hA] at h; cases h)
        (fun _ _ h => by rw [hB] at h; cases h)

private def CleanRes.combineGate (isOr : Bool) {A B : DMFormula m} (rA : CleanRes A)
    (rB : CleanRes B)
    (rec : ∀ G : DMFormula m, G.leafSize < (mkGate isOr A B).leafSize → CleanRes G) :
    CleanRes (mkGate isOr A B) :=
  match hA : rA.val with
  | const c =>
    if hc : c = isOr then CleanRes.of_gate_annih_left isOr rA (hc ▸ hA)
    else CleanRes.of_gate_id_left isOr rA rB (by cases c <;> cases isOr <;> simp_all)
  | lit _ _ | and _ _ | or _ _ =>
    have hncA : ∀ c, rA.val ≠ const c := fun _ hc => by rw [hA] at hc; cases hc
    match hB : rB.val with
    | const c =>
      if hc : c = isOr then CleanRes.of_gate_annih_right isOr rB (hc ▸ hB)
      else CleanRes.of_gate_id_right isOr rA rB (by cases c <;> cases isOr <;> simp_all)
    | lit _ _ | and _ _ | or _ _ =>
      have hncB : ∀ c, rB.val ≠ const c := fun _ hc => by rw [hB] at hc; cases hc
      CleanRes.combineNonConst isOr rA rB hncA hncB rec

private theorem lex_lt_of_le_lt {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ ≤ a₂) (h2 : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) := by
  rcases h1.lt_or_eq with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ h2

/-- Bundled computable sibling-variable cleaner carrying its invariants across recursion on
`(F.leafSize, F.nodeSize)`. -/
private def siblingCleanAux (F : DMFormula m) : CleanRes F :=
  match F with
  | const c => ⟨const c, le_rfl, fun _ => rfl, fun _ => le_rfl, trivial⟩
  | lit i pos => ⟨lit i pos, le_rfl, fun _ => rfl, fun _ => le_rfl, trivial⟩
  | and A B =>
    CleanRes.combineGate false (siblingCleanAux A) (siblingCleanAux B)
      (fun G _ => siblingCleanAux G)
  | or A B =>
    CleanRes.combineGate true (siblingCleanAux A) (siblingCleanAux B)
      (fun G _ => siblingCleanAux G)
termination_by (F.leafSize, F.nodeSize)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ ‹_›
    | exact lex_lt_of_le_lt (by simp only [leafSize_and]; omega) (by simp only [nodeSize]; omega)
    | exact lex_lt_of_le_lt (by simp only [leafSize_or]; omega) (by simp only [nodeSize]; omega)

/-- Computable sibling-variable cleaner on `DMFormula m`: removes all internal constants and
simplifies sibling-literal occurrences `v ∧ G(v) ↦ v ∧ G(1)` and `v ∨ G(v) ↦ v ∨ G(0)`. -/
def siblingClean (F : DMFormula m) : DMFormula m :=
  (siblingCleanAux F).val

/-- `siblingClean` never increases leaf size. -/
theorem leafSize_siblingClean_le (F : DMFormula m) : F.siblingClean.leafSize ≤ F.leafSize :=
  (siblingCleanAux F).leaf_le

/-- `siblingClean` preserves semantic evaluation on every input. -/
@[simp] theorem eval_siblingClean (F : DMFormula m) (x : BitString m) :
    F.siblingClean.eval x = F.eval x :=
  (siblingCleanAux F).eval_eq x

/-- `siblingClean` never increases any variable's occurrence count. -/
theorem occ_siblingClean_le (F : DMFormula m) (v : Fin m) : F.siblingClean.occ v ≤ F.occ v :=
  (siblingCleanAux F).occ_le v

/-- The output of `siblingClean` is always sibling-clean. -/
theorem isSiblingClean_siblingClean (F : DMFormula m) : F.siblingClean.IsSiblingClean :=
  (siblingCleanAux F).clean

/-! ### Part 2: Pointwise truncated Subbotovskaya drop lemma -/

private theorem leafSize_cleanMkGate_comm (isOr : Bool) (A B : DMFormula m) :
    (cleanMkGate isOr A B).leafSize = (cleanMkGate isOr B A).leafSize := by
  have h : ∀ A B : DMFormula m,
      (cleanMkAnd A B).leafSize = (cleanMkAnd B A).leafSize ∧
      (cleanMkOr A B).leafSize = (cleanMkOr B A).leafSize := by
    intro A B; cases A with
    | const c => cases c <;> cases B with
      | const d => cases d <;> exact ⟨rfl, rfl⟩
      | lit _ _ | and _ _ | or _ _ => exact ⟨rfl, rfl⟩
    | lit _ _ | and _ _ | or _ _ => cases B with
      | const d => cases d <;> exact ⟨rfl, rfl⟩
      | lit _ _ | and _ _ | or _ _ =>
        exact ⟨by simp [cleanMkAnd, Nat.add_comm], by simp [cleanMkOr, Nat.add_comm]⟩
  cases isOr
  · exact (h A B).1
  · exact (h A B).2

private theorem drop_cleanMkGate_ge (isOr : Bool) (A B : DMFormula m) (v : Fin m) (b : Bool) :
    (mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v b).leafSize ≥
      (A.leafSize - (A.restrictSimplify v b).leafSize) +
      (B.leafSize - (B.restrictSimplify v b).leafSize) := by
  have hmk : ((mkGate isOr A B).restrictSimplify v b).leafSize ≤
      (A.restrictSimplify v b).leafSize + (B.restrictSimplify v b).leafSize := by
    cases isOr
    · exact leafSize_cleanMkAnd_le _ _
    · exact leafSize_cleanMkOr_le _ _
  have hA := leafSize_restrictSimplify_le A v b
  have hB := leafSize_restrictSimplify_le B v b
  rw [leafSize_mkGate]; omega

private theorem min_drop_gate_lit_left (isOr : Bool) {B : DMFormula m} {i : Fin m} {p : Bool}
    (hB1 : 1 ≤ B.leafSize) (hBo : B.occ i = 0) :
    3 * (mkGate isOr (lit i p) B).occ i ≤
      min ((mkGate isOr (lit i p) B).leafSize -
            ((mkGate isOr (lit i p) B).restrictSimplify i false).leafSize)
          (2 * (mkGate isOr (lit i p) B).occ i) +
      min ((mkGate isOr (lit i p) B).leafSize -
            ((mkGate isOr (lit i p) B).restrictSimplify i true).leafSize)
          (2 * (mkGate isOr (lit i p) B).occ i) := by
  have hocc : (mkGate isOr (lit i p) B).occ i = 1 := by rw [occ_mkGate]; simp [hBo]
  have hB0 := leafSize_restrictSimplify_le B i false
  have hB1' := leafSize_restrictSimplify_le B i true
  have hl : ∀ b : Bool, ((mkGate isOr (lit i p) B).restrictSimplify i b).leafSize =
      (cleanMkGate isOr (const (b != p)) (B.restrictSimplify i b)).leafSize := by
    intro b; cases isOr
    · simp [mkGate, cleanMkGate, restrictSimplify_and, restrictSimplify]
    · simp [mkGate, cleanMkGate, restrictSimplify_or, restrictSimplify]
  rw [hocc, hl false, hl true, leafSize_mkGate, leafSize_lit]
  cases isOr
  · cases p <;> simp [cleanMkGate, cleanMkAnd] <;> omega
  · cases p <;> simp [cleanMkGate, cleanMkOr] <;> omega

private theorem min_drop_gate_lit_right (isOr : Bool) {A : DMFormula m} {j : Fin m} {q : Bool}
    (hA1 : 1 ≤ A.leafSize) (hAo : A.occ j = 0) :
    3 * (mkGate isOr A (lit j q)).occ j ≤
      min ((mkGate isOr A (lit j q)).leafSize -
            ((mkGate isOr A (lit j q)).restrictSimplify j false).leafSize)
          (2 * (mkGate isOr A (lit j q)).occ j) +
      min ((mkGate isOr A (lit j q)).leafSize -
            ((mkGate isOr A (lit j q)).restrictSimplify j true).leafSize)
          (2 * (mkGate isOr A (lit j q)).occ j) := by
  have hL : (mkGate isOr A (lit j q)).leafSize = (mkGate isOr (lit j q) A).leafSize := by
    simp only [leafSize_mkGate, Nat.add_comm]
  have hO : (mkGate isOr A (lit j q)).occ j = (mkGate isOr (lit j q) A).occ j := by
    simp only [occ_mkGate, Nat.add_comm]
  have hR : ∀ b : Bool, ((mkGate isOr A (lit j q)).restrictSimplify j b).leafSize =
      ((mkGate isOr (lit j q) A).restrictSimplify j b).leafSize := by
    intro b; cases isOr
    · exact leafSize_cleanMkGate_comm false _ _
    · exact leafSize_cleanMkGate_comm true _ _
  rw [hL, hO, hR false, hR true]
  exact min_drop_gate_lit_left isOr hA1 hAo

private theorem min_drop_combine {dF0 dF1 dA0 dA1 dB0 dB1 oA oB : ℕ}
    (hd0 : dA0 + dB0 ≤ dF0) (hd1 : dA1 + dB1 ≤ dF1)
    (hA : 3 * oA ≤ min dA0 (2 * oA) + min dA1 (2 * oA))
    (hB : 3 * oB ≤ min dB0 (2 * oB) + min dB1 (2 * oB)) :
    3 * (oA + oB) ≤ min dF0 (2 * (oA + oB)) + min dF1 (2 * (oA + oB)) := by
  omega

private theorem min_drop_mono {dF0 dF1 dB0 dB1 o : ℕ}
    (hd0 : dB0 ≤ dF0) (hd1 : dB1 ≤ dF1)
    (hB : 3 * o ≤ min dB0 (2 * o) + min dB1 (2 * o)) :
    3 * o ≤ min dF0 (2 * o) + min dF1 (2 * o) := by
  omega

private theorem min_drop_gate_step (isOr : Bool) {A B : DMFormula m} (v : Fin m)
    (hc : (mkGate isOr A B).IsSiblingClean)
    (ihA : A.IsSiblingClean → 2 ≤ A.leafSize → 3 * A.occ v ≤
      min (A.leafSize - (A.restrictSimplify v false).leafSize) (2 * A.occ v) +
      min (A.leafSize - (A.restrictSimplify v true).leafSize) (2 * A.occ v))
    (ihB : B.IsSiblingClean → 2 ≤ B.leafSize → 3 * B.occ v ≤
      min (B.leafSize - (B.restrictSimplify v false).leafSize) (2 * B.occ v) +
      min (B.leafSize - (B.restrictSimplify v true).leafSize) (2 * B.occ v)) :
    3 * (mkGate isOr A B).occ v ≤
      min ((mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v false).leafSize)
          (2 * (mkGate isOr A B).occ v) +
      min ((mkGate isOr A B).leafSize - ((mkGate isOr A B).restrictSimplify v true).leafSize)
          (2 * (mkGate isOr A B).occ v) := by
  have hc' : A.IsSiblingClean ∧ B.IsSiblingClean ∧ (∀ c, A ≠ const c) ∧ (∀ c, B ≠ const c) ∧
      (∀ u p, A = lit u p → B.occ u = 0) ∧ (∀ u p, B = lit u p → A.occ u = 0) := by
    cases isOr <;> exact hc
  rcases hc' with ⟨hcA, hcB, hncA, hncB, hdisjA, hdisjB⟩
  have hA1 := one_le_leafSize_of_isSiblingClean hcA hncA
  have hB1 := one_le_leafSize_of_isSiblingClean hcB hncB
  have hdF0 := drop_cleanMkGate_ge isOr A B v false
  have hdF1 := drop_cleanMkGate_ge isOr A B v true
  have htwo : ∀ {G : DMFormula m}, G.IsSiblingClean → (∀ c, G ≠ const c) →
      (∀ u p, G ≠ lit u p) → 2 ≤ G.leafSize := by
    intro G hcG hncG hnlG
    cases G with
    | const c => exact (hncG c rfl).elim
    | lit u p => exact (hnlG u p rfl).elim
    | and C D => exact two_le_leafSize_of_gate_isSiblingClean (isOr := false) hcG
    | or C D => exact two_le_leafSize_of_gate_isSiblingClean (isOr := true) hcG
  cases A with
  | const c => exact (hncA c rfl).elim
  | lit i p =>
    by_cases hiv : i = v
    · subst hiv
      exact min_drop_gate_lit_left isOr hB1 (hdisjA i p rfl)
    · have hocc : (mkGate isOr (lit i p) B).occ v = B.occ v := by
        rw [occ_mkGate]
        simp [hiv]
      cases B with
      | const c => exact (hncB c rfl).elim
      | lit j q =>
        by_cases hjv : j = v
        · subst hjv
          exact min_drop_gate_lit_right isOr hA1 (hdisjB j q rfl)
        · have h0 : (mkGate isOr (lit i p) (lit j q)).occ v = 0 := by
            rw [occ_mkGate]
            simp [hiv, hjv]
          rw [h0]
          omega
      | and _ _ | or _ _ =>
        rw [hocc]
        exact min_drop_mono (Nat.le_of_add_left_le hdF0) (Nat.le_of_add_left_le hdF1)
          (ihB hcB (htwo hcB hncB (fun _ _ h => by cases h)))
  | and _ _ | or _ _ =>
    have hIHA := ihA hcA (htwo hcA hncA (fun _ _ h => by cases h))
    cases B with
    | const c => exact (hncB c rfl).elim
    | lit j q =>
      by_cases hjv : j = v
      · subst hjv
        exact min_drop_gate_lit_right isOr hA1 (hdisjB j q rfl)
      · simp only [occ_mkGate, occ_lit, hjv, ↓reduceIte, add_zero]
        exact min_drop_mono (Nat.le_of_add_right_le hdF0) (Nat.le_of_add_right_le hdF1) hIHA
    | and _ _ | or _ _ =>
      rw [occ_mkGate]
      exact min_drop_combine hdF0 hdF1 hIHA (ihB hcB (htwo hcB hncB (fun _ _ h => by cases h)))

/-- **Pointwise truncated Subbotovskaya drop lemma**: for any sibling-clean NNF formula `F` with
`2 ≤ F.leafSize` and any variable `v`, the two single-bit drops truncated at `2 * F.occ v` sum to
at least `3 * F.occ v`. -/
theorem min_drop_false_add_true_ge {F : DMFormula m} (hc : F.IsSiblingClean)
    (hL : 2 ≤ F.leafSize) (v : Fin m) :
    3 * F.occ v ≤
      min (F.leafSize - (F.restrictSimplify v false).leafSize) (2 * F.occ v) +
      min (F.leafSize - (F.restrictSimplify v true).leafSize) (2 * F.occ v) := by
  induction F with
  | const _ => simp at hL
  | lit _ _ => simp at hL
  | and A B ihA ihB => exact min_drop_gate_step false v hc ihA ihB
  | or A B ihA ihB => exact min_drop_gate_step true v hc ihA ihB

end Cslib.Circuits.Formula.Hastad.DMFormula

namespace Cslib.Circuits.Boolean

open BitString Finset Function Probability
open Cslib.Circuits.Boolean.WeightedThreshold
open Cslib.Circuits.Formula.Hastad

/-! ### Part 3: Prefix-free Polish counting of `DMFormula k` -/

private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, a => (a % 2 == 1) :: natToBits d (a / 2)

private theorem length_natToBits (d a : ℕ) : (natToBits d a).length = d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [natToBits, ih]

private theorem natToBits_inj {d a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (h : natToBits d a = natToBits d b) : a = b := by
  induction d generalizing a b with
  | zero => simp at ha hb; omega
  | succ d ih =>
    simp only [natToBits, List.cons.injEq] at h
    have ha' : a / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hb' : b / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hdiv := ih ha' hb' h.2
    have hmod : a % 2 = b % 2 := by
      have h1 := h.1
      have : a % 2 < 2 := Nat.mod_lt a (by omega)
      have : b % 2 < 2 := Nat.mod_lt b (by omega)
      by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;> simp_all
    omega

private def polishEncode {k : ℕ} : DMFormula k → List Bool
  | .const _ => []
  | .lit i pos => false :: pos :: natToBits (Nat.clog 2 k) i.val
  | .and A B => true :: false :: (polishEncode A ++ polishEncode B)
  | .or A B => true :: true :: (polishEncode A ++ polishEncode B)

private theorem length_polishEncode_add_two {k : ℕ} {F : DMFormula k}
    (hc : F.IsSiblingClean) (hnc : ∀ c, F ≠ .const c) :
    (polishEncode F).length + 2 = F.leafSize * (4 + Nat.clog 2 k) := by
  induction F with
  | const c => exact (hnc c rfl).elim
  | lit i pos =>
    simp only [polishEncode, List.length_cons, length_natToBits, DMFormula.leafSize_lit]
    ring
  | and A B ihA ihB =>
    have hA := ihA hc.1 hc.2.2.1
    have hB := ihB hc.2.1 hc.2.2.2.1
    simp only [polishEncode, List.length_cons, List.length_append, DMFormula.leafSize_and]
    linarith
  | or A B ihA ihB =>
    have hA := ihA hc.1 hc.2.2.1
    have hB := ihB hc.2.1 hc.2.2.2.1
    simp only [polishEncode, List.length_cons, List.length_append, DMFormula.leafSize_or]
    linarith

private theorem polishEncode_gate_step {k : ℕ} (isOr : Bool) {A₁ B₁ F₂ : DMFormula k}
    {r₁ r₂ : List Bool} (hc₁ : (DMFormula.mkGate isOr A₁ B₁).IsSiblingClean)
    (hc₂ : F₂.IsSiblingClean) (hnc₂ : ∀ c, F₂ ≠ .const c)
    (ihA : ∀ {F₂}, A₁.IsSiblingClean → (∀ c, A₁ ≠ .const c) → F₂.IsSiblingClean →
      (∀ c, F₂ ≠ .const c) → ∀ {r₁ r₂}, polishEncode A₁ ++ r₁ = polishEncode F₂ ++ r₂ →
        A₁ = F₂ ∧ r₁ = r₂)
    (ihB : ∀ {F₂}, B₁.IsSiblingClean → (∀ c, B₁ ≠ .const c) → F₂.IsSiblingClean →
      (∀ c, F₂ ≠ .const c) → ∀ {r₁ r₂}, polishEncode B₁ ++ r₁ = polishEncode F₂ ++ r₂ →
        B₁ = F₂ ∧ r₁ = r₂)
    (heq : polishEncode (DMFormula.mkGate isOr A₁ B₁) ++ r₁ = polishEncode F₂ ++ r₂) :
    DMFormula.mkGate isOr A₁ B₁ = F₂ ∧ r₁ = r₂ := by
  have hc₁' : A₁.IsSiblingClean ∧ B₁.IsSiblingClean ∧ (∀ c, A₁ ≠ .const c) ∧
      (∀ c, B₁ ≠ .const c) := by
    cases isOr <;> exact ⟨hc₁.1, hc₁.2.1, hc₁.2.2.1, hc₁.2.2.2.1⟩
  have hpair : ∀ {A₂ B₂}, A₂.IsSiblingClean → B₂.IsSiblingClean →
      (∀ c, A₂ ≠ .const c) → (∀ c, B₂ ≠ .const c) →
      (polishEncode A₁ ++ polishEncode B₁) ++ r₁ = (polishEncode A₂ ++ polishEncode B₂) ++ r₂ →
      (A₁ = A₂ ∧ B₁ = B₂) ∧ r₁ = r₂ := by
    intro A₂ B₂ hA₂ hB₂ hncA₂ hncB₂ h
    simp only [List.append_assoc] at h
    obtain ⟨rfl, hrest⟩ := ihA hc₁'.1 hc₁'.2.2.1 hA₂ hncA₂ h
    obtain ⟨rfl, hr⟩ := ihB hc₁'.2.1 hc₁'.2.2.2 hB₂ hncB₂ hrest
    exact ⟨⟨rfl, rfl⟩, hr⟩
  cases F₂ with
  | const c => exact (hnc₂ c rfl).elim
  | lit _ _ => cases isOr <;> simp [DMFormula.mkGate, polishEncode] at heq
  | and A₂ B₂ =>
    cases isOr
    · simp only [DMFormula.mkGate, Bool.false_eq_true, ↓reduceIte, polishEncode,
        List.cons_append, List.cons.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := hpair hc₂.1 hc₂.2.1 hc₂.2.2.1 hc₂.2.2.2.1 heq.2.2; exact ⟨rfl, hr⟩
    · simp [DMFormula.mkGate, polishEncode] at heq
  | or A₂ B₂ =>
    cases isOr
    · simp [DMFormula.mkGate, polishEncode] at heq
    · simp only [DMFormula.mkGate, ↓reduceIte, polishEncode,
        List.cons_append, List.cons.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := hpair hc₂.1 hc₂.2.1 hc₂.2.2.1 hc₂.2.2.2.1 heq.2.2; exact ⟨rfl, hr⟩

private theorem polishEncode_prefix_inj {k : ℕ} {F₁ F₂ : DMFormula k}
    (hc₁ : F₁.IsSiblingClean) (hnc₁ : ∀ c, F₁ ≠ .const c)
    (hc₂ : F₂.IsSiblingClean) (hnc₂ : ∀ c, F₂ ≠ .const c)
    {r₁ r₂ : List Bool} (heq : polishEncode F₁ ++ r₁ = polishEncode F₂ ++ r₂) :
    F₁ = F₂ ∧ r₁ = r₂ := by
  induction F₁ generalizing F₂ r₁ r₂ with
  | const c => exact (hnc₁ c rfl).elim
  | lit i₁ p₁ =>
    cases F₂ with
    | const c => exact (hnc₂ c rfl).elim
    | lit i₂ p₂ =>
      simp only [polishEncode, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨_, hp, hrest⟩
      rcases List.append_inj hrest (by simp [length_natToBits]) with ⟨hbits, hr⟩
      have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog one_lt_two k
      have hi : i₁ = i₂ := Fin.ext (natToBits_inj (lt_of_lt_of_le i₁.isLt hk)
        (lt_of_lt_of_le i₂.isLt hk) hbits)
      exact ⟨by subst hp; subst hi; rfl, hr⟩
    | and _ _ | or _ _ => simp [polishEncode] at heq
  | and A₁ B₁ ihA ihB => exact polishEncode_gate_step false hc₁ hc₂ hnc₂ ihA ihB heq
  | or A₁ B₁ ihA ihB => exact polishEncode_gate_step true hc₁ hc₂ hnc₂ ihA ihB heq

private theorem card_dmFormula_exact_le (k s : ℕ) (S : Finset (BooleanFunction k))
    (hS : ∀ f ∈ S, ∃ F : DMFormula k, F.IsSiblingClean ∧ (∀ c, F ≠ .const c) ∧
      F.leafSize = s ∧ F.eval = f) :
    #S ≤ 2 ^ (s * (4 + Nat.clog 2 k)) := by
  classical
  let N := s * (4 + Nat.clog 2 k)
  let encFun : (f : BooleanFunction k) → f ∈ S → BitString N := fun f hf =>
    let F := (hS f hf).choose
    fun idx => (polishEncode F).getD idx.val false
  have hinj : ∀ f₁ (hf₁ : f₁ ∈ S) f₂ (hf₂ : f₂ ∈ S), encFun f₁ hf₁ = encFun f₂ hf₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ heq
    have h₁ := (hS f₁ hf₁).choose_spec
    have h₂ := (hS f₂ hf₂).choose_spec
    have hlen₁ : (polishEncode (hS f₁ hf₁).choose).length + 2 = N := by
      rw [length_polishEncode_add_two h₁.1 h₁.2.1, h₁.2.2.1]
    have hlen₂ : (polishEncode (hS f₂ hf₂).choose).length + 2 = N := by
      rw [length_polishEncode_add_two h₂.1 h₂.2.1, h₂.2.2.1]
    have hlist : polishEncode (hS f₁ hf₁).choose = polishEncode (hS f₂ hf₂).choose := by
      apply List.ext_getElem (by omega)
      intro i hi₁ hi₂
      have hiN : i < N := by omega
      have hidx : (polishEncode (hS f₁ hf₁).choose).getD i false =
          (polishEncode (hS f₂ hf₂).choose).getD i false := congrFun heq ⟨i, hiN⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some] at hidx
      exact hidx
    have hF : (hS f₁ hf₁).choose = (hS f₂ hf₂).choose :=
      (polishEncode_prefix_inj h₁.1 h₁.2.1 h₂.1 h₂.2.1 (r₁ := []) (r₂ := [])
        (by simpa using hlist)).1
    rw [← h₁.2.2.2, ← h₂.2.2.2, hF]
  calc #S ≤ #(Finset.univ : Finset (BitString N)) :=
        card_le_card_of_injOn (fun f => if h : f ∈ S then encFun f h else fun _ => false)
          (fun _ _ => mem_univ _)
          (fun f₁ hf₁ f₂ hf₂ h => by
            simp only [mem_coe] at hf₁ hf₂
            dsimp only at h
            simp only [hf₁, hf₂, ↓reduceDIte] at h
            exact hinj f₁ hf₁ f₂ hf₂ h)
    _ = 2 ^ N := by simp [BitString]

private theorem sum_Icc_two_pow_mul_le {D : ℕ} (hD : 1 ≤ D) :
    ∀ M : ℕ, ∑ s ∈ Finset.Icc 1 M, 2 ^ (s * D) ≤ 2 ^ (M * D + 1)
  | 0 => by simp
  | M + 1 => by
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp)]
    have hle : M * D + 1 ≤ (M + 1) * D := by nlinarith
    calc 2 ^ ((M + 1) * D) + ∑ s ∈ Finset.Icc 1 M, 2 ^ (s * D)
        ≤ 2 ^ ((M + 1) * D) + 2 ^ (M * D + 1) :=
          Nat.add_le_add_left (sum_Icc_two_pow_mul_le hD M) _
      _ ≤ 2 ^ ((M + 1) * D) + 2 ^ ((M + 1) * D) :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hle) _
      _ = 2 ^ ((M + 1) * D + 1) := by ring

/-- **Prefix-free Polish counting of `DMFormula k`**: any family of `k`-bit Boolean functions
computed by `DMFormula k` formulas of leaf size at most `L` has cardinality at most
`2 ^ (L * (4 + Nat.clog 2 k) + 2)`. -/
theorem card_dmFormula_eval_le (k L : ℕ) (S : Finset (BooleanFunction k))
    (hS : ∀ f ∈ S, ∃ F : DMFormula k, F.leafSize ≤ L ∧ F.eval = f) :
    #S ≤ 2 ^ (L * (4 + Nat.clog 2 k) + 2) := by
  classical
  let D := 4 + Nat.clog 2 k
  let Sc : Finset (BooleanFunction k) := {fun _ => false, fun _ => true}
  let Ts : ℕ → Finset (BooleanFunction k) := fun s =>
    S.filter (fun f => ∃ F : DMFormula k, F.IsSiblingClean ∧ (∀ c, F ≠ .const c) ∧
      F.leafSize = s ∧ F.eval = f)
  have hsub : S ⊆ Sc ∪ (Finset.Icc 1 L).biUnion Ts := by
    intro f hf
    obtain ⟨F, hFL, rfl⟩ := hS f hf
    let G := F.siblingClean
    have hGL : G.leafSize ≤ L := (DMFormula.leafSize_siblingClean_le F).trans hFL
    have hGe : G.eval = F.eval := funext (DMFormula.eval_siblingClean F)
    have hGc : G.IsSiblingClean := DMFormula.isSiblingClean_siblingClean F
    cases hG : G with
    | const c =>
      refine mem_union_left _ ?_
      have heq : F.eval = fun _ => c := by
        rw [← hGe, hG]
        funext x
        exact DMFormula.eval_const c x
      rw [heq]
      cases c <;> simp [Sc]
    | lit _ _ | and _ _ | or _ _ =>
      have hnc : ∀ c, G ≠ .const c := by
        rw [hG]
        intro c h
        cases h
      have hs1 : 1 ≤ G.leafSize := DMFormula.one_le_leafSize_of_isSiblingClean hGc hnc
      refine mem_union_right _ (mem_biUnion.mpr ⟨G.leafSize, mem_Icc.mpr ⟨hs1, hGL⟩, ?_⟩)
      exact mem_filter.mpr ⟨hf, G, hGc, hnc, rfl, hGe⟩
  have hconst : #Sc ≤ 2 := (card_insert_le _ _).trans (by simp)
  have h2le : 2 ≤ 2 ^ (L * D + 1) :=
    (show (2 : ℕ) = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 _)
  calc #S ≤ #(Sc ∪ (Finset.Icc 1 L).biUnion Ts) := card_le_card hsub
    _ ≤ #Sc + ∑ s ∈ Finset.Icc 1 L, #(Ts s) :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    _ ≤ 2 + ∑ s ∈ Finset.Icc 1 L, 2 ^ (s * D) :=
        Nat.add_le_add hconst (sum_le_sum fun s _ =>
          card_dmFormula_exact_le k s (Ts s) (fun _ hf => (mem_filter.mp hf).2))
    _ ≤ 2 + 2 ^ (L * D + 1) := Nat.add_le_add_left (sum_Icc_two_pow_mul_le (by omega) L) 2
    _ ≤ 2 ^ (L * D + 1) + 2 ^ (L * D + 1) := Nat.add_le_add_right h2le _
    _ = 2 ^ (L * D + 2) := by ring

/-! ### Part 4: Elementary supermartingale step inequalities -/

/-- Truncated Subbotovskaya MGF inequality: for `2 ≤ M`, `0 < ε₀ < 1 / 2`, and `0 ≤ Y ≤ 2 / M`,
`(1 - Y) ^ (ε₀ * M) ≤ 1 - (1 - ε₀) * (ε₀ * M) * Y`. -/
private theorem rpow_one_sub_le_linear {M : ℕ} (hM : 2 ≤ M) {ε₀ Y : ℝ}
    (hε₀0 : 0 < ε₀) (hY0 : 0 ≤ Y) (hYM : Y ≤ 2 / (M : ℝ)) :
    (1 - Y) ^ (ε₀ * (M : ℝ)) ≤ 1 - (1 - ε₀) * (ε₀ * (M : ℝ)) * Y := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hY1 : Y ≤ 1 := hYM.trans ((div_le_one hMpos).mpr hM2)
  have h1 : 1 - Y ≤ Real.exp (-Y) := by linarith [Real.add_one_le_exp (-Y)]
  have hlam : 0 ≤ ε₀ * (M : ℝ) := by positivity
  have h2 : (1 - Y) ^ (ε₀ * (M : ℝ)) ≤ Real.exp (-(ε₀ * (M : ℝ) * Y)) := by
    calc (1 - Y) ^ (ε₀ * (M : ℝ))
        ≤ (Real.exp (-Y)) ^ (ε₀ * (M : ℝ)) := Real.rpow_le_rpow (by linarith) h1 hlam
      _ = Real.exp (-Y * (ε₀ * (M : ℝ))) := (Real.exp_mul (-Y) _).symm
      _ = Real.exp (-(ε₀ * (M : ℝ) * Y)) := by ring_nf
  have h3 := Real.exp_neg_le_one_sub_add_sq_div_two (x := ε₀ * (M : ℝ) * Y) (by positivity)
  have hMY : (M : ℝ) * Y ≤ 2 := by
    have := (le_div_iff₀ hMpos).mp hYM
    linarith
  have hsq : (ε₀ * (M : ℝ) * Y) ^ 2 / 2 ≤ ε₀ * (ε₀ * (M : ℝ) * Y) := by
    calc (ε₀ * (M : ℝ) * Y) ^ 2 / 2
        = (ε₀ * (ε₀ * (M : ℝ) * Y)) * ((M : ℝ) * Y / 2) := by ring
      _ ≤ (ε₀ * (ε₀ * (M : ℝ) * Y)) * 1 := by
          gcongr
          linarith
      _ = ε₀ * (ε₀ * (M : ℝ) * Y) := mul_one _
  linarith

/-- Deterministic drift comparison `exp (-γ / n) * n ^ (-γ) ≤ (n + 1) ^ (-γ)` for `n ≥ 1` and
`γ ≥ 0`. -/
private theorem exp_neg_div_mul_rpow_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp (-γ / (n : ℝ)) * (n : ℝ) ^ (-γ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-γ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    have hEq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 := by
      push_cast; field_simp; ring
    rw [hEq]
    exact Real.add_one_le_exp _
  have hpow : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ γ ≤ Real.exp (γ / (n : ℝ)) := by
    calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ γ
        ≤ (Real.exp (1 / (n : ℝ))) ^ γ := Real.rpow_le_rpow (by positivity) hstep hγ
      _ = Real.exp (1 / (n : ℝ) * γ) := (Real.exp_mul _ _).symm
      _ = Real.exp (γ / (n : ℝ)) := by ring_nf
  rw [Real.div_rpow hn1.le hn0.le, div_le_iff₀ (Real.rpow_pos_of_pos hn0 γ)] at hpow
  rw [Real.rpow_neg hn0.le, Real.rpow_neg hn1.le, neg_div, Real.exp_neg]
  rw [← mul_inv, inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hn1 γ)]
  linarith

/-- Bernoulli tangent inequality: `u ^ (A - 1) * (u + A * δ) ≤ (u + δ) ^ A` for `u, δ ≥ 0` and
`A ≥ 1`. -/
private theorem pow_mul_add_mul_le_add_pow {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ) :
    ∀ {A : ℕ}, 1 ≤ A → u ^ (A - 1) * (u + (A : ℝ) * δ) ≤ (u + δ) ^ A
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_mul_add_mul_le_add_pow hu hδ (A := k + 1) (by omega)
    have hrem : 0 ≤ ((k : ℝ) + 1) * u ^ k * δ ^ 2 := by positivity
    have hdiff : (u + δ) * (u ^ k * (u + ((k + 1 : ℕ) : ℝ) * δ)) -
        u ^ (k + 1) * (u + ((k + 2 : ℕ) : ℝ) * δ) = ((k : ℝ) + 1) * u ^ k * δ ^ 2 := by
      push_cast; ring
    calc u ^ (k + 1) * (u + ((k + 2 : ℕ) : ℝ) * δ)
        ≤ (u + δ) * (u ^ k * (u + ((k + 1 : ℕ) : ℝ) * δ)) := by linarith
      _ ≤ (u + δ) * (u + δ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (u + δ) ^ (k + 2) := by ring

/-- Exact one-step convexity supermartingale inequality for block survival on a non-heavy step. -/
private theorem block_convexity_step {n K A : ℕ} (hnK : 2 * K < n) (hAn : A ≤ n) :
    ((A : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (A - 1) +
      (1 - (A : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ A ≤
      (1 - (K : ℝ) / (n : ℝ)) ^ A := by
  by_cases hA : A = 0
  · subst hA; simp
  by_cases hK : K = 0
  · subst hK; simp
  have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA
  have hn1 : 1 ≤ n - 1 := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set u : ℝ := 1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)
  set δ : ℝ := (K : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
  have hu : 0 ≤ u := by
    rw [sub_nonneg, div_le_one hnm1]
    exact_mod_cast (show K ≤ n - 1 by omega)
  have hδ : 0 ≤ δ := by positivity
  have hud : u + δ = 1 - (K : ℝ) / (n : ℝ) := by
    simp only [u, δ, hnm1_eq]
    have hnm1' : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlhs : ((A : ℝ) / (n : ℝ)) * u ^ (A - 1) + (1 - (A : ℝ) / (n : ℝ)) * u ^ A =
      u ^ (A - 1) * (u + (A : ℝ) * δ) := by
    have hpow : u ^ A = u ^ (A - 1) * u := by
      conv_lhs => rw [← Nat.sub_add_cancel hA1, pow_succ]
    rw [hpow]
    simp only [u, δ]
    have hn_ne : (n : ℝ) ≠ 0 := hn0.ne'
    have hnm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hnm1.ne'
    field_simp
    ring
  rw [hlhs, ← hud]
  exact pow_mul_add_mul_le_add_pow hu hδ hA1

/-! ### Part 5: Finite adaptive heavy-variable restriction tree and exact uniformity -/

/-- Expectation of a terminal payoff `Φ F_T live_T y_T H_T` under the finite adaptive
heavy-variable restriction tree stopping once `live.card ≤ 2 * K_live`. -/
private noncomputable def adaptiveExpect {m : ℕ} (M K_live : ℕ)
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) : ℝ :=
  let F' := F.siblingClean
  if live.card ≤ 2 * K_live then
    Φ F' live y H
  else if hheavy : 2 ≤ F'.leafSize ∧ ∃ v ∈ live, F'.leafSize ≤ M * F'.occ v then
    (1 / 2 : ℝ) *
      (adaptiveExpect M K_live Φ (F'.restrictSimplify (Classical.choose hheavy.2) false)
          (live.erase (Classical.choose hheavy.2))
          (Function.update y (Classical.choose hheavy.2) false) (H + 1) +
        adaptiveExpect M K_live Φ (F'.restrictSimplify (Classical.choose hheavy.2) true)
          (live.erase (Classical.choose hheavy.2))
          (Function.update y (Classical.choose hheavy.2) true) (H + 1))
  else
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (adaptiveExpect M K_live Φ (F'.restrictSimplify v.val false) (live.erase v.val)
          (Function.update y v.val false) H +
        adaptiveExpect M K_live Φ (F'.restrictSimplify v.val true) (live.erase v.val)
          (Function.update y v.val true) H)
termination_by live.card
decreasing_by
  all_goals
    first
    | exact Finset.card_erase_lt_of_mem v.property
    | exact Finset.card_erase_lt_of_mem (Classical.choose_spec hheavy.2).1

private theorem leafSize_restrictSimplify_le_of_heavy {m M : ℕ} (hM : 1 ≤ M)
    {F : DMFormula m} {v : Fin m} (hheavy : F.leafSize ≤ M * F.occ v) (b : Bool) :
    ((F.restrictSimplify v b).leafSize : ℝ) ≤ (1 - 1 / (M : ℝ)) * (F.leafSize : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h1 : ((F.restrictSimplify v b).leafSize : ℝ) + (F.occ v : ℝ) ≤ (F.leafSize : ℝ) := by
    exact_mod_cast DMFormula.leafSize_restrictSimplify_add_occ_le F v b
  have h2 : (F.leafSize : ℝ) / (M : ℝ) ≤ (F.occ v : ℝ) :=
    (div_le_iff₀' hMpos).mpr (by exact_mod_cast hheavy)
  have h3 : (1 - 1 / (M : ℝ)) * (F.leafSize : ℝ) =
      (F.leafSize : ℝ) - (F.leafSize : ℝ) / (M : ℝ) := by ring
  linarith

/-- State invariant maintained along every path of the adaptive heavy-variable restriction tree. -/
private def StateInv {m : ℕ} (L₀ M K_live : ℕ) (F₀ : DMFormula m)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) : Prop :=
  (∀ v, v ∉ live → F.occ v = 0) ∧
  (∀ z : BitString m, (∀ i, i ∉ live → z i = y i) → F.eval z = F₀.eval z) ∧
  ((F.leafSize : ℝ) * Real.exp ((H : ℝ) / (M : ℝ)) ≤ L₀) ∧
  H ≤ ⌈(M : ℝ) * Real.log L₀⌉₊ ∧
  2 * K_live ≤ live.card

private theorem stateInv_init {m : ℕ} {L₀ M K_live : ℕ} (hK : 2 * K_live ≤ m)
    (F₀ : DMFormula m) (hL : F₀.leafSize ≤ L₀) :
    StateInv L₀ M K_live F₀ F₀ univ (fun _ => false) 0 := by
  refine ⟨fun _ hv => (hv (mem_univ _)).elim, fun _ _ => rfl, ?_, Nat.zero_le _, ?_⟩
  · simp only [Nat.cast_zero, zero_div, Real.exp_zero, mul_one]
    exact_mod_cast hL
  · simpa using hK

private theorem stateInv_siblingClean {m L₀ M K_live : ℕ} {F₀ F : DMFormula m}
    {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : StateInv L₀ M K_live F₀ F live y H) :
    StateInv L₀ M K_live F₀ F.siblingClean live y H := by
  rcases h with ⟨hocc, heval, hshrink, hH, hcard⟩
  refine ⟨fun v hv => Nat.eq_zero_of_le_zero ((DMFormula.occ_siblingClean_le F v).trans_eq
      (hocc v hv)),
    fun z hz => (DMFormula.eval_siblingClean F z).trans (heval z hz), ?_, hH, hcard⟩
  have hL : (F.siblingClean.leafSize : ℝ) ≤ F.leafSize :=
    Nat.cast_le.mpr (DMFormula.leafSize_siblingClean_le F)
  exact (mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le).trans hshrink

private theorem stateInv_nonHeavyStep {m L₀ M K_live : ℕ} {F₀ F : DMFormula m}
    {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : StateInv L₀ M K_live F₀ F live y H) (hlt : 2 * K_live < live.card)
    {v : Fin m} (hv : v ∈ live) (b : Bool) :
    StateInv L₀ M K_live F₀ (F.restrictSimplify v b) (live.erase v) (Function.update y v b) H := by
  rcases h with ⟨hocc, heval, hshrink, hH, _⟩
  refine ⟨fun w hw => ?_, fun z hz => ?_, ?_, hH, ?_⟩
  · by_cases hwv : w = v
    · subst hwv; exact DMFormula.occ_restrictSimplify_self F w b
    · have hwl : w ∉ live := fun hmem => hw (mem_erase.mpr ⟨hwv, hmem⟩)
      exact Nat.eq_zero_of_le_zero ((DMFormula.occ_restrictSimplify_le F v w b).trans_eq
        (hocc w hwl))
  · rw [DMFormula.eval_restrictSimplify]
    have hzv : z v = b := by simpa using hz v (notMem_erase v live)
    have hupd : Function.update z v b = z := by
      funext i; by_cases hi : i = v
      · subst hi; simp [hzv]
      · simp [Function.update_of_ne hi]
    rw [hupd]
    refine heval z fun i hi => ?_
    have hiv : i ≠ v := fun heq => hi (heq ▸ hv)
    simpa [Function.update_of_ne hiv] using hz i (fun hmem => hi (mem_of_mem_erase hmem))
  · have hL : ((F.restrictSimplify v b).leafSize : ℝ) ≤ F.leafSize :=
      Nat.cast_le.mpr (DMFormula.leafSize_restrictSimplify_le F v b)
    exact (mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le).trans hshrink
  · rw [card_erase_of_mem hv]; omega

private theorem stateInv_heavyStep {m L₀ M K_live : ℕ} (hL₀ : 2 ≤ L₀) (hM : 2 ≤ M)
    {F₀ F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : StateInv L₀ M K_live F₀ F live y H) (hlt : 2 * K_live < live.card)
    (hF2 : 2 ≤ F.leafSize) {v : Fin m} (hv : v ∈ live) (hheavy : F.leafSize ≤ M * F.occ v)
    (b : Bool) :
    StateInv L₀ M K_live F₀ (F.restrictSimplify v b) (live.erase v)
      (Function.update y v b) (H + 1) := by
  have hbase := stateInv_nonHeavyStep h hlt hv b
  rcases h with ⟨_, _, hshrink, _, _⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hdrop := leafSize_restrictSimplify_le_of_heavy (by omega) hheavy b
  have hshrink' : ((F.restrictSimplify v b).leafSize : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) ≤
      L₀ := by
    have hexp1 : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (M : ℝ)))]
    have hprod : Real.exp (-(1 / (M : ℝ))) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) =
        Real.exp ((H : ℝ) / (M : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc ((F.restrictSimplify v b).leafSize : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ))
        ≤ (1 - 1 / (M : ℝ)) * (F.leafSize : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hdrop (Real.exp_pos _).le
      _ ≤ Real.exp (-(1 / (M : ℝ))) * (F.leafSize : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) :=
          by gcongr
      _ = (F.leafSize : ℝ) * (Real.exp (-(1 / (M : ℝ))) *
            Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ))) := by ring
      _ = (F.leafSize : ℝ) * Real.exp ((H : ℝ) / (M : ℝ)) := by rw [hprod]
      _ ≤ L₀ := hshrink
  have hH' : H + 1 ≤ ⌈(M : ℝ) * Real.log L₀⌉₊ := by
    have h2e : (2 : ℝ) * Real.exp ((H : ℝ) / (M : ℝ)) ≤ (L₀ : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.mpr hF2) (Real.exp_pos _).le).trans hshrink
    have hL₀pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log (by positivity) h2e
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hMlog2 : (1 : ℝ) ≤ (M : ℝ) * Real.log 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlog hMpos.le
    have hsimp : (M : ℝ) * (Real.log 2 + (H : ℝ) / (M : ℝ)) = (M : ℝ) * Real.log 2 + (H : ℝ) := by
      field_simp
    have hbound : ((H + 1 : ℕ) : ℝ) ≤ (M : ℝ) * Real.log L₀ := by push_cast; linarith
    exact_mod_cast hbound.trans (Nat.le_ceil _)
  exact ⟨hbase.1, hbase.2.1, hshrink', hH', hbase.2.2.2.2⟩

/-- Monotonicity of `adaptiveExpect` restricted to reachable states satisfying `StateInv`. -/
private theorem adaptiveExpect_mono_on {m L₀ M K_live : ℕ} (hL₀ : 2 ≤ L₀) (hM : 2 ≤ M)
    {F₀ : DMFormula m} {Φ₁ Φ₂ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ}
    (hle : ∀ F live y H, StateInv L₀ M K_live F₀ F live y H → live.card ≤ 2 * K_live →
      Φ₁ F live y H ≤ Φ₂ F live y H) :
    ∀ {F live y H}, StateInv L₀ M K_live F₀ F live y H →
      adaptiveExpect M K_live Φ₁ F live y H ≤ adaptiveExpect M K_live Φ₂ F live y H := by
  intro F live y H hinv
  induction hn : live.card using Nat.strong_induction_on generalizing F live y H with
  | _ n ih =>
    rw [adaptiveExpect, adaptiveExpect]; dsimp only
    have hinv' := stateInv_siblingClean hinv
    split_ifs with hstop hheavy
    · exact hle _ _ _ _ hinv' hstop
    · have hlt : 2 * K_live < live.card := by omega
      have hv := (Classical.choose_spec hheavy.2).1
      have hh := (Classical.choose_spec hheavy.2).2
      gcongr
      · exact ih _ (hn ▸ card_erase_lt_of_mem hv)
          (stateInv_heavyStep hL₀ hM hinv' hlt hheavy.1 hv hh false) rfl
      · exact ih _ (hn ▸ card_erase_lt_of_mem hv)
          (stateInv_heavyStep hL₀ hM hinv' hlt hheavy.1 hv hh true) rfl
    · have hlt : 2 * K_live < live.card := by omega
      gcongr with v _
      · exact ih _ (hn ▸ card_erase_lt_of_mem v.property)
          (stateInv_nonHeavyStep hinv' hlt v.property false) rfl
      · exact ih _ (hn ▸ card_erase_lt_of_mem v.property)
          (stateInv_nonHeavyStep hinv' hlt v.property true) rfl

private theorem adaptiveExpect_add {m M K_live : ℕ}
    (Φ₁ Φ₂ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ) :
    ∀ (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ),
      adaptiveExpect M K_live (fun F' l' y' H' => Φ₁ F' l' y' H' + Φ₂ F' l' y' H') F live y H =
        adaptiveExpect M K_live Φ₁ F live y H + adaptiveExpect M K_live Φ₂ F live y H := by
  intro F live y H
  induction hn : live.card using Nat.strong_induction_on generalizing F live y H with
  | _ n ih =>
    rw [adaptiveExpect, adaptiveExpect, adaptiveExpect]; dsimp only
    split_ifs with hstop hheavy
    · rfl
    · have hv := (Classical.choose_spec hheavy.2).1
      rw [ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ _ _ rfl,
        ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ _ _ rfl]; ring
    · rw [← mul_add, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun v _ => ?_
      rw [ih _ (hn ▸ card_erase_lt_of_mem v.property) _ _ _ _ rfl,
        ih _ (hn ▸ card_erase_lt_of_mem v.property) _ _ _ _ rfl]; ring

private theorem adaptiveExpect_eq_of_step {m M K_live : ℕ}
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (hclean : ∀ F live y H, Φ F.siblingClean live y H = Φ F live y H)
    (hstep : ∀ F live y H, 2 * K_live < live.card → ∀ v ∈ live, ∀ dH ≤ 1,
      (1 / 2 : ℝ) * (Φ (F.restrictSimplify v false) (live.erase v)
          (Function.update y v false) (H + dH) +
        Φ (F.restrictSimplify v true) (live.erase v)
          (Function.update y v true) (H + dH)) = Φ F live y H) :
    ∀ F live y H, adaptiveExpect M K_live Φ F live y H = Φ F live y H := by
  intro F live y H
  induction hn : live.card using Nat.strong_induction_on generalizing F live y H with
  | _ n ih =>
    rw [adaptiveExpect]; dsimp only
    split_ifs with hstop hheavy
    · exact hclean F live y H
    · have hv := (Classical.choose_spec hheavy.2).1
      rw [ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ _ _ rfl,
        ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ _ _ rfl,
        hstep _ _ _ _ (by omega) _ hv 1 le_rfl, hclean]
    · have hpos : (live.card : ℝ) ≠ 0 := by exact_mod_cast (show 0 < live.card by omega).ne'
      have hcongr : ∀ v ∈ live.attach,
          adaptiveExpect M K_live Φ (F.siblingClean.restrictSimplify v.val false)
            (live.erase v.val) (Function.update y v.val false) H +
          adaptiveExpect M K_live Φ (F.siblingClean.restrictSimplify v.val true)
            (live.erase v.val) (Function.update y v.val true) H = 2 * Φ F live y H := by
        intro v _
        rw [ih _ (hn ▸ card_erase_lt_of_mem v.property) _ _ _ _ rfl,
          ih _ (hn ▸ card_erase_lt_of_mem v.property) _ _ _ _ rfl]
        have := hstep F.siblingClean live y H (by omega) v.val v.property 0 (Nat.zero_le 1)
        rw [Nat.add_zero, hclean] at this; linarith
      rw [sum_congr rfl hcongr, sum_const, card_attach, nsmul_eq_mul]; field_simp

private theorem adaptiveExpect_const {m M K_live : ℕ} (c : ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun _ _ _ _ => c) F live y H = c :=
  adaptiveExpect_eq_of_step _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => by ring) F live y H

private theorem adaptiveExpect_sum {m M K_live : ℕ} {ι : Type*} (s : Finset ι)
    (Φ : ι → DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun F' l' y' H' => ∑ i ∈ s, Φ i F' l' y' H') F live y H =
      ∑ i ∈ s, adaptiveExpect M K_live (Φ i) F live y H := by
  classical
  induction s using Finset.induction with
  | empty => simpa using adaptiveExpect_const (M := M) (K_live := K_live) 0 F live y H
  | insert a s ha ih =>
    have h1 : (fun F' l' y' H' => ∑ i ∈ insert a s, Φ i F' l' y' H') =
        (fun F' l' y' H' => Φ a F' l' y' H' + ∑ i ∈ s, Φ i F' l' y' H') := by
      funext F' l' y' H'; exact sum_insert ha
    rw [h1, adaptiveExpect_add, ih, sum_insert ha]

private theorem adaptiveExpect_const_mul {m M K_live : ℕ} (c : ℝ)
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ) :
    ∀ (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ),
      adaptiveExpect M K_live (fun F' l' y' H' => c * Φ F' l' y' H') F live y H =
        c * adaptiveExpect M K_live Φ F live y H := by
  intro F live y H
  induction hn : live.card using Nat.strong_induction_on generalizing F live y H with
  | _ n ih =>
    rw [adaptiveExpect, adaptiveExpect]; dsimp only
    split_ifs with hstop hheavy
    · rfl
    · have hv := (Classical.choose_spec hheavy.2).1
      rw [ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ _ _ rfl,
        ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ _ _ rfl]; ring
    · conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine sum_congr rfl fun v _ => ?_
      rw [ih _ (hn ▸ card_erase_lt_of_mem v.property) _ _ _ _ rfl,
        ih _ (hn ▸ card_erase_lt_of_mem v.property) _ _ _ _ rfl, mul_add]

/-- Average of `f` over all completions of `y` on the remaining live coordinates `live`. -/
private noncomputable def finishUniform {m : ℕ} (f : BitString m → ℝ) (live : Finset (Fin m))
    (y : BitString m) : ℝ :=
  (1 / (2 : ℝ) ^ live.card) *
    ∑ z ∈ Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i), f z

private theorem finishUniform_step {m : ℕ} (f : BitString m → ℝ) (live : Finset (Fin m))
    (y : BitString m) {v : Fin m} (hv : v ∈ live) :
    (1 / 2 : ℝ) * (finishUniform f (live.erase v) (Function.update y v false) +
      finishUniform f (live.erase v) (Function.update y v true)) = finishUniform f live y := by
  let S := Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i)
  let Sb : Bool → Finset (BitString m) := fun b =>
    Finset.univ.filter (fun z : BitString m =>
      ∀ i, i ∉ live.erase v → z i = Function.update y v b i)
  have hSb : ∀ b : Bool, Sb b = S.filter (fun z => z v = b) := by
    intro b; ext z
    simp only [S, Sb, mem_filter, mem_univ, true_and, mem_erase, not_and_or, not_not]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, by simpa using h v (Or.inl rfl)⟩
      have hiv : i ≠ v := fun heq => hi (heq ▸ hv)
      simpa [Function.update_of_ne hiv] using h i (Or.inr hi)
    · rintro ⟨hz, hzv⟩ i (rfl | hi)
      · simpa using hzv
      · by_cases hiv : i = v
        · subst hiv; simpa using hzv
        · simpa [Function.update_of_ne hiv] using hz i hi
  have hS1 : Sb true = S.filter (fun z => ¬ z v = false) := by
    rw [hSb true]; ext z; simp only [mem_filter, Bool.eq_false_iff, not_not]
  have hsum : ∑ z ∈ Sb false, f z + ∑ z ∈ Sb true, f z = ∑ z ∈ S, f z := by
    rw [hSb false, hS1]
    exact sum_filter_add_sum_filter_not S (fun z => z v = false) f
  have hcard : live.card = (live.erase v).card + 1 := (card_erase_add_one hv).symm
  simp only [finishUniform]
  change (1 / 2 : ℝ) * ((1 / 2 ^ (live.erase v).card) * ∑ z ∈ Sb false, f z +
      (1 / 2 ^ (live.erase v).card) * ∑ z ∈ Sb true, f z) = (1 / 2 ^ live.card) * ∑ z ∈ S, f z
  rw [← mul_add, hsum, hcard, pow_succ]
  ring

/-- **Exact uniformity of the adaptive heavy-variable restriction tree**: finishing the remaining
live coordinates with independent fair coins reproduces the exact uniform average on
`BitString m`. -/
private theorem adaptiveExpect_finishUniform {m M K_live : ℕ} (f : BitString m → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun _ l' y' _ => finishUniform f l' y') F live y H =
      finishUniform f live y :=
  adaptiveExpect_eq_of_step _ (fun _ _ _ _ => rfl)
    (fun _ live y _ _ _ hv _ _ => finishUniform_step f live y hv) F live y H

/-! ### Part 6: Shrinkage supermartingale and block-survival convexity supermartingale -/

/-- Shrinkage supermartingale potential: `0` once `F.leafSize ≤ 1`, otherwise
`F.leafSize ^ lam * (live.card + 1) ^ (-γ)`. -/
private noncomputable def shrinkPot {m : ℕ} (lam γ : ℝ) (F : DMFormula m)
    (live : Finset (Fin m)) : ℝ :=
  if F.leafSize ≤ 1 then 0
  else (F.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ)

private theorem shrinkPot_nonneg {m : ℕ} (lam γ : ℝ) (F : DMFormula m)
    (live : Finset (Fin m)) : 0 ≤ shrinkPot lam γ F live := by
  simp only [shrinkPot]
  split_ifs
  · exact le_rfl
  · positivity

private theorem shrinkPot_siblingClean_le {m : ℕ} {lam γ : ℝ} (hlam : 0 ≤ lam)
    (F : DMFormula m) (live : Finset (Fin m)) :
    shrinkPot lam γ F.siblingClean live ≤ shrinkPot lam γ F live := by
  simp only [shrinkPot]
  have hle := DMFormula.leafSize_siblingClean_le F
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · omega
  · gcongr

private theorem shrinkPot_heavy_step_le {m M K_live : ℕ} (hM : 2 ≤ M)
    {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    {F' : DMFormula m} {live : Finset (Fin m)} {v : Fin m}
    (hlt : 2 * K_live < live.card) (hL2 : 2 ≤ F'.leafSize) (hv : v ∈ live)
    (hh : F'.leafSize ≤ M * F'.occ v) (b : Bool) :
    shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M)) (F'.restrictSimplify v b) (live.erase v) ≤
      shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M)) F' live := by
  set lam : ℝ := ε₀ * M
  set γ : ℝ := (3 / 2) * (1 - ε₀) * lam
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := by positivity
  have h1e : 0 < 1 - ε₀ := by linarith
  have hγ : 0 ≤ γ := by positivity
  have hnot1 : ¬ F'.leafSize ≤ 1 := by omega
  simp only [shrinkPot, hnot1, ↓reduceIte]
  split_ifs with hb
  · positivity
  · have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
    have hdrop := leafSize_restrictSimplify_le_of_heavy (by omega) hh b
    have h1M : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (M : ℝ)))]
    have h1M_nn : 0 ≤ 1 - 1 / (M : ℝ) := by
      rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast (show 1 ≤ M by omega)
    have hLrpow : ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam ≤
        Real.exp (-ε₀) * (F'.leafSize : ℝ) ^ lam := by
      calc ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam
          ≤ ((1 - 1 / (M : ℝ)) * (F'.leafSize : ℝ)) ^ lam :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdrop hlam.le
        _ = (1 - 1 / (M : ℝ)) ^ lam * (F'.leafSize : ℝ) ^ lam := Real.mul_rpow h1M_nn hLpos.le
        _ ≤ (Real.exp (-(1 / (M : ℝ)))) ^ lam * (F'.leafSize : ℝ) ^ lam := by gcongr
        _ = Real.exp (-(1 / (M : ℝ)) * lam) * (F'.leafSize : ℝ) ^ lam := by rw [← Real.exp_mul]
        _ = Real.exp (-ε₀) * (F'.leafSize : ℝ) ^ lam := by congr 2; simp only [lam]; field_simp
    have hcard_pos : 1 ≤ live.card := by omega
    have hγ_le : γ / (live.card : ℝ) ≤ ε₀ := by
      have hn_gt : ((2 * K_live : ℕ) : ℝ) < (live.card : ℝ) := by exact_mod_cast hlt
      rw [div_le_iff₀ (Nat.cast_pos.mpr hcard_pos)]
      simp only [γ, lam]; nlinarith
    have hexp_le : Real.exp (-ε₀) ≤ Real.exp (-γ / (live.card : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have hdrift := exp_neg_div_mul_rpow_le hcard_pos hγ
    rw [card_erase_add_one hv]
    calc ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)
        ≤ (Real.exp (-ε₀) * (F'.leafSize : ℝ) ^ lam) * (live.card : ℝ) ^ (-γ) := by gcongr
      _ ≤ (Real.exp (-γ / (live.card : ℝ)) * (F'.leafSize : ℝ) ^ lam) *
            (live.card : ℝ) ^ (-γ) := by gcongr
      _ = (F'.leafSize : ℝ) ^ lam *
            (Real.exp (-γ / (live.card : ℝ)) * (live.card : ℝ) ^ (-γ)) := by ring
      _ ≤ (F'.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ) := by gcongr

private theorem shrinkPot_nonHeavy_child_le {m M : ℕ} (hM : 2 ≤ M)
    {ε₀ : ℝ} (hε₀0 : 0 < ε₀)
    {F' : DMFormula m} {live : Finset (Fin m)} {v : Fin m}
    (hL2 : 2 ≤ F'.leafSize) (hv : v ∈ live) (hno : M * F'.occ v < F'.leafSize) (b : Bool) :
    let lam : ℝ := ε₀ * M
    let γ : ℝ := (3 / 2) * (1 - ε₀) * lam
    let Y : ℝ :=
      ((min (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v) : ℕ) : ℝ) /
        (F'.leafSize : ℝ)
    shrinkPot lam γ (F'.restrictSimplify v b) (live.erase v) ≤
      (1 - (1 - ε₀) * lam * Y) * ((F'.leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)) := by
  intro lam γ Y
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hYM : Y ≤ 2 / (M : ℝ) := by
    rw [div_le_div_iff₀ hLpos hMpos]
    cast_nlinarith [min_le_right (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v),
      hno]
  have hlin := rpow_one_sub_le_linear hM hε₀0 hY0 hYM
  have hY1 : 0 ≤ 1 - Y := by
    have : 2 / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (Nat.ofNat_le_cast.mpr hM)
    linarith
  simp only [shrinkPot, card_erase_add_one hv]
  split_ifs with hb
  · have hnn : 0 ≤ 1 - (1 - ε₀) * lam * Y := le_trans (Real.rpow_nonneg hY1 lam) hlin
    positivity
  · have hLle : ((F'.restrictSimplify v b).leafSize : ℝ) / (F'.leafSize : ℝ) ≤ 1 - Y := by
      have hle1 : (min (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v) : ℕ) ≤
          F'.leafSize - (F'.restrictSimplify v b).leafSize := min_le_left _ _
      have hle2 := DMFormula.leafSize_restrictSimplify_le F' v b
      have hle3 : ((F'.restrictSimplify v b).leafSize : ℝ) +
          ((min (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v) : ℕ) : ℝ) ≤
          (F'.leafSize : ℝ) := by exact_mod_cast (show _ + _ ≤ _ by omega)
      rw [le_sub_iff_add_le, ← add_div, div_le_one hLpos]; exact hle3
    have hrp : ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam ≤
        (1 - Y) ^ lam * (F'.leafSize : ℝ) ^ lam := by
      have hdiv : ((F'.restrictSimplify v b).leafSize : ℝ) =
          (((F'.restrictSimplify v b).leafSize : ℝ) / (F'.leafSize : ℝ)) * (F'.leafSize : ℝ) := by
        field_simp
      rw [hdiv, Real.mul_rpow (by positivity) hLpos.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hLle hlam.le)
        (by positivity)
    calc ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)
        ≤ ((1 - Y) ^ lam * (F'.leafSize : ℝ) ^ lam) * (live.card : ℝ) ^ (-γ) := by gcongr
      _ ≤ ((1 - (1 - ε₀) * lam * Y) * (F'.leafSize : ℝ) ^ lam) * (live.card : ℝ) ^ (-γ) := by
          gcongr
      _ = (1 - (1 - ε₀) * lam * Y) * ((F'.leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)) := by ring

private theorem sum_truncated_drop_ge_three {m : ℕ} {F' : DMFormula m} {live : Finset (Fin m)}
    (hclean : F'.IsSiblingClean) (hocc : ∀ v, v ∉ live → F'.occ v = 0) (hL2 : 2 ≤ F'.leafSize) :
    (3 : ℝ) ≤ ∑ v ∈ live,
      (((min (F'.leafSize - (F'.restrictSimplify v false).leafSize) (2 * F'.occ v) : ℕ) : ℝ) /
        (F'.leafSize : ℝ) +
      ((min (F'.leafSize - (F'.restrictSimplify v true).leafSize) (2 * F'.occ v) : ℕ) : ℝ) /
        (F'.leafSize : ℝ)) := by
  have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
  have hocc_sum : ∑ v ∈ live, F'.occ v = F'.leafSize := by
    rw [← DMFormula.sum_occ_eq_leafSize F']
    exact sum_subset (subset_univ live) fun v _ hv => hocc v hv
  calc (3 : ℝ) = (3 * (F'.leafSize : ℝ)) / (F'.leafSize : ℝ) := by field_simp
    _ = (∑ v ∈ live, (3 * (F'.occ v : ℝ))) / (F'.leafSize : ℝ) := by
        rw [← mul_sum]
        congr 2
        exact_mod_cast hocc_sum.symm
    _ = ∑ v ∈ live, (3 * (F'.occ v : ℝ)) / (F'.leafSize : ℝ) := sum_div _ _ _
    _ ≤ _ := sum_le_sum fun v _ => by
        have hsub : (3 * (F'.occ v : ℝ)) ≤
            ((min (F'.leafSize - (F'.restrictSimplify v false).leafSize) (2 * F'.occ v) : ℕ) : ℝ)
            + ((min (F'.leafSize - (F'.restrictSimplify v true).leafSize) (2 * F'.occ v) : ℕ) :
              ℝ) := by exact_mod_cast DMFormula.min_drop_false_add_true_ge hclean hL2 v
        rw [← add_div]
        exact div_le_div_of_nonneg_right hsub hLpos.le

private theorem shrinkPot_nonHeavy_avg_le {m M : ℕ} (hM : 2 ≤ M)
    {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2)
    {F' : DMFormula m} {live : Finset (Fin m)}
    (hclean : F'.IsSiblingClean) (hocc : ∀ v, v ∉ live → F'.occ v = 0)
    (hcard_pos : 1 ≤ live.card) (hL2 : 2 ≤ F'.leafSize)
    (hnoheavy : ∀ v ∈ live, M * F'.occ v < F'.leafSize) :
    let lam : ℝ := ε₀ * M
    let γ : ℝ := (3 / 2) * (1 - ε₀) * lam
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
        shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val)) ≤
      shrinkPot lam γ F' live := by
  intro lam γ
  have hcard_posR : (0 : ℝ) < live.card := Nat.cast_pos.mpr hcard_pos
  have hlam : 0 < lam := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    positivity
  have h1e : 0 < 1 - ε₀ := by linarith
  have hγ : 0 ≤ γ := by positivity
  set W : ℝ := (F'.leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)
  let Y : Fin m → Bool → ℝ := fun v b =>
    ((min (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v) : ℕ) : ℝ) /
      (F'.leafSize : ℝ)
  have hsum_drop : (3 : ℝ) ≤ ∑ v ∈ live, (Y v false + Y v true) :=
    sum_truncated_drop_ge_three hclean hocc hL2
  have hsum_le : ∑ v ∈ live.attach,
      (shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
        shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val)) ≤
      (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) * W := by
    calc _ ≤ ∑ v ∈ live, (2 - (1 - ε₀) * lam * (Y v false + Y v true)) * W := by
          rw [← sum_attach live (fun v => (2 - (1 - ε₀) * lam * (Y v false + Y v true)) * W)]
          refine sum_le_sum fun v _ => ?_
          have hc := shrinkPot_nonHeavy_child_le hM hε₀0 hL2 v.property (hnoheavy _ v.property)
          linarith [hc false, hc true]
      _ = (∑ v ∈ live, (2 - (1 - ε₀) * lam * (Y v false + Y v true))) * W := (sum_mul ..).symm
      _ ≤ (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) * W := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          have : 0 ≤ (1 - ε₀) * lam := by positivity
          nlinarith
  have h1sub : (1 / (2 * (live.card : ℝ))) * (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) =
      1 - γ / (live.card : ℝ) := by
    simp only [γ]
    field_simp
  have hexp : 1 - γ / (live.card : ℝ) ≤ Real.exp (-γ / (live.card : ℝ)) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(γ / (live.card : ℝ)))]
  have hdrift := exp_neg_div_mul_rpow_le hcard_pos hγ
  have hnot1 : ¬ F'.leafSize ≤ 1 := by omega
  simp only [shrinkPot, hnot1, ↓reduceIte]
  calc (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
        (shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
          shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val))
      ≤ (1 / (2 * (live.card : ℝ))) * ((2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) * W) := by gcongr
    _ ≤ Real.exp (-γ / (live.card : ℝ)) * W := by
          rw [← mul_assoc, h1sub]
          gcongr
    _ ≤ (F'.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ) := by
          simp only [W]
          rw [mul_left_comm]
          gcongr

private theorem occ_restrictSimplify_eq_zero_of_not_mem_erase {m : ℕ} {F' : DMFormula m}
    {live : Finset (Fin m)} (hocc' : ∀ w, w ∉ live → F'.occ w = 0)
    (v : Fin m) (b : Bool) (w : Fin m) (hw : w ∉ live.erase v) :
    (F'.restrictSimplify v b).occ w = 0 := by
  by_cases hwv : w = v
  · subst hwv
    exact DMFormula.occ_restrictSimplify_self F' w b
  · exact Nat.eq_zero_of_le_zero ((DMFormula.occ_restrictSimplify_le F' v w b).trans_eq
      (hocc' w (fun hmem => hw (mem_erase.mpr ⟨hwv, hmem⟩))))

/-- **Shrinkage supermartingale**: under the adaptive heavy-variable restriction tree,
`shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M))` is a supermartingale. -/
private theorem adaptiveExpect_shrinkPot_le {m M K_live : ℕ} (hM : 2 ≤ M)
    {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ)) :
    let lam := ε₀ * (M : ℝ)
    let γ := (3 / 2 : ℝ) * (1 - ε₀) * lam
    ∀ {F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ},
      (∀ v, v ∉ live → F.occ v = 0) →
      adaptiveExpect M K_live (fun F' l' _ _ => shrinkPot lam γ F' l') F live y H ≤
        shrinkPot lam γ F live := by
  intro lam γ F live y H hocc
  have hlam : 0 ≤ lam := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    positivity
  induction hn : live.card using Nat.strong_induction_on generalizing F live y H with
  | _ n ih =>
    rw [adaptiveExpect]
    dsimp only
    have hocc' : ∀ v, v ∉ live → F.siblingClean.occ v = 0 := fun v hv =>
      Nat.eq_zero_of_le_zero ((DMFormula.occ_siblingClean_le F v).trans_eq (hocc v hv))
    refine le_trans ?_ (shrinkPot_siblingClean_le (γ := γ) hlam F live)
    set F' := F.siblingClean
    have hocc_step := occ_restrictSimplify_eq_zero_of_not_mem_erase hocc'
    split_ifs with hstop hheavy
    · exact le_rfl
    · have hv := (Classical.choose_spec hheavy.2).1
      have hh := (Classical.choose_spec hheavy.2).2
      set v := Classical.choose hheavy.2
      have h0 := (ih _ (hn ▸ card_erase_lt_of_mem hv) (y := Function.update y v false) (H := H + 1)
        (hocc_step v false) rfl).trans
        (shrinkPot_heavy_step_le hM hε₀0 hε₀1 hheavy_cond (by omega) hheavy.1 hv hh false)
      have h1 := (ih _ (hn ▸ card_erase_lt_of_mem hv) (y := Function.update y v true) (H := H + 1)
        (hocc_step v true) rfl).trans
        (shrinkPot_heavy_step_le hM hε₀0 hε₀1 hheavy_cond (by omega) hheavy.1 hv hh true)
      linarith
    · have hih_avg : (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
          (adaptiveExpect M K_live (fun F'' l' _ _ => shrinkPot lam γ F'' l')
              (F'.restrictSimplify v.val false) (live.erase v.val)
              (Function.update y v.val false) H +
            adaptiveExpect M K_live (fun F'' l' _ _ => shrinkPot lam γ F'' l')
              (F'.restrictSimplify v.val true) (live.erase v.val)
              (Function.update y v.val true) H) ≤
          (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
            (shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
              shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val)) := by
        gcongr with v _
        · exact ih _ (hn ▸ card_erase_lt_of_mem v.property) (hocc_step _ false) rfl
        · exact ih _ (hn ▸ card_erase_lt_of_mem v.property) (hocc_step _ true) rfl
      refine hih_avg.trans ?_
      by_cases hsmall : F'.leafSize ≤ 1
      · have hz : ∀ v ∈ live.attach,
            shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
              shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val) = 0 := fun v _ =>
          by
            have h0 := (DMFormula.leafSize_restrictSimplify_le F' v.val false).trans hsmall
            have h1 := (DMFormula.leafSize_restrictSimplify_le F' v.val true).trans hsmall
            simp [shrinkPot, h0, h1]
        rw [sum_congr rfl hz, sum_const_zero, mul_zero]
        exact shrinkPot_nonneg lam γ F' live
      · exact shrinkPot_nonHeavy_avg_le hM hε₀0 hε₀1 (DMFormula.isSiblingClean_siblingClean F)
          hocc' (by omega) (by omega) fun v hv => by
            by_contra hcon
            exact hheavy ⟨by change 2 ≤ F'.leafSize; omega, v, hv,
              by change F'.leafSize ≤ M * F'.occ v; omega⟩

/-- Block-survival convexity supermartingale potential:
`2 ^ (H_max - H) * (1 - K_live / live.card) ^ (live ∩ B).card`. -/
private noncomputable def blockPot {m : ℕ} (H_max K_live : ℕ) (B : Finset (Fin m))
    (live : Finset (Fin m)) (H : ℕ) : ℝ :=
  (2 : ℝ) ^ (H_max - H) * (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live ∩ B).card

private theorem sum_pow_card_erase_inter {m : ℕ} (B live : Finset (Fin m)) (q : ℝ) :
    ∑ v ∈ live, q ^ ((live.erase v ∩ B).card) =
      ((live ∩ B).card : ℝ) * q ^ ((live ∩ B).card - 1) +
        ((live.card - (live ∩ B).card : ℕ) : ℝ) * q ^ (live ∩ B).card := by
  let A := (live ∩ B).card
  rw [← sum_filter_add_sum_filter_not live (fun v => v ∈ B)]
  have h1 : live.filter (fun v => v ∈ B) = live ∩ B := by
    ext x
    simp [mem_inter]
  have h2 : ∑ v ∈ live.filter (fun v => v ∈ B), q ^ ((live.erase v ∩ B).card) =
      (A : ℝ) * q ^ (A - 1) := by
    have hc : ∀ v ∈ live.filter (fun v => v ∈ B), (live.erase v ∩ B).card = A - 1 := by
      intro v hv
      have heq : live.erase v ∩ B = (live ∩ B).erase v := by
        ext x
        simp only [mem_inter, mem_erase]
        tauto
      rw [heq, card_erase_of_mem (h1 ▸ hv)]
    rw [sum_congr rfl (fun v hv => by rw [hc v hv]), sum_const, h1, nsmul_eq_mul]
  have h3 : ∑ v ∈ live.filter (fun v => v ∉ B), q ^ ((live.erase v ∩ B).card) =
      ((live.card - A : ℕ) : ℝ) * q ^ A := by
    have hc : ∀ v ∈ live.filter (fun v => v ∉ B), (live.erase v ∩ B).card = A := by
      intro v hv
      have hvB : v ∉ B := (mem_filter.mp hv).2
      have heq : live.erase v ∩ B = live ∩ B := by
        ext x
        simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨_, hxl⟩, hxB⟩ => ⟨hxl, hxB⟩,
          fun ⟨hxl, hxB⟩ => ⟨⟨fun h => hvB (h ▸ hxB), hxl⟩, hxB⟩⟩
      rw [heq]
    have hcard_not : (live.filter (fun v => v ∉ B)).card = live.card - A := by
      have := card_filter_add_card_filter_not (s := live) (p := fun v => v ∈ B)
      rw [h1] at this
      omega
    rw [sum_congr rfl (fun v hv => by rw [hc v hv]), sum_const, hcard_not, nsmul_eq_mul]
  rw [h2, h3]

/-- Helper for one non-heavy step of `blockPot`. -/
private theorem blockPot_nonHeavy_avg_le {m H_max K_live : ℕ} {B live : Finset (Fin m)} {H : ℕ}
    (hlt : 2 * K_live < live.card) :
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (blockPot H_max K_live B (live.erase v.val) H +
        blockPot H_max K_live B (live.erase v.val) H) ≤
      blockPot H_max K_live B live H := by
  have hcard_pos : (0 : ℝ) < live.card := Nat.cast_pos.mpr (by omega)
  let A := (live ∩ B).card
  have hAn : A ≤ live.card := card_le_card inter_subset_left
  let q : ℝ := 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ)
  have hconv := block_convexity_step (K := K_live) hlt hAn
  have hsubR : ((live.card - A : ℕ) : ℝ) / (live.card : ℝ) = 1 - (A : ℝ) / (live.card : ℝ) := by
    rw [Nat.cast_sub hAn]
    field_simp
  have hsum_eq : ∑ v ∈ live.attach,
      (blockPot H_max K_live B (live.erase v.val) H +
          blockPot H_max K_live B (live.erase v.val) H) =
      2 * (2 : ℝ) ^ (H_max - H) * ∑ v ∈ live, q ^ ((live.erase v ∩ B).card) := by
    have hcongr : ∀ v ∈ live.attach,
        blockPot H_max K_live B (live.erase v.val) H +
            blockPot H_max K_live B (live.erase v.val) H =
          2 * (2 : ℝ) ^ (H_max - H) * q ^ ((live.erase v.val ∩ B).card) := by
      intro v _
      simp only [blockPot, card_erase_of_mem v.property, q]
      ring
    rw [sum_congr rfl hcongr, ← mul_sum, sum_attach live (fun v => q ^ ((live.erase v ∩ B).card))]
  rw [hsum_eq, sum_pow_card_erase_inter]
  simp only [blockPot]
  have hrew : (1 / (2 * (live.card : ℝ))) *
      (2 * (2 : ℝ) ^ (H_max - H) * ((A : ℝ) * q ^ (A - 1) + ((live.card - A : ℕ) : ℝ) * q ^ A)) =
      (2 : ℝ) ^ (H_max - H) * (((A : ℝ) / (live.card : ℝ)) * q ^ (A - 1) +
        (1 - (A : ℝ) / (live.card : ℝ)) * q ^ A) := by
    rw [← hsubR]
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hconv (by positivity)

private theorem blockPot_heavy_step_le {m H_max K_live : ℕ} {B live : Finset (Fin m)} {H : ℕ}
    {v : Fin m} (hK : 1 ≤ K_live) (hlt : 2 * K_live < live.card) (hv : v ∈ live)
    (hH1 : H + 1 ≤ H_max) :
    blockPot H_max K_live B (live.erase v) (H + 1) ≤ blockPot H_max K_live B live H := by
  simp only [blockPot, card_erase_of_mem hv]
  have hpow2 : (2 : ℝ) ^ (H_max - H) = (2 : ℝ) ^ (H_max - (H + 1)) * 2 := by
    rw [show H_max - H = (H_max - (H + 1)) + 1 by omega, pow_succ]
  rw [hpow2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn0 : (0 : ℝ) < live.card := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < ((live.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_le : 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ) ≤
      1 - (K_live : ℝ) / (live.card : ℝ) := by
    have : (K_live : ℝ) / (live.card : ℝ) ≤ (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ) := by
      gcongr; exact_mod_cast (show live.card - 1 ≤ live.card by omega)
    linarith
  have hq_nn : 0 ≤ 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one hnm1]; exact_mod_cast (show K_live ≤ live.card - 1 by omega)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (K_live : ℝ) / (live.card : ℝ) := by
    have : (K_live : ℝ) / (live.card : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)).mpr (by cast_linarith)
    linarith
  have hA_cases : (live.erase v ∩ B).card = (live ∩ B).card ∨
      ((live.erase v ∩ B).card + 1 = (live ∩ B).card) := by
    have heq : live.erase v ∩ B = (live ∩ B).erase v := by
      ext x; simp only [mem_inter, mem_erase]; tauto
    rw [heq]
    by_cases hvB : v ∈ live ∩ B
    · exact Or.inr (card_erase_add_one hvB)
    · exact Or.inl (by rw [erase_eq_of_notMem hvB])
  rcases hA_cases with hEq | hDec
  · rw [hEq]
    have hpow := pow_le_pow_left₀ hq_nn hq_le (live ∩ B).card
    have hnn : 0 ≤ (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live ∩ B).card :=
      pow_nonneg (by linarith) _
    linarith
  · calc (1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ)) ^ (live.erase v ∩ B).card
        ≤ (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live.erase v ∩ B).card :=
          pow_le_pow_left₀ hq_nn hq_le _
      _ ≤ 2 * (1 - (K_live : ℝ) / (live.card : ℝ)) *
            (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live.erase v ∩ B).card := by
          have hpow_nn : 0 ≤ (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live.erase v ∩ B).card :=
            pow_nonneg (by linarith) _
          nlinarith
      _ = 2 * (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live ∩ B).card := by
          rw [← hDec, pow_succ]; ring

/-- **Block-survival convexity supermartingale**: for every target block `B : Finset (Fin m)`,
`blockPot ⌈M * log L₀⌉₊ K_live B` is a supermartingale along the adaptive tree. -/
private theorem adaptiveExpect_blockPot_le {m L₀ M K_live : ℕ} (hL₀ : 2 ≤ L₀) (hM : 2 ≤ M)
    (hK : 1 ≤ K_live) (B : Finset (Fin m)) {F₀ : DMFormula m} :
    let H_max := ⌈(M : ℝ) * Real.log L₀⌉₊
    ∀ {F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ},
      StateInv L₀ M K_live F₀ F live y H →
      adaptiveExpect M K_live (fun _ l' _ H' => blockPot H_max K_live B l' H') F live y H ≤
        blockPot H_max K_live B live H := by
  intro H_max F live y H hinv
  induction hn : live.card using Nat.strong_induction_on generalizing F live y H with
  | _ n ih =>
    rw [adaptiveExpect]; dsimp only
    have hinv' := stateInv_siblingClean hinv
    split_ifs with hstop hheavy
    · exact le_rfl
    · have hlt : 2 * K_live < live.card := by omega
      have hv := (Classical.choose_spec hheavy.2).1
      have hh := (Classical.choose_spec hheavy.2).2
      have hinv0 := stateInv_heavyStep hL₀ hM hinv' hlt hheavy.1 hv hh false
      have h0 := ih _ (hn ▸ card_erase_lt_of_mem hv) hinv0 rfl
      have h1 := ih _ (hn ▸ card_erase_lt_of_mem hv)
        (stateInv_heavyStep hL₀ hM hinv' hlt hheavy.1 hv hh true) rfl
      have hstep := blockPot_heavy_step_le (B := B) hK hlt hv hinv0.2.2.2.1
      linarith
    · have hlt : 2 * K_live < live.card := by omega
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => add_le_add
        (ih _ (hn ▸ card_erase_lt_of_mem v.property)
          (stateInv_nonHeavyStep hinv' hlt v.property false) rfl)
        (ih _ (hn ▸ card_erase_lt_of_mem v.property)
          (stateInv_nonHeavyStep hinv' hlt v.property true) rfl))
        (by positivity)) (blockPot_nonHeavy_avg_le hlt)

/-! ### Part 7: Finite adaptive-shrinkage correlation bound on `kaneWilliamsB` -/

/-- Substitute the first `n` prefix inputs `x : BitString n` into an `DMFormula (n + m)`. -/
private def substPrefix {n m : ℕ} (x : BitString n) : DMFormula (n + m) → DMFormula m
  | .const c => .const c
  | .lit i pos =>
      Fin.addCases (m := n) (n := m) (motive := fun _ => DMFormula m)
        (fun a => .const (x a != pos)) (fun b => .lit b pos) i
  | .and A B => .and (substPrefix x A) (substPrefix x B)
  | .or A B => .or (substPrefix x A) (substPrefix x B)

private theorem leafSize_substPrefix_le {n m : ℕ} (x : BitString n) (F : DMFormula (n + m)) :
    (substPrefix x F).leafSize ≤ F.leafSize := by
  induction F with
  | const _ => simp [substPrefix]
  | lit i pos =>
    refine Fin.addCases (m := n) (n := m)
      (motive := fun i =>
        (substPrefix x (DMFormula.lit i pos)).leafSize ≤ (DMFormula.lit i pos).leafSize)
      (fun a => by simp [substPrefix]) (fun b => by simp [substPrefix]) i
  | and A B ihA ihB => simp only [substPrefix, DMFormula.leafSize_and]; omega
  | or A B ihA ihB => simp only [substPrefix, DMFormula.leafSize_or]; omega

private theorem eval_substPrefix {n m : ℕ} (x : BitString n) (F : DMFormula (n + m))
    (y : BitString m) :
    (substPrefix x F).eval y = F.eval (Fin.appendEquiv n m (x, y)) := by
  induction F with
  | const _ => simp [substPrefix]
  | lit i pos =>
    refine Fin.addCases (m := n) (n := m)
      (motive := fun i =>
        (substPrefix x (DMFormula.lit i pos)).eval y =
          (DMFormula.lit i pos).eval (Fin.appendEquiv n m (x, y)))
      (fun a => by simp [substPrefix, Fin.appendEquiv])
      (fun b => by simp [substPrefix, Fin.appendEquiv]) i
  | and A B ihA ihB => simp only [substPrefix, DMFormula.eval_and, ihA, ihB]
  | or A B ihA ihB => simp only [substPrefix, DMFormula.eval_or, ihA, ihB]

/-- Restrict a `(k * ℓ)`-variable NNF formula to the `k` block-representative coordinates
`j ↦ finProdFinEquiv (j, σ j)`, substituting `z'` on all other coordinates. -/
private def projectBlocks {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ)) :
    DMFormula (k * ℓ) → DMFormula k
  | .const c => .const c
  | .lit idx pos =>
      let jt := finProdFinEquiv.symm idx
      if jt.2 = σ jt.1 then .lit jt.1 pos else .const (z' idx != pos)
  | .and A B => .and (projectBlocks σ z' A) (projectBlocks σ z' B)
  | .or A B => .or (projectBlocks σ z' A) (projectBlocks σ z' B)

private theorem leafSize_projectBlocks_le {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ))
    (F : DMFormula (k * ℓ)) :
    (projectBlocks σ z' F).leafSize ≤ F.leafSize := by
  induction F with
  | const _ => simp [projectBlocks]
  | lit idx pos =>
    simp only [projectBlocks, DMFormula.leafSize_lit]
    split_ifs <;> simp
  | and A B ihA ihB => simp only [projectBlocks, DMFormula.leafSize_and]; omega
  | or A B ihA ihB => simp only [projectBlocks, DMFormula.leafSize_or]; omega

private theorem eval_projectBlocks {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ))
    (F : DMFormula (k * ℓ)) (u : BitString k) :
    (projectBlocks σ z' F).eval u =
      F.eval (embedUpdate (fun j => finProdFinEquiv (j, σ j)) z' u) := by
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  have hemb : Function.Injective emb := fun j₁ j₂ h =>
    (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
  induction F with
  | const _ => simp [projectBlocks]
  | lit idx pos =>
    simp only [projectBlocks, DMFormula.eval_lit]
    split_ifs with h
    · have hidx : idx = emb (finProdFinEquiv.symm idx).1 := by
        simp only [emb, ← h, Prod.mk.eta, Equiv.apply_symm_apply]
      conv_rhs => rw [hidx]
      rw [embedUpdate_emb hemb z' u]
      simp
    · have hnot : idx ∉ Finset.univ.image emb := by
        simp only [mem_image, mem_univ, true_and, not_exists]
        intro j hj
        have hpair : (j, σ j) = finProdFinEquiv.symm idx := by
          rw [← hj, Equiv.symm_apply_apply]
        have h1 : j = (finProdFinEquiv.symm idx).1 := congrArg Prod.fst hpair
        have h2 : σ j = (finProdFinEquiv.symm idx).2 := congrArg Prod.snd hpair
        exact h (h2.symm.trans (congrArg σ h1))
      rw [embedUpdate_of_notMem z' u hnot]
      simp
  | and A B ihA ihB => simp only [projectBlocks, DMFormula.eval_and, ihA, ihB]
  | or A B ihA ihB => simp only [projectBlocks, DMFormula.eval_or, ihA, ihB]

private theorem appendEquiv_embedUpdate {n k ℓ : ℕ} (σ : Fin k → Fin ℓ)
    (x : BitString n) (z' : BitString (k * ℓ)) (u : BitString k) :
    Fin.appendEquiv n (k * ℓ) (x, embedUpdate (fun j => finProdFinEquiv (j, σ j)) z' u) =
      embedUpdate (kaneWilliamsLiveVar n k ℓ σ) (Fin.appendEquiv n (k * ℓ) (x, z')) u := by
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  have hemb : Function.Injective emb := fun j₁ j₂ h =>
    (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
  have hlive : Function.Injective (kaneWilliamsLiveVar n k ℓ σ) :=
    kaneWilliamsLiveVar_injective n k ℓ σ
  funext idx
  refine Fin.addCases (m := n) (n := k * ℓ)
    (motive := fun idx =>
      Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u) idx =
        embedUpdate (kaneWilliamsLiveVar n k ℓ σ) (Fin.appendEquiv n (k * ℓ) (x, z')) u idx)
    (fun a => ?_) (fun b => ?_) idx
  · have hnot : Fin.castAdd (k * ℓ) a ∉ Finset.univ.image (kaneWilliamsLiveVar n k ℓ σ) := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro j hj
      exact kaneWilliamsMessageIndex_ne_blockVar n k ℓ a j (σ j) hj.symm
    rw [embedUpdate_of_notMem _ _ hnot]
    simp [Fin.appendEquiv, Fin.append_left]
  · by_cases hb : b ∈ Finset.univ.image emb
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      have hNat : Fin.natAdd n (emb j) = kaneWilliamsLiveVar n k ℓ σ j := rfl
      rw [hNat, embedUpdate_emb hlive _ u j]
      have : Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u) (Fin.natAdd n (emb j)) =
          embedUpdate emb z' u (emb j) := by simp [Fin.appendEquiv, Fin.append_right]
      rw [← hNat, this, embedUpdate_emb hemb z' u j]
    · have hnot : Fin.natAdd n b ∉ Finset.univ.image (kaneWilliamsLiveVar n k ℓ σ) := by
        simp only [mem_image, mem_univ, true_and, not_exists]
        intro j hj
        have : emb j = b := Fin.natAdd_injective (k * ℓ) n hj
        exact hb (mem_image.mpr ⟨j, mem_univ j, this⟩)
      rw [embedUpdate_of_notMem _ _ hnot]
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_right]
      exact embedUpdate_of_notMem z' u hb

/-- Cardinality of the cylinder `{z | ∀ i ∉ live, z i = y i}` is `2 ^ live.card`. -/
private theorem card_cylinder {m : ℕ} (live : Finset (Fin m)) (y : BitString m) :
    (#(Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i)) : ℝ) =
      (2 : ℝ) ^ live.card := by
  have h1 : finishUniform (fun _ : BitString m => (1 : ℝ)) live y = 1 := by
    induction hn : live.card using Nat.strong_induction_on generalizing live y with
    | _ n ih =>
      by_cases hne : live.Nonempty
      · obtain ⟨v, hv⟩ := hne
        rw [← finishUniform_step (fun _ => (1 : ℝ)) live y hv,
          ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ rfl,
          ih _ (hn ▸ card_erase_lt_of_mem hv) _ _ rfl]
        ring
      · have hempty : live = ∅ := not_nonempty_iff_eq_empty.mp hne
        subst hempty
        have hfilt : Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ (∅ : Finset (Fin m)) →
            z i = y i) = {y} := by
          ext z; simp [funext_iff]
        rw [finishUniform, hfilt]
        simp
  simp only [finishUniform, sum_const, nsmul_eq_mul, mul_one] at h1
  have hpow : (2 : ℝ) ^ live.card ≠ 0 := by positivity
  rw [one_div, inv_mul_eq_one₀ hpow] at h1
  exact h1.symm

private theorem finishUniform_le_one {m : ℕ} {f : BitString m → ℝ}
    (hf : ∀ z, f z ≤ 1) (live : Finset (Fin m)) (y : BitString m) :
    finishUniform f live y ≤ 1 := by
  calc finishUniform f live y
      ≤ (1 / (2 : ℝ) ^ live.card) *
          ∑ _z ∈ Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i),
            (1 : ℝ) := by
        simp only [finishUniform]; gcongr with z _; exact hf z
    _ = 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_cylinder]
        have : (2 : ℝ) ^ live.card ≠ 0 := by positivity
        field_simp

/-- On any terminal state where `F_T.leafSize ≤ L_T` and every block retains a live coordinate,
if `x` does not correlate above `1 / 2 + ε / 4` with any `(G, c)` of leaf size `≤ L_T`, then
`finishUniform` agreement for `x` is at most `1 / 2 + ε / 4`. -/
private theorem sum_cylinder_eq_sum_embedUpdate {k ℓ : ℕ} (emb : Fin k → Fin (k * ℓ))
    (hemb_inj : Function.Injective emb) (live : Finset (Fin (k * ℓ)))
    (hSσ_sub : Finset.univ.image emb ⊆ live) (y : BitString (k * ℓ)) (f : BitString (k * ℓ) → ℝ) :
    let Sσ := Finset.univ.image emb
    let y0 : BitString (k * ℓ) := fun i => if i ∈ Sσ then false else y i
    ∑ z ∈ Finset.univ.filter (fun z : BitString (k * ℓ) => ∀ i, i ∉ live → z i = y i), f z =
      ∑ z' ∈ Finset.univ.filter (fun z' : BitString (k * ℓ) => ∀ i, i ∉ live \ Sσ → z' i = y0 i),
        ∑ u : BitString k, f (embedUpdate emb z' u) := by
  classical
  intro Sσ y0
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => embedUpdate emb p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨z', u⟩ hp
    have hz' := (mem_filter.mp (mem_product.mp hp).1).2
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    have hiS : i ∉ Sσ := fun hmem => hi (hSσ_sub hmem)
    rw [embedUpdate_of_notMem z' u hiS]
    have hi' : i ∉ live \ Sσ := fun hmem => hi (mem_sdiff.mp hmem).1
    simpa [y0, hiS] using hz' i hi'
  · intro ⟨z₁, u₁⟩ hp₁ ⟨z₂, u₂⟩ hp₂ heq
    have hz₁ := (mem_filter.mp (mem_product.mp hp₁).1).2
    have hz₂ := (mem_filter.mp (mem_product.mp hp₂).1).2
    dsimp only at hz₁ hz₂ heq
    have hu : u₁ = u₂ := by
      funext j
      have := congrFun heq (emb j)
      rwa [embedUpdate_emb hemb_inj z₁ u₁ j, embedUpdate_emb hemb_inj z₂ u₂ j] at this
    have hz : z₁ = z₂ := by
      funext i
      by_cases hiS : i ∈ Sσ
      · have hi' : i ∉ live \ Sσ := fun hmem => (mem_sdiff.mp hmem).2 hiS
        rw [hz₁ i hi', hz₂ i hi']
      · have := congrFun heq i
        rwa [embedUpdate_of_notMem z₁ u₁ hiS, embedUpdate_of_notMem z₂ u₂ hiS] at this
    exact Prod.ext hz hu
  · intro z hz
    have hzc := (mem_filter.mp hz).2
    let z' : BitString (k * ℓ) := fun i => if i ∈ Sσ then false else z i
    let u : BitString k := fun j => z (emb j)
    refine ⟨(z', u),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, mem_univ _⟩, ?_⟩
    · by_cases hiS : i ∈ Sσ
      · simp [z', y0, hiS]
      · have hil : i ∉ live := fun hmem => hi (mem_sdiff.mpr ⟨hmem, hiS⟩)
        simp [z', y0, hiS, hzc i hil]
    · funext i
      by_cases hiS : i ∈ Sσ
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hiS
        rw [embedUpdate_emb hemb_inj z' u j]
      · rw [embedUpdate_of_notMem z' u hiS]
        simp [z', hiS]

private theorem sum_embedUpdate_agree_le {n k ℓ L_T : ℕ} {ε : ℝ}
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live : Finset (Fin (k * ℓ))) (y : BitString (k * ℓ))
    (σ : Fin k → Fin ℓ) (hSσ_sub : Finset.univ.image (fun j => finProdFinEquiv (j, σ j)) ⊆ live)
    (heval : ∀ z : BitString (k * ℓ), (∀ i, i ∉ live → z i = y i) → F_T.eval z = F_x.eval z)
    (hsize : F_T.leafSize ≤ L_T)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k)
    {z' : BitString (k * ℓ)}
    (hz' : ∀ i, i ∉ live \ Finset.univ.image (fun j => finProdFinEquiv (j, σ j)) →
      z' i = if i ∈ Finset.univ.image (fun j => finProdFinEquiv (j, σ j)) then false else y i) :
    ∑ u : BitString k,
      (if F_x.eval (embedUpdate (fun j => finProdFinEquiv (j, σ j)) z' u) =
          kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ)
            (x, embedUpdate (fun j => finProdFinEquiv (j, σ j)) z' u))
       then (1 : ℝ) else 0) ≤
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k := by
  classical
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  let Sσ : Finset (Fin (k * ℓ)) := Finset.univ.image emb
  let G := projectBlocks σ z' F_T
  let c := kaneWilliamsResidualParities n k ℓ σ (Fin.appendEquiv n (k * ℓ) (x, z'))
  have hcongr : ∀ u : BitString k,
      (if F_x.eval (embedUpdate emb z' u) =
          kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u))
       then (1 : ℝ) else 0) =
        if G.eval u = (r_rows (u + c) ⬝ᵥ x) then (1 : ℝ) else 0 := by
    intro u
    have hmem : ∀ i, i ∉ live → embedUpdate emb z' u i = y i := by
      intro i hi
      have hiS : i ∉ Sσ := fun hmem => hi (hSσ_sub hmem)
      rw [embedUpdate_of_notMem z' u hiS]
      have hi' : i ∉ live \ Sσ := fun hmem => hi (mem_sdiff.mp hmem).1
      have hzi := hz' i hi'
      simp only [Sσ, emb] at hiS
      simpa only [hiS, ↓reduceIte] using hzi
    have hFeq : F_x.eval (embedUpdate emb z' u) = G.eval u := by
      rw [← heval _ hmem, eval_projectBlocks]
    have hBeq : kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u)) =
        r_rows (u + c) ⬝ᵥ x := by
      rw [appendEquiv_embedUpdate, kaneWilliamsB_embedUpdate]
      have hmsg : kaneWilliamsMessage n k ℓ (Fin.appendEquiv n (k * ℓ) (x, z')) = x := by
        funext i
        simp [kaneWilliamsMessage, kaneWilliamsMessageIndex, Fin.appendEquiv, Fin.append_left]
      rw [hmsg]
    simp only [hFeq, hBeq]
  rw [sum_congr rfl (fun u _ => hcongr u), sum_boole]
  exact hnotbad G ((leafSize_projectBlocks_le σ z' F_T).trans hsize) c

private theorem finishUniform_agree_le_of_good {n k ℓ L_T : ℕ} {ε : ℝ}
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live : Finset (Fin (k * ℓ))) (y : BitString (k * ℓ))
    (heval : ∀ z : BitString (k * ℓ), (∀ i, i ∉ live → z i = y i) → F_T.eval z = F_x.eval z)
    (hsize : F_T.leafSize ≤ L_T)
    (hblocks : ∀ j : Fin k,
      (live ∩ Finset.univ.image (fun t : Fin ℓ => finProdFinEquiv (j, t))).Nonempty)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (fun z =>
      if F_x.eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, z)) then (1 : ℝ) else 0)
      live y ≤ 1 / 2 + ε / 4 := by
  classical
  have hslot : ∀ j : Fin k, ∃ t : Fin ℓ, finProdFinEquiv (j, t) ∈ live := by
    intro j
    obtain ⟨v, hv⟩ := hblocks j
    obtain ⟨hvl, hvi⟩ := mem_inter.mp hv
    obtain ⟨t, _, rfl⟩ := mem_image.mp hvi
    exact ⟨t, hvl⟩
  let σ : Fin k → Fin ℓ := fun j => (hslot j).choose
  let emb : Fin k → Fin (k * ℓ) := fun j => finProdFinEquiv (j, σ j)
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h =>
    (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
  let Sσ : Finset (Fin (k * ℓ)) := Finset.univ.image emb
  have hSσ_sub : Sσ ⊆ live := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact (hslot j).choose_spec
  have hSσ_card : Sσ.card = k := by
    rw [card_image_of_injective _ hemb_inj, card_univ, Fintype.card_fin]
  let y0 : BitString (k * ℓ) := fun i => if i ∈ Sσ then false else y i
  let Cyl' := Finset.univ.filter (fun z' : BitString (k * ℓ) => ∀ i, i ∉ live \ Sσ → z' i = y0 i)
  have hCyl'_card : (#Cyl' : ℝ) = (2 : ℝ) ^ (live \ Sσ).card := card_cylinder (live \ Sσ) y0
  have hcard_eq : (live \ Sσ).card + k = live.card := by
    rw [card_sdiff_of_subset hSσ_sub, hSσ_card]
    have := card_le_card hSσ_sub
    rw [hSσ_card] at this
    omega
  simp only [finishUniform]
  rw [sum_cylinder_eq_sum_embedUpdate emb hemb_inj live hSσ_sub y]
  calc (1 / (2 : ℝ) ^ live.card) * ∑ z' ∈ Cyl', ∑ u : BitString k,
          (if F_x.eval (embedUpdate emb z' u) =
              kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, embedUpdate emb z' u))
           then (1 : ℝ) else 0)
      ≤ (1 / (2 : ℝ) ^ live.card) * ∑ _z' ∈ Cyl', ((1 / 2 + ε / 4) * (2 : ℝ) ^ k) := by
        gcongr with z' hz'
        exact sum_embedUpdate_agree_le r_rows x F_x F_T live y σ hSσ_sub heval hsize hnotbad
          (mem_filter.mp hz').2
    _ = (1 / (2 : ℝ) ^ live.card) * ((#Cyl' : ℝ) * ((1 / 2 + ε / 4) * (2 : ℝ) ^ k)) := by
        rw [sum_const, nsmul_eq_mul]
    _ = (1 / (2 : ℝ) ^ live.card) * ((2 : ℝ) ^ (live \ Sσ).card * (2 : ℝ) ^ k) *
          (1 / 2 + ε / 4) := by
        rw [hCyl'_card]
        ring
    _ = (1 / (2 : ℝ) ^ live.card) * (2 : ℝ) ^ live.card * (1 / 2 + ε / 4) := by
        rw [← pow_add, hcard_eq]
    _ = 1 / 2 + ε / 4 := by
        have : (2 : ℝ) ^ live.card ≠ 0 := by positivity
        field_simp

/-- Johnson list-decoding bound for agreement with shifted small-bias rows: for `3 ≤ r`,
`δ = (1 / 2) ^ (7 * r)`, and `ε = (1 / 2) ^ (3 * r)`, at most `2 ^ (6 * r + 3)` messages `x`
agree with `u ↦ g u` along `u ↦ r_rows (u + c) ⬝ᵥ x` on at least a `1 / 2 + ε / 4` fraction. -/
private theorem card_johnson_agree_le {n k r : ℕ} (hr : 3 ≤ r)
    {r_rows : BitString k → BitString n}
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString k)).map r_rows))
    (g : BooleanFunction k) (c : BitString k) :
    (#{x : BitString n |
        (1 / 2 + (1 / 2 : ℝ) ^ (3 * r) / 4) * (2 : ℝ) ^ k ≤
          (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)} : ℝ) ≤
      (2 : ℝ) ^ (6 * r + 3) := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  let δ : ℝ := (1 / 2 : ℝ) ^ (7 * r)
  let T : BitString k → Bool := fun u => g (u + c)
  have hsub : Finset.univ.filter (fun x : BitString n =>
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)) ⊆
      Finset.univ.filter (fun x : BitString n =>
        (ε / 2) * (Fintype.card (BitString k) : ℝ) ≤
          |∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x)|) := by
    intro x hx
    have hag := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hcard_k : (Fintype.card (BitString k) : ℝ) = (2 : ℝ) ^ k := by
      simp [BitString]
    have hsum_eq : ∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x) =
        2 * (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) - (2 : ℝ) ^ k := by
      have hshift : ∑ u : BitString k, signVal (g (u + c)) * signVal (r_rows u ⬝ᵥ x) =
          ∑ u : BitString k, signVal (g u) * signVal (r_rows (u + c) ⬝ᵥ x) := by
        have hcc : c + c = 0 := funext fun i => BooleanRing.add_self (c i)
        refine Fintype.sum_equiv (Equiv.addRight c) _ _ fun u => ?_
        change signVal (g (u + c)) * signVal (r_rows u ⬝ᵥ x) =
          signVal (g (u + c)) * signVal (r_rows (u + c + c) ⬝ᵥ x)
        rw [add_assoc, hcc, add_zero]
      rw [show T = fun u => g (u + c) from rfl, hshift,
        BitString.sum_signVal_mul_signVal_eq_two_mul_card_sub, hcard_k]
    rw [hcard_k, hsum_eq]
    exact le_trans (by linarith) (le_abs_self _)
  have hεhalf : (0 : ℝ) ≤ ε / 2 := by positivity
  have hjohnson := BitString.card_le_abs_sum_signVal_mul_signVal_dotProduct_mul_le
    (hδ := by positivity) (hγ := hεhalf) hrows T
  have hgap : (1 / 2 : ℝ) ^ (6 * r + 3) ≤ (ε / 2) ^ 2 - δ := by
    have h1 : (ε / 2) ^ 2 = 2 * (1 / 2 : ℝ) ^ (6 * r + 3) := by
      simp only [ε, inv_pow, div_eq_mul_inv, mul_pow, ← pow_mul]
      rw [show 6 * r + 3 = 3 * r * 2 + 3 by omega, pow_add]; ring
    have h2 : δ ≤ (1 / 2 : ℝ) ^ (6 * r + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hle1 : (#{x : BitString n |
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)} :
        ℝ) * (1 / 2 : ℝ) ^ (6 * r + 3) ≤ 1 := by
    have hcard_le : (#{x : BitString n |
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)} :
          ℝ) ≤
        (#{x : BitString n |
          (ε / 2) * (Fintype.card (BitString k) : ℝ) ≤
            |∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x)|} : ℝ) := by
      exact_mod_cast card_le_card hsub
    calc _ ≤ (#{x : BitString n |
            (ε / 2) * (Fintype.card (BitString k) : ℝ) ≤
              |∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x)|} : ℝ) *
            ((ε / 2) ^ 2 - δ) := mul_le_mul hcard_le hgap (by positivity) (Nat.cast_nonneg _)
      _ ≤ 1 := hjohnson
  rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)] at hle1
  simpa only [one_mul] using hle1

private theorem card_badMessages_lt {n r L_T : ℕ} (hr : 3 ≤ r)
    (r_rows : BitString (16 * r) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString (16 * r))).map r_rows))
    (hcount : L_T * (4 + Nat.clog 2 (16 * r)) + 16 * r + 9 * r + 6 < n)
    (BadX : Finset (BitString n))
    (hBadX : ∀ x ∈ BadX, ∃ G : DMFormula (16 * r), G.leafSize ≤ L_T ∧ ∃ c : BitString (16 * r),
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * r) / 4) * (2 : ℝ) ^ (16 * r) ≤
        (#{u : BitString (16 * r) | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)) :
    (#BadX : ℝ) < ((1 / 2 : ℝ) ^ (3 * r) / 2) * (2 : ℝ) ^ n := by
  classical
  let k := 16 * r
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  let Pool : Finset (BooleanFunction k) :=
    Finset.univ.filter (fun g : BooleanFunction k =>
      ∃ G : DMFormula k, G.leafSize ≤ L_T ∧ G.eval = g)
  let BadFor : BooleanFunction k → BitString k → Finset (BitString n) := fun g c =>
    Finset.univ.filter (fun x : BitString n =>
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ))
  have hsub : BadX ⊆ (Pool ×ˢ (Finset.univ : Finset (BitString k))).biUnion
      (fun gc => BadFor gc.1 gc.2) := by
    intro x hx
    obtain ⟨G, hGL, c, hc⟩ := hBadX x hx
    exact mem_biUnion.mpr ⟨(G.eval, c),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, G, hGL, rfl⟩, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  have hPoolR : (#Pool : ℝ) ≤ (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + 2) := by
    exact_mod_cast card_dmFormula_eval_le k L_T Pool (fun _ hg => (mem_filter.mp hg).2)
  have hbi : (#BadX : ℝ) ≤
      ∑ gc ∈ Pool ×ˢ (Finset.univ : Finset (BitString k)), (#(BadFor gc.1 gc.2) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hpow_lt : (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + k + 9 * r + 6) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hcount
  have hcomb : (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + 2) * (2 : ℝ) ^ k * (2 : ℝ) ^ (6 * r + 3) =
      (ε / 2) * (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + k + 9 * r + 6) := by
    simp only [ε, one_div_pow, div_eq_mul_inv]
    field_simp
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]
    congr 1
    omega
  calc (#BadX : ℝ) ≤ ∑ _gc ∈ Pool ×ˢ (Finset.univ : Finset (BitString k)), (2 : ℝ) ^ (6 * r + 3) :=
        hbi.trans (sum_le_sum fun gc _ => card_johnson_agree_le hr hrows gc.1 gc.2)
    _ = ((#Pool : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ (6 * r + 3) := by
        rw [sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        push_cast
        ring
    _ ≤ ((2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + 2) * (2 : ℝ) ^ k) * (2 : ℝ) ^ (6 * r + 3) := by
        gcongr
    _ = (ε / 2) * (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + k + 9 * r + 6) := hcomb
    _ < (ε / 2) * (2 : ℝ) ^ n := by gcongr

private theorem finishUniform_le_potentials {n k ℓ L₀ M K_live L_T H_max : ℕ} {ε lam γ : ℝ}
    (hK : 1 ≤ K_live) (hLT : 1 ≤ L_T) (hε : 0 ≤ ε) (hlam : 0 < lam)
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live_T : Finset (Fin (k * ℓ))) (y_T : BitString (k * ℓ))
    (H_T : ℕ) (hinv : StateInv L₀ M K_live F_x F_T live_T y_T H_T)
    (hstop : live_T.card ≤ 2 * K_live)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (fun z =>
        if F_x.eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, z)) then (1 : ℝ)
        else 0) live_T y_T ≤
      (1 / 2 + ε / 4) +
        ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ * shrinkPot lam γ F_T live_T +
        ∑ j : Fin k, blockPot H_max K_live
          (Finset.univ.image (fun t : Fin ℓ => finProdFinEquiv (j, t))) live_T H_T := by
  let blk : Fin k → Finset (Fin (k * ℓ)) := fun j =>
    Finset.univ.image (fun t : Fin ℓ => finProdFinEquiv (j, t))
  let cShrink : ℝ := ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹
  have hden : 0 < (L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ) := by
    have : (0 : ℝ) < L_T := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < ((2 * K_live + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcard_eq : live_T.card = 2 * K_live := le_antisymm hstop hinv.2.2.2.2
  have hfu_le1 : finishUniform (fun z =>
      if F_x.eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, z)) then (1 : ℝ)
      else 0) live_T y_T ≤ 1 :=
    finishUniform_le_one (fun z => by split_ifs <;> norm_num) live_T y_T
  have hsp_nn : 0 ≤ cShrink * shrinkPot lam γ F_T live_T :=
    mul_nonneg (inv_nonneg.mpr hden.le) (shrinkPot_nonneg lam γ F_T live_T)
  have hbp_nn : ∀ j : Fin k, 0 ≤ blockPot H_max K_live (blk j) live_T H_T := fun j => by
    simp only [blockPot, hcard_eq]
    have hhalf : 0 ≤ 1 - (K_live : ℝ) / ((2 * K_live : ℕ) : ℝ) := by
      have hKp : (0 : ℝ) < ((2 * K_live : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [sub_nonneg, div_le_one hKp]
      exact_mod_cast (show K_live ≤ 2 * K_live by omega)
    exact mul_nonneg (by positivity) (pow_nonneg hhalf _)
  have hsum_bp_nn : 0 ≤ ∑ j : Fin k, blockPot H_max K_live (blk j) live_T H_T :=
    sum_nonneg fun j _ => hbp_nn j
  by_cases hsize : F_T.leafSize ≤ L_T
  · by_cases hall : ∀ j : Fin k, (live_T ∩ blk j).Nonempty
    · have hgood := finishUniform_agree_le_of_good r_rows x F_x F_T live_T y_T
        hinv.2.1 hsize hall hnotbad
      linarith
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hbp1 : 1 ≤ blockPot H_max K_live (blk j₀) live_T H_T := by
        simp only [blockPot, hj₀, card_empty, pow_zero, mul_one]
        exact one_le_pow₀ (by norm_num)
      have hsum1 : 1 ≤ ∑ j : Fin k, blockPot H_max K_live (blk j) live_T H_T :=
        hbp1.trans (single_le_sum (fun j _ => hbp_nn j) (mem_univ j₀))
      linarith
  · have hF2 : ¬ F_T.leafSize ≤ 1 := by omega
    have hsp1 : 1 ≤ cShrink * shrinkPot lam γ F_T live_T := by
      simp only [shrinkPot, hF2, ↓reduceIte, hcard_eq, cShrink]
      have hLTle : (L_T : ℝ) ^ lam ≤ (F_T.leafSize : ℝ) ^ lam :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hlam.le
      rw [inv_mul_eq_div, one_le_div hden]
      gcongr
    linarith

private theorem sum_adaptiveExpect_blockPot_le {k ℓ L₀ M K_live : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hL₀2 : 2 ≤ L₀) (hM : 2 ≤ M) (hK : 1 ≤ K_live)
    (hK2 : 2 * K_live ≤ k * ℓ) {F_x : DMFormula (k * ℓ)}
    (hinv0 : StateInv L₀ M K_live F_x F_x Finset.univ (fun _ => false) 0) :
    let H_max := ⌈(M : ℝ) * Real.log L₀⌉₊
    ∑ j : Fin k,
      adaptiveExpect M K_live
        (fun _ l' _ H' => blockPot H_max K_live
          (Finset.univ.image (fun t : Fin ℓ => finProdFinEquiv (j, t))) l' H')
        F_x Finset.univ (fun _ => false) 0 ≤
      (k : ℝ) * (2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
  intro H_max
  let blk : Fin k → Finset (Fin (k * ℓ)) := fun j =>
    Finset.univ.image (fun t : Fin ℓ => finProdFinEquiv (j, t))
  have h1 : ∀ j : Fin k,
      blockPot H_max K_live (blk j) Finset.univ 0 ≤
        (2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
    intro j
    have hblk_card : (Finset.univ ∩ blk j).card = ℓ := by
      rw [univ_inter]
      have hinj : Function.Injective (fun t : Fin ℓ => finProdFinEquiv (j, t)) :=
        fun t₁ t₂ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    simp only [blockPot, Nat.sub_zero, hblk_card, card_univ, Fintype.card_fin]
    have hNy_pos : (0 : ℝ) < ((k * ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hℓ)
    have h1sub_nn : 0 ≤ 1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hNy_pos]
      exact_mod_cast (show K_live ≤ k * ℓ by omega)
    have h1sub_exp :
        1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ) ≤ Real.exp (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)))]
    have hpow_exp :
        (1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)) ^ ℓ ≤ Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
      calc (1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)) ^ ℓ
          ≤ (Real.exp (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)))) ^ ℓ :=
            pow_le_pow_left₀ h1sub_nn h1sub_exp ℓ
        _ = Real.exp ((ℓ : ℝ) * (-((K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)))) :=
            (Real.exp_natCast_mul ℓ _).symm
        _ = Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
            congr 1
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
            have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
            push_cast
            field_simp
    exact mul_le_mul_of_nonneg_left hpow_exp (by positivity)
  calc ∑ j : Fin k,
        adaptiveExpect M K_live (fun _ l' _ H' => blockPot H_max K_live (blk j) l' H')
          F_x Finset.univ (fun _ => false) 0
      ≤ ∑ j : Fin k, blockPot H_max K_live (blk j) Finset.univ 0 :=
        sum_le_sum fun j _ => adaptiveExpect_blockPot_le hL₀2 hM hK (blk j) hinv0
    _ ≤ ∑ _j : Fin k, ((2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ)))) :=
        sum_le_sum fun j _ => h1 j
    _ = (k : ℝ) * (2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem finishUniform_agree_le_of_good_msg {n k ℓ M K_live L_T : ℕ} {ε₀ ε : ℝ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hM : 2 ≤ M) (hK : 1 ≤ K_live) (hK2 : 2 * K_live ≤ k * ℓ)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2) (hε : 0 ≤ ε)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ)) (hLT : 1 ≤ L_T)
    (r_rows : BitString k → BitString n) (F : DMFormula (n + k * ℓ))
    (hshrink :
      (((max F.leafSize 2 : ℕ) : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
        (((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) ^
          ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤ (1 / 8 : ℝ) * ε)
    (hblock :
      (k : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (max F.leafSize 2 : ℕ)⌉₊ *
        Real.exp (-((K_live : ℝ) / (k : ℝ))) ≤ (1 / 8 : ℝ) * ε)
    (x : BitString n)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (fun z : BitString (k * ℓ) =>
      if (substPrefix x F).eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, z))
      then (1 : ℝ) else 0) Finset.univ (fun _ => false) ≤ 1 / 2 + ε / 2 := by
  let L₀ := max F.leafSize 2
  let H_max := ⌈(M : ℝ) * Real.log L₀⌉₊
  let lam : ℝ := ε₀ * (M : ℝ)
  let γ : ℝ := (3 / 2 : ℝ) * (1 - ε₀) * lam
  have hL₀2 : 2 ≤ L₀ := le_max_right _ _
  have hlam : 0 < lam := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    positivity
  have h1e : 0 < 1 - ε₀ := by linarith
  let F_x := substPrefix x F
  let cShrink : ℝ := ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹
  have hL₀pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr (by omega)
  have hLTpos : (0 : ℝ) < L_T := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < ((2 * K_live + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNypos : (0 : ℝ) < ((k * ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcShrink_pos : 0 < cShrink := by positivity
  have hinv0 : StateInv L₀ M K_live F_x F_x Finset.univ (fun _ => false) 0 :=
    stateInv_init hK2 F_x ((leafSize_substPrefix_le x F).trans (le_max_left _ _))
  have hE_mono := adaptiveExpect_mono_on hL₀2 hM
    (fun F_T live_T y_T H_T hinv hstop =>
      finishUniform_le_potentials (H_max := H_max) (γ := γ) hK hLT hε hlam r_rows x F_x F_T
        live_T y_T H_T hinv hstop hnotbad)
    hinv0
  rw [adaptiveExpect_finishUniform, adaptiveExpect_add, adaptiveExpect_add, adaptiveExpect_const,
    adaptiveExpect_const_mul, adaptiveExpect_sum] at hE_mono
  have hE_shrink := adaptiveExpect_shrinkPot_le hM hε₀0 hε₀1 hheavy_cond
    (y := fun _ => false) (H := 0) hinv0.1
  have hsp_le : shrinkPot lam γ F_x Finset.univ ≤
      (L₀ : ℝ) ^ lam * ((k * ℓ + 1 : ℕ) : ℝ) ^ (-γ) := by
    simp only [shrinkPot, card_univ, Fintype.card_fin]
    split_ifs
    · positivity
    · have hF_le : (F_x.leafSize : ℝ) ≤ L₀ :=
        Nat.cast_le.mpr ((leafSize_substPrefix_le x F).trans (le_max_left _ _))
      gcongr
  have hshrink_val : cShrink * shrinkPot lam γ F_x Finset.univ ≤ (1 / 8 : ℝ) * ε := by
    calc cShrink * shrinkPot lam γ F_x Finset.univ
        ≤ cShrink * ((L₀ : ℝ) ^ lam * ((k * ℓ + 1 : ℕ) : ℝ) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left hsp_le hcShrink_pos.le
      _ = ((L₀ : ℝ) / (L_T : ℝ)) ^ lam *
            (((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) ^ γ := by
          simp only [cShrink]
          rw [Real.div_rpow hL₀pos.le hLTpos.le, Real.div_rpow hKpos.le hNypos.le,
            Real.rpow_neg hKpos.le, Real.rpow_neg hNypos.le]
          field_simp
      _ ≤ (1 / 8 : ℝ) * ε := hshrink
  have hE_block := (sum_adaptiveExpect_blockPot_le hk hℓ hL₀2 hM hK hK2 hinv0).trans hblock
  have hE_shrink' := (mul_le_mul_of_nonneg_left hE_shrink hcShrink_pos.le).trans hshrink_val
  linarith

private theorem card_agree_eq_sum_finishUniform {n k ℓ : ℕ}
    (r_rows : BitString k → BitString n) (F : DMFormula (n + k * ℓ)) :
    (#{w : BitString (n + k * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) =
      ∑ x : BitString n,
        (2 : ℝ) ^ (k * ℓ) * finishUniform (fun z : BitString (k * ℓ) =>
          if (substPrefix x F).eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, z))
          then (1 : ℝ) else 0) Finset.univ (fun _ => false) := by
  classical
  have h1 : (#{w : BitString (n + k * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) =
      ∑ w : BitString (n + k * ℓ),
        if F.eval w = kaneWilliamsB r_rows ℓ w then (1 : ℝ) else 0 := by
    rw [sum_boole]
  rw [h1]
  have h2 : ∑ w : BitString (n + k * ℓ),
        (if F.eval w = kaneWilliamsB r_rows ℓ w then (1 : ℝ) else 0) =
      ∑ p : BitString n × BitString (k * ℓ),
        if F.eval (Fin.appendEquiv n (k * ℓ) p) =
            kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) p) then (1 : ℝ) else 0 := by
    symm
    exact Fintype.sum_equiv (Fin.appendEquiv n (k * ℓ)) _ _ (fun _ => rfl)
  rw [h2, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [finishUniform, card_univ, Fintype.card_fin, mem_univ, not_true_eq_false,
    IsEmpty.forall_iff, implies_true, filter_true]
  have hpow : (2 : ℝ) ^ (k * ℓ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hpow, one_mul]
  exact sum_congr rfl fun z _ => by rw [eval_substPrefix]

/-- **Finite adaptive-shrinkage correlation bound on `kaneWilliamsB`**: combines the shrinkage
supermartingale, the block-survival convexity supermartingale, prefix-free Polish counting, and
small-bias Johnson list-decoding into a single explicit-parameter upper bound on agreement
([KomargodskiRaz2013]). -/
theorem card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage
    {n r ℓ M K_live L_T : ℕ} {ε₀ : ℝ}
    (hr : 3 ≤ r) (hM : 2 ≤ M)
    (hK2 : 2 * K_live ≤ 16 * r * ℓ)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    (hLT : 1 ≤ L_T)
    (r_rows : BitString (16 * r) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString (16 * r))).map r_rows))
    (F : DMFormula (n + 16 * r * ℓ))
    (hshrink :
      (((max F.leafSize 2 : ℕ) : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
        (((2 * K_live + 1 : ℕ) : ℝ) / ((16 * r * ℓ + 1 : ℕ) : ℝ)) ^
          ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r))
    (hblock :
      ((16 * r : ℕ) : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (max F.leafSize 2 : ℕ)⌉₊ *
        Real.exp (-((K_live : ℝ) / ((16 * r : ℕ) : ℝ))) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r))
    (hcount : L_T * (4 + Nat.clog 2 (16 * r)) + 16 * r + 9 * r + 6 < n) :
    (#{w : BitString (n + 16 * r * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) <
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + 16 * r * ℓ) := by
  classical
  have hK : 1 ≤ K_live := by
    have hMR : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
    have : 1 < 2 * K_live := by exact_mod_cast (show (1 : ℝ) < ((2 * K_live : ℕ) : ℝ) by nlinarith)
    omega
  have hℓ : 1 ≤ ℓ := by
    by_contra hℓ0
    have : ℓ = 0 := by omega
    subst this
    simp at hK2
    omega
  let k := 16 * r
  let N_y := k * ℓ
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  let BadX : Finset (BitString n) := Finset.univ.filter fun x : BitString n =>
    ∃ G : DMFormula k, G.leafSize ≤ L_T ∧ ∃ c : BitString k,
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤
        (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)
  have hBadX_lt : (#BadX : ℝ) < (ε / 2) * (2 : ℝ) ^ n :=
    card_badMessages_lt hr r_rows hrows hcount BadX fun _ hx => (mem_filter.mp hx).2
  have hper_x : ∀ x : BitString n,
      finishUniform (fun z : BitString N_y =>
        if (substPrefix x F).eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n N_y (x, z))
        then (1 : ℝ) else 0) Finset.univ (fun _ => false) ≤
        (1 / 2 + ε / 2) + if x ∈ BadX then (1 : ℝ) else 0 := fun x => by
    by_cases hx : x ∈ BadX
    · simp only [hx, ↓reduceIte]
      have hfu1 := finishUniform_le_one (m := N_y) (f := fun z =>
          if (substPrefix x F).eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n N_y (x, z))
          then (1 : ℝ) else 0) (fun z => by split_ifs <;> norm_num) Finset.univ (fun _ => false)
      linarith [show (0 : ℝ) ≤ 1 / 2 + ε / 2 by positivity]
    · simp only [hx, ↓reduceIte, add_zero]
      refine finishUniform_agree_le_of_good_msg (by omega) hℓ hM hK hK2 hε₀0 hε₀1 (by positivity)
        hheavy_cond hLT r_rows F hshrink hblock x fun G hGL c => ?_
      by_contra hcon
      push Not at hcon
      exact hx (mem_filter.mpr ⟨mem_univ _, G, hGL, c, hcon.le⟩)
  rw [card_agree_eq_sum_finishUniform]
  calc ∑ x : BitString n, (2 : ℝ) ^ N_y * finishUniform _ Finset.univ (fun _ => false)
      ≤ ∑ x : BitString n, (2 : ℝ) ^ N_y *
          ((1 / 2 + ε / 2) + if x ∈ BadX then (1 : ℝ) else 0) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hper_x x) (by positivity)
    _ = (2 : ℝ) ^ N_y * ((1 / 2 + ε / 2) * (2 : ℝ) ^ n + (#BadX : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, sum_boole,
          filter_mem_eq_inter, univ_inter]
        push_cast
        ring
    _ < (2 : ℝ) ^ N_y * ((1 / 2 + ε / 2) * (2 : ℝ) ^ n + (ε / 2) * (2 : ℝ) ^ n) := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ N_y := by positivity
        gcongr
    _ = (1 / 2 + ε) * (2 : ℝ) ^ (n + N_y) := by
        rw [pow_add]
        ring

/-! ### Part 8: Asymptotic Komargodski–Raz exponentially small correlation -/

private theorem le_rpow_of_rpow_inv_le {C x α : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hx : C ^ α⁻¹ ≤ x) : C ≤ x ^ α := by
  calc C = (C ^ α⁻¹) ^ α := (Real.rpow_inv_rpow hC hα.ne').symm
    _ ≤ x ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hx hα.le

private theorem nat_clog_le_two_mul_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 k) with hc | hc
  · rw [hc, Nat.cast_zero]
    linarith [Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  · have hlt : (2 : ℝ) ^ (Nat.clog 2 k - 1) < k := by
      exact_mod_cast lt_of_not_ge fun h =>
        Nat.not_lt_of_ge ((Nat.clog_le_iff_le_pow one_lt_two).mpr h) (Nat.sub_lt hc Nat.one_pos)
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow, Nat.cast_sub hc, Nat.cast_one] at hlog
    cast_nlinarith [Real.log_two_gt_d9]

private theorem exp_neg_three_r_add_three_log_two (r : ℕ) :
    Real.exp (-(((3 * r + 3 : ℕ) : ℝ) * Real.log 2)) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r) := by
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), pow_add]
  norm_num [one_div_pow]

private theorem mul_log_le_rpow_of_le_half_rpow {c β x : ℝ} (hc : 0 ≤ c) (hβ : 0 < β)
    (hx : 0 < x) (h : 2 * c / β ≤ x ^ (β / 2)) :
    c * Real.log x ≤ x ^ β := by
  have hl := Real.log_le_rpow_div hx.le (half_pos hβ)
  calc c * Real.log x ≤ c * (x ^ (β / 2) / (β / 2)) := mul_le_mul_of_nonneg_left hl hc
    _ = (2 * c / β) * x ^ (β / 2) := by field_simp
    _ ≤ x ^ (β / 2) * x ^ (β / 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x ^ β := by rw [← Real.rpow_add hx]; congr 1; ring

private theorem asymp_shrink_ratio_le
    {x β δ' ε₀ η C_log C_sh : ℝ} {C_K L_T L₀ : ℕ}
    (hβ0 : 0 < β) (hδ' : 0 < δ') (hδ'le : δ' ≤ (1 - 2 * β) / 4)
    (hε₀ : ε₀ = δ' / 6) (hη : η = δ' / 8)
    (hClog : C_log = 1 + 2 / η)
    (hCsh : C_sh = 8 * (8 * C_log) * (66 * (C_K : ℝ)) ^ ((3 / 2 : ℝ) * (1 - 2 * ε₀)))
    (hx16 : 16 ≤ x) (hLTpos : 1 ≤ L_T) (hCKpos : (1 : ℝ) ≤ (C_K : ℝ))
    (hL₀_le : (L₀ : ℝ) ≤ 8 * x ^ (5 / 2 - 3 * β - δ'))
    (hLT_ge : x ^ (1 - η) / (8 * C_log) ≤ (L_T : ℝ))
    {p_inv : ℝ} (hp_inv_ge_full : x ^ (1 - 2 * β) / (66 * (C_K : ℝ)) ≤ p_inv)
    (hT7 : C_sh ≤ x ^ (3 / 8 * δ')) :
    (L₀ : ℝ) / (L_T : ℝ) ≤ p_inv ^ ((3 / 2 : ℝ) * (1 - 2 * ε₀)) := by
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hηpos : 0 < η := by linarith
  have hClog_pos : 0 < C_log := by
    rw [hClog]
    positivity
  have hLT_posR : (0 : ℝ) < L_T := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hLT_posR]
  set a : ℝ := (3 / 2 : ℝ) * (1 - 2 * ε₀)
  have ha_pos : 0 < a := by
    simp only [a]
    nlinarith
  have hCK_pos : 0 < 66 * (C_K : ℝ) := by linarith
  have hp_rpow : x ^ ((1 - 2 * β) * a) / (66 * (C_K : ℝ)) ^ a ≤ p_inv ^ a := by
    rw [Real.rpow_mul hxpos.le, ← Real.div_rpow (Real.rpow_nonneg hxpos.le _) hCK_pos.le]
    exact Real.rpow_le_rpow (by positivity) hp_inv_ge_full ha_pos.le
  have hexp_ge : 5 / 2 - 3 * β - δ' + 3 / 8 * δ' ≤ (1 - η) + (1 - 2 * β) * a := by
    simp only [a, hη, hε₀]
    nlinarith
  have hpow_ge : x ^ (5 / 2 - 3 * β - δ') * x ^ (3 / 8 * δ') ≤
      x ^ (1 - η) * x ^ ((1 - 2 * β) * a) := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hexp_ge
  have hprod_ge : 8 * x ^ (5 / 2 - 3 * β - δ') ≤
      (x ^ (1 - η) / (8 * C_log)) * (x ^ ((1 - 2 * β) * a) / (66 * (C_K : ℝ)) ^ a) := by
    have hden_pos : 0 < (8 * C_log) * (66 * (C_K : ℝ)) ^ a := by positivity
    rw [div_mul_div_comm, le_div_iff₀ hden_pos]
    calc 8 * x ^ (5 / 2 - 3 * β - δ') * ((8 * C_log) * (66 * (C_K : ℝ)) ^ a)
        = C_sh * x ^ (5 / 2 - 3 * β - δ') := by
          rw [hCsh]
          ring
      _ ≤ x ^ (3 / 8 * δ') * x ^ (5 / 2 - 3 * β - δ') := by gcongr
      _ = x ^ (5 / 2 - 3 * β - δ') * x ^ (3 / 8 * δ') := mul_comm _ _
      _ ≤ x ^ (1 - η) * x ^ ((1 - 2 * β) * a) := hpow_ge
  calc (L₀ : ℝ) ≤ 8 * x ^ (5 / 2 - 3 * β - δ') := hL₀_le
    _ ≤ (x ^ (1 - η) / (8 * C_log)) * (x ^ ((1 - 2 * β) * a) / (66 * (C_K : ℝ)) ^ a) := hprod_ge
    _ ≤ (L_T : ℝ) * p_inv ^ a := mul_le_mul hLT_ge hp_rpow (by positivity) (Nat.cast_nonneg _)
    _ = p_inv ^ a * (L_T : ℝ) := mul_comm _ _

private theorem asymp_shrink_tail_le {x β ε₀ θ p : ℝ} {r M : ℕ}
    (hβhalf : β < 1 / 2) (hε₀pos : 0 < ε₀) (hθ : θ = (1 - 2 * β) / 2)
    (hx16 : 16 ≤ x) (hr10 : 10 ≤ r) (hp_pos : 0 < p) (hp_inv_ge_pow : x ^ θ ≤ p⁻¹)
    (hM_ge : 8 * (r : ℝ) / (ε₀ ^ 2 * (1 - 2 * β) * Real.log x) ≤ (M : ℝ)) :
    p ^ ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ)) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h12β : 0 < 1 - 2 * β := by linarith
  have hp_le : p ≤ (x ^ θ)⁻¹ := by
    rw [← inv_inv p, inv_le_inv₀ (inv_pos.mpr hp_pos) (Real.rpow_pos_of_pos hxpos θ)]
    exact hp_inv_ge_pow
  have hexp_ge : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤
      (3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ) * (θ * Real.log x) := by
    have hMmul : 8 * (r : ℝ) ≤ ε₀ ^ 2 * (1 - 2 * β) * Real.log x * (M : ℝ) := by
      have hden : 0 < ε₀ ^ 2 * (1 - 2 * β) * Real.log x := by positivity
      exact (div_le_iff₀' hden).mp hM_ge
    have h6r : 6 * (r : ℝ) ≤ (3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ) * (θ * Real.log x) := by
      rw [hθ]
      have hEq : (3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ) * ((1 - 2 * β) / 2 * Real.log x) =
          (3 / 4 : ℝ) * (ε₀ ^ 2 * (1 - 2 * β) * Real.log x * (M : ℝ)) := by ring
      rw [hEq]
      linarith
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hrR : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
    have h3r : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ 6 * (r : ℝ) := by
      cast_nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith
  have hexp_nn : 0 ≤ (3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ) := by positivity
  have h1 : p ^ ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ)) ≤
      Real.exp (-((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ) * (θ * Real.log x))) := by
    calc p ^ ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ))
        ≤ ((x ^ θ)⁻¹) ^ ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ)) :=
          Real.rpow_le_rpow hp_pos.le hp_le hexp_nn
      _ = (Real.exp (-(θ * Real.log x))) ^ ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ)) := by
          rw [Real.rpow_def_of_pos hxpos, ← Real.exp_neg, mul_comm]
      _ = Real.exp (-(θ * Real.log x) * ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ))) :=
          (Real.exp_mul _ _).symm
      _ = Real.exp (-((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ) * (θ * Real.log x))) := by ring_nf
  exact h1.trans ((Real.exp_le_exp.mpr (neg_le_neg hexp_ge)).trans_eq
    (exp_neg_three_r_add_three_log_two r))

/-- Helper: verify the shrinkage-failure inequality of
`card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage` under the asymptotic parameter choices. -/
private theorem asymp_shrink_bound
    {x β δ' ε₀ η θ C_log C_sh : ℝ} {r k ℓ M K_live C_K L_T L₀ : ℕ}
    (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hδ' : 0 < δ') (hδ'le : δ' ≤ (1 - 2 * β) / 4)
    (hε₀ : ε₀ = δ' / 6) (hη : η = δ' / 8) (hθ : θ = (1 - 2 * β) / 2)
    (hClog : C_log = 1 + 2 / η)
    (hCsh : C_sh = 8 * (8 * C_log) * (66 * (C_K : ℝ)) ^
      ((3 / 2 : ℝ) * (1 - 2 * ε₀)))
    (hx16 : 16 ≤ x) (hr10 : 10 ≤ r) (hM2 : 2 ≤ M)
    (hLTpos : 1 ≤ L_T) (hKpos : 1 ≤ K_live) (hNypos : 1 ≤ k * ℓ)
    (hL₀_le : (L₀ : ℝ) ≤ 8 * x ^ (5 / 2 - 3 * β - δ'))
    (hLT_ge : x ^ (1 - η) / (8 * C_log) ≤ (L_T : ℝ))
    (hp_inv_ge_pow : x ^ θ ≤ ((k * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ))
    (hp_inv_ge_full : x ^ (1 - 2 * β) / (66 * (C_K : ℝ)) ≤
      ((k * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ))
    (hM_ge : 8 * (r : ℝ) / (ε₀ ^ 2 * (1 - 2 * β) * Real.log x) ≤ (M : ℝ))
    (hT7 : C_sh ≤ x ^ (3 / 8 * δ'))
    (hCKpos : (1 : ℝ) ≤ (C_K : ℝ)) :
    ((L₀ : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
      (((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) ^
        ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r) := by
  have hε₀pos : 0 < ε₀ := by linarith
  have hlam_pos : 0 < ε₀ * (M : ℝ) := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    positivity
  let p : ℝ := ((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < ((2 * K_live + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < ((k * ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hp_inv_eq : p⁻¹ = ((k * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ) := inv_div _ _
  have hL0_div_le : (L₀ : ℝ) / (L_T : ℝ) ≤ p⁻¹ ^ ((3 / 2 : ℝ) * (1 - 2 * ε₀)) :=
    asymp_shrink_ratio_le hβ0 hδ' hδ'le hε₀ hη hClog hCsh hx16 hLTpos
      hCKpos hL₀_le hLT_ge (hp_inv_eq ▸ hp_inv_ge_full) hT7
  have h1 : ((L₀ : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) ≤
      p ^ (-((3 / 2 : ℝ) * (1 - 2 * ε₀) * (ε₀ * (M : ℝ)))) := by
    have hpinv : p⁻¹ ^ ((3 / 2 : ℝ) * (1 - 2 * ε₀)) = p ^ (-((3 / 2 : ℝ) * (1 - 2 * ε₀))) := by
      rw [Real.inv_rpow hp_pos.le, Real.rpow_neg hp_pos.le]
    calc ((L₀ : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ))
        ≤ (p⁻¹ ^ ((3 / 2 : ℝ) * (1 - 2 * ε₀))) ^ (ε₀ * (M : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hL0_div_le hlam_pos.le
      _ = (p ^ (-((3 / 2 : ℝ) * (1 - 2 * ε₀)))) ^ (ε₀ * (M : ℝ)) := by rw [hpinv]
      _ = p ^ (-((3 / 2 : ℝ) * (1 - 2 * ε₀)) * (ε₀ * (M : ℝ))) :=
          (Real.rpow_mul hp_pos.le _ _).symm
      _ = p ^ (-((3 / 2 : ℝ) * (1 - 2 * ε₀) * (ε₀ * (M : ℝ)))) := by ring_nf
  have hcomb : ((L₀ : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
      p ^ ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤
      p ^ ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ)) := by
    calc ((L₀ : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
          p ^ ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ)))
        ≤ p ^ (-((3 / 2 : ℝ) * (1 - 2 * ε₀) * (ε₀ * (M : ℝ)))) *
            p ^ ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le _)
      _ = p ^ (-((3 / 2 : ℝ) * (1 - 2 * ε₀) * (ε₀ * (M : ℝ))) +
            (3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) := (Real.rpow_add hp_pos _ _).symm
      _ = p ^ ((3 / 2 : ℝ) * ε₀ ^ 2 * (M : ℝ)) := by
          congr 1
          ring
  exact hcomb.trans (asymp_shrink_tail_le hβhalf hε₀pos hθ hx16 hr10 hp_pos
    (hp_inv_eq ▸ hp_inv_ge_pow) hM_ge)

/-- Helper: verify the block-death inequality of `card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`
under the asymptotic parameter choices. -/
private theorem asymp_block_bound
    {x A_M : ℝ} {r M C_K L₀ : ℕ}
    (hr10 : 10 ≤ r) (hL₀2 : 2 ≤ L₀) (hx16 : 16 ≤ x)
    (hCK_ge : 4 * A_M + 10 ≤ (C_K : ℝ))
    (hL₀_le : (L₀ : ℝ) ≤ x ^ (4 : ℕ))
    (hM_le : (M : ℝ) ≤ A_M * (r : ℝ) / Real.log x + 2)
    (hlogx_le : 8 * Real.log x ≤ (r : ℝ))
    (hlogk_le : Real.log ((16 * r : ℕ) : ℝ) ≤ (r : ℝ)) :
    ((16 * r : ℕ) : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ *
      Real.exp (-((((C_K * r * (16 * r) : ℕ) : ℝ)) / ((16 * r : ℕ) : ℝ))) ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hrR : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
  have hL₀pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr (by omega)
  have hlogL₀ : Real.log (L₀ : ℝ) ≤ 4 * Real.log x := by
    calc Real.log (L₀ : ℝ) ≤ Real.log (x ^ (4 : ℕ)) := Real.log_le_log hL₀pos hL₀_le
      _ = 4 * Real.log x := by
          rw [Real.log_pow]
          norm_num
  have hlogL₀_nn : 0 ≤ Real.log (L₀ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ L₀ by omega))
  have hMlog : (M : ℝ) * Real.log (L₀ : ℝ) ≤ (4 * A_M + 1) * (r : ℝ) := by
    calc (M : ℝ) * Real.log (L₀ : ℝ)
        ≤ (A_M * (r : ℝ) / Real.log x + 2) * (4 * Real.log x) :=
          mul_le_mul hM_le hlogL₀ hlogL₀_nn (by
            have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
            linarith)
      _ = 4 * A_M * (r : ℝ) + 8 * Real.log x := by
          field_simp
          ring
      _ ≤ (4 * A_M + 1) * (r : ℝ) := by linarith
  have hHmax : (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) ≤ (4 * A_M + 2) * (r : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) * Real.log (L₀ : ℝ))).le
    linarith
  have hk_pos : (0 : ℝ) < ((16 * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_eq : (((C_K * r * (16 * r) : ℕ) : ℝ)) / ((16 * r : ℕ) : ℝ) = (C_K : ℝ) * (r : ℝ) := by
    push_cast
    field_simp
  rw [hdiv_eq]
  have hlog_sum : Real.log ((16 * r : ℕ) : ℝ) +
      (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * Real.log 2 +
      ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ (C_K : ℝ) * (r : ℝ) := by
    have hH2 : (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * Real.log 2 ≤ (4 * A_M + 2) * (r : ℝ) := by
      have : (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * Real.log 2 ≤
          (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg _)
      linarith
    have h3r : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ 4 * (r : ℝ) := by
      have : ((3 * r + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((3 * r + 3 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg _)
      cast_linarith
    nlinarith
  have hexp_eq : ((16 * r : ℕ) : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ *
      Real.exp (-((C_K : ℝ) * (r : ℝ))) =
      Real.exp (Real.log ((16 * r : ℕ) : ℝ) +
        (⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊ : ℝ) * Real.log 2 - (C_K : ℝ) * (r : ℝ)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hk_pos,
      ← Real.log_pow (2 : ℝ) ⌈(M : ℝ) * Real.log (L₀ : ℝ)⌉₊, Real.exp_log (by positivity)]
  rw [hexp_eq, ← exp_neg_three_r_add_three_log_two r]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem asymp_verify_LT_bounds {β η C_log : ℝ} {n r : ℕ}
    (hη0 : 0 < η) (hClog : C_log = 1 + 2 / η) (hx16 : 16 ≤ (n : ℝ)) (hr10 : 10 ≤ r)
    (hr_le : (r : ℝ) ≤ (n : ℝ) ^ β) (hxβ_le_2β : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 * β))
    (h66 : 66 * (n : ℝ) ^ (2 * β) ≤ (n : ℝ))
    (hT5 : (13 : ℝ) ≤ (n : ℝ) ^ η) (hT6 : 8 * C_log ≤ (n : ℝ) ^ (1 - η)) :
    let k := 16 * r
    let D := 4 + Nat.clog 2 k
    let L_T := n / (4 * D)
    1 ≤ L_T ∧ (n : ℝ) ^ (1 - η) / (8 * C_log) ≤ (L_T : ℝ) ∧ L_T * D + k + 9 * r + 6 < n := by
  intro k D L_T
  have hxpos : (0 : ℝ) < n := by linarith
  have hClog_pos : 0 < C_log := by
    rw [hClog]
    positivity
  have hk_eq : (k : ℝ) = 16 * (r : ℝ) := by exact_mod_cast rfl
  have hD_le : (D : ℝ) ≤ C_log * (n : ℝ) ^ η := by
    have hclog := nat_clog_le_two_mul_log_add_one (show 1 ≤ k by omega)
    have hlogk := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (show (k : ℝ) ≤ n by linarith)
    have hlogx_rpow := Real.log_le_rpow_div hxpos.le hη0
    have hdiv : 2 * ((n : ℝ) ^ η / η) = (2 / η) * (n : ℝ) ^ η := by ring
    simp only [D, hClog]
    cast_linarith
  have h8D_le_x : 8 * (D : ℝ) ≤ (n : ℝ) := by
    calc 8 * (D : ℝ) ≤ (8 * C_log) * (n : ℝ) ^ η := by linarith
      _ ≤ (n : ℝ) ^ (1 - η) * (n : ℝ) ^ η := by gcongr
      _ = (n : ℝ) := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
  have hLT1 : 1 ≤ L_T :=
    Nat.div_pos (by exact_mod_cast (show ((4 * D : ℕ) : ℝ) ≤ n by push_cast; linarith)) (by omega)
  have hLT_ge : (n : ℝ) ^ (1 - η) / (8 * C_log) ≤ (L_T : ℝ) := by
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hdiv_ge : (n : ℝ) / (8 * (D : ℝ)) ≤ (L_T : ℝ) := by
      have h1 : (n : ℝ) ≤ 4 * (D : ℝ) * (L_T : ℝ) + 4 * (D : ℝ) := by
        exact_mod_cast (show n ≤ 4 * D * L_T + 4 * D by
          have hmod : n % (4 * D) < 4 * D := Nat.mod_lt n (by omega)
          have hdm : 4 * D * L_T + n % (4 * D) = n := Nat.div_add_mod n (4 * D)
          omega)
      have h4D : 4 * (D : ℝ) ≤ 4 * (D : ℝ) * (L_T : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hLT1)
          (by positivity : (0 : ℝ) ≤ 4 * D)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hden : (n : ℝ) ^ (1 - η) / (8 * C_log) ≤ (n : ℝ) / (8 * (D : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (n : ℝ) ^ (1 - η) * (8 * (D : ℝ))
          ≤ (n : ℝ) ^ (1 - η) * (8 * (C_log * (n : ℝ) ^ η)) := by gcongr
        _ = ((n : ℝ) ^ (1 - η) * (n : ℝ) ^ η) * (8 * C_log) := by ring
        _ = (n : ℝ) * (8 * C_log) := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
    exact hden.trans hdiv_ge
  have hcount : L_T * D + k + 9 * r + 6 < n := by
    have h1 : 4 * (L_T * D) ≤ n := by
      rw [show 4 * (L_T * D) = 4 * D * L_T by ring]
      exact Nat.mul_div_le n (4 * D)
    have h2N : 2 * (k + 9 * r + 6) ≤ n := by
      have hrR : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
      have hr2β : (r : ℝ) ≤ (n : ℝ) ^ (2 * β) := hr_le.trans hxβ_le_2β
      exact_mod_cast (show ((2 * (k + 9 * r + 6) : ℕ) : ℝ) ≤ n by push_cast; linarith)
    have hn16 : 16 ≤ n := by exact_mod_cast hx16
    omega
  exact ⟨hLT1, hLT_ge, hcount⟩

private theorem asymp_verify_p_inv_bounds {β θ : ℝ} {C_K n r ℓ : ℕ}
    (hβ0 : 0 < β) (hθ : θ = (1 - 2 * β) / 2) (hx16 : 16 ≤ (n : ℝ))
    (hCK1 : (1 : ℝ) ≤ C_K) (hT3 : 66 * (C_K : ℝ) ≤ (n : ℝ) ^ θ)
    (hCK_r2_le : 66 * (C_K : ℝ) * (n : ℝ) ^ (2 * β) ≤ (n : ℝ))
    (hNy_ge : (n : ℝ) / 2 ≤ ((16 * r * ℓ : ℕ) : ℝ))
    (hr_le : (r : ℝ) ≤ (n : ℝ) ^ β) :
    let K_live := C_K * r * (16 * r)
    2 * K_live ≤ 16 * r * ℓ ∧
      (n : ℝ) ^ (1 - 2 * β) / (66 * (C_K : ℝ)) ≤
        ((16 * r * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ) ∧
      (n : ℝ) ^ θ ≤ ((16 * r * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ) := by
  intro K_live
  have hxpos : (0 : ℝ) < n := by linarith
  have hx1 : (1 : ℝ) ≤ n := by linarith
  have hr2 : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * β) := by
    have hsq : ((n : ℝ) ^ β) ^ (2 : ℕ) = (n : ℝ) ^ (2 * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      congr 1
      ring
    exact hsq ▸ pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
  have h2K_eq : ((2 * K_live : ℕ) : ℝ) = 32 * (C_K : ℝ) * (r : ℝ) ^ 2 := by
    simp only [K_live]
    push_cast
    ring
  have h32 : 32 * (C_K : ℝ) * (r : ℝ) ^ 2 ≤ 32 * (C_K : ℝ) * (n : ℝ) ^ (2 * β) :=
    mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hK2 : 2 * K_live ≤ 16 * r * ℓ := by
    have h2K_le : ((2 * K_live : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 0 ≤ (C_K : ℝ) * (n : ℝ) ^ (2 * β) := by positivity
      linarith
    exact_mod_cast h2K_le.trans hNy_ge
  have h2K1_le : ((2 * K_live + 1 : ℕ) : ℝ) ≤ 33 * (C_K : ℝ) * (n : ℝ) ^ (2 * β) := by
    have h1 : (1 : ℝ) ≤ (C_K : ℝ) * (n : ℝ) ^ (2 * β) :=
      one_le_mul_of_one_le_of_one_le hCK1 (Real.one_le_rpow hx1 (by positivity))
    cast_linarith
  have hden66 : 0 < 66 * (C_K : ℝ) := by positivity
  have hp_inv_ge_full : (n : ℝ) ^ (1 - 2 * β) / (66 * (C_K : ℝ)) ≤
      ((16 * r * ℓ + 1 : ℕ) : ℝ) / ((2 * K_live + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hden66 (Nat.cast_pos.mpr (by omega))]
    have hnum : (n : ℝ) / 2 ≤ ((16 * r * ℓ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hmul : (n : ℝ) ^ (1 - 2 * β) * (n : ℝ) ^ (2 * β) = (n : ℝ) := by
      rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
    calc (n : ℝ) ^ (1 - 2 * β) * ((2 * K_live + 1 : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (1 - 2 * β) * (33 * (C_K : ℝ) * (n : ℝ) ^ (2 * β)) := by gcongr
      _ = ((n : ℝ) ^ (1 - 2 * β) * (n : ℝ) ^ (2 * β)) / 2 * (66 * (C_K : ℝ)) := by ring
      _ ≤ ((16 * r * ℓ + 1 : ℕ) : ℝ) * (66 * (C_K : ℝ)) := by
          rw [hmul]
          gcongr
  refine ⟨hK2, hp_inv_ge_full, le_trans ?_ hp_inv_ge_full⟩
  rw [le_div_iff₀ hden66]
  calc (n : ℝ) ^ θ * (66 * (C_K : ℝ)) ≤ (n : ℝ) ^ θ * (n : ℝ) ^ θ := by gcongr
    _ = (n : ℝ) ^ (1 - 2 * β) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        rw [hθ]
        ring

private theorem asymp_verify_L0_bounds {β δ δ' : ℝ} {n k ℓ L : ℕ}
    (hβ0 : 0 < β) (hδ' : 0 < δ') (hδ'_le_δ : δ' ≤ δ)
    (hδ'_le : δ' ≤ (1 - 2 * β) / 4) (hx16 : 16 ≤ (n : ℝ)) (hNy_le : k * ℓ ≤ n)
    (hL_lt : (L : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (5 / 2 - 3 * β - δ)) :
    let L₀ := max L 2
    (L₀ : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * β - δ') ∧ (L₀ : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
  intro L₀
  have hxpos : (0 : ℝ) < n := by linarith
  have hx1 : (1 : ℝ) ≤ n := by linarith
  have hN_le : ((n + k * ℓ : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by cast_linarith
  have hN_ge1 : (1 : ℝ) ≤ ((n + k * ℓ : ℕ) : ℝ) := by
    have : 16 ≤ n := by exact_mod_cast hx16
    exact_mod_cast (show 1 ≤ n + k * ℓ by omega)
  have hL₀_le : (L₀ : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * β - δ') := by
    have hF_le1 : (L : ℝ) ≤ (2 * (n : ℝ)) ^ (5 / 2 - 3 * β - δ') :=
      hL_lt.le.trans ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans
        (Real.rpow_le_rpow (by linarith) hN_le (by linarith)))
    have h2pow : (2 * (n : ℝ)) ^ (5 / 2 - 3 * β - δ') ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * β - δ') := by
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      have h2le : (2 : ℝ) ^ (5 / 2 - 3 * β - δ') ≤ 8 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (show 5 / 2 - 3 * β - δ' ≤ (3 : ℝ) by linarith)).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hxpos.le _)
    have h2_le : (2 : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 2 - 3 * β - δ') := by
      linarith [Real.one_le_rpow hx1 (show 0 ≤ 5 / 2 - 3 * β - δ' by linarith)]
    simp only [L₀, Nat.cast_max, Nat.cast_ofNat]
    exact max_le (hF_le1.trans h2pow) h2_le
  have hL₀_x4 : (L₀ : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
    have h1 : (n : ℝ) ^ (5 / 2 - 3 * β - δ') ≤ (n : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : 8 * (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 8 * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    exact hL₀_le.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2)
  exact ⟨hL₀_le, hL₀_x4⟩

private theorem asymp_verify_heavy_cond {ε₀ A_M : ℝ} {C_K n r M : ℕ}
    (hε₀0 : 0 < ε₀) (hAM_pos : 0 < A_M) (hCK_ge : 4 * A_M + 10 ≤ (C_K : ℝ))
    (hr10 : 10 ≤ r) (hlogx_gt1 : 1 < Real.log (n : ℝ))
    (hM_le : (M : ℝ) ≤ A_M * (r : ℝ) / Real.log (n : ℝ) + 2) :
    (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ ((2 * (C_K * r * (16 * r)) : ℕ) : ℝ) := by
  have hAM_div := div_le_self (by positivity : 0 ≤ A_M * (r : ℝ)) hlogx_gt1.le
  have hrR : (10 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr10
  have hCKr : (C_K : ℝ) * (r : ℝ) ≤ ((2 * (C_K * r * (16 * r)) : ℕ) : ℝ) := by
    exact_mod_cast (show C_K * r ≤ 2 * (C_K * r * (16 * r)) by
      calc C_K * r = C_K * r * 1 := (mul_one _).symm
        _ ≤ C_K * r * (2 * (16 * r)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (C_K * r * (16 * r)) := by ring)
  have h2M : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ 2 * (M : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
  have h4AM := mul_le_mul_of_nonneg_right hCK_ge (Nat.cast_nonneg r)
  have : 0 ≤ A_M * (r : ℝ) := by positivity
  linarith

private theorem asymp_verify_block_dims {β θ : ℝ} {C_K n : ℕ}
    (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hθ : θ = (1 - 2 * β) / 2)
    (hCK1 : (1 : ℝ) ≤ C_K) (hx16 : 16 ≤ (n : ℝ))
    (hT2 : (10 : ℝ) ≤ (n : ℝ) ^ β) (hT3 : 66 * (C_K : ℝ) ≤ (n : ℝ) ^ θ)
    (hT4 : 32 / β ≤ (n : ℝ) ^ (β / 2)) :
    let r := ⌊(n : ℝ) ^ β⌋₊
    let k := 16 * r
    let ℓ := n / k
    10 ≤ r ∧ 1 < Real.log (n : ℝ) ∧ 8 * Real.log (n : ℝ) ≤ (r : ℝ) ∧
      66 * (C_K : ℝ) * (n : ℝ) ^ (2 * β) ≤ (n : ℝ) ∧ 66 * (n : ℝ) ^ (2 * β) ≤ (n : ℝ) ∧
      1 ≤ ℓ ∧ (n : ℝ) / 2 ≤ ((k * ℓ : ℕ) : ℝ) ∧ Real.log (k : ℝ) ≤ (r : ℝ) := by
  intro r k ℓ
  have hxpos : (0 : ℝ) < n := by linarith
  have hx1 : (1 : ℝ) ≤ n := by linarith
  have hr10 : 10 ≤ r := Nat.le_floor (by exact_mod_cast hT2)
  have hr_le : (r : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (Real.rpow_nonneg hxpos.le β)
  have hr_ge : (n : ℝ) ^ β / 2 ≤ (r : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ β)]
  have hlogx_gt1 : 1 < Real.log (n : ℝ) := by
    have h16 : (4 : ℝ) * Real.log 2 = Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16, Real.log_two_gt_d9]
  have h8log : 8 * Real.log (n : ℝ) ≤ (r : ℝ) := by
    have h16log : 16 * Real.log (n : ℝ) ≤ (n : ℝ) ^ β :=
      mul_log_le_rpow_of_le_half_rpow (by norm_num) hβ0 hxpos
        (by simpa [show (2 : ℝ) * 16 = 32 by norm_num] using hT4)
    linarith
  have hCK_r2_le : 66 * (C_K : ℝ) * (n : ℝ) ^ (2 * β) ≤ (n : ℝ) := by
    have hexp : (n : ℝ) ^ θ * (n : ℝ) ^ (2 * β) ≤ (n : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hθ]; linarith)).trans_eq (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_right hT3 (Real.rpow_nonneg hxpos.le _)).trans hexp
  have hxβ_le_2β : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 * β) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h66 : 66 * (n : ℝ) ^ (2 * β) ≤ (n : ℝ) := by
    calc 66 * (n : ℝ) ^ (2 * β) = 66 * 1 * (n : ℝ) ^ (2 * β) := by ring
      _ ≤ 66 * (C_K : ℝ) * (n : ℝ) ^ (2 * β) := by gcongr
      _ ≤ (n : ℝ) := hCK_r2_le
  have hk_le_quarter : (k : ℝ) ≤ (n : ℝ) / 4 := by
    simp only [k]
    cast_linarith
  have hk_le_n : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ n by linarith)
  have hℓ1 : 1 ≤ ℓ := Nat.div_pos hk_le_n (by omega)
  have hNy_ge : (n : ℝ) / 2 ≤ ((k * ℓ : ℕ) : ℝ) := by
    have hgt : ((n - k : ℕ) : ℝ) ≤ ((k * ℓ : ℕ) : ℝ) := Nat.cast_le.mpr (by
      have hmod : n % k < k := Nat.mod_lt n (by omega)
      have hdiv : k * ℓ + n % k = n := Nat.div_add_mod n k
      omega)
    rw [Nat.cast_sub hk_le_n] at hgt
    linarith
  have hlogk_le : Real.log (k : ℝ) ≤ (r : ℝ) := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (show (k : ℝ) ≤ n by exact hk_le_quarter.trans (by linarith))]
  exact ⟨hr10, hlogx_gt1, h8log, hCK_r2_le, h66, hℓ1, hNy_ge, hlogk_le⟩

/-- Helper: given the asymptotic threshold bounds on `n`, verify the numerical bounds on `L_T`,
`K_live`, `M`, `p⁻¹`, and `L₀` needed to invoke
`card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`. -/
private theorem asymp_verify_params
    {β δ δ' ε₀ η θ A_M C_log C_sh : ℝ} {C_K n : ℕ}
    (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hδ' : 0 < δ') (hδ'_le_δ : δ' ≤ δ)
    (hδ'_le : δ' ≤ (1 - 2 * β) / 4)
    (hε₀ : ε₀ = δ' / 6) (hη : η = δ' / 8) (hθ : θ = (1 - 2 * β) / 2)
    (hAM : A_M = 8 / (ε₀ ^ 2 * (1 - 2 * β)))
    (hCK_ge : 4 * A_M + 10 ≤ (C_K : ℝ)) (hCK10 : 10 ≤ C_K)
    (hClog : C_log = 1 + 2 / η)
    (hCsh : C_sh = 8 * (8 * C_log) * (66 * (C_K : ℝ)) ^ ((3 / 2 : ℝ) * (1 - 2 * ε₀)))
    (hx16 : 16 ≤ (n : ℝ))
    (hT2 : (10 : ℝ) ≤ (n : ℝ) ^ β)
    (hT3 : 66 * (C_K : ℝ) ≤ (n : ℝ) ^ θ)
    (hT4 : 32 / β ≤ (n : ℝ) ^ (β / 2))
    (hT5 : (13 : ℝ) ≤ (n : ℝ) ^ η)
    (hT6 : 8 * C_log ≤ (n : ℝ) ^ (1 - η))
    (hT7 : C_sh ≤ (n : ℝ) ^ (3 / 8 * δ'))
    (r_rows : BitString (16 * ⌊(n : ℝ) ^ β⌋₊) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * ⌊(n : ℝ) ^ β⌋₊))
      ((PMF.uniformOfFintype (BitString (16 * ⌊(n : ℝ) ^ β⌋₊))).map r_rows))
    (F : DMFormula (n + (16 * ⌊(n : ℝ) ^ β⌋₊) * (n / (16 * ⌊(n : ℝ) ^ β⌋₊))))
    (hF_lt : (F.leafSize : ℝ) <
      ((n + (16 * ⌊(n : ℝ) ^ β⌋₊) * (n / (16 * ⌊(n : ℝ) ^ β⌋₊)) : ℕ) : ℝ) ^
        (5 / 2 - 3 * β - δ)) :
    (#{w | F.eval w = kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ β⌋₊)) w} : ℝ) <
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * ⌊(n : ℝ) ^ β⌋₊)) *
        (2 : ℝ) ^ (n + (16 * ⌊(n : ℝ) ^ β⌋₊) * (n / (16 * ⌊(n : ℝ) ^ β⌋₊))) := by
  let r := ⌊(n : ℝ) ^ β⌋₊
  let k := 16 * r
  let ℓ := n / k
  have hxpos : (0 : ℝ) < n := by linarith
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀]
    positivity
  have hε₀1 : ε₀ < 1 / 2 := by
    rw [hε₀]
    linarith
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hAM_pos : 0 < A_M := by
    rw [hAM]
    have : 0 < 1 - 2 * β := by linarith
    positivity
  have hCK1 : (1 : ℝ) ≤ C_K := Nat.one_le_cast.mpr (by omega)
  have hr_le : (r : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (Real.rpow_nonneg hxpos.le β)
  have hxβ_le_2β : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 * β) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨hr10, hlogx_gt1, h8log, hCK_r2_le, h66, hℓ1, hNy_ge, hlogk_le⟩ :=
    asymp_verify_block_dims hβ0 hβhalf hθ hCK1 hx16 hT2 hT3 hT4
  let M : ℕ := max 2 ⌈A_M * (r : ℝ) / Real.log (n : ℝ)⌉₊
  have hM_le : (M : ℝ) ≤ A_M * (r : ℝ) / Real.log (n : ℝ) + 2 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ A_M * (r : ℝ) / Real.log (n : ℝ))).le
    have h2 : (0 : ℝ) ≤ A_M * (r : ℝ) / Real.log (n : ℝ) := by positivity
    simp only [M, Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith)
  have hM_ge' : 8 * (r : ℝ) / (ε₀ ^ 2 * (1 - 2 * β) * Real.log (n : ℝ)) ≤ (M : ℝ) := by
    have hM_ge : A_M * (r : ℝ) / Real.log (n : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rwa [hAM, div_mul_eq_mul_div, div_div] at hM_ge
  obtain ⟨hLT1, hLT_ge, hcount⟩ :=
    asymp_verify_LT_bounds hη0 hClog hx16 hr10 hr_le hxβ_le_2β h66 hT5 hT6
  obtain ⟨hK2, hp_inv_ge_full, hp_inv_ge_pow⟩ :=
    asymp_verify_p_inv_bounds hβ0 hθ hx16 hCK1 hT3 hCK_r2_le hNy_ge hr_le
  obtain ⟨hL₀_le, hL₀_x4⟩ :=
    asymp_verify_L0_bounds hβ0 hδ' hδ'_le_δ hδ'_le hx16 (Nat.mul_div_le n k) hF_lt
  exact card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage (by omega) (le_max_left _ _) hK2 hε₀0 hε₀1
    (asymp_verify_heavy_cond hε₀0 hAM_pos hCK_ge hr10 hlogx_gt1 hM_le) hLT1 r_rows hrows F
    (asymp_shrink_bound hβ0 hβhalf hδ' hδ'_le hε₀ hη hθ hClog hCsh hx16 hr10 (le_max_left _ _)
      hLT1 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (Nat.mul_pos (by omega) hℓ1) hL₀_le hLT_ge hp_inv_ge_pow hp_inv_ge_full hM_ge' hT7 hCK1)
    (asymp_block_bound hr10 (le_max_right _ _) hx16 hCK_ge hL₀_x4 hM_le h8log hlogk_le) hcount

/-- **Komargodski–Raz exponentially small correlation lower bound for canonical De Morgan
`Formula signature`** ([KomargodskiRaz2013]): for every
`0 < β < 1 / 2` and `0 < δ`, for all sufficiently large `n` (writing `r = ⌊n ^ β⌋₊`,
`k = 16 * r`, `ℓ = n / k`, `N = n + k * ℓ`), every `2 ^ (-7 * r)`-biased row map
`r_rows : BitString k → BitString n` and every De Morgan formula
`F : Cslib.Circuits.Formula signature N` of leaf size `< (N : ℝ) ^ (5 / 2 - 3 * β - δ)` agrees with
`kaneWilliamsB r_rows ℓ` on strictly fewer than a `1 / 2 + 2 ^ (-3 * r)` fraction of all uniform
inputs. -/
theorem card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr
    {β δ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hδ0 : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      let r := ⌊(n : ℝ) ^ β⌋₊
      let k := 16 * r
      let ℓ := n / k
      ∀ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) →
      ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
        (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (5 / 2 - 3 * β - δ) →
        (#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) <
          (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) := by
  let δ' : ℝ := min δ ((1 - 2 * β) / 4)
  have hδ' : 0 < δ' := lt_min hδ0 (by linarith)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le : δ' ≤ (1 - 2 * β) / 4 := min_le_right _ _
  let ε₀ : ℝ := δ' / 6
  let η : ℝ := δ' / 8
  let θ : ℝ := (1 - 2 * β) / 2
  have hη0 : 0 < η := by positivity
  have hη1 : 0 < 1 - η := by simp only [η]; linarith
  have hθ0 : 0 < θ := by simp only [θ]; linarith
  let A_M : ℝ := 8 / (ε₀ ^ 2 * (1 - 2 * β))
  have hAM_pos : 0 < A_M := by
    have : 0 < 1 - 2 * β := by linarith
    positivity
  let C_K : ℕ := ⌈4 * A_M + 10⌉₊
  have hCK_ge : 4 * A_M + 10 ≤ (C_K : ℝ) := Nat.le_ceil _
  have hCK10 : 10 ≤ C_K := by
    have : (10 : ℝ) ≤ (C_K : ℝ) := by linarith
    exact_mod_cast this
  let C_log : ℝ := 1 + 2 / η
  have hClog_pos : 0 < C_log := by positivity
  let C_sh : ℝ := 8 * (8 * C_log) * (66 * (C_K : ℝ)) ^ ((3 / 2 : ℝ) * (1 - 2 * ε₀))
  have hCsh_pos : 0 < C_sh := by
    have : (0 : ℝ) < C_K := Nat.cast_pos.mpr (by omega)
    positivity
  let B1 : ℝ := max 16 ((10 : ℝ) ^ β⁻¹)
  let B2 : ℝ := max ((66 * (C_K : ℝ)) ^ θ⁻¹) ((32 / β) ^ (β / 2)⁻¹)
  let B3 : ℝ := max ((13 : ℝ) ^ η⁻¹) ((8 * C_log) ^ (1 - η)⁻¹)
  let B4 : ℝ := C_sh ^ (3 / 8 * δ')⁻¹
  refine ⟨⌈max (max B1 B2) (max B3 B4)⌉₊, fun {n} hn₀ r_rows hrows F hF_lt => ?_⟩
  have hn₀R : max (max B1 B2) (max B3 B4) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr hn₀)
  have hB1 : B1 ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hn₀R)
  have hB2 : B2 ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hn₀R)
  have hB3 : B3 ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hn₀R)
  have hB4 : B4 ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hn₀R)
  have hN := asymp_verify_params hβ0 hβhalf hδ' hδ'_le_δ hδ'_le rfl rfl rfl rfl hCK_ge hCK10 rfl rfl
    ((le_max_left _ _).trans hB1)
    (le_rpow_of_rpow_inv_le hβ0 (by norm_num) ((le_max_right _ _).trans hB1))
    (le_rpow_of_rpow_inv_le hθ0 (by positivity) ((le_max_left _ _).trans hB2))
    (le_rpow_of_rpow_inv_le (by positivity) (by positivity) ((le_max_right _ _).trans hB2))
    (le_rpow_of_rpow_inv_le hη0 (by norm_num) ((le_max_left _ _).trans hB3))
    (le_rpow_of_rpow_inv_le hη1 (by positivity) ((le_max_right _ _).trans hB3))
    (le_rpow_of_rpow_inv_le (by positivity) hCsh_pos.le hB4)
    r_rows hrows (DMFormula.ofFormula F)
    (lt_of_le_of_lt (Nat.cast_le.mpr (DMFormula.leafSize_ofFormula_le F)) hF_lt)
  have heq :
      Finset.univ.filter (fun w =>
        F.eval interpretation w = kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ β⌋₊)) w) =
      Finset.univ.filter (fun w =>
        (DMFormula.ofFormula F).eval w = kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ β⌋₊)) w) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, DMFormula.eval_ofFormula]
  rw [heq]
  exact hN

/-- **Instantiated Komargodski–Raz exponentially small correlation for canonical De Morgan
`Formula signature`**: combines `card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr` and
`exists_isSmallBias_kaneWilliamsRows` ([AlonGoldreichHastadPeralta1992]) to witness the small-bias
row map (retaining `IsSmallBias`) unconditionally for all sufficiently large `n`
([KomargodskiRaz2013]). -/
theorem exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr
    {β δ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (hδ0 : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      let r := ⌊(n : ℝ) ^ β⌋₊
      let k := 16 * r
      let ℓ := n / k
      ∃ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) ∧
        ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
          (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (5 / 2 - 3 * β - δ) →
          (#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) <
            (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) := by
  obtain ⟨n₁, hn₁⟩ := card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr hβ0 hβhalf hδ0
  let B : ℝ := max (max 2 ((2 : ℝ) ^ β⁻¹)) ((8 / β) ^ (β / 2)⁻¹)
  refine ⟨max n₁ ⌈B⌉₊, fun {n} hn => ?_⟩
  have hn_n1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn_B : B ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hx2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hn_B)
  have hxpos : (0 : ℝ) < n := by linarith
  have h2β : (2 : ℝ) ≤ (n : ℝ) ^ β :=
    le_rpow_of_rpow_inv_le hβ0 (by norm_num)
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn_B))
  have h8β : 8 / β ≤ (n : ℝ) ^ (β / 2) :=
    le_rpow_of_rpow_inv_le (by positivity) (by positivity) ((le_max_right _ _).trans hn_B)
  let r := ⌊(n : ℝ) ^ β⌋₊
  have hr1 : 1 ≤ r := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) ^ β by linarith))
  have hn_2r : n ≤ 2 ^ r := by
    have h4log : 4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ β :=
      mul_log_le_rpow_of_le_half_rpow (by norm_num) hβ0 hxpos
        (by simpa [show (2 : ℝ) * 4 = 8 by norm_num] using h8β)
    have hr_ge : (n : ℝ) ^ β / 2 ≤ (r : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ β)]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : Real.log (n : ℝ) ≤ (r : ℝ) * Real.log 2 := by nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hxpos, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    exact_mod_cast hexp
  obtain ⟨r_rows, hrows⟩ := exists_isSmallBias_kaneWilliamsRows hr1 hn_2r
  exact ⟨r_rows, hrows, hn₁ hn_n1 r_rows hrows⟩

end Cslib.Circuits.Boolean
