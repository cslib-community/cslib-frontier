/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.WidthBPSharpSAT
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.SumIndicator
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity

/-!
# `k`-pass fixed-order width-`w` branching programs: `#SAT` and `dotProduct` width bounds

This module formalizes `k`-pass ordered `WidthBPInstance`s in the **fixed natural variable order**
`0 ≤ 1 ≤ …` (allowing consecutive repeated queries to the same variable within a pass, rather than
arbitrary variable permutations `π`) and proves three original results:

1. **Optimal greedy pass decomposition** (`splitPasses`, `WidthBPInstance.IsKPassOrdered`,
   `flatten_splitPasses`, `pairwise_of_mem_splitPasses`,
   `WidthBPInstance.isKPassOrdered_iff_exists_partition`): `splitPasses` splits `P.steps` into the
   minimum number of contiguous non-decreasing-variable passes, so `P.IsKPassOrdered k` holds iff
   `P.steps` admits a partition into at most `k` non-decreasing passes.
2. **Native `MultiTapeTM` polynomial-time exact `#SAT`**
   (`exists_kPassOBDD_polyTime_sharpSatCounter`): for every fixed pass count `k` and width bound
   `w`, a single polynomial-time multi-tape Turing machine computes `P.satCount` on every
   `k`-pass fixed-order `WidthBPInstance` with `P.width ≤ w` via a base-`w` pull dynamic program
   over `w ^ (k - 1)` pass-boundary state tuples.
3. **Monochromatic rectangle cover and exponential width lower bound on `BitString.dotProduct`**
   (`WidthBPInstance.exists_monochromatic_rectangle_cover_of_isKPassOrdered`,
   `two_pow_le_width_pow_of_kPassOrdered_dotProduct`): any `k`-pass fixed-order `WidthBPInstance`
   on `m + m` inputs admits a cover of `BitString m × BitString m` by at most
   `2 * (max 1 P.width) ^ (2 * k - 1)` monochromatic rectangles (for `k ≥ 1`; `1` for `k = 0`),
   yielding via Lindsey's lemma (`card_mul_le_two_pow_of_dotProduct_eq`) the unconditional bound
   `2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1)` on `(x, y) ↦ x ⬝ᵥ y`.

## Main definitions

* `Cslib.BranchingPrograms.splitPasses`: greedy partition of `List WidthBPStep` into maximal
  contiguous passes non-decreasing in the fixed natural variable order `0 ≤ 1 ≤ …`.
* `Cslib.BranchingPrograms.WidthBPInstance.IsKPassOrdered`: `k`-pass fixed-order predicate.

## Main results

* `Cslib.BranchingPrograms.flatten_splitPasses`,
  `Cslib.BranchingPrograms.pairwise_of_mem_splitPasses`,
  `Cslib.BranchingPrograms.WidthBPInstance.isKPassOrdered_iff_exists_partition`: exact
  characterization of `splitPasses` and `IsKPassOrdered`.
* `Cslib.BranchingPrograms.exists_kPassOBDD_polyTime_sharpSatCounter`: native `MultiTapeTM`
  polynomial-time exact `#SAT` for fixed-`(k, w)` fixed-order `k`-pass branching programs.
* `Cslib.BranchingPrograms.WidthBPInstance.exists_monochromatic_rectangle_cover_of_isKPassOrdered`:
  monochromatic rectangle cover of size `≤ 2 * (max 1 P.width) ^ (2 * k - 1)` (for `k ≥ 1`).
* `Cslib.BranchingPrograms.two_pow_le_width_pow_of_kPassOrdered_dotProduct`: unconditional
  `2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1)` width lower bound on `BitString.dotProduct`.
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Turing.MultiTapeTM

/-! ### Greedy fixed-order pass decomposition and characterization -/

private def splitPassesStep (acc : List (List WidthBPStep)) (st : WidthBPStep) :
    List (List WidthBPStep) :=
  match acc with
  | (prev :: cur) :: rest =>
    if prev.var ≤ st.var then (st :: prev :: cur) :: rest
    else [st] :: (prev :: cur) :: rest
  | _ => [[st]]

/-- Greedily partition `steps` into maximal contiguous passes whose queried variable indices are
non-decreasing in the **fixed natural order** `0 ≤ 1 ≤ …` (consecutive repeated queries to the same
variable stay in the same pass). -/
def splitPasses (steps : List WidthBPStep) : List (List WidthBPStep) :=
  (steps.foldl splitPassesStep []).reverse.map List.reverse

/-- A `WidthBPInstance` is `k`-pass ordered in the **fixed natural variable order** `0 ≤ 1 ≤ …`
(allowing consecutive repeated queries to the same variable) when `splitPasses P.steps` has at most
`k` passes; equivalently (`WidthBPInstance.isKPassOrdered_iff_exists_partition`), `P.steps` splits
into at most `k` contiguous non-decreasing-variable passes. -/
@[expose] def WidthBPInstance.IsKPassOrdered (P : WidthBPInstance) (k : ℕ) : Prop :=
  (splitPasses P.steps).length ≤ k

/-- Splitting an empty step list produces zero passes. -/
@[simp] theorem splitPasses_nil : splitPasses [] = [] := by
  simp only [splitPasses, List.foldl_nil, List.reverse_nil, List.map_nil]

private theorem foldl_splitPassesStep_invariants (acc : List (List WidthBPStep))
    (l : List WidthBPStep) (hne : ∀ c ∈ acc, c ≠ [])
    (hsort : ∀ c ∈ acc, c.reverse.Pairwise fun a b => a.var ≤ b.var) :
    (∀ c ∈ l.foldl splitPassesStep acc, c ≠ []) ∧
    ((l.foldl splitPassesStep acc).reverse.map List.reverse).flatten =
      (acc.reverse.map List.reverse).flatten ++ l ∧
    (∀ c ∈ l.foldl splitPassesStep acc, c.reverse.Pairwise fun a b => a.var ≤ b.var) := by
  induction l generalizing acc with
  | nil => exact ⟨hne, by simp only [List.foldl_nil, List.append_nil], hsort⟩
  | cons st l ih =>
    rw [List.foldl_cons]
    have hstep :
        (∀ c ∈ splitPassesStep acc st, c ≠ []) ∧
        ((splitPassesStep acc st).reverse.map List.reverse).flatten =
          (acc.reverse.map List.reverse).flatten ++ [st] ∧
        (∀ c ∈ splitPassesStep acc st, c.reverse.Pairwise fun a b => a.var ≤ b.var) := by
      cases acc with
      | nil =>
        refine ⟨by simp [splitPassesStep], rfl, ?_⟩
        intro c hc; simp only [splitPassesStep, List.mem_singleton] at hc; subst hc
        simp only [List.reverse_singleton, List.pairwise_singleton]
      | cons cur rest =>
        cases cur with
        | nil => exact absurd rfl (hne [] (List.mem_cons_self ..))
        | cons prev cur' =>
          simp only [splitPassesStep]
          split_ifs with hle
          · refine ⟨fun c hc => by
              rcases List.mem_cons.1 hc with rfl | hrest
              · exact List.cons_ne_nil _ _
              · exact hne c (List.mem_cons_of_mem _ hrest),
              by simp only [List.reverse_cons, List.map_append, List.map_singleton,
                List.flatten_append, List.flatten_singleton, List.append_assoc],
              fun c hc => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hrest
            · have hprev := hsort (prev :: cur') (List.mem_cons_self ..)
              rw [List.reverse_cons, List.pairwise_append]
              refine ⟨hprev, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
              rw [List.mem_singleton] at hb; subst hb
              rw [List.reverse_cons] at hprev ha
              rcases List.mem_append.1 ha with hac | hap
              · exact ((List.pairwise_append.1 hprev).2.2 a hac prev
                  (List.mem_singleton_self _)).trans hle
              · rw [List.mem_singleton] at hap; subst hap; exact hle
            · exact hsort c (List.mem_cons_of_mem _ hrest)
          · refine ⟨fun c hc => by
              simp only [List.mem_cons] at hc
              rcases hc with rfl | rfl | hrest
              · exact List.cons_ne_nil _ _
              · exact List.cons_ne_nil _ _
              · exact hne c (List.mem_cons_of_mem _ hrest),
              by simp only [List.reverse_cons, List.map_append, List.map_singleton,
                List.flatten_append, List.flatten_singleton, List.append_assoc]; rfl,
              fun c hc => ?_⟩
            simp only [List.mem_cons] at hc
            rcases hc with rfl | rfl | hrest
            · simp only [List.reverse_singleton, List.pairwise_singleton]
            · exact hsort (prev :: cur') (List.mem_cons_self ..)
            · exact hsort c (List.mem_cons_of_mem _ hrest)
    obtain ⟨h1, h2, h3⟩ := ih (splitPassesStep acc st) hstep.1 hstep.2.2
    exact ⟨h1, by rw [h2, hstep.2.1, List.append_assoc, List.singleton_append], h3⟩

/-- Flattening `splitPasses steps` recovers `steps` verbatim. -/
theorem flatten_splitPasses (steps : List WidthBPStep) :
    (splitPasses steps).flatten = steps := by
  have h := (foldl_splitPassesStep_invariants [] steps (fun _ h => nomatch h)
    (fun _ h => nomatch h)).2.1
  simpa only [splitPasses, List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append]
    using h

/-- Every pass produced by `splitPasses` is non-decreasing in the fixed natural variable order. -/
theorem pairwise_of_mem_splitPasses (steps : List WidthBPStep) :
    ∀ pass ∈ splitPasses steps, pass.Pairwise fun a b => a.var ≤ b.var := by
  intro pass hpass
  simp only [splitPasses, List.mem_map, List.mem_reverse] at hpass
  obtain ⟨cur, hcur, rfl⟩ := hpass
  exact (foldl_splitPassesStep_invariants [] steps (fun _ h => nomatch h)
    (fun _ h => nomatch h)).2.2 cur hcur

private def countDescents : List WidthBPStep → ℕ
  | [] | [_] => 0
  | a :: b :: rest => (if a.var ≤ b.var then 0 else 1) + countDescents (b :: rest)

private theorem countDescents_eq_zero_of_pairwise {l : List WidthBPStep}
    (hl : l.Pairwise fun a b => a.var ≤ b.var) : countDescents l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hrest⟩ := List.pairwise_cons.1 hl
      simp only [countDescents, hab b (List.mem_cons_self ..), ↓reduceIte, Nat.zero_add]
      exact ih hrest

private theorem countDescents_append_le (a b : List WidthBPStep) :
    countDescents (a ++ b) ≤ countDescents a + 1 + countDescents b := by
  induction a with
  | nil => simp only [List.nil_append, countDescents]; omega
  | cons x a ih =>
    cases a with
    | nil =>
      cases b with
      | nil => simp only [List.append_nil, countDescents]; omega
      | cons y b' => simp only [List.singleton_append, countDescents]; split_ifs <;> omega
    | cons y a' =>
      simp only [List.cons_append, countDescents] at ih ⊢; omega

private theorem countDescents_append_singleton (l : List WidthBPStep) (a st : WidthBPStep) :
    countDescents (l ++ [a, st]) =
      countDescents (l ++ [a]) + if a.var ≤ st.var then 0 else 1 := by
  induction l with
  | nil => simp only [List.nil_append, countDescents, Nat.add_zero, Nat.zero_add]
  | cons x l ih =>
    cases l with
    | nil => simp only [List.singleton_append, countDescents, Nat.add_zero]
    | cons y l' => simp only [List.cons_append, countDescents] at ih ⊢; rw [ih, Nat.add_assoc]

private theorem length_splitPasses_eq {steps : List WidthBPStep} (hne : steps ≠ []) :
    (splitPasses steps).length = countDescents steps + 1 := by
  have hgen : ∀ (l : List WidthBPStep) (last : WidthBPStep),
      ∃ cur rest, (l ++ [last]).foldl splitPassesStep [] = (last :: cur) :: rest ∧
        ((l ++ [last]).foldl splitPassesStep []).length = countDescents (l ++ [last]) + 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro last; exact ⟨[], [], rfl, rfl⟩
    | append_singleton pref a ih =>
      intro last
      obtain ⟨cur, rest, hfold, hlen⟩ := ih a
      rw [hfold] at hlen
      have hcat : pref ++ [a] ++ [last] = pref ++ [a, last] := by
        simp only [List.append_assoc, List.singleton_append]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hfold, splitPassesStep,
        hcat, countDescents_append_singleton]
      split_ifs with hle
      · exact ⟨a :: cur, rest, rfl, by simp only [List.length_cons] at hlen ⊢; omega⟩
      · exact ⟨[], (a :: cur) :: rest, rfl, by simp only [List.length_cons] at hlen ⊢; omega⟩
  rw [← List.dropLast_append_getLast hne]
  obtain ⟨_, _, _, hlen⟩ := hgen steps.dropLast (steps.getLast hne)
  simpa only [splitPasses, List.length_map, List.length_reverse] using hlen

/-- Exact characterization of `WidthBPInstance.IsKPassOrdered`: `P` is `k`-pass ordered in the
fixed natural variable order iff `P.steps` partitions into at most `k` contiguous
non-decreasing-variable passes. -/
theorem WidthBPInstance.isKPassOrdered_iff_exists_partition (P : WidthBPInstance) (k : ℕ) :
    P.IsKPassOrdered k ↔
      ∃ passes : List (List WidthBPStep),
        passes.length ≤ k ∧ passes.flatten = P.steps ∧
        ∀ pass ∈ passes, pass.Pairwise fun a b => a.var ≤ b.var := by
  constructor
  · intro hk
    exact ⟨splitPasses P.steps, hk, flatten_splitPasses P.steps,
      pairwise_of_mem_splitPasses P.steps⟩
  · rintro ⟨passes, hlen, hflat, hsort⟩
    by_cases hemp : P.steps = []
    · simp only [WidthBPInstance.IsKPassOrdered, hemp, splitPasses_nil, List.length_nil,
        Nat.zero_le]
    · rw [WidthBPInstance.IsKPassOrdered, length_splitPasses_eq hemp]
      have hdesc : ∀ ps : List (List WidthBPStep), ps.flatten ≠ [] →
          (∀ p ∈ ps, p.Pairwise fun a b => a.var ≤ b.var) →
          countDescents ps.flatten + 1 ≤ ps.length := fun ps => by
        induction ps with
        | nil => intro h; exact absurd rfl h
        | cons p rest ih =>
          intro hne hps
          have hp0 : countDescents p = 0 :=
            countDescents_eq_zero_of_pairwise (hps p (List.mem_cons_self ..))
          by_cases hrf : rest.flatten = []
          · simp only [List.flatten_cons, hrf, List.append_nil, hp0, List.length_cons]; omega
          · have hih := ih hrf fun q hq => hps q (List.mem_cons_of_mem _ hq)
            by_cases hp : p = []
            · simp only [hp, List.flatten_cons, List.nil_append, List.length_cons]; omega
            · have hle := countDescents_append_le p rest.flatten
              simp only [List.flatten_cons, List.length_cons]; omega
      rw [← hflat]
      exact (hdesc passes (hflat ▸ hemp) hsort).trans hlen

/-! #### Boundary witnesses for `splitPasses` and `IsKPassOrdered` -/

-- Empty step list is 0-pass ordered.
private example :
    ({ numInputs := 2, width := 2, startState := 0, acceptStates := [0],
       steps := [] } : WidthBPInstance).IsKPassOrdered 0 := by
  simp [WidthBPInstance.IsKPassOrdered]

-- Consecutive repeated queries to the same variable stay within a single pass.
private example :
    ({ numInputs := 2, width := 2, startState := 0, acceptStates := [1],
       steps := [⟨0, [0, 1], [1, 0]⟩, ⟨0, [1, 0], [0, 1]⟩, ⟨1, [0, 1], [1, 0]⟩] } :
      WidthBPInstance).IsKPassOrdered 1 := by
  dsimp only [WidthBPInstance.IsKPassOrdered]; decide

-- A strict descent `var = 1` followed by `var = 0` requires 2 passes and fails 1-pass order.
private example :
    let P : WidthBPInstance :=
      { numInputs := 2, width := 2, startState := 0, acceptStates := [1],
        steps := [⟨1, [0, 1], [1, 0]⟩, ⟨0, [1, 0], [0, 1]⟩] }
    P.IsKPassOrdered 2 ∧ ¬ P.IsKPassOrdered 1 := by
  dsimp only [WidthBPInstance.IsKPassOrdered]; decide

/-! ### Pass splitting helpers -/

private theorem pairwise_getD_splitPasses (steps : List WidthBPStep) (p : ℕ) :
    ((splitPasses steps).getD p []).Pairwise fun a b => a.var ≤ b.var := by
  by_cases hp : p < (splitPasses steps).length
  · rw [List.getD_eq_getElem _ _ hp]
    exact pairwise_of_mem_splitPasses steps _ (List.getElem_mem hp)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact List.Pairwise.nil

private theorem flatten_range_splitPasses {steps : List WidthBPStep} {k : ℕ}
    (hk : (splitPasses steps).length ≤ k) :
    ((List.range k).map fun p => (splitPasses steps).getD p []).flatten = steps := by
  set passes := splitPasses steps
  rw [show List.range k = List.range passes.length ++ (List.range (k - passes.length)).map
      (passes.length + ·) by rw [← List.range_add, Nat.add_sub_cancel' hk],
    List.map_append, List.flatten_append, List.map_getD_range]
  have h2 : (((List.range (k - passes.length)).map (passes.length + ·)).map
      fun p => passes.getD p []).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    rintro l hl
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 h1
    exact List.getD_eq_default _ _ (by omega)
  rw [h2, List.append_nil]
  exact flatten_splitPasses steps

private theorem pairwise_split_lt_ge (m : ℕ) {l : List WidthBPStep}
    (hl : l.Pairwise fun a b => a.var ≤ b.var) :
    l = l.filter (fun st => decide (st.var < m)) ++ l.filter (fun st => decide (m ≤ st.var)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha_le, hl'⟩ := List.pairwise_cons.1 hl
    simp only [List.filter_cons]
    by_cases hlt : a.var < m
    · have hge : ¬ m ≤ a.var := by omega
      simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact congrArg (a :: ·) (ih hl')
    · have hge : m ≤ a.var := by omega
      have hnone : l.filter (fun st => decide (st.var < m)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by
          have := ha_le b hb; simp only [decide_eq_true_eq]; omega
      have hall : l.filter (fun st => decide (m ≤ st.var)) = l :=
        List.filter_eq_self.2 fun b hb => by
          have := ha_le b hb; simp only [decide_eq_true_eq]; omega
      simp only [hlt, hge, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        hnone, hall, List.nil_append]

private theorem sorted_pass_split (n : ℕ) {pass : List WidthBPStep}
    (hsort : pass.Pairwise fun a b => a.var ≤ b.var) :
    pass = (List.range n).flatMap (fun i => pass.filter fun st => st.var == i) ++
      pass.filter fun st => decide (n ≤ st.var) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.nil_append, Nat.zero_le, decide_true,
      List.filter_true]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    conv_lhs => rw [ih]
    congr 1
    have h1 := pairwise_split_lt_ge (n + 1) (l := pass.filter fun st => decide (n ≤ st.var))
      (hsort.sublist List.filter_sublist)
    simp only [List.filter_filter] at h1
    have hL : pass.filter (fun st => decide (st.var < n + 1) && decide (n ≤ st.var)) =
        pass.filter fun st => st.var == n :=
      List.filter_congr fun st _ => by
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]
        omega
    have hR : pass.filter (fun st => decide (n + 1 ≤ st.var) && decide (n ≤ st.var)) =
        pass.filter fun st => decide (n + 1 ≤ st.var) :=
      List.filter_congr fun st _ => by
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
    rw [hL, hR] at h1
    exact h1

/-! ### Base-`w` tuple encoding and `k`-pass pull-DP exact `#SAT` -/

private def decodeDigit (w code p : ℕ) : ℕ :=
  (code / w ^ p) % w

private def encodeDigits (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + w * encodeDigits w k fun i => f (i + 1)

private theorem encodeDigits_congr {w : ℕ} :
    ∀ (m : ℕ) {f₁ f₂ : ℕ → ℕ}, (∀ p < m, f₁ p = f₂ p) →
      encodeDigits w m f₁ = encodeDigits w m f₂
  | 0, _, _, _ => rfl
  | m + 1, f₁, f₂, hf => by
    simp only [encodeDigits, hf 0 (Nat.zero_lt_succ m)]
    congr 2; exact encodeDigits_congr m fun p hp => hf (p + 1) (Nat.succ_lt_succ hp)

private theorem encodeDigits_lt {w : ℕ} (k : ℕ) {f : ℕ → ℕ} (hf : ∀ p < k, f p < w) :
    encodeDigits w k f < w ^ k := by
  induction k generalizing f with
  | zero => simp only [encodeDigits, pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    simp only [encodeDigits, pow_succ']
    have h0 : f 0 < w := hf 0 (Nat.zero_lt_succ k)
    have hrest : encodeDigits w k (fun i => f (i + 1)) + 1 ≤ w ^ k :=
      ih fun p hp => hf (p + 1) (Nat.succ_lt_succ hp)
    have hmul := Nat.mul_le_mul_left w hrest
    nlinarith

private theorem decodeDigit_encodeDigits {w : ℕ} (k : ℕ) {f : ℕ → ℕ}
    (hf : ∀ p < k, f p < w) {p : ℕ} (hp : p < k) :
    decodeDigit w (encodeDigits w k f) p = f p := by
  induction k generalizing f p with
  | zero => omega
  | succ k ih =>
    have h0 : f 0 < w := hf 0 (Nat.zero_lt_succ k)
    cases p with
    | zero =>
      simp only [decodeDigit, encodeDigits, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0]
    | succ p =>
      simp only [decodeDigit, encodeDigits, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h0),
        Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)) (Nat.lt_of_succ_lt_succ hp)

private theorem encodeDigits_decodeDigit {w : ℕ} (k : ℕ) {code : ℕ} (hc : code < w ^ k) :
    encodeDigits w k (decodeDigit w code) = code := by
  induction k generalizing code with
  | zero => simp only [pow_zero] at hc; simp only [encodeDigits]; omega
  | succ k ih =>
    simp only [encodeDigits, decodeDigit, pow_zero, Nat.div_one]
    have hshift : (fun i => (code / w ^ (i + 1)) % w) = decodeDigit w (code / w) :=
      funext fun i => by simp only [decodeDigit, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hshift, ih (Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using hc)), Nat.mod_add_div]

private theorem foldl_congr_mem {α β : Type*} {f g : β → α → β} {l : List α} {init : β}
    (h : ∀ b, ∀ a ∈ l, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h init a (List.mem_cons_self ..)]
    exact ih fun b x hx => h b x (List.mem_cons_of_mem _ hx)

private theorem sum_range_ite_card_fiber {α : Type*} [Fintype α] {N : ℕ} {code : α → ℕ}
    (hcode : ∀ x, code x < N) (pred : ℕ → Prop) [DecidablePred pred] :
    ∑ u ∈ Finset.range N, (if pred u then #{x : α | code x = u} else 0) =
      #{x : α | pred (code x)} := by
  rw [← Finset.sum_filter, Finset.sum_card_fiberwise_eq_card_filter]
  congr 1; ext x
  simp only [mem_filter, mem_univ, mem_range, true_and, hcode x]

private def passPrefix (passes : List (List WidthBPStep)) (i p : ℕ) : List WidthBPStep :=
  (List.range i).flatMap fun j => (passes.getD p []).filter fun st => st.var == j

private def passBucketStep (w₀ : ℕ) (pass : List WidthBPStep) (i : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  (pass.filter fun st => st.var == i).foldl (fun s st => st.nextState w₀ bit s) u

private def passTailStep (w₀ n : ℕ) (pass : List WidthBPStep) (u : ℕ) : ℕ :=
  (pass.filter fun st => decide (n ≤ st.var)).foldl (fun s st => st.nextState w₀ false s) u

private def advanceCode (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (i : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  encodeDigits w k fun p => passBucketStep P.width (passes.getD p []) i bit (decodeDigit w u p)

private def tailCode (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (u : ℕ) : ℕ :=
  encodeDigits w k fun p => passTailStep P.width P.numInputs (passes.getD p []) (decodeDigit w u p)

private def kPassStartF (w : ℕ) (P : WidthBPInstance) (bnd : ℕ) : ℕ → ℕ
  | 0 => P.startState % P.width
  | p + 1 => decodeDigit w bnd p

private def kPassInitCode (k w : ℕ) (P : WidthBPInstance) (bnd : ℕ) : ℕ :=
  encodeDigits w k (kPassStartF w P bnd)

private def kPassInitDP (k w : ℕ) (P : WidthBPInstance) (bnd : ℕ) : List ℕ :=
  (List.range (w ^ k)).map fun v => if v == kPassInitCode k w P bnd then 1 else 0

private def kPassDPStep (k w : ℕ) (par : WidthBPInstance × List (List WidthBPStep))
    (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 + 1, (List.range (w ^ k)).map fun v =>
    ((List.range (w ^ k)).map fun u =>
      (if advanceCode k w par.1 par.2 st.1 false u == v then st.2.getD u 0 else 0) +
      (if advanceCode k w par.1 par.2 st.1 true u == v then st.2.getD u 0 else 0)).sum)

private def kPassFinalize (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (bnd : ℕ) (dp : List ℕ) : ℕ :=
  ((List.range (w ^ k)).map fun u =>
    let u' := tailCode k w P passes u
    let okBnd := (List.range (k - 1)).all fun p => decodeDigit w u' p == decodeDigit w bnd p
    let okAcc := P.acceptStates.any (· == decodeDigit w u' (k - 1))
    if okBnd && okAcc then dp.getD u 0 else 0).sum

private def kPassCountForBnd (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (bnd : ℕ) : ℕ :=
  if (List.range (k - 1)).all (fun p => decide (decodeDigit w bnd p < P.width)) then
    kPassFinalize k w P passes bnd
      (((kPassDPStep k w (P, passes))^[P.numInputs] (0, kPassInitDP k w P bnd)).2)
  else 0

private def kPassSatCount (k w : ℕ) (P : WidthBPInstance) : ℕ :=
  if P.width == 0 then 0
  else if k == 0 then
    if P.acceptStates.any (· == P.startState % P.width) then 2 ^ P.numInputs else 0
  else
    let passes := splitPasses P.steps
    ((List.range (w ^ (k - 1))).map fun bnd => kPassCountForBnd k w P passes bnd).sum

private theorem evalSteps_passPrefix_snoc {w₀ i : ℕ} (passes : List (List WidthBPStep))
    (x : BitString i) (bit : Bool) (p s₀ : ℕ) :
    WidthBPInstance.evalSteps w₀ (passPrefix passes (i + 1) p) (Fin.snoc x bit) s₀ =
      passBucketStep w₀ (passes.getD p []) i bit
        (WidthBPInstance.evalSteps w₀ (passPrefix passes i p) x s₀) := by
  rw [passPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    WidthBPInstance.evalSteps, List.foldl_append]
  have hpref :
      (passPrefix passes i p).foldl
        (fun s st => st.nextState w₀ (WidthBPInstance.evalVar (Fin.snoc x bit) st.var) s) s₀ =
      WidthBPInstance.evalSteps w₀ (passPrefix passes i p) x s₀ :=
    foldl_congr_mem fun s st hmem => by
      obtain ⟨j, hj, hst⟩ := List.mem_flatMap.1 hmem
      have hlt1 : st.var < i := (beq_iff_eq.1 (List.mem_filter.1 hst).2) ▸ List.mem_range.1 hj
      simp only [WidthBPInstance.evalVar, hlt1, Nat.lt_succ_of_lt hlt1, ↓reduceDIte]
      have hcast : (⟨st.var, Nat.lt_succ_of_lt hlt1⟩ : Fin (i + 1)) =
          (⟨st.var, hlt1⟩ : Fin i).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
  rw [← passPrefix, hpref, passBucketStep]
  exact foldl_congr_mem fun s st hmem => by
    have hvar : st.var = i := beq_iff_eq.1 (List.mem_filter.1 hmem).2
    simp only [WidthBPInstance.evalVar, hvar, Nat.lt_succ_self, ↓reduceDIte]
    have hlast : (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i := rfl
    rw [hlast, Fin.snoc_last]

private theorem kPassDPStep_spec {k w : ℕ} (P : WidthBPInstance)
    (hw₀ : 1 ≤ P.width) (hwle : P.width ≤ w) (passes : List (List WidthBPStep))
    (startF : ℕ → ℕ) (hstart : ∀ p < k, startF p < P.width) (i : ℕ) :
    let initCode := encodeDigits w k startF
    let dp0 := (List.range (w ^ k)).map fun v => if v == initCode then 1 else 0
    ((kPassDPStep k w (P, passes))^[i] (0, dp0)).1 = i ∧
    ((kPassDPStep k w (P, passes))^[i] (0, dp0)).2.length = w ^ k ∧
    ∀ v < w ^ k,
      ((kPassDPStep k w (P, passes))^[i] (0, dp0)).2.getD v 0 =
        #{x : BitString i |
          encodeDigits w k (fun p =>
            WidthBPInstance.evalSteps P.width (passPrefix passes i p) x (startF p)) = v} := by
  intro initCode dp0
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, dp0, List.length_map, List.length_range, true_and]
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hv),
      List.getElem_map, List.getElem_range]
    simp only [passPrefix, List.range_zero, List.flatMap_nil, WidthBPInstance.evalSteps,
      List.foldl_nil, show encodeDigits w k startF = initCode from rfl]
    by_cases hv0 : v = initCode
    · subst hv0
      simp only [beq_self_eq_true, ↓reduceIte, filter_true, card_univ, Fintype.card_unique]
    · simp only [beq_eq_false_iff_ne.2 hv0, Bool.false_eq_true, ↓reduceIte, Ne.symm hv0,
        filter_false, card_empty]
  | succ i ih =>
    obtain ⟨hidx, hlen, hdp⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := (kPassDPStep k w (P, passes))^[i] (0, dp0)
    simp only [kPassDPStep, hidx, List.length_map, List.length_range, true_and]
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hv),
      List.getElem_map, List.getElem_range]
    let codeI (x : BitString i) : ℕ :=
      encodeDigits w k fun p =>
        WidthBPInstance.evalSteps P.width (passPrefix passes i p) x (startF p)
    have hdig_lt (x : BitString i) (p : ℕ) (hp : p < k) :
        WidthBPInstance.evalSteps P.width (passPrefix passes i p) x (startF p) < w :=
      (WidthBPStep.foldl_nextState_lt hw₀ _ _ (hstart p hp)).trans_le hwle
    have hsnoc (x : BitString i) (bit : Bool) :
        encodeDigits w k (fun p =>
          WidthBPInstance.evalSteps P.width (passPrefix passes (i + 1) p)
            (Fin.snoc x bit) (startF p)) =
          advanceCode k w P passes i bit (codeI x) :=
      encodeDigits_congr k fun p hp => by
        rw [evalSteps_passPrefix_snoc, decodeDigit_encodeDigits k (hdig_lt x) hp]
    have hbit (bit : Bool) :
        ∑ u ∈ Finset.range (w ^ k),
          (if (advanceCode k w P passes i bit u == v) = true then st.2.getD u 0 else 0) =
        ∑ x : BitString i, if advanceCode k w P passes i bit (codeI x) = v then 1 else 0 := by
      have heq : ∑ u ∈ Finset.range (w ^ k),
          (if (advanceCode k w P passes i bit u == v) = true then st.2.getD u 0 else 0) =
          ∑ u ∈ Finset.range (w ^ k),
            if advanceCode k w P passes i bit u = v then #{x : BitString i | codeI x = u} else 0 :=
        sum_congr rfl fun u hu => by simp only [hdp u (mem_range.1 hu), beq_iff_eq]; rfl
      rw [heq, sum_range_ite_card_fiber (fun x => encodeDigits_lt k (hdig_lt x)),
        Finset.card_filter]
    rw [List.sum_map_range_eq_sum_range, sum_add_distrib, hbit false, hbit true, add_comm,
      ← Fintype.sum_bool (f := fun b =>
        ∑ x : BitString i, if advanceCode k w P passes i b (codeI x) = v then 1 else 0),
      Finset.card_filter, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun p : Bool × BitString i => Fin.snoc p.2 p.1
        invFun := fun x' : BitString (i + 1) => (x' (Fin.last i), Fin.init x')
        left_inv := fun ⟨b, x⟩ => by simp only [Fin.snoc_last, Fin.init_snoc]
        right_inv := fun x' => Fin.snoc_init_self x' } _ _ fun ⟨b, x⟩ => by
      simp only [Equiv.coe_fn_mk, hsnoc]

private theorem evalSteps_pass_eq_tail {P : WidthBPInstance} (p : ℕ) (x : BitString P.numInputs)
    (s : ℕ) :
    WidthBPInstance.evalSteps P.width ((splitPasses P.steps).getD p []) x s =
      passTailStep P.width P.numInputs ((splitPasses P.steps).getD p [])
        (WidthBPInstance.evalSteps P.width
          (passPrefix (splitPasses P.steps) P.numInputs p) x s) := by
  conv_lhs => rw [sorted_pass_split P.numInputs (pairwise_getD_splitPasses P.steps p)]
  rw [WidthBPInstance.evalSteps, List.foldl_append]
  refine foldl_congr_mem fun u st hmem => ?_
  have hge : P.numInputs ≤ st.var := of_decide_eq_true (List.mem_filter.1 hmem).2
  simp only [WidthBPInstance.evalVar, show ¬ st.var < P.numInputs by omega, ↓reduceDIte]

private theorem steps_eq_nil_of_isKPassOrdered_zero {P : WidthBPInstance}
    (hk : P.IsKPassOrdered 0) : P.steps = [] := by
  rw [← flatten_splitPasses P.steps, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk),
    List.flatten_nil]

private theorem evalSteps_passesPrefix_succ {n w : ℕ} (passes : List (List WidthBPStep))
    (x : BitString n) (s₀ r : ℕ) :
    WidthBPInstance.evalSteps w
        (((List.range (r + 1)).map fun p => passes.getD p []).flatten) x s₀ =
      WidthBPInstance.evalSteps w (passes.getD r []) x
        (WidthBPInstance.evalSteps w
          (((List.range r).map fun p => passes.getD p []).flatten) x s₀) := by
  simp only [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
    List.flatten_singleton, WidthBPInstance.evalSteps, List.foldl_append]

private theorem kPassSatCount_eq_satCount {k w : ℕ} {P : WidthBPInstance}
    (hwle : P.width ≤ w) (hk : P.IsKPassOrdered k) :
    kPassSatCount k w P = P.satCount := by
  unfold kPassSatCount
  by_cases hw0 : P.width = 0
  · simp only [hw0, beq_self_eq_true, ↓reduceIte, WidthBPInstance.satCount, WidthBPInstance.eval,
      Bool.false_eq_true, filter_false, card_empty]
  · have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw0
    rw [ite_eq_right (by simpa only [beq_iff_eq] using hw0)]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, WidthBPInstance.satCount, WidthBPInstance.eval,
        hw0, steps_eq_nil_of_isKPassOrdered_zero hk, WidthBPInstance.evalSteps, List.foldl_nil]
      by_cases hacc : P.acceptStates.any (· == P.startState % P.width)
      · simp only [hacc, ↓reduceIte, filter_true, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte, filter_false, card_empty]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [ite_eq_right (by simpa only [beq_iff_eq] using hk0)]
      set passes := splitPasses P.steps
      have hflat_k : ((List.range k).map fun p => passes.getD p []).flatten = P.steps :=
        flatten_range_splitPasses hk
      let bndState (x : BitString P.numInputs) (p : ℕ) : ℕ :=
        WidthBPInstance.evalSteps P.width (((List.range p).map fun q => passes.getD q []).flatten) x
          (P.startState % P.width)
      have hbnd_lt (x : BitString P.numInputs) (p : ℕ) : bndState x p < P.width :=
        WidthBPStep.foldl_nextState_lt hw1 _ _ (Nat.mod_lt _ hw1)
      let bndCodeOf (x : BitString P.numInputs) : ℕ :=
        encodeDigits w (k - 1) fun p => bndState x (p + 1)
      have hforBnd (bnd : ℕ) (hbnd : bnd < w ^ (k - 1)) :
          kPassCountForBnd k w P passes bnd =
            #{x ∈ univ.filter (fun x : BitString P.numInputs => P.eval x = true) |
              bndCodeOf x = bnd} := by
        rw [Finset.filter_filter, kPassCountForBnd]
        by_cases hvalid : (List.range (k - 1)).all fun p => decide (decodeDigit w bnd p < P.width)
        · rw [ite_eq_left hvalid]
          have hstart : ∀ p < k, kPassStartF w P bnd p < P.width := fun p hp => by
            cases p with
            | zero => exact Nat.mod_lt _ hw1
            | succ p => exact of_decide_eq_true (List.all_eq_true.1 hvalid p
                (List.mem_range.2 (by omega)))
          let prefCode (x : BitString P.numInputs) : ℕ := encodeDigits w k fun p =>
            WidthBPInstance.evalSteps P.width (passPrefix passes P.numInputs p) x
              (kPassStartF w P bnd p)
          have hdp : ∀ u < w ^ k,
              ((kPassDPStep k w (P, passes))^[P.numInputs] (0, kPassInitDP k w P bnd)).2.getD u 0 =
                #{x : BitString P.numInputs | prefCode x = u} :=
            (kPassDPStep_spec P hw1 hwle passes (kPassStartF w P bnd) hstart P.numInputs).2.2
          have hlt_all (x : BitString P.numInputs) (q : ℕ) (hq : q < k) :
              WidthBPInstance.evalSteps P.width (passPrefix passes P.numInputs q) x
                (kPassStartF w P bnd q) < P.width :=
            WidthBPStep.foldl_nextState_lt hw1 _ _ (hstart q hq)
          have htail_eq (x : BitString P.numInputs) (p : ℕ) (hp : p < k) :
              decodeDigit w (tailCode k w P passes (prefCode x)) p =
                WidthBPInstance.evalSteps P.width (passes.getD p []) x (kPassStartF w P bnd p) := by
            have hdec (q : ℕ) (hq : q < k) :=
              decodeDigit_encodeDigits k (fun r hr => (hlt_all x r hr).trans_le hwle) hq
            unfold tailCode
            rw [decodeDigit_encodeDigits k (fun q hq => by
                unfold passTailStep
                exact (WidthBPStep.foldl_nextState_lt hw1 _ _
                  (hdec q hq ▸ hlt_all x q hq)).trans_le hwle) hp,
              hdec p hp, ← evalSteps_pass_eq_tail]
          have hmatch (x : BitString P.numInputs) :
              (((List.range (k - 1)).all (fun p =>
                  decodeDigit w (tailCode k w P passes (prefCode x)) p == decodeDigit w bnd p)) &&
                P.acceptStates.any (· ==
                  decodeDigit w (tailCode k w P passes (prefCode x)) (k - 1))) = true ↔
                P.eval x = true ∧ bndCodeOf x = bnd := by
            have hstart_bnd (p : ℕ) (hp : p < k) :
                kPassStartF w P (bndCodeOf x) p = bndState x p := by
              cases p with
              | zero => rfl
              | succ p =>
                exact decodeDigit_encodeDigits (k - 1)
                  (fun q _ => (hbnd_lt x (q + 1)).trans_le hwle) (by omega)
            have hbnd_iff :
                ((List.range (k - 1)).all fun p =>
                  decodeDigit w (tailCode k w P passes (prefCode x)) p == decodeDigit w bnd p) =
                  true ↔ bndCodeOf x = bnd := by
              rw [List.all_eq_true]
              refine ⟨fun hall => ?_, fun h => ?_⟩
              · have heq : ∀ p ≤ k - 1, bndState x p = kPassStartF w P bnd p := fun p hp => by
                  induction p with
                  | zero => rfl
                  | succ p ihp =>
                    dsimp only [bndState]
                    rw [evalSteps_passesPrefix_succ]
                    change WidthBPInstance.evalSteps P.width (passes.getD p []) x (bndState x p) = _
                    rw [ihp (by omega), ← htail_eq x p (by omega)]
                    exact beq_iff_eq.1 (hall p (List.mem_range.2 (by omega)))
                exact (encodeDigits_congr (k - 1) fun p hp => heq (p + 1) (by omega)).trans
                  (encodeDigits_decodeDigit (k - 1) hbnd)
              · subst h
                intro p hp
                rw [List.mem_range] at hp
                rw [beq_iff_eq, htail_eq x p (by omega), hstart_bnd p (by omega),
                  ← evalSteps_passesPrefix_succ]
                exact (decodeDigit_encodeDigits (k - 1)
                  (fun q _ => (hbnd_lt x (q + 1)).trans_le hwle) hp).symm
            rw [Bool.and_eq_true, hbnd_iff, and_comm]
            refine and_congr_left ?_
            rintro rfl
            rw [htail_eq x (k - 1) (by omega), hstart_bnd (k - 1) (by omega)]
            dsimp only [bndState, WidthBPInstance.eval]
            rw [← evalSteps_passesPrefix_succ, Nat.sub_add_cancel hk1, hflat_k, ite_eq_right hw0]
          dsimp only [kPassFinalize]
          rw [List.sum_map_range_eq_sum_range,
            sum_congr rfl fun u hu => by rw [hdp u (mem_range.1 hu)],
            sum_range_ite_card_fiber (code := prefCode)
              (fun x => encodeDigits_lt k fun p hp => (hlt_all x p hp).trans_le hwle)]
          congr 1
          ext x
          simp only [mem_filter, mem_univ, true_and, hmatch]
        · rw [ite_eq_right hvalid]
          refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)).symm
          rintro x _ ⟨_, rfl⟩
          exact hvalid (List.all_eq_true.2 fun p hp => decide_eq_true <| by
            rw [decodeDigit_encodeDigits (k - 1) (fun q _ => (hbnd_lt x (q + 1)).trans_le hwle)
              (List.mem_range.1 hp)]
            exact hbnd_lt x (p + 1))
      rw [List.sum_map_range_eq_sum_range, sum_congr rfl fun bnd hb => hforBnd bnd (mem_range.1 hb),
        ← Finset.card_eq_sum_card_fiberwise (fun x _ =>
          mem_range.2 (encodeDigits_lt (k - 1) fun p _ => (hbnd_lt x (p + 1)).trans_le hwle))]
      rfl

/-! #### Polynomial-time computability of `kPassSatCount` -/

private theorem computableInPolyTime_splitPassesStep :
    ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => splitPassesStep p.1 p.2)
      (encProd (encList (encList encWidthBPStep)) encWidthBPStep)
      (encList (encList encWidthBPStep)) := by
  let encL2 := encList (encList encWidthBPStep)
  have hle : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep =>
        decide (((p.1.headD []).headD default).var ≤ p.2.var))
      (encProd encL2 encWidthBPStep) encBool :=
    ComputableInPolyTime.binary_le' (by polytime) (by polytime)
  have hfn : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep =>
        if p.1.isEmpty then [[p.2]]
        else if (p.1.headD []).isEmpty then [[p.2]]
        else if ((p.1.headD []).headD default).var ≤ p.2.var then
          (p.2 :: p.1.headD []) :: p.1.tail
        else [p.2] :: p.1) (encProd encL2 encWidthBPStep) encL2 := by polytime
  exact hfn.of_enc_eq fun ⟨acc, st⟩ => by
    congr 1
    cases acc with
    | nil => rfl
    | cons cur rest =>
      cases cur with
      | nil => rfl
      | cons prev cur' =>
        simp only [splitPassesStep, List.isEmpty_cons, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hcmp : prev.var ≤ st.var <;> simp only [hcmp, ↓reduceIte]

private theorem computableInPolyTime_splitPasses :
    ComputableInPolyTime splitPasses (encList encWidthBPStep)
      (encList (encList encWidthBPStep)) := by
  have hfold : ComputableInPolyTime
      (fun l : List WidthBPStep => l.foldl splitPassesStep [])
      (encList encWidthBPStep) (encList (encList encWidthBPStep)) := by
    have hrev := computableInPolyTime_splitPassesStep
    refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encWidthBPStep)
      (encL := encList encWidthBPStep) (encB := encList (encList encWidthBPStep)) (encP := encBool)
      (par := fun _ => false) (list := id) (init := fun _ => [])
      (step := fun _ acc st => splitPassesStep acc st)
      (by polytime) (by polytime) (by polytime) (by polytime)
      (growth := fun l => 4 * (encList encWidthBPStep l).length + 8) (by growth_poly) ?_
    intro l acc st hst
    have hst_len : (encWidthBPStep st).length ≤ (encList encWidthBPStep l).length :=
      length_le_encList_of_mem encWidthBPStep hst
    cases acc with
    | nil => enc_len [splitPassesStep]
    | cons cur rest =>
      cases cur with
      | nil => enc_len [splitPassesStep]
      | cons prev cur' => simp only [splitPassesStep]; split_ifs <;> enc_len
  polytime [splitPasses]

private theorem computableInPolyTime_nextState :
    ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep => q.2.nextState q.1.1.1 q.1.1.2 q.1.2)
      (encProd (encProd (encProd encUnary encBool) encNat) encWidthBPStep) encNat := by
  have htbl : ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep => if q.1.1.2 then q.2.mapTrue else q.2.mapFalse)
      (encProd (encProd (encProd encUnary encBool) encNat) encWidthBPStep) (encList encNat) := by
    polytime
  have hget : ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep =>
        (if q.1.1.2 then q.2.mapTrue else q.2.mapFalse).getD q.1.2 0)
      (encProd (encProd (encProd encUnary encBool) encNat) encWidthBPStep) encNat :=
    ComputableInPolyTime.listGetD_binary 0 htbl (by polytime)
  unfold WidthBPStep.nextState; polytime

private theorem length_encNat_foldl_nextState_le {w : ℕ} {bit : Bool} {steps l : List WidthBPStep}
    (hl : ∀ st ∈ l, st ∈ steps) {u₀ : ℕ} {j : ℕ} :
    (encNat ((l.take j).foldl (fun s st => st.nextState w bit s) u₀)).length ≤
      (encList encWidthBPStep steps).length + (encNat u₀).length := by
  by_cases hemp : l.take j = []
  · rw [hemp, List.foldl_nil]; omega
  · set pref := l.take j
    rw [← List.dropLast_append_getLast hemp, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := pref.getLast hemp
    have hmem_len : (encWidthBPStep st).length ≤ (encList encWidthBPStep steps).length :=
      length_le_encList_of_mem encWidthBPStep (hl st (List.mem_of_mem_take (List.getLast_mem hemp)))
    set s := pref.dropLast.foldl (fun u x => x.nextState w bit u) u₀
    set tbl := if bit then st.mapTrue else st.mapFalse
    have htbl_le : (encList encNat tbl).length ≤ (encWidthBPStep st).length := by
      cases bit
      · exact encWidthBPStep_mapFalse_length_le st
      · exact encWidthBPStep_mapTrue_length_le st
    have hget_le : (encNat (tbl.getD s 0)).length ≤ (encWidthBPStep st).length := by
      by_cases hs : s < tbl.length
      · rw [List.getD_eq_getElem _ _ hs]
        exact (length_le_encList_of_mem encNat (List.getElem_mem hs)).trans htbl_le
      · rw [List.getD_eq_default _ _ (by omega), length_encNat_eq_size, Nat.size_zero]
        exact Nat.zero_le _
    have hmod_le : (encNat (st.nextState w bit s)).length ≤ (encNat (tbl.getD s 0)).length := by
      simp only [WidthBPStep.nextState, tbl, length_encNat_eq_size]
      exact Nat.size_le_size (Nat.mod_le _ _)
    omega

private theorem computableInPolyTime_passBucketStep (u_const : ℕ) (bit : Bool) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List WidthBPStep) × ℕ =>
        passBucketStep q.1.1.width q.1.2 q.2 bit u_const)
      (encProd (encProd encWidthBPInstance (encList encWidthBPStep)) encUnary) encNat := by
  let encQ := encProd (encProd encWidthBPInstance (encList encWidthBPStep)) encUnary
  unfold passBucketStep
  refine ComputableInPolyTime.foldlWith (encA := encWidthBPStep) (encB := encNat)
    (encL := encList encWidthBPStep) (encP := encProd encUnary encBool)
    (par := fun q => (q.1.1.width, bit)) (list := fun q => q.1.2.filter fun st => st.var == q.2)
    (init := fun _ => u_const) (step := fun p s st => st.nextState p.1 p.2 s)
    (by polytime) (by polytime) (by polytime) computableInPolyTime_nextState
    (B := fun q => (encQ q).length + (encNat u_const).length) (by growth_poly) fun q j _ => ?_
  have h1 := length_encNat_foldl_nextState_le (w := q.1.1.width) (bit := bit) (steps := q.1.2)
    (l := q.1.2.filter fun st => st.var == q.2) (fun _ h => (List.mem_filter.1 h).1)
    (u₀ := u_const) (j := j)
  enc_len [encQ]

private theorem computableInPolyTime_passTailStep (u_const : ℕ) :
    ComputableInPolyTime
      (fun q : WidthBPInstance × List WidthBPStep =>
        passTailStep q.1.width q.1.numInputs q.2 u_const)
      (encProd encWidthBPInstance (encList encWidthBPStep)) encNat := by
  let encQ := encProd encWidthBPInstance (encList encWidthBPStep)
  have hfilt : ComputableInPolyTime
      (fun q : WidthBPInstance × List WidthBPStep =>
        q.2.filter fun st => decide (q.1.numInputs ≤ st.var)) encQ (encList encWidthBPStep) :=
    ComputableInPolyTime.filterWithInput (by polytime)
      (ComputableInPolyTime.binary_le' (by polytime) (by polytime))
  unfold passTailStep
  refine ComputableInPolyTime.foldlWith (encA := encWidthBPStep) (encB := encNat)
    (encL := encList encWidthBPStep) (encP := encProd encUnary encBool)
    (par := fun q => (q.1.width, false)) (init := fun _ => u_const)
    (step := fun p s st => st.nextState p.1 p.2 s)
    (by polytime) hfilt (by polytime) computableInPolyTime_nextState
    (B := fun q => (encQ q).length + (encNat u_const).length) (by growth_poly) fun q j _ => ?_
  have h1 := length_encNat_foldl_nextState_le (w := q.1.width) (bit := false) (steps := q.2)
    (l := q.2.filter fun st => decide (q.1.numInputs ≤ st.var))
    (fun _ h => (List.mem_filter.1 h).1) (u₀ := u_const) (j := j)
  enc_len [encQ]

private theorem computableInPolyTime_encodeDigits (w : ℕ) {α : Type} {encA : α ↪ List Bool} :
    ∀ (m : ℕ) (f : α → ℕ → ℕ),
      (∀ p < m, ComputableInPolyTime (fun x => f x p) encA encNat) →
      ComputableInPolyTime (fun x => encodeDigits w m (f x)) encA encNat := fun m => by
  induction m with
  | zero => intro _ _; polytime [encodeDigits]
  | succ m ih =>
    intro f hf
    have h0 := hf 0 (Nat.zero_lt_succ m)
    have hrest := ih (fun x i => f x (i + 1)) fun p hp => hf (p + 1) (Nat.succ_lt_succ hp)
    polytime [encodeDigits]

private theorem computableInPolyTime_advanceCode (k w : ℕ) (bit : Bool) (u : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × ℕ =>
        advanceCode k w q.1.1 q.1.2 q.2 bit u)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep))) encUnary)
      encNat := by
  unfold advanceCode
  refine computableInPolyTime_encodeDigits w k _ fun p _ => ?_
  have hstep := computableInPolyTime_passBucketStep (decodeDigit w u p) bit
  polytime

private theorem computableInPolyTime_tailCode (k w u : ℕ) :
    ComputableInPolyTime
      (fun q : WidthBPInstance × List (List WidthBPStep) => tailCode k w q.1 q.2 u)
      (encProd encWidthBPInstance (encList (encList encWidthBPStep))) encNat := by
  unfold tailCode
  refine computableInPolyTime_encodeDigits w k _ fun p _ => ?_
  have hstep := computableInPolyTime_passTailStep (decodeDigit w u p)
  polytime

private theorem computableInPolyTime_kPassDPStep (k w : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
        kPassDPStep k w q.1 q.2)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep)))
        (encProd encUnary (encList encNat)))
      (encProd encUnary (encList encNat)) := by
  unfold kPassDPStep
  have h2 : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
        (List.range (w ^ k)).map fun v =>
          ((List.range (w ^ k)).map fun u =>
            (if advanceCode k w q.1.1 q.1.2 q.2.1 false u == v then q.2.2.getD u 0 else 0) +
            (if advanceCode k w q.1.1 q.1.2 q.2.1 true u == v then q.2.2.getD u 0 else 0)).sum)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep)))
        (encProd encUnary (encList encNat))) (encList encNat) := by
    refine ComputableInPolyTime.mapConst (List.range (w ^ k)) fun v _ =>
      ComputableInPolyTime.binary_sum.comp
        (ComputableInPolyTime.mapConst (List.range (w ^ k)) fun u _ => ?_)
    have hadvF := computableInPolyTime_advanceCode k w false u
    have hadvT := computableInPolyTime_advanceCode k w true u
    polytime
  polytime

private theorem kPassDPStep_sum_le (k w : ℕ) (par : WidthBPInstance × List (List WidthBPStep))
    {st : ℕ × List ℕ} (hlen : st.2.length = w ^ k) :
    (kPassDPStep k w par st).2.length = w ^ k ∧
    (kPassDPStep k w par st).2.sum ≤ 2 * st.2.sum := by
  simp only [kPassDPStep, List.length_map, List.length_range, true_and]
  have hite (a c : ℕ) :
      ∑ v ∈ Finset.range (w ^ k), (if a == v then c else 0) ≤ c := by
    have heq : ∑ v ∈ Finset.range (w ^ k), (if a == v then c else 0) =
        ((List.range (w ^ k)).map fun v => if v = a then c else 0).sum := by
      rw [List.sum_map_range_eq_sum_range]
      exact sum_congr rfl fun v _ => by
        by_cases hav : a = v
        · subst hav; simp
        · simp [hav, Ne.symm hav]
    rw [heq, List.sum_map_range_ite_eq]; split_ifs <;> omega
  rw [List.sum_map_range_eq_sum_range]
  simp_rw [List.sum_map_range_eq_sum_range]
  rw [Finset.sum_comm]
  calc ∑ u ∈ Finset.range (w ^ k), ∑ v ∈ Finset.range (w ^ k),
        ((if advanceCode k w par.1 par.2 st.1 false u == v then st.2.getD u 0 else 0) +
         (if advanceCode k w par.1 par.2 st.1 true u == v then st.2.getD u 0 else 0))
      ≤ ∑ u ∈ Finset.range (w ^ k), 2 * st.2.getD u 0 :=
        sum_le_sum fun u _ => by
          rw [sum_add_distrib]
          have hF := hite (advanceCode k w par.1 par.2 st.1 false u) (st.2.getD u 0)
          have hT := hite (advanceCode k w par.1 par.2 st.1 true u) (st.2.getD u 0)
          omega
    _ = 2 * st.2.sum := by
        rw [← mul_sum, ← List.sum_map_range_eq_sum_range, ← hlen, List.map_getD_range]

private theorem computableInPolyTime_kPassFinalize (k w bnd : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        kPassFinalize k w q.1.1 q.1.2 bnd q.2)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep))) (encList encNat))
      encNat := by
  let encP := encProd encWidthBPInstance (encList (encList encWidthBPStep))
  let encQ := encProd encP (encList encNat)
  unfold kPassFinalize
  refine ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapConst (List.range (w ^ k)) fun u _ => ?_)
  have hu' : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        tailCode k w q.1.1 q.1.2 u) encQ encNat :=
    (computableInPolyTime_tailCode k w u).comp (ComputableInPolyTime.fst _ _)
  have hdig (p : ℕ) : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        decodeDigit w (tailCode k w q.1.1 q.1.2 u) p) encQ encNat := by
    unfold decodeDigit; polytime
  have hokBnd : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        (List.range (k - 1)).all fun p =>
          decodeDigit w (tailCode k w q.1.1 q.1.2 u) p == decodeDigit w bnd p) encQ encBool :=
    ComputableInPolyTime.allConst (List.range (k - 1)) fun p _ =>
      ComputableInPolyTime.beq (hdig p) (by polytime)
  have hokAcc : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        q.1.1.acceptStates.any (· == decodeDigit w (tailCode k w q.1.1 q.1.2 u) (k - 1)))
      encQ encBool :=
    ComputableInPolyTime.anyWithInput (by polytime)
      (ComputableInPolyTime.beq (by polytime) ((hdig (k - 1)).comp (ComputableInPolyTime.fst _ _)))
  polytime

private theorem computableInPolyTime_kPassCountForBnd (k w bnd : ℕ) :
    ComputableInPolyTime
      (fun P : WidthBPInstance => kPassCountForBnd k w P (splitPasses P.steps) bnd)
      encWidthBPInstance encNat := by
  have hs := computableInPolyTime_splitPasses
  have hvalid : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        (List.range (k - 1)).all fun p => decide (decodeDigit w bnd p < P.width))
      encWidthBPInstance encBool :=
    ComputableInPolyTime.allConst (List.range (k - 1)) fun _ _ => by polytime
  have hinitCode : ComputableInPolyTime (fun P : WidthBPInstance => kPassInitCode k w P bnd)
      encWidthBPInstance encNat :=
    computableInPolyTime_encodeDigits w k _ fun p _ => by
      cases p <;> dsimp only [kPassStartF] <;> polytime
  have hdp0 : ComputableInPolyTime (fun P : WidthBPInstance => kPassInitDP k w P bnd)
      encWidthBPInstance (encList encNat) := by
    unfold kPassInitDP
    refine ComputableInPolyTime.mapConst (List.range (w ^ k)) fun v _ => ?_
    have hbeq : ComputableInPolyTime (fun P : WidthBPInstance => v == kPassInitCode k w P bnd)
        encWidthBPInstance encBool :=
      ComputableInPolyTime.beq (by polytime) hinitCode
    polytime
  have hiter : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        (kPassDPStep k w (P, splitPasses P.steps))^[P.numInputs] (0, kPassInitDP k w P bnd))
      encWidthBPInstance (encProd encUnary (encList encNat)) := by
    let B : WidthBPInstance → ℕ := fun P =>
      2 * P.numInputs + 1 + w ^ k * (2 * (P.numInputs + 1) + 1)
    have h_n : ComputableInPolyTime (fun P : WidthBPInstance => P.numInputs)
        encWidthBPInstance encUnary := by polytime
    have hB : PolyBounded (fun P => (encWidthBPInstance P).length) B := by
      dsimp only [B]; growth_poly [h_n]
    refine ComputableInPolyTime.iterateWith (by polytime) h_n (by polytime)
      (computableInPolyTime_kPassDPStep k w) hB fun P i hi => ?_
    have hinv : ∀ j : ℕ,
        let st := (kPassDPStep k w (P, splitPasses P.steps))^[j] (0, kPassInitDP k w P bnd)
        st.1 = j ∧ st.2.length = w ^ k ∧ st.2.sum ≤ 2 ^ j := fun j => by
      induction j with
      | zero =>
        simp only [Function.iterate_zero, id_eq, kPassInitDP, List.length_map, List.length_range,
          pow_zero, true_and]
        have hsum : ((List.range (w ^ k)).map fun v =>
            if v == kPassInitCode k w P bnd then 1 else 0).sum =
            if kPassInitCode k w P bnd < w ^ k then 1 else 0 := by
          simpa only [beq_iff_eq] using
            List.sum_map_range_ite_eq (w ^ k) (kPassInitCode k w P bnd) 1
        rw [hsum]
        split_ifs <;> omega
      | succ j ihj =>
        obtain ⟨hj1, hj2, hjsum⟩ := ihj
        rw [Function.iterate_succ_apply']
        obtain ⟨hl, hs'⟩ := kPassDPStep_sum_le k w (P, splitPasses P.steps) hj2
        refine ⟨by simp only [kPassDPStep, hj1], hl, hs'.trans ?_⟩
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 hjsum
    obtain ⟨h1, h2, hsum⟩ := hinv i
    have hlist_bd :
        (encList encNat ((kPassDPStep k w (P, splitPasses P.steps))^[i]
          (0, kPassInitDP k w P bnd)).2).length ≤ w ^ k * (2 * (P.numInputs + 1) + 1) := by
      refine (length_encList_le encNat _ fun a ha => ?_).trans (by rw [h2])
      rw [length_encNat_eq_size]
      have hsz : a.size ≤ i + 1 := Nat.size_le.2
        (((List.le_sum_of_mem ha).trans hsum).trans_lt
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i)))
      omega
    enc_len [B, h1]
  have hfin := computableInPolyTime_kPassFinalize k w bnd
  unfold kPassCountForBnd; polytime

private theorem computableInPolyTime_kPassSatCount (k w : ℕ) :
    ComputableInPolyTime (kPassSatCount k w) encWidthBPInstance encNat := by
  have hacc0 : ComputableInPolyTime
      (fun P : WidthBPInstance => P.acceptStates.any (· == P.startState % P.width))
      encWidthBPInstance encBool :=
    ComputableInPolyTime.anyWithInput (by polytime)
      (ComputableInPolyTime.beq (by polytime) (by polytime))
  unfold kPassSatCount
  by_cases hk : k = 0
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte]
    have hbr0 : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          if P.acceptStates.any (· == P.startState % P.width) then 2 ^ P.numInputs else 0)
        encWidthBPInstance encNat :=
      hacc0.ite (by polytime) (by polytime)
    polytime
  · simp only [beq_eq_false_iff_ne.2 hk, Bool.false_eq_true, ↓reduceIte]
    have hbrK : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          ((List.range (w ^ (k - 1))).map fun bnd =>
            kPassCountForBnd k w P (splitPasses P.steps) bnd).sum)
        encWidthBPInstance encNat :=
      ComputableInPolyTime.binary_sum.comp
        (ComputableInPolyTime.mapConst (List.range (w ^ (k - 1))) fun bnd _ =>
          computableInPolyTime_kPassCountForBnd k w bnd)
    polytime

/-- **Native `MultiTapeTM` polynomial-time exact `#SAT` for fixed-order `k`-pass width-`w`
branching programs**: for every fixed pass count `k` and width bound `w`, one polynomial-time
multi-tape Turing machine computes `P.satCount` on every `WidthBPInstance` with `P.width ≤ w` that
is `k`-pass ordered in the fixed natural variable order `0 ≤ 1 ≤ …` (allowing consecutive repeated
queries to the same variable). -/
theorem exists_kPassOBDD_polyTime_sharpSatCounter (k w : ℕ) :
    ∃ cnt : WidthBPInstance → ℕ,
      ComputableInPolyTime cnt encWidthBPInstance encNat ∧
      ∀ P, P.width ≤ w → P.IsKPassOrdered k → cnt P = P.satCount :=
  ⟨kPassSatCount k w, computableInPolyTime_kPassSatCount k w,
    fun _ hw hk => kPassSatCount_eq_satCount hw hk⟩

/-! ### Monochromatic rectangle cover and `dotProduct` width lower bound -/

private theorem evalVar_cast_append {N m : ℕ} (hN : N = m + m) (x y : BitString m) (v : ℕ) :
    WidthBPInstance.evalVar (hN ▸ Fin.append x y) v =
      if v < m then WidthBPInstance.evalVar x v else WidthBPInstance.evalVar y (v - m) := by
  subst hN
  by_cases hlt : v < m
  · simp only [hlt, Nat.lt_add_right m hlt, ↓reduceIte, WidthBPInstance.evalVar, ↓reduceDIte]
    exact Fin.append_left x y ⟨v, hlt⟩
  · simp only [hlt, ↓reduceIte]
    by_cases hlt2 : v < m + m
    · have hsub : v - m < m := by omega
      simp only [WidthBPInstance.evalVar, hlt2, hsub, ↓reduceDIte]
      have hnat : (⟨v, hlt2⟩ : Fin (m + m)) = Fin.natAdd m ⟨v - m, hsub⟩ := by
        ext; dsimp only [Fin.natAdd]; omega
      rw [hnat, Fin.append_right]
    · simp only [WidthBPInstance.evalVar, hlt2, show ¬ v - m < m by omega, ↓reduceDIte]

/-- **Monochromatic rectangle cover for fixed-order `k`-pass width-`w` branching programs**: any
`P : WidthBPInstance` on `m + m` inputs that is `k`-pass ordered in the fixed natural variable order
`0 ≤ 1 ≤ …` admits a cover of `BitString m × BitString m` by at most `1` monochromatic rectangle
when `k = 0` and at most `2 * (max 1 P.width) ^ (2 * k - 1)` monochromatic rectangles when `k ≥ 1`
(sending only the 1-bit acceptance outcome on the final pass `k - 1`). -/
theorem WidthBPInstance.exists_monochromatic_rectangle_cover_of_isKPassOrdered {m k : ℕ}
    (P : WidthBPInstance) (hn : P.numInputs = m + m) (hk : P.IsKPassOrdered k) :
    ∃ (ι : Type) (_ : Fintype ι) (A B : ι → Finset (BitString m)) (c : ι → Bool),
      Fintype.card ι ≤ (if k = 0 then 1 else 2 * (max 1 P.width) ^ (2 * k - 1)) ∧
      (∀ x y : BitString m, ∃ i, x ∈ A i ∧ y ∈ B i) ∧
      (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, P.eval (hn ▸ Fin.append x y) = c i) := by
  classical
  by_cases htriv : P.width = 0 ∨ k = 0
  · obtain ⟨b, hb⟩ : ∃ b, ∀ x, P.eval x = b := by
      rcases htriv with hw0 | hk0
      · exact ⟨false, fun _ => by simp only [WidthBPInstance.eval, hw0, ↓reduceIte]⟩
      · subst hk0
        by_cases hw0 : P.width = 0
        · exact ⟨false, fun _ => by simp only [WidthBPInstance.eval, hw0, ↓reduceIte]⟩
        · exact ⟨P.acceptStates.any (· == P.startState % P.width), fun _ => by
            simp only [WidthBPInstance.eval, hw0, steps_eq_nil_of_isKPassOrdered_zero hk,
              ↓reduceIte, WidthBPInstance.evalSteps, List.foldl_nil]⟩
    refine ⟨Unit, inferInstance, fun _ => univ, fun _ => univ, fun _ => b, ?_,
      fun _ _ => ⟨(), mem_univ _, mem_univ _⟩, fun _ _ _ _ _ => hb _⟩
    simp only [Fintype.card_unit]
    split_ifs
    · exact le_rfl
    · have : 1 ≤ (max 1 P.width) ^ (2 * k - 1) :=
        Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 P.width))
      omega
  obtain ⟨hw0, hk0⟩ := not_or.1 htriv
  have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw0
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set w := P.width
  set passes := splitPasses P.steps
  let leftEval (p : ℕ) (x : BitString m) (s : Fin w) : Fin w :=
    ⟨((passes.getD p []).filter fun st => decide (st.var < m)).foldl
        (fun u st => st.nextState w (WidthBPInstance.evalVar x st.var) u) s.val,
      WidthBPStep.foldl_nextState_lt hw1 _ _ s.isLt⟩
  let rightEval (p : ℕ) (y : BitString m) (s : Fin w) : Fin w :=
    ⟨((passes.getD p []).filter fun st => decide (m ≤ st.var)).foldl
        (fun u st => st.nextState w (WidthBPInstance.evalVar y (st.var - m)) u) s.val,
      WidthBPStep.foldl_nextState_lt hw1 _ _ s.isLt⟩
  have hpass_xy (p : ℕ) (x y : BitString m) (s : Fin w) :
      WidthBPInstance.evalSteps w (passes.getD p []) (hn ▸ Fin.append x y) s.val =
        (rightEval p y (leftEval p x s)).val := by
    conv_lhs => rw [pairwise_split_lt_ge m (pairwise_getD_splitPasses P.steps p)]
    rw [WidthBPInstance.evalSteps, List.foldl_append,
      foldl_congr_mem (l := (passes.getD p []).filter fun st => decide (st.var < m))
        (g := fun u st => st.nextState w (WidthBPInstance.evalVar x st.var) u)
        fun _ st h => by
          rw [evalVar_cast_append hn, ite_eq_left (of_decide_eq_true (List.mem_filter.1 h).2)]]
    exact foldl_congr_mem fun _ st h => by
      have := of_decide_eq_true (List.mem_filter.1 h).2
      rw [evalVar_cast_append hn, ite_eq_right (by omega)]
  let s₀ : Fin w := ⟨P.startState % w, Nat.mod_lt _ hw1⟩
  let prevState (τ : Fin (k - 1) → Fin w × Fin w) (r : ℕ) (hr : r < k) : Fin w :=
    if h : r = 0 then s₀ else (τ ⟨r - 1, by omega⟩).2
  let ι := (Fin (k - 1) → Fin w × Fin w) × Fin w × Bool
  let A (t : ι) : Finset (BitString m) :=
    univ.filter fun x =>
      (∀ p : Fin (k - 1), leftEval p.val x (prevState t.1 p.val (by omega)) = (t.1 p).1) ∧
      leftEval (k - 1) x (prevState t.1 (k - 1) (by omega)) = t.2.1
  let B (t : ι) : Finset (BitString m) :=
    univ.filter fun y =>
      (∀ p : Fin (k - 1), rightEval p.val y (t.1 p).1 = (t.1 p).2) ∧
      P.acceptStates.any (· == (rightEval (k - 1) y t.2.1).val) = t.2.2
  refine ⟨ι, inferInstance, A, B, fun t => t.2.2, ?_, ?_, ?_⟩
  · rw [ite_eq_right hk0, max_eq_right hw1]
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← sq, ← pow_mul, ← mul_assoc, ← pow_succ, mul_comm _ 2,
      show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
  · intro x y
    let run (r : ℕ) : Fin w :=
      ⟨WidthBPInstance.evalSteps w (((List.range r).map fun p => passes.getD p []).flatten)
          (hn ▸ Fin.append x y) s₀.val, WidthBPStep.foldl_nextState_lt hw1 _ _ s₀.isLt⟩
    let τ : Fin (k - 1) → Fin w × Fin w := fun p =>
      (leftEval p.val x (run p.val), rightEval p.val y (leftEval p.val x (run p.val)))
    let sLast : Fin w := leftEval (k - 1) x (run (k - 1))
    let out : Bool := P.acceptStates.any (· == (rightEval (k - 1) y sLast).val)
    have hprev (r : ℕ) (hr : r < k) : prevState τ r hr = run r := by
      cases r with
      | zero => exact Fin.ext rfl
      | succ r =>
        exact (Fin.ext ((evalSteps_passesPrefix_succ passes _ s₀.val r).trans
          (hpass_xy r x y (run r)))).symm
    exact ⟨(τ, sLast, out),
      mem_filter.2 ⟨mem_univ x, fun p => by rw [hprev p.val (by omega)],
        by rw [hprev (k - 1) (by omega)]⟩,
      mem_filter.2 ⟨mem_univ y, fun _ => rfl, rfl⟩⟩
  · rintro ⟨τ, sLast, out⟩ x hx y hy
    obtain ⟨hx_pre, hx_last⟩ := (mem_filter.1 hx).2
    obtain ⟨hy_pre, hy_last⟩ := (mem_filter.1 hy).2
    have hstate : ∀ r (hr : r ≤ k - 1),
        WidthBPInstance.evalSteps w (((List.range r).map fun p => passes.getD p []).flatten)
          (hn ▸ Fin.append x y) s₀.val = (prevState τ r (by omega)).val := fun r hr => by
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [evalSteps_passesPrefix_succ, ihr (by omega), hpass_xy r x y (prevState τ r (by omega)),
          hx_pre ⟨r, by omega⟩, hy_pre ⟨r, by omega⟩]
        simp only [prevState, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    have hfin : WidthBPInstance.evalSteps w P.steps (hn ▸ Fin.append x y) s₀.val =
        (rightEval (k - 1) y sLast).val := by
      conv_lhs => rw [← flatten_range_splitPasses hk, show k = (k - 1) + 1 by omega]
      rw [evalSteps_passesPrefix_succ, hstate (k - 1) le_rfl, hpass_xy (k - 1) x y _, hx_last]
    rw [WidthBPInstance.eval, ite_eq_right hw0]
    exact (congrArg (fun u => P.acceptStates.any (· == u)) hfin).trans hy_last

/-- **Exponential width lower bound for fixed-order `k`-pass branching programs computing
`BitString.dotProduct`**: any `WidthBPInstance` on `m + m` inputs that is `k`-pass ordered in the
fixed natural variable order `0 ≤ 1 ≤ …` and computes `(x, y) ↦ x ⬝ᵥ y` satisfies
`2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1)` (giving `P.width ≥ 2 ^ (m - 1)` for `k = 1`). -/
theorem two_pow_le_width_pow_of_kPassOrdered_dotProduct {m k : ℕ}
    (P : WidthBPInstance) (hn : P.numInputs = m + m) (hk : P.IsKPassOrdered k)
    (hP : ∀ x y : BitString m, P.eval (hn ▸ Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1) := by
  classical
  obtain ⟨ι, _, A, B, c, hcard, hcover, hmono⟩ :=
    P.exists_monochromatic_rectangle_cover_of_isKPassOrdered hn hk
  have hsub : (univ : Finset (BitString m × BitString m)) ⊆
      univ.biUnion fun i : ι => A i ×ˢ B i := by
    rintro ⟨x, y⟩ _
    obtain ⟨i, hx, hy⟩ := hcover x y
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_product.2 ⟨hx, hy⟩⟩
  have htot : 2 ^ m * 2 ^ m ≤ Fintype.card ι * 2 ^ m := by
    calc 2 ^ m * 2 ^ m
        = #(univ : Finset (BitString m × BitString m)) := by
          rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ #(univ.biUnion fun i : ι => A i ×ˢ B i) := card_le_card hsub
      _ ≤ ∑ i : ι, #(A i ×ˢ B i) := card_biUnion_le
      _ = ∑ i : ι, #(A i) * #(B i) := sum_congr rfl fun _ _ => card_product _ _
      _ ≤ ∑ _i : ι, 2 ^ m := sum_le_sum fun i _ => by
          simpa only [Fintype.card_fin] using card_mul_le_two_pow_of_dotProduct_eq (A i) (B i) (c i)
            fun x hx y hy => (hP x y).symm.trans (hmono i x hx y hy)
      _ = Fintype.card ι * 2 ^ m := by rw [sum_const, card_univ, smul_eq_mul]
  have hle : 2 ^ m ≤ Fintype.card ι := Nat.le_of_mul_le_mul_right htot (by positivity)
  refine hle.trans (hcard.trans ?_)
  split_ifs with hk0
  · have : 1 ≤ (max 1 P.width) ^ (2 * k - 1) :=
      Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 P.width))
    omega
  · exact le_rfl

end Cslib.BranchingPrograms
