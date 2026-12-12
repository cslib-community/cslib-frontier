/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.MissingString
import Mathlib.Tactic.FinCases

/-!
# Concrete boundary witnesses and client checks for `Missing-String` local algorithms

Verifies ordinary-`import` usability (`0 import all`), non-vacuous concrete instances exercising
every boundary of `Cslib.Complexity.MissingString` ([VyasWilliams2023]):

* Empty table (`M = 0`) and single-row table (`M = 1`, `N = 1`, exact `≤ 2 * 1 - 1 = 1` probe).
* Uniqueness boundary (`M = 2 ^ 2 - 1 = 3`, `N = 2`): `greedyMissingTree 3 2` recovers the unique
  missing string `![true, true]` in `≤ 5` probes (`≤ 2 * 3 - 1`), and
  `unique_avoidsTable_of_card_pred` confirms uniqueness.
* Impossibility boundary (`M = 2 ^ 2 = 4`, `N = 2`): surjective table admits no missing string.
* Block-partitioned `O(K log K)`-probe local algorithm (`K = 1`, `N = 12`, `M = 12`, single block,
  and `K = 1`, `N = 14`, `M = 14`, two active blocks): concrete non-trivial tables where
  `localMissingString` avoids every row and every single coordinate makes at most
  `4 * 1 * blockLen 1 = 28` probes (checked via `DecisionTree.depth` and concrete
  `DecisionTree.cost`).
* Dyadic block sizing witnesses (`dyadicBlockExp`, `dyadicBlockLen`) and non-uniform
  lower-bound bridge (`exists_hard_function_of_localMissing`) exhibiting a single `F`-oblivious
  `DecisionTree` family evaluated against two distinct 4-bit Boolean-function families `F₁, F₂`.
-/

open Cslib Cslib.Complexity.MissingString Cslib.Circuits.Boolean

/-! ### 1. Empty and single-row boundaries -/

/-- At `M = 0`, `greedyMissingTree 0 3` makes `0` queries and returns a valid missing string. -/
example :
    let L : Fin 0 → Fin 3 → Bool := fun j => Fin.elim0 j
    (greedyMissingTree 0 3).depth = 0 ∧
    AvoidsTable L ((greedyMissingTree 0 3).eval (fun p => L p.1 p.2)) :=
  ⟨Nat.eq_zero_of_le_zero (greedyMissingTree_depth_le 0 3),
    greedyMissingTree_avoids _ (by decide)⟩

/-- At `M = 1, N = 1`, `greedyMissingTree 1 1` makes strictly `≤ 2 * 1 - 1 = 1` probe and flips
the single present bit. -/
example :
    let L : Fin 1 → Fin 1 → Bool := fun _ _ => true
    (greedyMissingTree 1 1).depth ≤ 1 ∧
    (greedyMissingTree 1 1).cost (fun p => L p.1 p.2) ≤ 1 ∧
    ((greedyMissingTree 1 1).eval (fun p => L p.1 p.2)) 0 = false ∧
    AvoidsTable L ((greedyMissingTree 1 1).eval (fun p => L p.1 p.2)) := by
  dsimp only
  let L : Fin 1 → Fin 1 → Bool := fun _ _ => true
  have hav : AvoidsTable L ((greedyMissingTree 1 1).eval (fun p => L p.1 p.2)) :=
    greedyMissingTree_avoids L (by decide)
  have hbit : ((greedyMissingTree 1 1).eval (fun p => L p.1 p.2)) 0 = false := by
    cases h : ((greedyMissingTree 1 1).eval (fun p => L p.1 p.2)) 0
    · rfl
    · exfalso
      apply hav 0
      funext i
      fin_cases i
      exact h
  refine ⟨greedyMissingTree_depth_le_pred (by decide), ?_, hbit, hav⟩
  exact (DecisionTree.cost_le_depth _ _).trans (greedyMissingTree_depth_le_pred (by decide))

/-! ### 2. Exact uniqueness (`M = 2 ^ N - 1`) and impossibility (`M = 2 ^ N`) boundaries -/

/-- Three distinct 2-bit strings leave `![true, true]` as the unique missing string;
`greedyMissingTree 3 2` recovers `![true, true]` within `2 * 3 - 1 = 5` probes. -/
example :
    let L : Fin 3 → Fin 2 → Bool :=
      ![![false, false], ![false, true], ![true, false]]
    (greedyMissingTree 3 2).depth ≤ 5 ∧
    (greedyMissingTree 3 2).eval (fun p => L p.1 p.2) = ![true, true] ∧
    AvoidsTable L ((greedyMissingTree 3 2).eval (fun p => L p.1 p.2)) ∧
    (∃! y : Fin 2 → Bool, AvoidsTable L y) := by
  dsimp only
  let L : Fin 3 → Fin 2 → Bool :=
    ![![false, false], ![false, true], ![true, false]]
  have hinj : Function.Injective L := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
  have huniq : ∃! y : Fin 2 → Bool, AvoidsTable L y :=
    unique_avoidsTable_of_card_pred hinj (by decide)
  have hav : AvoidsTable L ((greedyMissingTree 3 2).eval (fun p => L p.1 p.2)) :=
    greedyMissingTree_avoids L (by decide)
  have hav_tt : AvoidsTable L ![true, true] := by
    intro j hj
    fin_cases j <;> (revert hj; decide)
  have heval : (greedyMissingTree 3 2).eval (fun p => L p.1 p.2) = ![true, true] :=
    huniq.unique hav hav_tt
  exact ⟨greedyMissingTree_depth_le_pred (by decide), heval, hav, huniq⟩

/-- A surjective `4 × 2` table covering all of `{0, 1}²` admits no missing string. -/
example :
    let L : Fin 4 → Fin 2 → Bool :=
      ![![false, false], ![false, true], ![true, false], ![true, true]]
    ¬ ∃ y : Fin 2 → Bool, AvoidsTable L y := by
  dsimp only
  apply not_exists_avoidsTable_of_surjective
  intro y
  cases h0 : y 0 <;> cases h1 : y 1
  · exact ⟨0, by funext i; fin_cases i <;> simp [h0, h1]⟩
  · exact ⟨1, by funext i; fin_cases i <;> simp [h0, h1]⟩
  · exact ⟨2, by funext i; fin_cases i <;> simp [h0, h1]⟩
  · exact ⟨3, by funext i; fin_cases i <;> simp [h0, h1]⟩

/-! ### 3. Block-partitioned `O(K log K)`-probe local algorithm concrete witnesses -/

/-- Concrete block sizing at `K = 1` and `K = 2`: `blockLen 1 = 7`, `2 * 1 * 7 = 14 < 128`,
and `blockLen 2 = 7`, `2 * 2 * 7 = 28 < 128`. -/
example :
    blockLen 1 = 7 ∧ 2 * 1 * blockLen 1 < 2 ^ blockLen 1 ∧
    blockLen 2 = 7 ∧ 2 * 2 * blockLen 2 < 2 ^ blockLen 2 :=
  ⟨by decide, two_mul_mul_blockLen_lt_two_pow 1,
    by decide, two_mul_mul_blockLen_lt_two_pow 2⟩

/-- Non-trivial `12 × 12` concrete table (`K = 1`, `M = 12 ≤ 1 * 12`, `blockLen 1 = 7 ≤ 12`):
`localMissingString` avoids all 12 rows (the identity matrix), every coordinate makes `≤ 28`
probes, and satisfies the asymptotic `O(K log K)` bound. -/
example :
    let L : Fin 12 → Fin 12 → Bool := fun j i => decide (j.val = i.val)
    AvoidsTable L (localMissingString 12 12 1 L) ∧
    (∀ i : Fin 12, (localMissingBitTree 12 12 1 i).depth ≤ 4 * 1 * blockLen 1) ∧
    (∀ i : Fin 12, (localMissingBitTree 12 12 1 i).cost (fun p => L p.1 p.2) ≤ 28) ∧
    (∀ i : Fin 12, (localMissingBitTree 12 12 1 i).depth ≤ 8 * 1 * (Nat.log 2 1 + 5)) := by
  dsimp only
  let L : Fin 12 → Fin 12 → Bool := fun j i => decide (j.val = i.val)
  have hdepth : ∀ i : Fin 12, (localMissingBitTree 12 12 1 i).depth ≤ 4 * 1 * blockLen 1 :=
    fun i => localMissingBitTree_depth_le (by decide) (by decide) (by decide) i
  refine ⟨localMissingString_avoids (by decide) (by decide) (by decide) L, hdepth, fun i => ?_,
    fun i => localMissingBitTree_depth_le_log (by decide) (by decide) (by decide) i⟩
  exact (DecisionTree.cost_le_depth _ _).trans
    ((hdepth i).trans (by decide : 4 * 1 * blockLen 1 ≤ 28))

/-- Multi-block concrete table (`K = 1`, `N = 14`, `M = 14`, `numBlocks 14 1 = 2`): exercises
two active blocks (`[0, 7)` and `[7, 14)`), partitioning the 14 rows evenly into two 7-row
blocks (`blockGroup 14 14 1 0` and `blockGroup 14 14 1 1`). -/
example :
    let L : Fin 14 → Fin 14 → Bool := fun j i => decide (j.val ≤ i.val)
    numBlocks 14 1 = 2 ∧
    (blockGroup 14 14 1 0).length = 7 ∧
    (blockGroup 14 14 1 1).length = 7 ∧
    AvoidsTable L (localMissingString 14 14 1 L) ∧
    (∀ i : Fin 14, (localMissingBitTree 14 14 1 i).depth ≤ 4 * 1 * blockLen 1) := by
  refine ⟨by decide, by decide, by decide,
    localMissingString_avoids (by decide) (by decide) (by decide) _,
    fun i => localMissingBitTree_depth_le (by decide) (by decide) (by decide) i⟩

/-! ### 4. Dyadic block sizing and non-uniform lower-bound bridge witness -/

/-- Concrete dyadic block bounds at `(α, β) = (0, 0)` and `(2, 3)`. -/
example :
    dyadicBlockExp 0 0 = 3 ∧ dyadicBlockLen 0 0 = 8 ∧ 0 + 0 + 1 + 3 < 8 ∧
    dyadicBlockExp 2 3 = 4 ∧ dyadicBlockLen 2 3 = 16 ∧ 2 + 3 + 1 + 4 < 16 :=
  ⟨by decide, by decide, add_dyadicBlockExp_lt_dyadicBlockLen 0 0,
    by decide, by decide, add_dyadicBlockExp_lt_dyadicBlockLen 2 3⟩

/-- Non-uniform lower-bound bridge witness on `n = 4` (`2 ^ 4 = 16 ≥ blockLen 1 = 7`, `M = 8`):
exhibits a *single* family-oblivious `DecisionTree` family `T` of depth `≤ 40` evaluated on two
distinct 8-element families `F₁` (coordinate projections and negations) and `F₂` (parity-shifted
variants), yielding a distinct Boolean function outside each family's range. -/
example :
    let F₁ : Fin 8 → BooleanFunction 4 := fun j x =>
      if h : j.val < 4 then x ⟨j.val, h⟩ else !x ⟨j.val - 4, by omega⟩
    let F₂ : Fin 8 → BooleanFunction 4 := fun j x =>
      if h : j.val < 4 then x ⟨j.val, h⟩ ^^ x 0 else true
    ∃ T : BitString 4 → DecisionTree (Fin 8 × Fin (2 ^ 4)) Bool,
      (∀ x : BitString 4, (T x).depth ≤ 40) ∧
      (∀ j : Fin 8,
        (fun x => (T x).eval (fun p => F₁ p.1 ((BitString.equivFin 4).symm p.2))) ≠ F₁ j) ∧
      (∀ j : Fin 8,
        (fun x => (T x).eval (fun p => F₂ p.1 ((BitString.equivFin 4).symm p.2))) ≠ F₂ j) := by
  dsimp only
  obtain ⟨T, hdep, hF⟩ := exists_hard_function_of_localMissing
    (n := 4) (M := 8) (K := 1) (by decide) (by decide) (by decide)
  exact ⟨T, fun x => (hdep x).trans (by decide),
    hF (fun j x => if h : j.val < 4 then x ⟨j.val, h⟩ else !x ⟨j.val - 4, by omega⟩),
    hF (fun j x => if h : j.val < 4 then x ⟨j.val, h⟩ ^^ x 0 else true)⟩

/-- Cross-module definitional unfolding checks for `greedyMissingTree` and `localMissingBitTree`:
`rfl` must reduce both trees without needing `import all`. -/
example :
    (greedyMissingTree 2 2).depth ≤ 4 ∧
    (localMissingBitTree 8 7 1 0).depth ≤ 20 ∧
    localMissingString 2 2 1 (fun _ _ => false) 0 = false :=
  ⟨by decide, by decide, rfl⟩
