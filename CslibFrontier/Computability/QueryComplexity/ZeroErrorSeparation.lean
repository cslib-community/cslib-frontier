/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Randomized
public import CslibFrontier.Computability.QueryComplexity.PointerFunction
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized query separations on the pointer function and refutation of Saks–Wigderson

Building on the `m × (m + 1)` pointer function `pointerFn m` defined in
`CslibFrontier.Computability.QueryComplexity.PointerFunction` (where
`D(pointerFn m) ≥ m * (m + 3) / 2` and `C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`), this module
constructs explicit bounded-error and zero-error randomized decision trees and proves:

1. **Near-linear bounded-error (one-sided) randomized upper bound (`R_{1/3} = O(m log³ m)`):**
   Maintaining an active column set `A` of size `k = r + 2`, the Monte Carlo algorithm
   (`mcPointerAlg`) samples `⌈m / (r + 1)⌉ * (⌊log₂ (m + 1)⌋ + 3)` uniformly random rows of the
   minimum active column `a = min A`. Whenever `a` is the unique valid column `j*`, each probe hits
   `A \ {j*}` with probability `(r + 1) / m` and eliminates a non-valid column; otherwise no valid
   column can ever be eliminated. After `m` elimination rounds, a single deterministic verification
   checks the surviving column, giving zero false positives and false-negative probability at most
   `m * 2 ^ (-(⌊log₂ (m + 1)⌋ + 3)) ≤ 1 / 8 ≤ 1 / 3`
   (`Cslib.QueryComplexity.randomizedComplexity_pointerFn_le`).
2. **Tight quadratic `D = Ω̃(R_{1/3}²)` separation**
   [GoosPitassiWatson2018] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]:
   For every exponent `α > 1 / 2`, there exists `m` with
   `(R_{1/3}(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`
   (`Cslib.QueryComplexity.exists_randomizedComplexity_lt_complexity_rpow`).
3. **Zero-error Las Vegas upper bound (`R₀(pointerFn m) = O(m^{3/2} log m) = Õ(D^{3/4})`):**
   In each elimination round (`|A| = k ≥ 2`), the Las Vegas algorithm (`lvPointerAlg`) scans column
   `a = min A` in a uniformly random row permutation `π : Equiv.Perm (Fin m)`, tracking seen target
   columns outside `A` and stopping on the first zero-error elimination witness (a `false` cell, a
   pointer into `A`, or a duplicate target column). Combining a first-hit symmetry bound when many
   rows stop immediately with a telescoping second-moment birthday bound over disjoint colliding
   pairs gives `O(m / √k)` expected cell probes per round, summing to `O(m^{3/2} log m)` expected
   bit queries (`Cslib.QueryComplexity.zeroErrorComplexity_pointerFn_le`) and
   `R₀(pointerFn m) < D(pointerFn m) ^ α` for every `α > 3 / 4`
   (`Cslib.QueryComplexity.exists_zeroErrorComplexity_lt_complexity_rpow`).
4. **Formal refutation of the Saks–Wigderson (1986) conjecture**
   [SaksWigderson1986] [MukhopadhyaySanyal2015] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]:
   Since `3 / 4 = 0.75 < log₂ ((1 + √33) / 4) ≈ 0.7537`
   (`Cslib.QueryComplexity.three_quarters_lt_logb_directionalRate`), `pointerFn m` beats the
   Saks–Wigderson NAND-tree exponent `Real.logb 2 NandTree.directionalRate` by an arbitrary
   constant factor (`Cslib.QueryComplexity.exists_zeroErrorComplexity_lt_mul_rpow_directionalRate`,
   `Cslib.QueryComplexity.not_saksWigderson_conjecture`).

## Main definitions

* `Cslib.QueryComplexity.mcPointerAlg`: bounded-error Monte Carlo randomized decision tree for
  `pointerFn m` (`m ≥ 1`).
* `Cslib.QueryComplexity.lvPointerAlg`: zero-error Las Vegas randomized decision tree for
  `pointerFn m` (`m ≥ 1`).

## Main results

* `Cslib.QueryComplexity.mcPointerAlg_computes`:
  `mcPointerAlg m hm` computes `pointerFn m` with error at most `1 / 3` (zero false positives).
* `Cslib.QueryComplexity.randomizedComplexity_pointerFn_le`:
  explicit `O(m log³ m)` upper bound on `R_{1/3}(pointerFn m)`.
* `Cslib.QueryComplexity.exists_randomizedComplexity_lt_complexity_rpow`:
  tight quadratic separation `∀ α > 1 / 2, ∃ m, (R_{1/3}(pointerFn m) : ℝ) < D(pointerFn m) ^ α`.
* `Cslib.QueryComplexity.lvPointerAlg_computes`:
  `lvPointerAlg m` computes `pointerFn m` with zero error (`Computes 0`).
* `Cslib.QueryComplexity.zeroErrorComplexity_pointerFn_le`:
  explicit `O(m^{3/2} log m)` upper bound on `R₀(pointerFn m)`.
* `Cslib.QueryComplexity.exists_zeroErrorComplexity_lt_mul_complexity_rpow`,
  `Cslib.QueryComplexity.exists_zeroErrorComplexity_lt_complexity_rpow`:
  `∀ α > 3 / 4, ∀ c > 0, ∃ m, R₀(pointerFn m) < c * D(pointerFn m) ^ α`.
* `Cslib.QueryComplexity.three_quarters_lt_logb_directionalRate`:
  `3 / 4 < Real.logb 2 NandTree.directionalRate`.
* `Cslib.QueryComplexity.exists_zeroErrorComplexity_lt_mul_rpow_directionalRate`,
  `Cslib.QueryComplexity.not_saksWigderson_conjecture`:
  formal refutation of the Saks–Wigderson (1986) conjecture.

## References

* [M. Saks, A. Wigderson, *Probabilistic Boolean decision trees and the complexity of evaluating
  game trees*][SaksWigderson1986]
* [S. Mukhopadhyay, S. Sanyal, *Towards better separation between deterministic and randomized
  query complexity*][MukhopadhyaySanyal2015]
* [M. Göös, T. Pitassi, T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha, J. Smotrovs, *Separations in query
  complexity based on pointer functions*][AmbainisBalodisBelovsLeeSanthaSmotrovs2017]
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString DecisionTree RandomizedDecisionTree
open scoped BigOperators NNReal

/-! ### Shared cell-reading, column-verification, and row-probing decision trees -/

section CellPrimitives

/-- The value-bit index of cell `(i, j)`. -/
private def valBit (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : Fin (pointerBits m) :=
  pointerIndexEquiv m ((i, j), ⟨0, by unfold cellBits; omega⟩)

/-- Single-bit query reading `cellVal x i j`. -/
private def readValTree (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    DecisionTree (Fin (pointerBits m)) Bool :=
  .node (valBit m i j) (.leaf false) (.leaf true)

private theorem eval_readValTree (m : ℕ) (i : Fin m) (j : Fin (m + 1))
    (x : BitString (pointerBits m)) :
    (readValTree m i j).eval x = cellVal x i j := by
  simp only [readValTree, valBit, eval_node, eval_leaf, cellVal]
  cases x (pointerIndexEquiv m ((i, j), ⟨0, by unfold cellBits; omega⟩)) <;> rfl

private theorem depth_readValTree (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (readValTree m i j).depth = 1 := rfl

/-- Decode `(val, rowPtr, colPtr)` from the `cellBits m` bits of cell `(i, j)` by constructing a
dummy input agreeing with `bits` on cell `(i, j)`. -/
private def decodeCellBits {m : ℕ} (i : Fin m) (j : Fin (m + 1))
    (bits : Fin (cellBits m) → Bool) : Bool × Fin m × Fin (m + 1) :=
  let y : BitString (pointerBits m) := fun idx => bits ((pointerIndexEquiv m).symm idx).2
  (cellVal y i j, cellRowPtr y i j, cellColPtr y i j)

/-- Query all `cellBits m` bits of cell `(i, j)` and output `(val, rowPtr, colPtr)`. -/
private def readCellTree (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    DecisionTree (Fin (pointerBits m)) (Bool × Fin m × Fin (m + 1)) :=
  (DecisionTree.seqFin fun off : Fin (cellBits m) =>
      .node (pointerIndexEquiv m ((i, j), off)) (.leaf false) (.leaf true)).bind
    fun bits => .leaf (decodeCellBits i j bits)

private theorem eval_readCellTree (m : ℕ) (i : Fin m) (j : Fin (m + 1))
    (x : BitString (pointerBits m)) :
    (readCellTree m i j).eval x = (cellVal x i j, cellRowPtr x i j, cellColPtr x i j) := by
  simp only [readCellTree, eval_bind, eval_seqFin, eval_leaf, eval_node, decodeCellBits]
  have hbit : ∀ off : Fin (cellBits m),
      cond (x (pointerIndexEquiv m ((i, j), off))) true false =
        x (pointerIndexEquiv m ((i, j), off)) := by
    intro off
    cases x (pointerIndexEquiv m ((i, j), off)) <;> rfl
  simp only [hbit]
  refine Prod.ext (by simp [cellVal]) (Prod.ext ?_ ?_)
  · apply Fin.ext
    dsimp only [cellRowPtr]
    simp only [Equiv.symm_apply_apply]
  · apply Fin.ext
    dsimp only [cellColPtr]
    simp only [Equiv.symm_apply_apply]

private theorem depth_readCellTree_le (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (readCellTree m i j).depth ≤ cellBits m := by
  refine (depth_bind_le _ _ fun _ => (depth_leaf _).le).trans ?_
  have hseq : (DecisionTree.seqFin fun off : Fin (cellBits m) =>
      DecisionTree.node (pointerIndexEquiv m ((i, j), off))
        (.leaf false) (.leaf true)).depth ≤ cellBits m * 1 :=
    depth_seqFin_le _ fun _ => le_rfl
  omega

/-- Deterministically verify whether column `j` satisfies `IsValidCol x j`, querying all `m` cells
in column `j` and the `m` target value bits (`≤ m * (cellBits m + 1)` bit queries). -/
private def verifyColTree (m : ℕ) (j : Fin (m + 1)) :
    DecisionTree (Fin (pointerBits m)) Bool :=
  (DecisionTree.seqFin fun i : Fin m => readCellTree m i j).bind fun cells =>
    (DecisionTree.seqFin fun i : Fin m =>
        readValTree m (cells i).2.1 (cells i).2.2).bind fun targetVals =>
      .leaf (decide (
        (∀ i : Fin m, (cells i).1 = true) ∧
        (∀ i : Fin m, (cells i).2.2 ≠ j) ∧
        (∀ i₁ i₂ : Fin m, (cells i₁).2.2 = (cells i₂).2.2 → i₁ = i₂) ∧
        (∀ i : Fin m, targetVals i = false)))

private theorem eval_verifyColTree (m : ℕ) (j : Fin (m + 1)) (x : BitString (pointerBits m)) :
    (verifyColTree m j).eval x = decide (IsValidCol x j) := by
  simp only [verifyColTree, eval_bind, eval_seqFin, eval_readCellTree, eval_readValTree,
    eval_leaf]
  exact decide_eq_decide.2
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

private theorem depth_verifyColTree_le (m : ℕ) (j : Fin (m + 1)) :
    (verifyColTree m j).depth ≤ m * (cellBits m + 1) := by
  refine (depth_bind_le (d := m) _ _ fun cells => ?_).trans ?_
  · refine (depth_bind_le (d := 0) _ _ fun _ => (depth_leaf _).le).trans ?_
    have hseq := depth_seqFin_le (fun i : Fin m => readValTree m (cells i).2.1 (cells i).2.2)
      fun _ => (depth_readValTree m _ _).le
    omega
  · have h1 := depth_seqFin_le (fun i : Fin m => readCellTree m i j)
      fun i => depth_readCellTree_le m i j
    rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem cost_verifyColTree_le (m : ℕ) (j : Fin (m + 1)) (x : BitString (pointerBits m)) :
    (verifyColTree m j).cost x ≤ m * (cellBits m + 1) :=
  (cost_le_depth _ x).trans (depth_verifyColTree_le m j)

/-- Probe row `i` of active column `a ∈ A` with previously observed target columns `seen`:
returns `Sum.inl e` for a zero-error elimination of `e ∈ A`, or `Sum.inr c` if cell `(i, a)` has
`val = true` and points to `c ∉ A` with `c ∉ seen`. -/
private def probeRowTree (m : ℕ) (A seen : Finset (Fin (m + 1))) (a : Fin (m + 1)) (i : Fin m) :
    DecisionTree (Fin (pointerBits m)) (Sum (Fin (m + 1)) (Fin (m + 1))) :=
  (readCellTree m i a).bind fun ⟨v, r, c⟩ =>
    if !v || c == a || c ∈ seen then
      .leaf (Sum.inl a)
    else if c ∈ A then
      (readValTree m r c).bind fun tv =>
        if tv then .leaf (Sum.inl a) else .leaf (Sum.inl c)
    else
      .leaf (Sum.inr c)

private theorem depth_probeRowTree_le (m : ℕ) (A seen : Finset (Fin (m + 1)))
    (a : Fin (m + 1)) (i : Fin m) :
    (probeRowTree m A seen a i).depth ≤ cellBits m + 1 := by
  unfold probeRowTree
  refine (depth_bind_le (d := 1) _ _ fun p => ?_).trans ?_
  · rcases p with ⟨v, r, c⟩
    dsimp only
    split_ifs
    · simp
    · refine (depth_bind_le (d := 0) _ _ fun tv => ?_).trans ?_
      · cases tv <;> simp
      · simp [depth_readValTree]
    · simp
  · have h := depth_readCellTree_le m i a
    omega

private theorem cost_probeRowTree_le (m : ℕ) (A seen : Finset (Fin (m + 1)))
    (a : Fin (m + 1)) (i : Fin m) (x : BitString (pointerBits m)) :
    (probeRowTree m A seen a i).cost x ≤ cellBits m + 1 :=
  (cost_le_depth _ x).trans (depth_probeRowTree_le m A seen a i)

/-- Every `Sum.inl e` returned by `probeRowTree` lies inside `A`. -/
private theorem probeRowTree_inl_mem {m : ℕ} {A seen : Finset (Fin (m + 1))} {a e : Fin (m + 1)}
    {i : Fin m} {x : BitString (pointerBits m)} (ha : a ∈ A)
    (he : (probeRowTree m A seen a i).eval x = Sum.inl e) : e ∈ A := by
  simp only [probeRowTree, eval_bind, eval_readCellTree] at he
  split_ifs at he with h1 h2
  · simp only [eval_leaf, Sum.inl.injEq] at he
    exact he ▸ ha
  · simp only [eval_bind, eval_readValTree] at he
    split_ifs at he
    · simp only [eval_leaf, Sum.inl.injEq] at he
      exact he ▸ ha
    · simp only [eval_leaf, Sum.inl.injEq] at he
      exact he ▸ h2
  · simp only [eval_leaf, reduceCtorEq] at he

/-- Zero-error soundness of `probeRowTree`: whenever `seen` contains only column pointers from
other rows `i' ≠ i` of column `a`, any column `e` eliminated by `probeRowTree` cannot be valid. -/
private theorem probeRowTree_inl_not_valid {m : ℕ} {A seen : Finset (Fin (m + 1))}
    {a e : Fin (m + 1)} {i : Fin m} {x : BitString (pointerBits m)}
    (hseen : ∀ c ∈ seen, ∃ i' : Fin m, i' ≠ i ∧ cellColPtr x i' a = c)
    (he : (probeRowTree m A seen a i).eval x = Sum.inl e) :
    ¬ IsValidCol x e := by
  simp only [probeRowTree, eval_bind, eval_readCellTree] at he
  split_ifs at he with h1 h2
  · simp only [eval_leaf, Sum.inl.injEq] at he
    subst he
    intro hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with (hf | hself) | hmem
    · exact Bool.noConfusion (hf.symm.trans (hv.all_true i))
    · exact hv.colPtr_ne i hself
    · obtain ⟨i', hne, hi'⟩ := hseen _ hmem
      exact hne (hv.colPtr_inj hi')
  · simp only [eval_bind, eval_readValTree] at he
    split_ifs at he with htv
    · simp only [eval_leaf, Sum.inl.injEq] at he
      subst he
      intro hv
      exact Bool.noConfusion (htv.symm.trans (hv.pointed_false i))
    · simp only [eval_leaf, Sum.inl.injEq] at he
      subst he
      intro hv
      have hfalse : cellVal x (cellRowPtr x i a) (cellColPtr x i a) = false := by
        cases h : cellVal x (cellRowPtr x i a) (cellColPtr x i a)
        · rfl
        · exact absurd h htv
      exact Bool.noConfusion (hfalse.symm.trans (hv.all_true (cellRowPtr x i a)))
  · simp only [eval_leaf, reduceCtorEq] at he

/-- Whenever `probeRowTree` returns `Sum.inr c`, we have `c = cellColPtr x i a`, `cellVal = true`,
`c ∉ A`, and `c ∉ seen`. -/
private theorem probeRowTree_inr_spec {m : ℕ} {A seen : Finset (Fin (m + 1))} {a c : Fin (m + 1)}
    {i : Fin m} {x : BitString (pointerBits m)}
    (hc : (probeRowTree m A seen a i).eval x = Sum.inr c) :
    c = cellColPtr x i a ∧ cellVal x i a = true ∧ c ∉ A ∧ c ∉ seen := by
  simp only [probeRowTree, eval_bind, eval_readCellTree] at hc
  split_ifs at hc with h1 h2
  · simp only [eval_leaf, reduceCtorEq] at hc
  · simp only [eval_bind, eval_readValTree] at hc
    split_ifs at hc <;> simp only [eval_leaf, reduceCtorEq] at hc
  · simp only [eval_leaf, Sum.inr.injEq] at hc
    subst hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, not_or] at h1
    have hv : cellVal x i a = true := by
      cases h : cellVal x i a
      · exact absurd h h1.1.1
      · rfl
    exact ⟨rfl, hv, h2, h1.2⟩

/-- If `a` is valid and `cellColPtr x i a ∈ A`, then `probeRowTree m A ∅ a i` eliminates
`cellColPtr x i a` (which is distinct from `a`). -/
private theorem probeRowTree_valid_hit {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    {i : Fin m} {x : BitString (pointerBits m)} (hv : IsValidCol x a)
    (hmem : cellColPtr x i a ∈ A) :
    (probeRowTree m A ∅ a i).eval x = Sum.inl (cellColPtr x i a) := by
  simp only [probeRowTree, eval_bind, eval_readCellTree]
  have h1 : (!cellVal x i a || (cellColPtr x i a == a) ||
      decide (cellColPtr x i a ∈ (∅ : Finset (Fin (m + 1))))) = false := by
    simp [hv.all_true i, hv.colPtr_ne i]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hmem, eval_bind, eval_readValTree,
    hv.pointed_false i, eval_leaf]

/-- If `cellVal x i a = false` or `cellColPtr x i a ∈ A` or `cellColPtr x i a ∈ seen`, then
`probeRowTree` stops immediately with `Sum.inl`. -/
private theorem probeRowTree_isInl_of_stop {m : ℕ} {A seen : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} {i : Fin m} {x : BitString (pointerBits m)}
    (h : cellVal x i a = false ∨ cellColPtr x i a ∈ A ∨ cellColPtr x i a ∈ seen) :
    ∃ e, (probeRowTree m A seen a i).eval x = Sum.inl e := by
  cases hres : (probeRowTree m A seen a i).eval x with
  | inl e => exact ⟨e, rfl⟩
  | inr c =>
    obtain ⟨rfl, hv, hA, hS⟩ := probeRowTree_inr_spec hres
    rcases h with hf | hmA | hmS
    · exact Bool.noConfusion (hf.symm.trans hv)
    · exact absurd hmA hA
    · exact absurd hmS hS

end CellPrimitives

/-! ### Part A: Bounded-error Monte Carlo algorithm (`R_{1/3} = O(m log³ m)`, `D = Ω̃(R_{1/3}²)`) -/

section MonteCarlo

/-- Number of repetition blocks per round: `⌊log₂ (m + 1)⌋ + 3`. -/
private def mcReps (m : ℕ) : ℕ :=
  Nat.log 2 (m + 1) + 3

/-- Number of independent row samples drawn in a round with `r + 2` active columns. -/
private def mcSamples (m r : ℕ) : ℕ :=
  ((m + r) / (r + 1)) * mcReps m

private theorem mcSamples_mul_ge (m r : ℕ) :
    m * mcReps m ≤ mcSamples m r * (r + 1) := by
  unfold mcSamples
  have hq : m ≤ ((m + r) / (r + 1)) * (r + 1) := by
    have hmod := Nat.div_add_mod (m + r) (r + 1)
    have hlt : (m + r) % (r + 1) < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
    rw [Nat.mul_comm]
    omega
  calc m * mcReps m
      ≤ (((m + r) / (r + 1)) * (r + 1)) * mcReps m := Nat.mul_le_mul_right _ hq
    _ = ((m + r) / (r + 1)) * mcReps m * (r + 1) := by ring

/-- Coin-toss space for `r` remaining Monte Carlo elimination rounds on an `m × (m + 1)` grid. -/
private def MCCoins (m : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => (Fin (mcSamples m r) → Fin m) × MCCoins m r

private instance instFintypeMCCoins (m : ℕ) : (r : ℕ) → Fintype (MCCoins m r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
    letI := instFintypeMCCoins m r
    inferInstanceAs (Fintype ((Fin (mcSamples m r) → Fin m) × MCCoins m r))

private instance instNonemptyMCCoins (m : ℕ) [NeZero m] : (r : ℕ) → Nonempty (MCCoins m r)
  | 0 => ⟨()⟩
  | r + 1 =>
    letI := instNonemptyMCCoins m r
    inferInstanceAs (Nonempty ((Fin (mcSamples m r) → Fin m) × MCCoins m r))

private def mcCoinsEquiv (m r : ℕ) :
    MCCoins m (r + 1) ≃ (Fin (mcSamples m r) → Fin m) × MCCoins m r :=
  Equiv.refl _

/-- Probe `s` sampled rows of `a ∈ A` in order; stop at the first elimination, or eliminate `a`
if all `s` probes miss `A`. -/
private def mcProbeSeq (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1)) :
    {s : ℕ} → (Fin s → Fin m) → DecisionTree (Fin (pointerBits m)) (Finset (Fin (m + 1)))
  | 0, _ => .leaf (A.erase a)
  | _ + 1, rows =>
    (probeRowTree m A ∅ a (rows 0)).bind fun res =>
      match res with
      | Sum.inl e => .leaf (A.erase e)
      | Sum.inr _ => mcProbeSeq m A a (fun t => rows t.succ)

private theorem depth_mcProbeSeq_le (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1)) :
    ∀ {s : ℕ} (rows : Fin s → Fin m),
      (mcProbeSeq m A a rows).depth ≤ s * (cellBits m + 1)
  | 0, _ => by simp [mcProbeSeq]
  | s + 1, rows => by
    refine (depth_bind_le (d := s * (cellBits m + 1)) _ _ fun res => ?_).trans ?_
    · cases res with
      | inl e => exact Nat.zero_le (s * (cellBits m + 1))
      | inr _ => exact depth_mcProbeSeq_le m A a (fun t => rows t.succ)
    · have hp := depth_probeRowTree_le m A ∅ a (rows 0)
      rw [Nat.succ_mul]
      omega

private theorem card_eval_mcProbeSeq {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    (ha : a ∈ A) (x : BitString (pointerBits m)) :
    ∀ {s : ℕ} (rows : Fin s → Fin m),
      ((mcProbeSeq m A a rows).eval x).card = A.card - 1
  | 0, _ => by
    simp only [mcProbeSeq, eval_leaf, card_erase_of_mem ha]
  | s + 1, rows => by
    simp only [mcProbeSeq, eval_bind]
    cases h : (probeRowTree m A ∅ a (rows 0)).eval x with
    | inl e =>
      have he : e ∈ A := probeRowTree_inl_mem ha h
      simp only [eval_leaf, card_erase_of_mem he]
    | inr _ =>
      exact card_eval_mcProbeSeq ha x (fun t => rows t.succ)

/-- If `j*` is valid, `j* ∈ A`, and `a ≠ j*`, then `mcProbeSeq` never eliminates `j*`. -/
private theorem valid_mem_eval_mcProbeSeq_of_ne {m : ℕ} {A : Finset (Fin (m + 1))}
    {a jstar : Fin (m + 1)} {x : BitString (pointerBits m)}
    (hv : IsValidCol x jstar) (hjA : jstar ∈ A) (hne : a ≠ jstar) :
    ∀ {s : ℕ} (rows : Fin s → Fin m), jstar ∈ (mcProbeSeq m A a rows).eval x
  | 0, _ => by
    simp only [mcProbeSeq, eval_leaf, mem_erase]
    exact ⟨Ne.symm hne, hjA⟩
  | s + 1, rows => by
    simp only [mcProbeSeq, eval_bind]
    cases h : (probeRowTree m A ∅ a (rows 0)).eval x with
    | inl e =>
      have hne_e : jstar ≠ e := fun heq =>
        probeRowTree_inl_not_valid (by simp) (heq ▸ h) hv
      simp only [eval_leaf, mem_erase]
      exact ⟨hne_e, hjA⟩
    | inr _ =>
      exact valid_mem_eval_mcProbeSeq_of_ne hv hjA hne (fun t => rows t.succ)

/-- If `a` is valid and `a ∈ A`, then `a` is eliminated by `mcProbeSeq` only if every sampled row
`rows t` points outside `A.erase a`. -/
private theorem valid_not_mem_eval_mcProbeSeq_imp {m : ℕ} {A : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} {x : BitString (pointerBits m)} (hv : IsValidCol x a) (ha : a ∈ A) :
    ∀ {s : ℕ} (rows : Fin s → Fin m),
      a ∉ (mcProbeSeq m A a rows).eval x →
        ∀ t : Fin s, cellColPtr x (rows t) a ∉ A.erase a
  | 0, _, _, t => t.elim0
  | s + 1, rows, hnot, t => by
    simp only [mcProbeSeq, eval_bind] at hnot
    have hmiss0 : cellColPtr x (rows 0) a ∉ A.erase a := by
      intro hmem
      have hmemA : cellColPtr x (rows 0) a ∈ A := (mem_erase.1 hmem).2
      have hhit := probeRowTree_valid_hit hv hmemA
      rw [hhit] at hnot
      simp only [eval_leaf, mem_erase] at hnot
      exact hnot ⟨Ne.symm (hv.colPtr_ne (rows 0)), ha⟩
    have hinr : ∃ c, (probeRowTree m A ∅ a (rows 0)).eval x = Sum.inr c := by
      cases h : (probeRowTree m A ∅ a (rows 0)).eval x with
      | inl e =>
        exfalso
        have hne : e ≠ a := fun heq =>
          probeRowTree_inl_not_valid (by simp) (heq ▸ h) hv
        rw [h] at hnot
        simp only [eval_leaf, mem_erase] at hnot
        exact hnot ⟨Ne.symm hne, ha⟩
      | inr c => exact ⟨c, rfl⟩
    obtain ⟨c, hc⟩ := hinr
    rw [hc] at hnot
    refine Fin.cases hmiss0 (fun t' => ?_) t
    exact valid_not_mem_eval_mcProbeSeq_imp hv ha (fun u => rows u.succ) hnot t'

/-- Run `r` Monte Carlo elimination rounds on active set `A` (`|A| = r + 1`), then deterministically
verify the last surviving column. -/
private def mcRun (m : ℕ) : (r : ℕ) → Finset (Fin (m + 1)) → MCCoins m r →
    DecisionTree (Fin (pointerBits m)) Bool
  | 0, A, _ =>
    if hA : A.Nonempty then verifyColTree m (A.min' hA) else .leaf false
  | r + 1, A, (rows, tail) =>
    if hA : A.Nonempty then
      (mcProbeSeq m A (A.min' hA) rows).bind fun A' => mcRun m r A' tail
    else
      .leaf false

/-- The deterministic tree of `mcPointerAlg` for fixed coin tosses `coins : MCCoins m m`. -/
private def mcTree (m : ℕ) (coins : MCCoins m m) : DecisionTree (Fin (pointerBits m)) Bool :=
  mcRun m m Finset.univ coins

private theorem depth_mcRun_le (m : ℕ) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))) (coins : MCCoins m r),
      (mcRun m r A coins).depth ≤
        (m + ∑ k ∈ Finset.range r, mcSamples m k) * (cellBits m + 1)
  | 0, A, _ => by
    simp only [mcRun, range_zero, sum_empty, add_zero]
    split_ifs
    · exact depth_verifyColTree_le m _
    · simp
  | r + 1, A, (rows, tail) => by
    simp only [mcRun]
    split_ifs with hA
    · refine (depth_bind_le _ _ fun A' => depth_mcRun_le m r A' tail).trans ?_
      have hseq := depth_mcProbeSeq_le m A (A.min' hA) rows
      rw [Finset.sum_range_succ]
      have hmul : (m + (∑ k ∈ Finset.range r, mcSamples m k + mcSamples m r)) *
          (cellBits m + 1) =
          mcSamples m r * (cellBits m + 1) +
            (m + ∑ k ∈ Finset.range r, mcSamples m k) * (cellBits m + 1) := by ring
      omega
    · simp

/-- `mcRun` has zero false positives: on any `0`-input, it always outputs `false`. -/
private theorem eval_mcRun_eq_false {m : ℕ} {x : BitString (pointerBits m)}
    (hx : pointerFn m x = false) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))) (coins : MCCoins m r),
      (mcRun m r A coins).eval x = false
  | 0, A, _ => by
    simp only [mcRun]
    split_ifs with hA
    · rw [eval_verifyColTree]
      have hnv : ¬ IsValidCol x (A.min' hA) := fun hv =>
        Bool.noConfusion (hx.symm.trans ((pointerFn_eq_true_iff x).2 ⟨_, hv⟩))
      simp [hnv]
    · rfl
  | r + 1, A, (rows, tail) => by
    simp only [mcRun]
    split_ifs with hA
    · simp only [eval_bind]
      exact eval_mcRun_eq_false hx r _ tail
    · rfl

/-- Single-round fraction of bad row samples when `a` is valid and `|A| = r + 2`. -/
private theorem card_bad_mcRows_le {m r : ℕ} (hm : 0 < m) {A : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} {x : BitString (pointerBits m)}
    (hv : IsValidCol x a) (ha : a ∈ A) (hcard : A.card = r + 2) :
    ((Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
        a ∉ (mcProbeSeq m A a rows).eval x).card : ℝ) /
      (Fintype.card (Fin (mcSamples m r) → Fin m) : ℝ) ≤
      (1 / 2 : ℝ) ^ mcReps m := by
  let miss : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m => cellColPtr x i a ∉ A.erase a
  let hit : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m => cellColPtr x i a ∈ A.erase a
  -- `cellColPtr x · a` maps `Fin m` bijectively onto `univ.erase a`.
  have himg_sub : (Finset.univ.image fun i : Fin m => cellColPtr x i a) ⊆ Finset.univ.erase a :=
    Finset.image_subset_iff.2 fun i _ => mem_erase.2 ⟨hv.colPtr_ne i, mem_univ _⟩
  have himg_card : (Finset.univ.image fun i : Fin m => cellColPtr x i a).card =
      (Finset.univ.erase a).card := by
    rw [Finset.card_image_of_injective _ hv.colPtr_inj, card_erase_of_mem (mem_univ a)]
    simp
  have himg_eq : (Finset.univ.image fun i : Fin m => cellColPtr x i a) = Finset.univ.erase a :=
    Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
  have hhit_img : hit.image (fun i : Fin m => cellColPtr x i a) = A.erase a := by
    ext c
    simp only [hit, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hc
      have hc_univ : c ∈ Finset.univ.erase a :=
        mem_erase.2 ⟨(mem_erase.1 hc).1, mem_univ _⟩
      rw [← himg_eq, mem_image] at hc_univ
      obtain ⟨i, -, rfl⟩ := hc_univ
      exact ⟨i, hc, rfl⟩
  have hhit_card : hit.card = r + 1 := by
    have h1 := Finset.card_image_of_injective hit hv.colPtr_inj
    rw [hhit_img, card_erase_of_mem ha, hcard] at h1
    omega
  have hmiss_card : miss.card = m - (r + 1) := by
    have hdisj : Disjoint miss hit := Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2
    have hunion : miss ∪ hit = Finset.univ := by
      ext i
      simp only [miss, hit, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact (em (cellColPtr x i a ∈ A.erase a)).symm
    have hsum : miss.card + hit.card = m := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    omega
  have hrm : r + 1 ≤ m := by
    have : A.card ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
    omega
  -- Every bad `rows` maps `Fin (mcSamples m r)` into `miss`.
  have hsub : (Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
        a ∉ (mcProbeSeq m A a rows).eval x) ⊆
      Fintype.piFinset (fun _ : Fin (mcSamples m r) => miss) := by
    intro rows hrows
    rw [Fintype.mem_piFinset]
    intro t
    exact mem_filter.2 ⟨mem_univ _,
      valid_not_mem_eval_mcProbeSeq_imp hv ha rows (mem_filter.1 hrows).2 t⟩
  have hcard_le : (Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
        a ∉ (mcProbeSeq m A a rows).eval x).card ≤ miss.card ^ mcSamples m r := by
    calc _ ≤ (Fintype.piFinset (fun _ : Fin (mcSamples m r) => miss)).card :=
          card_le_card hsub
      _ = miss.card ^ mcSamples m r := by simp [Fintype.card_piFinset]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have htot : (Fintype.card (Fin (mcSamples m r) → Fin m) : ℝ) = (m : ℝ) ^ mcSamples m r := by
    simp
  rw [htot]
  have hfrac : ((miss.card : ℝ) / (m : ℝ)) = 1 - ((r + 1 : ℝ) / (m : ℝ)) := by
    rw [hmiss_card, Nat.cast_sub hrm]
    push_cast
    field_simp
  have h1 : ((Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
        a ∉ (mcProbeSeq m A a rows).eval x).card : ℝ) / (m : ℝ) ^ mcSamples m r ≤
      (1 - ((r + 1 : ℝ) / (m : ℝ))) ^ mcSamples m r := by
    rw [← hfrac, div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hbase_nonneg : 0 ≤ 1 - ((r + 1 : ℝ) / (m : ℝ)) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact_mod_cast hrm
  have hbase_exp : 1 - ((r + 1 : ℝ) / (m : ℝ)) ≤ Real.exp (-((r + 1 : ℝ) / (m : ℝ))) := by
    linarith [Real.add_one_le_exp (-((r + 1 : ℝ) / (m : ℝ)))]
  have hexp_pow : (1 - ((r + 1 : ℝ) / (m : ℝ))) ^ mcSamples m r ≤
      Real.exp (-((mcSamples m r : ℝ) * ((r + 1 : ℝ) / (m : ℝ)))) := by
    calc (1 - ((r + 1 : ℝ) / (m : ℝ))) ^ mcSamples m r
        ≤ (Real.exp (-((r + 1 : ℝ) / (m : ℝ)))) ^ mcSamples m r :=
          pow_le_pow_left₀ hbase_nonneg hbase_exp _
      _ = Real.exp ((mcSamples m r : ℝ) * (-((r + 1 : ℝ) / (m : ℝ)))) := by
          rw [← Real.exp_natCast_mul]
      _ = Real.exp (-((mcSamples m r : ℝ) * ((r + 1 : ℝ) / (m : ℝ)))) := by ring_nf
  have hmul_ge : (mcReps m : ℝ) ≤ (mcSamples m r : ℝ) * ((r + 1 : ℝ) / (m : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hm_pos]
    have hnat : mcReps m * m ≤ mcSamples m r * (r + 1) := by
      rw [Nat.mul_comm]
      exact mcSamples_mul_ge m r
    exact_mod_cast hnat
  have hexp_le : Real.exp (-((mcSamples m r : ℝ) * ((r + 1 : ℝ) / (m : ℝ)))) ≤
      Real.exp (-(mcReps m : ℝ)) :=
    Real.exp_le_exp.2 (neg_le_neg hmul_ge)
  have hexp_half : Real.exp (-(mcReps m : ℝ)) ≤ (1 / 2 : ℝ) ^ mcReps m := by
    rw [Real.exp_neg, show (mcReps m : ℝ) = (mcReps m : ℕ) * (1 : ℝ) by ring,
      Real.exp_natCast_mul, ← inv_pow]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) h2e
    exact pow_le_pow_left₀ (by positivity) hinv _
  exact h1.trans (hexp_pow.trans (hexp_le.trans hexp_half))

/-- Union bound over `r` Monte Carlo rounds: if `j*` is valid and `j* ∈ A` with `|A| = r + 1`,
then `mcRun m r A coins` errs with probability at most `r * (1 / 2) ^ mcReps m`. -/
private theorem error_mcRun_le {m : ℕ} (hm : 0 < m) {x : BitString (pointerBits m)}
    {jstar : Fin (m + 1)} (hv : IsValidCol x jstar) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))), jstar ∈ A → A.card = r + 1 →
      𝔼 (coins : MCCoins m r), (if (mcRun m r A coins).eval x = true then (0 : ℝ) else 1) ≤
        (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m
  | 0, A, hjA, hcard => by
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have hA : A.Nonempty := ⟨jstar, hjA⟩
    have heq : A.min' hA = jstar := by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
      have h1 : jstar = c := mem_singleton.1 (hc ▸ hjA)
      have h2 : A.min' hA = c := mem_singleton.1 (hc ▸ min'_mem A hA)
      exact h2.trans h1.symm
    have h0 : ∀ coins : MCCoins m 0,
        (if (mcRun m 0 A coins).eval x = true then (0 : ℝ) else 1) = 0 := by
      intro coins
      simp only [mcRun, hA, ↓reduceDIte, heq, eval_verifyColTree, hv, decide_true, ↓reduceIte]
    simp_rw [h0]
    rw [Fintype.expect_const]
    simp
  | r + 1, A, hjA, hcard => by
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have hA : A.Nonempty := ⟨jstar, hjA⟩
    have hprod : 𝔼 (coins : MCCoins m (r + 1)),
        (if (mcRun m (r + 1) A coins).eval x = true then (0 : ℝ) else 1) =
        𝔼 (rows : Fin (mcSamples m r) → Fin m),
          𝔼 (tail : MCCoins m r),
            (if (mcRun m r ((mcProbeSeq m A (A.min' hA) rows).eval x) tail).eval x = true
              then (0 : ℝ) else 1) := by
      rw [Fintype.expect_equiv (mcCoinsEquiv m r) _
        (fun p => if (mcRun m (r + 1) A ((mcCoinsEquiv m r).symm p)).eval x = true
          then (0 : ℝ) else 1)
        (fun c => by rw [Equiv.symm_apply_apply]), ← univ_product_univ, expect_product]
      refine Finset.expect_congr rfl fun rows _ => Finset.expect_congr rfl fun tail _ => ?_
      change (if (mcRun m (r + 1) A (rows, tail)).eval x = true then (0 : ℝ) else 1) = _
      simp only [mcRun, hA, ↓reduceDIte, eval_bind]
    rw [hprod]
    have hstep : ∀ rows : Fin (mcSamples m r) → Fin m,
        𝔼 (tail : MCCoins m r),
          (if (mcRun m r ((mcProbeSeq m A (A.min' hA) rows).eval x) tail).eval x = true
            then (0 : ℝ) else 1) ≤
          (if jstar ∉ (mcProbeSeq m A (A.min' hA) rows).eval x then (1 : ℝ) else 0) +
            (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by
      intro rows
      by_cases hmem : jstar ∈ (mcProbeSeq m A (A.min' hA) rows).eval x
      · simp only [hmem, not_true_eq_false, ↓reduceIte, zero_add]
        have hcard' : ((mcProbeSeq m A (A.min' hA) rows).eval x).card = r + 1 := by
          rw [card_eval_mcProbeSeq (min'_mem A hA) x rows, hcard]
          omega
        exact error_mcRun_le hm hv r _ hmem hcard'
      · simp only [hmem, not_false_eq_true, ↓reduceIte]
        have hle1 : 𝔼 (tail : MCCoins m r),
            (if (mcRun m r ((mcProbeSeq m A (A.min' hA) rows).eval x) tail).eval x = true
              then (0 : ℝ) else 1) ≤ 1 := by
          calc _ ≤ 𝔼 (_ : MCCoins m r), (1 : ℝ) :=
                Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
            _ = 1 := Fintype.expect_const _
        have hnonneg : (0 : ℝ) ≤ (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by positivity
        linarith
    have hexp_le : 𝔼 (rows : Fin (mcSamples m r) → Fin m),
        𝔼 (tail : MCCoins m r),
          (if (mcRun m r ((mcProbeSeq m A (A.min' hA) rows).eval x) tail).eval x = true
            then (0 : ℝ) else 1) ≤
        (𝔼 (rows : Fin (mcSamples m r) → Fin m),
          if jstar ∉ (mcProbeSeq m A (A.min' hA) rows).eval x then (1 : ℝ) else 0) +
        (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by
      calc _ ≤ 𝔼 (rows : Fin (mcSamples m r) → Fin m),
            ((if jstar ∉ (mcProbeSeq m A (A.min' hA) rows).eval x then (1 : ℝ) else 0) +
              (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m) :=
            Finset.expect_le_expect fun rows _ => hstep rows
        _ = _ := by rw [expect_add_distrib, Fintype.expect_const]
    have hbad : (𝔼 (rows : Fin (mcSamples m r) → Fin m),
          if jstar ∉ (mcProbeSeq m A (A.min' hA) rows).eval x then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ mcReps m := by
      by_cases hmin : A.min' hA = jstar
      · rw [hmin, Fintype.expect_eq_sum_div_card]
        have hsum : (∑ rows : Fin (mcSamples m r) → Fin m,
            if jstar ∉ (mcProbeSeq m A jstar rows).eval x then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
              jstar ∉ (mcProbeSeq m A jstar rows).eval x).card : ℝ) := by
          rw [Finset.sum_boole]
        rw [hsum]
        exact card_bad_mcRows_le hm hv hjA hcard
      · have hzero : ∀ rows : Fin (mcSamples m r) → Fin m,
            (if jstar ∉ (mcProbeSeq m A (A.min' hA) rows).eval x then (1 : ℝ) else 0) = 0 := by
          intro rows
          simp [valid_mem_eval_mcProbeSeq_of_ne hv hjA hmin rows]
        simp_rw [hzero]
        rw [Fintype.expect_const]
        positivity
    calc _ ≤ (1 / 2 : ℝ) ^ mcReps m + (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by linarith
      _ = ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by push_cast; ring

/-- The bounded-error (one-sided) Monte Carlo randomized decision tree for `pointerFn m` (`m ≥ 1`).
-/
noncomputable def mcPointerAlg (m : ℕ) (hm : 0 < m) :
    RandomizedDecisionTree (Fin (pointerBits m)) Bool :=
  haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  uniformMixture (mcTree m)

/-- `mcPointerAlg m hm` computes `pointerFn m` with error at most `1 / 3` (in fact `≤ 1 / 4`, with
zero false positives). -/
theorem mcPointerAlg_computes (m : ℕ) (hm : 0 < m) :
    (mcPointerAlg m hm).Computes (1 / 3 : ℝ) (pointerFn m) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro x
  unfold mcPointerAlg
  rw [errorProb_uniformMixture]
  cases hx : pointerFn m x with
  | false =>
    have hempty : (Finset.univ.filter fun c : MCCoins m m => (mcTree m c).eval x ≠ false) = ∅ := by
      ext c
      simp [mcTree, eval_mcRun_eq_false hx]
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    norm_num
  | true =>
    obtain ⟨jstar, hv⟩ := (pointerFn_eq_true_iff x).1 hx
    have hrew : ((Finset.univ.filter fun c : MCCoins m m => (mcTree m c).eval x ≠ true).card : ℝ) /
        (Fintype.card (MCCoins m m) : ℝ) =
        𝔼 (c : MCCoins m m), (if (mcTree m c).eval x = true then (0 : ℝ) else 1) := by
      rw [Fintype.expect_eq_sum_div_card]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : (mcTree m c).eval x = true <;> simp [h]
    rw [hrew]
    have hcard : (Finset.univ : Finset (Fin (m + 1))).card = m + 1 := by simp
    have hbd : 𝔼 (c : MCCoins m m), (if (mcTree m c).eval x = true then (0 : ℝ) else 1) ≤
        (m : ℝ) * (1 / 2 : ℝ) ^ mcReps m :=
      error_mcRun_le hm hv m Finset.univ (mem_univ jstar) hcard
    have hpow_ge : (m + 1 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m + 1)
    have h2reps : (4 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ mcReps m := by
      unfold mcReps
      have hsplit : (2 : ℝ) ^ (Nat.log 2 (m + 1) + 3) =
          4 * (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
        rw [show Nat.log 2 (m + 1) + 3 = (Nat.log 2 (m + 1) + 1) + 2 by omega, pow_add]
        ring
      linarith
    have h14 : (m : ℝ) * (1 / 2 : ℝ) ^ mcReps m ≤ 1 / 4 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

/-- Harmonic-series upper bound `∑_{k=0}^{m-1} 1 / (k + 1) ≤ 1 + Real.log m` for `m ≥ 1`. -/
private theorem sum_inv_succ_le_one_add_log :
    ∀ {m : ℕ}, 0 < m →
      ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (m : ℝ)
  | 0, hm => absurd hm (lt_irrefl 0)
  | 1, _ => by simp
  | m + 2, _ => by
    rw [Finset.sum_range_succ]
    have ih := sum_inv_succ_le_one_add_log (m := m + 1) (Nat.succ_pos m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : (1 : ℝ) / ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) := by
      have hdiv_pos : (0 : ℝ) < ((m : ℝ) + 2) / ((m : ℝ) + 1) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos hdiv_pos
      rw [Real.log_div hm2_pos.ne' hm1_pos.ne', inv_div] at hlog
      have hsub : 1 - ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 / ((m : ℝ) + 2) := by
        field_simp
        ring
      linarith
    push_cast at ih ⊢
    have h12 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h12]
    linarith

/-- **Near-linear bounded-error randomized query upper bound** on `pointerFn m`:
`R_{1/3}(pointerFn m) ≤ (m * (2 + Real.log m) * (Nat.log 2 (m + 1) + 3) + m) * (cellBits m + 1)`
for every `m ≥ 1`. -/
theorem randomizedComplexity_pointerFn_le {m : ℕ} (hm : 0 < m) :
    (randomizedComplexity (1 / 3 : ℝ≥0) (pointerFn m) : ℝ) ≤
      ((m : ℝ) * (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) + (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hcomp : (mcPointerAlg m hm).Computes (1 / 3 : ℝ≥0) (pointerFn m) := by
    simpa using mcPointerAlg_computes m hm
  have hle_depth : randomizedComplexity (1 / 3 : ℝ≥0) (pointerFn m) ≤
      (mcPointerAlg m hm).depth :=
    randomizedComplexity_le_depth hcomp
  have hdepth : (mcPointerAlg m hm).depth ≤
      (m + ∑ k ∈ Finset.range m, mcSamples m k) * (cellBits m + 1) := by
    rw [RandomizedDecisionTree.depth_le_iff]
    intro t ht
    obtain ⟨c, rfl⟩ := exists_eq_of_mem_support_uniformMixture ht
    exact depth_mcRun_le m m Finset.univ c
  have hnat : randomizedComplexity (1 / 3 : ℝ≥0) (pointerFn m) ≤
      (m + ∑ k ∈ Finset.range m, mcSamples m k) * (cellBits m + 1) :=
    hle_depth.trans hdepth
  have hsum_samples : (∑ k ∈ Finset.range m, (mcSamples m k : ℝ)) ≤
      (m : ℝ) * (2 + Real.log (m : ℝ)) * (mcReps m : ℝ) := by
    have hterm : ∀ k ∈ Finset.range m,
        (mcSamples m k : ℝ) ≤ ((m : ℝ) / ((k : ℝ) + 1) + 1) * (mcReps m : ℝ) := by
      intro k _
      unfold mcSamples
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hdiv : (((m + k) / (k + 1) : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have halg : ((m + k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) / ((k : ℝ) + 1) + 1 := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        push_cast
        rw [div_le_iff₀ hkpos]
        field_simp
        linarith
      exact hdiv.trans halg
    calc (∑ k ∈ Finset.range m, (mcSamples m k : ℝ))
        ≤ ∑ k ∈ Finset.range m, ((m : ℝ) / ((k : ℝ) + 1) + 1) * (mcReps m : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range m, ((m : ℝ) / ((k : ℝ) + 1) + 1)) * (mcReps m : ℝ) := by
          rw [Finset.sum_mul]
      _ = ((m : ℝ) * (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) + (m : ℝ)) *
            (mcReps m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one,
            Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ((m : ℝ) * (1 + Real.log (m : ℝ)) + (m : ℝ)) * (mcReps m : ℝ) := by
          have hharm := sum_inv_succ_le_one_add_log hm
          have h1 : (m : ℝ) * (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) ≤
              (m : ℝ) * (1 + Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg m)
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (m : ℝ) * (2 + Real.log (m : ℝ)) * (mcReps m : ℝ) := by ring
  have hreal : (randomizedComplexity (1 / 3 : ℝ≥0) (pointerFn m) : ℝ) ≤
      ((m : ℝ) + ∑ k ∈ Finset.range m, (mcSamples m k : ℝ)) * ((cellBits m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine hreal.trans ?_
  have hcb_nonneg : (0 : ℝ) ≤ ((cellBits m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by unfold mcReps at hsum_samples; linarith) hcb_nonneg

end MonteCarlo

/-! ### Part B: Zero-error Las Vegas algorithm (`R₀ = O(m^{3/2} log m) = Õ(D^{3/4})`) -/

section LasVegasCombinatorics

/-- Uniformity of `π ↦ (fun i => π.symm (f i))` over `Equiv.Perm (Fin m)` for any `k`-element
embedding `f : Fin k ↪ Fin m`: every embedding `g : Fin k ↪ Fin m` is attained by the exact same
number of permutations. -/
private theorem card_perm_symm_comp_eq {m k : ℕ} (f g₁ g₂ : Fin k ↪ Fin m) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ i : Fin k, π.symm (f i) = g₁ i).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ i : Fin k, π.symm (f i) = g₂ i).card := by
  classical
  -- Extend `g₁ i ↦ g₂ i` to a permutation `σ : Equiv.Perm (Fin m)`.
  let R₁ : Finset (Fin m) := Finset.univ.image g₁
  let R₂ : Finset (Fin m) := Finset.univ.image g₂
  have hR₁ : R₁.card = k := by
    rw [Finset.card_image_of_injective _ g₁.injective, card_univ, Fintype.card_fin]
  have hR₂ : R₂.card = k := by
    rw [Finset.card_image_of_injective _ g₂.injective, card_univ, Fintype.card_fin]
  have hcomp_card : Fintype.card {x : Fin m // x ∉ R₁} = Fintype.card {x : Fin m // x ∉ R₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hR₁, hR₂]
  let eComp : {x : Fin m // x ∉ R₁} ≃ {x : Fin m // x ∉ R₂} := Fintype.equivOfCardEq hcomp_card
  let eImg : {x : Fin m // x ∈ R₁} ≃ {x : Fin m // x ∈ R₂} :=
    { toFun := fun x =>
        ⟨g₂ (Classical.choose (mem_image.1 x.property)),
          mem_image.2 ⟨_, mem_univ _, rfl⟩⟩
      invFun := fun y =>
        ⟨g₁ (Classical.choose (mem_image.1 y.property)),
          mem_image.2 ⟨_, mem_univ _, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        set i := Classical.choose (mem_image.1 hx)
        have hi : g₁ i = x := (Classical.choose_spec (mem_image.1 hx)).2
        set j := Classical.choose (mem_image.1 (mem_image.2 ⟨i, mem_univ i, rfl⟩ : g₂ i ∈ R₂))
        have hj : g₂ j = g₂ i :=
          (Classical.choose_spec (mem_image.1 (mem_image.2 ⟨i, mem_univ i, rfl⟩ : g₂ i ∈ R₂))).2
        have hji : j = i := g₂.injective hj
        exact (congrArg g₁ hji).trans hi
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        set j := Classical.choose (mem_image.1 hy)
        have hj : g₂ j = y := (Classical.choose_spec (mem_image.1 hy)).2
        set i := Classical.choose (mem_image.1 (mem_image.2 ⟨j, mem_univ j, rfl⟩ : g₁ j ∈ R₁))
        have hi : g₁ i = g₁ j :=
          (Classical.choose_spec (mem_image.1 (mem_image.2 ⟨j, mem_univ j, rfl⟩ : g₁ j ∈ R₁))).2
        have hij : i = j := g₁.injective hi
        exact (congrArg g₂ hij).trans hj }
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (fun x : Fin m => x ∈ R₁)).symm.trans
      ((eImg.sumCongr eComp).trans (Equiv.sumCompl (fun x : Fin m => x ∈ R₂)))
  have hσ_map : ∀ i : Fin k, σ (g₁ i) = g₂ i := by
    intro i
    have hmem : g₁ i ∈ R₁ := mem_image.2 ⟨i, mem_univ i, rfl⟩
    simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, eImg, Equiv.coe_fn_mk]
    congr 1
    exact g₁.injective (Classical.choose_spec (mem_image.1 hmem)).2
  refine Finset.card_bij (fun π _ => π * σ.symm) ?_ ?_ ?_
  · intro π hπ
    rw [mem_filter] at hπ ⊢
    refine ⟨mem_univ _, fun i => ?_⟩
    have hsymm : (π * σ.symm).symm (f i) = σ (π.symm (f i)) := by
      simp [Equiv.Perm.mul_def]
    rw [hsymm, hπ.2 i, hσ_map i]
  · intro π₁ _ π₂ _ h
    exact mul_right_cancel h
  · intro τ hτ
    rw [mem_filter] at hτ
    refine ⟨τ * σ, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, ?_⟩
    · have hsymm : (τ * σ).symm (f i) = σ.symm (τ.symm (f i)) := by
        simp [Equiv.Perm.mul_def]
      rw [hsymm, hτ.2 i, ← hσ_map i, Equiv.symm_apply_apply]
    · ext x
      simp [Equiv.Perm.mul_def]

/-- Probability that `π.symm` maps a `k`-element embedding `f : Fin k ↪ Fin m` into `< t`:
`(t.descFactorial k : ℝ) / (m.descFactorial k : ℝ)`. -/
private theorem expect_perm_emb_lt {m k t : ℕ} (ht : t ≤ m) (hkm : k ≤ m) (f : Fin k ↪ Fin m) :
    𝔼 (π : Equiv.Perm (Fin m)),
      (if ∀ i : Fin k, (π.symm (f i)).val < t then (1 : ℝ) else 0) =
      (t.descFactorial k : ℝ) / (m.descFactorial k : ℝ) := by
  classical
  let φ : Equiv.Perm (Fin m) → (Fin k ↪ Fin m) := fun π => f.trans π.symm.toEmbedding
  let T : Finset (Fin k ↪ Fin m) := Finset.univ.filter fun g => ∀ i : Fin k, (g i).val < t
  -- Every fiber of `φ` has the exact same size `c`.
  have hne_emb : Nonempty (Fin k ↪ Fin m) :=
    ⟨⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩⟩
  obtain ⟨g₀⟩ := hne_emb
  let c : ℕ := (Finset.univ.filter fun π : Equiv.Perm (Fin m) => φ π = g₀).card
  have hfiber : ∀ g : Fin k ↪ Fin m,
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => φ π = g).card = c := by
    intro g
    have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin m) => φ π = g) =
        Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ i : Fin k, π.symm (f i) = g i := by
      ext π; simp [φ, Function.Embedding.ext_iff]
    have h2 : (Finset.univ.filter fun π : Equiv.Perm (Fin m) => φ π = g₀) =
        Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ i : Fin k, π.symm (f i) = g₀ i := by
      ext π; simp [φ, Function.Embedding.ext_iff]
    rw [h1, card_perm_symm_comp_eq f g g₀, ← h2]
  have htot : Fintype.card (Equiv.Perm (Fin m)) = Fintype.card (Fin k ↪ Fin m) * c := by
    have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := (Finset.univ : Finset (Fin k ↪ Fin m))) (g := φ)
    simp only [mem_univ, filter_true, card_univ] at hfib_sum
    rw [← hfib_sum]
    calc (∑ g : Fin k ↪ Fin m, (Finset.univ.filter fun π => φ π = g).card)
        = ∑ _g : Fin k ↪ Fin m, c := Finset.sum_congr rfl fun g _ => hfiber g
      _ = Fintype.card (Fin k ↪ Fin m) * c := by simp
  have hhit : (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
      ∀ i : Fin k, (π.symm (f i)).val < t).card = T.card * c := by
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∀ i : Fin k, (π.symm (f i)).val < t) =
        Finset.univ.filter fun π : Equiv.Perm (Fin m) => φ π ∈ T := by
      ext π; simp [φ, T]
    rw [hfilt, ← Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := T) (g := φ)]
    calc (∑ g ∈ T, (Finset.univ.filter fun π => φ π = g).card)
        = ∑ _g ∈ T, c := Finset.sum_congr rfl fun g _ => hfiber g
      _ = T.card * c := by simp
  have hTcard : T.card = t.descFactorial k := by
    have heq : T.card = Fintype.card (Fin k ↪ Fin t) := by
      rw [← card_univ]
      refine Finset.card_bij (fun g hg =>
          ⟨fun i => ⟨(g i).val, (mem_filter.1 hg).2 i⟩,
            fun i₁ i₂ h => g.injective (Fin.ext (Fin.mk.inj h))⟩) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro g₁ _ g₂ _ h
        ext i
        have := congrArg (fun e : Fin k ↪ Fin t => (e i).val) h
        exact this
      · intro e _
        refine ⟨⟨fun i => ⟨(e i).val, lt_of_lt_of_le (e i).isLt ht⟩,
          fun i₁ i₂ h => e.injective (Fin.ext (Fin.mk.inj h))⟩, ?_, ?_⟩
        · exact mem_filter.2 ⟨mem_univ _, fun i => (e i).isLt⟩
        · ext i; rfl
    rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hMcard : Fintype.card (Fin k ↪ Fin m) = m.descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
    rw [htot] at hperm_pos
    exact Nat.cast_pos.2 (Nat.pos_of_mul_pos_left hperm_pos)
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ π : Equiv.Perm (Fin m),
      if ∀ i : Fin k, (π.symm (f i)).val < t then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∀ i : Fin k, (π.symm (f i)).val < t).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum, hhit, htot, hTcard, hMcard]
  push_cast
  rw [mul_div_mul_right _ _ hc_pos.ne']

/-- First-hit symmetry in a uniformly random permutation: for `g ∉ B`, the probability that `g`
appears before every element of `B` is `1 / (B.card + 1)`. -/
private theorem expect_perm_before_set {m : ℕ} {B : Finset (Fin m)} {g : Fin m} (hg : g ∉ B) :
    𝔼 (π : Equiv.Perm (Fin m)),
      (if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) =
      1 / ((B.card : ℝ) + 1) := by
  let S : Finset (Fin m) := insert g B
  have hScard : S.card = B.card + 1 := card_insert_of_notMem hg
  have hpart : ∀ s ∈ S,
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ y ∈ S, π.symm s ≤ π.symm y).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ y ∈ S, π.symm g ≤ π.symm y).card := by
    intro s hs
    refine Finset.card_bij (fun π _ => Equiv.swap g s * π) ?_ ?_ ?_
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, fun y hy => ?_⟩
      have h1 : (Equiv.swap g s * π).symm g = π.symm s := by
        simp [Equiv.Perm.mul_def]
      have h2 : (Equiv.swap g s * π).symm y = π.symm (Equiv.swap g s y) := by
        simp [Equiv.Perm.mul_def]
      rw [h1, h2]
      have hmem : Equiv.swap g s y ∈ S := by
        by_cases hyg : y = g
        · subst hyg; simp [hs]
        · by_cases hys : y = s
          · subst hys; simp [S]
          · rw [Equiv.swap_apply_of_ne_of_ne hyg hys]; exact hy
      exact hπ.2 _ hmem
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      rw [mem_filter] at hτ
      refine ⟨Equiv.swap g s * τ, mem_filter.2 ⟨mem_univ _, fun y hy => ?_⟩, ?_⟩
      · have h1 : (Equiv.swap g s * τ).symm s = τ.symm g := by
          simp [Equiv.Perm.mul_def]
        have h2 : (Equiv.swap g s * τ).symm y = τ.symm (Equiv.swap g s y) := by
          simp [Equiv.Perm.mul_def]
        rw [h1, h2]
        have hmem : Equiv.swap g s y ∈ S := by
          by_cases hyg : y = g
          · subst hyg; simp [hs]
          · by_cases hys : y = s
            · subst hys; simp [S]
            · rw [Equiv.swap_apply_of_ne_of_ne hyg hys]; exact hy
        exact hτ.2 _ hmem
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  -- Every permutation attains a unique minimum of `π.symm` on the nonempty set `S`.
  have hS_ne : S.Nonempty := ⟨g, mem_insert_self g B⟩
  have htot : Fintype.card (Equiv.Perm (Fin m)) =
      S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∀ y ∈ S, π.symm g ≤ π.symm y).card := by
    have hdisj : Set.PairwiseDisjoint (S : Set (Fin m))
        (fun s => Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∀ y ∈ S, π.symm s ≤ π.symm y) := by
      intro s₁ hs₁ s₂ hs₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      have hle1 := (mem_filter.1 h1).2 s₂ hs₂
      have hle2 := (mem_filter.1 h2).2 s₁ hs₁
      exact hne (π.symm.injective (le_antisymm hle1 hle2))
    have hunion : S.biUnion (fun s => Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∀ y ∈ S, π.symm s ≤ π.symm y) = Finset.univ := by
      ext π
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨s, hs, hmin⟩ := S.exists_min_image (fun y => π.symm y) hS_ne
      exact ⟨s, hs, hmin⟩
    calc Fintype.card (Equiv.Perm (Fin m))
        = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := (card_univ).symm
      _ = (S.biUnion (fun s => Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∀ y ∈ S, π.symm s ≤ π.symm y)).card := by rw [hunion]
      _ = ∑ s ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∀ y ∈ S, π.symm s ≤ π.symm y).card := card_biUnion hdisj
      _ = ∑ _s ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∀ y ∈ S, π.symm g ≤ π.symm y).card :=
          Finset.sum_congr rfl hpart
      _ = S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∀ y ∈ S, π.symm g ≤ π.symm y).card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hfilt_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∀ b ∈ B, π.symm g < π.symm b) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∀ y ∈ S, π.symm g ≤ π.symm y) := by
    ext π
    simp only [S, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h y hy
      rcases hy with rfl | hyB
      · exact le_rfl
      · exact (h y hyB).le
    · intro h b hb
      have hne : b ≠ g := fun heq => hg (heq ▸ hb)
      exact lt_of_le_of_ne (h b (Or.inr hb)) (fun heq => hne (π.symm.injective heq.symm))
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ π : Equiv.Perm (Fin m),
      if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
        ∀ b ∈ B, π.symm g < π.symm b).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum, hfilt_eq, htot, hScard]
  have hc_pos : (0 : ℝ) < ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
      ∀ y ∈ S, π.symm g ≤ π.symm y).card : ℝ) := by
    have hp : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
    rw [htot] at hp
    exact Nat.cast_pos.2 (Nat.pos_of_mul_pos_left hp)
  push_cast
  field_simp

/-- Extract at least `(G.card - Y.card) / 2` pairwise disjoint colliding pairs from any map
`f : Fin m → α` sending `G` into `Y`. -/
private theorem exists_disjoint_colliding_pairs {m : ℕ} {α : Type*}
    (G : Finset (Fin m)) (Y : Finset α) (f : Fin m → α) (hf : ∀ g ∈ G, f g ∈ Y) :
    ∃ (M : ℕ) (p : Fin M → Fin 2 → Fin m),
      G.card ≤ 2 * M + Y.card ∧
      Function.Injective (fun idx : Fin M × Fin 2 => p idx.1 idx.2) ∧
      (∀ r : Fin M, p r 0 ∈ G ∧ p r 1 ∈ G ∧ f (p r 0) = f (p r 1)) := by
  classical
  -- Extract consecutive disjoint pairs from each fiber `G.filter (fun g => f g = y)`.
  have hfib : ∀ y : α,
      ∃ (L : List (Fin m × Fin m)),
        (G.filter fun g => f g = y).card ≤ 2 * L.length + 1 ∧
        (L.flatMap fun pr => [pr.1, pr.2]).Nodup ∧
        (∀ pr ∈ L, pr.1 ∈ G ∧ pr.2 ∈ G ∧ f pr.1 = y ∧ f pr.2 = y) := by
    intro y
    let Fy := G.filter fun g => f g = y
    -- Clean strong induction on list length:
    have hstrong : ∀ (n : ℕ) (xs : List (Fin m)), xs.length ≤ n → xs.Nodup →
        (∀ g ∈ xs, g ∈ Fy) →
        ∃ (L : List (Fin m × Fin m)),
          xs.length ≤ 2 * L.length + 1 ∧
          (L.flatMap fun pr => [pr.1, pr.2]).Nodup ∧
          (∀ pr ∈ L, pr.1 ∈ Fy ∧ pr.2 ∈ Fy) ∧
          (∀ g ∈ L.flatMap fun pr => [pr.1, pr.2], g ∈ xs) := by
      intro n
      induction n with
      | zero =>
        intro xs hlen _ _
        cases xs with
        | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro xs hlen hnd hmem
        match xs with
        | [] => exact ⟨[], by simp, by simp, by simp, by simp⟩
        | [_] => exact ⟨[], by simp, by simp, by simp, by simp⟩
        | a :: b :: rest =>
          have hnd_a : a ∉ b :: rest := (List.nodup_cons.1 hnd).1
          have hnd_b : b ∉ rest := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
          have hnd_rest : rest.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
          have hrest_len : rest.length ≤ n := by simp at hlen; omega
          have hrest_mem : ∀ g ∈ rest, g ∈ Fy := fun g hg =>
            hmem g (List.mem_cons_of_mem a (List.mem_cons_of_mem b hg))
          obtain ⟨L, hLlen, hLnd, hLmem, hLsub⟩ := ih rest hrest_len hnd_rest hrest_mem
          refine ⟨(a, b) :: L, by simp; omega, ?_, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
            refine ⟨?_, ?_, hLnd⟩
            · intro ha
              simp only [List.mem_cons] at ha
              rcases ha with rfl | haL
              · exact hnd_a (List.mem_cons_self ..)
              · exact hnd_a (List.mem_cons_of_mem b (hLsub a haL))
            · intro hb
              exact hnd_b (hLsub b hb)
          · intro pr hpr
            simp only [List.mem_cons] at hpr
            rcases hpr with rfl | hprL
            · exact ⟨hmem a (List.mem_cons_self ..),
                hmem b (List.mem_cons_of_mem a (List.mem_cons_self ..))⟩
            · exact hLmem pr hprL
          · intro g hg
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hg
            rcases hg with rfl | rfl | hgL
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem a (List.mem_cons_self ..)
            · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (hLsub g hgL))
    obtain ⟨L, hLlen, hLnd, hLmem, -⟩ :=
      hstrong Fy.toList.length Fy.toList le_rfl (Finset.nodup_toList Fy)
        (fun g hg => (Finset.mem_toList).1 hg)
    rw [Finset.length_toList] at hLlen
    exact ⟨L, hLlen, hLnd, fun pr hpr => by
      have h1 := mem_filter.1 (hLmem pr hpr).1
      have h2 := mem_filter.1 (hLmem pr hpr).2
      exact ⟨h1.1, h2.1, h1.2, h2.2⟩⟩
  choose fibL hfib_len hfib_nd hfib_mem using hfib
  -- Concatenate all fiber pair lists over `Y.toList`.
  let allL : List (Fin m × Fin m) := Y.toList.flatMap fibL
  have hall_len : G.card ≤ 2 * allL.length + Y.card := by
    have hpart : G.card = ∑ y ∈ Y, (G.filter fun g => f g = y).card := by
      have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter (s := G) (t := Y) (g := f)
      rw [hfib_sum]
      congr 1
      ext g
      simp only [mem_filter, iff_self_and]
      exact hf g
    have hallL_len : allL.length = ∑ y ∈ Y, (fibL y).length := by
      have h1 : allL.length = (Y.toList.map fun y => (fibL y).length).sum := by
        simp [allL, List.length_flatMap]
      rw [h1, ← Finset.sum_map_toList]
    rw [hpart, hallL_len]
    calc ∑ y ∈ Y, (G.filter fun g => f g = y).card
        ≤ ∑ y ∈ Y, (2 * (fibL y).length + 1) :=
          Finset.sum_le_sum fun y _ => hfib_len y
      _ = 2 * ∑ y ∈ Y, (fibL y).length + Y.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  have hall_nd : (allL.flatMap fun pr => [pr.1, pr.2]).Nodup := by
    rw [show allL = Y.toList.flatMap fibL from rfl, List.flatMap_assoc]
    rw [List.nodup_flatMap]
    refine ⟨fun y _ => hfib_nd y, ?_⟩
    refine (Finset.nodup_toList Y).imp_of_mem ?_
    intro y₁ y₂ _ _ hne g hg₁ hg₂
    rw [List.mem_flatMap] at hg₁ hg₂
    obtain ⟨pr₁, hpr₁, hg₁'⟩ := hg₁
    obtain ⟨pr₂, hpr₂, hg₂'⟩ := hg₂
    have hf1 : f g = y₁ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁'
      rcases hg₁' with rfl | rfl
      · exact (hfib_mem y₁ pr₁ hpr₁).2.2.1
      · exact (hfib_mem y₁ pr₁ hpr₁).2.2.2
    have hf2 : f g = y₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂'
      rcases hg₂' with rfl | rfl
      · exact (hfib_mem y₂ pr₂ hpr₂).2.2.1
      · exact (hfib_mem y₂ pr₂ hpr₂).2.2.2
    exact hne (hf1.symm.trans hf2)
  let flat : List (Fin m) := allL.flatMap fun pr => [pr.1, pr.2]
  have hflat_len : flat.length = 2 * allL.length := by
    simp [flat, List.length_flatMap]
    omega
  have hflat_get : ∀ (r : Fin allL.length) (b : Fin 2),
      flat[2 * r.val + b.val]'(by rw [hflat_len]; omega) =
        if b.val = 0 then allL[r.val].1 else allL[r.val].2 := by
    have haux : ∀ (L : List (Fin m × Fin m)) (i : ℕ) (b : ℕ) (hi : i < L.length) (hb : b < 2),
        (L.flatMap fun pr => [pr.1, pr.2])[2 * i + b]'(by
            simp [List.length_flatMap]; omega) =
          if b = 0 then L[i].1 else L[i].2 := by
      intro L
      induction L with
      | nil => intro i _ hi; simp at hi
      | cons pr L ih =>
        intro i b hi hb
        cases i with
        | zero =>
          cases b with
          | zero => simp
          | succ b' =>
            have hb0 : b' = 0 := by omega
            subst hb0
            simp
        | succ i' =>
          have hi' : i' < L.length := by simp at hi; omega
          have hrew : 2 * (i' + 1) + b = (2 * i' + b) + 2 := by omega
          simpa [List.flatMap_cons, hrew] using ih i' b hi' hb
    intro r b
    exact haux allL r.val b.val r.isLt b.isLt
  refine ⟨allL.length, fun r b => if b.val = 0 then allL[r.val].1 else allL[r.val].2,
    hall_len, ?_, ?_⟩
  · intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ heq
    dsimp only at heq
    have h1 := hflat_get r₁ b₁
    have h2 := hflat_get r₂ b₂
    have hget : flat[2 * r₁.val + b₁.val]'(by rw [hflat_len]; omega) =
        flat[2 * r₂.val + b₂.val]'(by rw [hflat_len]; omega) :=
      h1.trans (heq.trans h2.symm)
    have hidx : (⟨2 * r₁.val + b₁.val, by rw [hflat_len]; omega⟩ : Fin flat.length) =
        ⟨2 * r₂.val + b₂.val, by rw [hflat_len]; omega⟩ :=
      (List.nodup_iff_injective_getElem.1 hall_nd) hget
    have hval : 2 * r₁.val + b₁.val = 2 * r₂.val + b₂.val := congrArg Fin.val hidx
    have hb₁ : b₁.val < 2 := b₁.isLt
    have hb₂ : b₂.val < 2 := b₂.isLt
    have hr : r₁ = r₂ := Fin.ext (by omega)
    have hb : b₁ = b₂ := Fin.ext (by omega)
    exact Prod.ext hr hb
  · intro r
    have hmem : allL[r.val] ∈ Y.toList.flatMap fibL := List.getElem_mem r.isLt
    rw [List.mem_flatMap] at hmem
    obtain ⟨y, -, hy⟩ := hmem
    have hspec := hfib_mem y allL[r.val] hy
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1.trans hspec.2.2.2.symm⟩

/-- **Telescoping second-moment birthday bound**: given `M ≥ 1` pairwise disjoint pairs in `Fin m`
(`m ≥ 2`), the expected waiting time in a uniformly random permutation `π : Equiv.Perm (Fin m)`
to observe both elements of some pair is at most `2 * m / √M + 3`. -/
private theorem expect_birthday_hit_le {m M : ℕ} (hm : 2 ≤ m) (hM : 0 < M)
    (p : Fin M → Fin 2 → Fin m)
    (hp : Function.Injective (fun idx : Fin M × Fin 2 => p idx.1 idx.2))
    (steps : Equiv.Perm (Fin m) → ℕ)
    (hsteps_le : ∀ π, steps π ≤ m)
    (hsteps_hit : ∀ (π : Equiv.Perm (Fin m)) (t : ℕ),
      (∃ r : Fin M, (π.symm (p r 0)).val < t ∧ (π.symm (p r 1)).val < t) →
        steps π ≤ t) :
    𝔼 (π : Equiv.Perm (Fin m)), (steps π : ℝ) ≤
      2 * (m : ℝ) / Real.sqrt (M : ℝ) + 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  -- Tail probability bound via Chebyshev on the pair-hit count `X_t` for every `2 ≤ t ≤ m`.
  have htail : ∀ t : ℕ, 2 ≤ t → t ≤ m →
      𝔼 (π : Equiv.Perm (Fin m)), (if t < steps π then (1 : ℝ) else 0) ≤
        ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) := by
    intro t ht2 htm
    let ind : Fin M → Equiv.Perm (Fin m) → ℝ := fun r π =>
      if (π.symm (p r 0)).val < t ∧ (π.symm (p r 1)).val < t then 1 else 0
    let X : Equiv.Perm (Fin m) → ℝ := fun π => ∑ r : Fin M, ind r π
    let q : ℝ := ((t : ℝ) * ((t : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ t := by exact_mod_cast ht2
      linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hq_pos : 0 < q := by positivity
    -- First moment of each pair indicator: `𝔼[ind r] = q`.
    have hind_exp : ∀ r : Fin M, 𝔼 (π : Equiv.Perm (Fin m)), ind r π = q := by
      intro r
      let emb : Fin 2 ↪ Fin m := ⟨fun b => p r b, fun b₁ b₂ h =>
        congrArg Prod.snd (hp (a₁ := (r, b₁)) (a₂ := (r, b₂)) h)⟩
      have hrew : ∀ π : Equiv.Perm (Fin m),
          ind r π = if ∀ i : Fin 2, (π.symm (emb i)).val < t then (1 : ℝ) else 0 := by
        intro π
        have hiff : ((π.symm (p r 0)).val < t ∧ (π.symm (p r 1)).val < t) ↔
            ∀ i : Fin 2, (π.symm (emb i)).val < t := by
          constructor
          · rintro ⟨h0, h1⟩ i
            fin_cases i
            · exact h0
            · exact h1
          · intro h; exact ⟨h 0, h 1⟩
        simp only [ind]
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      simp_rw [hrew]
      rw [expect_perm_emb_lt htm hm emb]
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one, q]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t),
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
    -- Cross moment for distinct pairs `r₁ ≠ r₂`: `𝔼[ind r₁ * ind r₂] ≤ q ^ 2`.
    have hcross : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
        𝔼 (π : Equiv.Perm (Fin m)), ind r₁ π * ind r₂ π ≤ q ^ 2 := by
      intro r₁ r₂ hne
      by_cases hm4 : 4 ≤ m
      · let pairAt : Fin 4 → Fin M × Fin 2 := fun i =>
          match i.val with
          | 0 => (r₁, 0)
          | 1 => (r₁, 1)
          | 2 => (r₂, 0)
          | _ => (r₂, 1)
        let emb4 : Fin 4 ↪ Fin m :=
          ⟨fun i => p (pairAt i).1 (pairAt i).2, fun i₁ i₂ h => by
            have hpair : pairAt i₁ = pairAt i₂ := hp h
            fin_cases i₁ <;> fin_cases i₂ <;> simp only [pairAt, Prod.mk.injEq] at hpair ⊢
            all_goals first
              | exact absurd hpair.1 hne
              | exact absurd hpair.1.symm hne
              | exact absurd hpair.2 (by decide)⟩
        have hrew : ∀ π : Equiv.Perm (Fin m),
            ind r₁ π * ind r₂ π =
              if ∀ i : Fin 4, (π.symm (emb4 i)).val < t then (1 : ℝ) else 0 := by
          intro π
          have hiff : ((π.symm (p r₁ 0)).val < t ∧ (π.symm (p r₁ 1)).val < t) ∧
              ((π.symm (p r₂ 0)).val < t ∧ (π.symm (p r₂ 1)).val < t) ↔
              ∀ i : Fin 4, (π.symm (emb4 i)).val < t := by
            constructor
            · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ i
              fin_cases i <;> assumption
            · intro h
              exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩
          simp only [ind]
          by_cases hA : (π.symm (p r₁ 0)).val < t ∧ (π.symm (p r₁ 1)).val < t
          · by_cases hB : (π.symm (p r₂ 0)).val < t ∧ (π.symm (p r₂ 1)).val < t
            · rw [ite_eq_left_iff.2 (fun h => absurd hA h),
                ite_eq_left_iff.2 (fun h => absurd hB h), mul_one,
                ite_eq_left_iff.2 (fun h => absurd (hiff.1 ⟨hA, hB⟩) h)]
            · rw [ite_eq_left_iff.2 (fun h => absurd hA h),
                ite_eq_right_iff.2 (fun h => absurd h hB), mul_zero,
                ite_eq_right_iff.2 (fun h => absurd (hiff.2 h).2 hB)]
          · rw [ite_eq_right_iff.2 (fun h => absurd h hA), zero_mul,
              ite_eq_right_iff.2 (fun h => absurd (hiff.2 h).1 hA)]
        simp_rw [hrew]
        rw [expect_perm_emb_lt htm hm4 emb4]
        by_cases ht4 : 4 ≤ t
        · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one]
          have hsub : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) :=
            fun a b h => Nat.cast_sub h
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            hsub t 1 (by omega), hsub t 2 (by omega), hsub t 3 (by omega),
            hsub m 1 (by omega), hsub m 2 (by omega), hsub m 3 (by omega)]
          push_cast
          have ht_le_m : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast htm
          have ht4R : (4 : ℝ) ≤ t := by exact_mod_cast ht4
          have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
            have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
            linarith
          have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by
            have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
            linarith
          have hfrac2 : ((t : ℝ) - 2) / ((m : ℝ) - 2) ≤ (t : ℝ) / (m : ℝ) := by
            rw [div_le_div_iff₀ hm2_pos hm_pos]; nlinarith
          have hfrac3 : ((t : ℝ) - 3) / ((m : ℝ) - 3) ≤ ((t : ℝ) - 1) / ((m : ℝ) - 1) := by
            rw [div_le_div_iff₀ hm3_pos hm1_pos]; nlinarith
          have hprod_le : (((t : ℝ) - 2) / ((m : ℝ) - 2)) * (((t : ℝ) - 3) / ((m : ℝ) - 3)) ≤
              ((t : ℝ) / (m : ℝ)) * (((t : ℝ) - 1) / ((m : ℝ) - 1)) :=
            mul_le_mul hfrac2 hfrac3 (div_nonneg (by linarith) hm3_pos.le) (by positivity)
          calc ((t : ℝ) - 3) * (((t : ℝ) - 2) * (((t : ℝ) - 1) * (t : ℝ))) /
                (((m : ℝ) - 3) * (((m : ℝ) - 2) * (((m : ℝ) - 1) * (m : ℝ))))
              = q * ((((t : ℝ) - 2) / ((m : ℝ) - 2)) * (((t : ℝ) - 3) / ((m : ℝ) - 3))) := by
                simp only [q]
                field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne', hm3_pos.ne']
            _ ≤ q * (((t : ℝ) / (m : ℝ)) * (((t : ℝ) - 1) / ((m : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_left hprod_le hq_pos.le
            _ = q ^ 2 := by
                simp only [q]
                field_simp [hm_pos.ne', hm1_pos.ne']
        · have hzero : t.descFactorial 4 = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
          rw [hzero, Nat.cast_zero, zero_div]
          positivity
      · -- `m < 4` is impossible when `M ≥ 2` since `p : Fin M × Fin 2 ↪ Fin m` gives `2 * M ≤ m`.
        exfalso
        have h2M : 2 * M ≤ m := by
          have := Fintype.card_le_of_injective _ hp
          simp only [Fintype.card_prod, Fintype.card_fin] at this
          omega
        have hM2 : 2 ≤ M := by
          have hcard : 1 < Fintype.card (Fin M) := Fintype.one_lt_card_iff.2 ⟨r₁, r₂, hne⟩
          simp only [Fintype.card_fin] at hcard
          omega
        omega
    have hEX : 𝔼 (π : Equiv.Perm (Fin m)), X π = (M : ℝ) * q := by
      simp only [X, Finset.expect_sum_comm]
      calc ∑ r : Fin M, 𝔼 (π : Equiv.Perm (Fin m)), ind r π
          = ∑ _r : Fin M, q := Finset.sum_congr rfl fun r _ => hind_exp r
        _ = (M : ℝ) * q := by simp
    have hEX2 : 𝔼 (π : Equiv.Perm (Fin m)), (X π) ^ 2 ≤ (M : ℝ) * q + ((M : ℝ) * q) ^ 2 := by
      have hexpand : ∀ π : Equiv.Perm (Fin m),
          (X π) ^ 2 = ∑ r₁ : Fin M, ∑ r₂ : Fin M, ind r₁ π * ind r₂ π := by
        intro π
        simp only [X, sq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum ..
      simp_rw [hexpand]
      rw [Finset.expect_sum_comm]
      have hinner : ∀ r₁ : Fin M,
          𝔼 (π : Equiv.Perm (Fin m)), (∑ r₂ : Fin M, ind r₁ π * ind r₂ π) ≤
            q + ((M : ℝ) - 1) * q ^ 2 := by
        intro r₁
        rw [Finset.expect_sum_comm]
        rw [← Finset.add_sum_erase _ _ (mem_univ r₁)]
        have hdiag : 𝔼 (π : Equiv.Perm (Fin m)), ind r₁ π * ind r₁ π = q := by
          have hsq : ∀ π, ind r₁ π * ind r₁ π = ind r₁ π := fun π => by
            simp only [ind]; split_ifs <;> ring
          simp_rw [hsq]
          exact hind_exp r₁
        have hoff : ∑ r₂ ∈ Finset.univ.erase r₁,
            𝔼 (π : Equiv.Perm (Fin m)), ind r₁ π * ind r₂ π ≤
            ((M : ℝ) - 1) * q ^ 2 := by
          calc _ ≤ ∑ _r₂ ∈ Finset.univ.erase r₁, q ^ 2 :=
                Finset.sum_le_sum fun r₂ hr₂ => hcross r₁ r₂ (mem_erase.1 hr₂).1.symm
            _ = (((Finset.univ.erase r₁).card : ℕ) : ℝ) * q ^ 2 := by simp
            _ = ((M : ℝ) - 1) * q ^ 2 := by
                rw [card_erase_of_mem (mem_univ r₁), card_univ, Fintype.card_fin,
                  Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        linarith
      calc ∑ r₁ : Fin M, 𝔼 (π : Equiv.Perm (Fin m)), (∑ r₂ : Fin M, ind r₁ π * ind r₂ π)
          ≤ ∑ _r₁ : Fin M, (q + ((M : ℝ) - 1) * q ^ 2) :=
            Finset.sum_le_sum fun r₁ _ => hinner r₁
        _ = (M : ℝ) * (q + ((M : ℝ) - 1) * q ^ 2) := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (M : ℝ) * q + ((M : ℝ) * q) ^ 2 := by
            have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
            nlinarith
    -- Chebyshev: `t < steps π` implies `X π = 0`, hence `(M * q) ^ 2 ≤ (X π - M * q) ^ 2`.
    have hpt : ∀ π : Equiv.Perm (Fin m),
        ((M : ℝ) * q) ^ 2 * (if t < steps π then (1 : ℝ) else 0) ≤
          (X π - (M : ℝ) * q) ^ 2 := by
      intro π
      by_cases hgt : t < steps π
      · simp only [hgt, ↓reduceIte, mul_one]
        have hX0 : X π = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [ind]
          exact ite_eq_right_iff.2 fun hhit => absurd (hsteps_hit π t ⟨r, hhit⟩) (not_le_of_gt hgt)
        rw [hX0]
        nlinarith
      · simp only [hgt, ↓reduceIte, mul_zero]
        exact sq_nonneg _
    have hvar : 𝔼 (π : Equiv.Perm (Fin m)), (X π - (M : ℝ) * q) ^ 2 ≤ (M : ℝ) * q := by
      have hexp_sq : (fun π : Equiv.Perm (Fin m) => (X π - (M : ℝ) * q) ^ 2) =
          (fun π => (X π) ^ 2 + (-2 * ((M : ℝ) * q)) * X π + ((M : ℝ) * q) ^ 2) := by
        funext π; ring
      rw [hexp_sq, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
        ← Finset.mul_expect, hEX]
      linarith
    have hcheb : ((M : ℝ) * q) ^ 2 *
        (𝔼 (π : Equiv.Perm (Fin m)), (if t < steps π then (1 : ℝ) else 0)) ≤ (M : ℝ) * q := by
      rw [Finset.mul_expect]
      exact (Finset.expect_le_expect fun π _ => hpt π).trans hvar
    have hMq_pos : 0 < (M : ℝ) * q := by positivity
    have hdiv : 𝔼 (π : Equiv.Perm (Fin m)), (if t < steps π then (1 : ℝ) else 0) ≤
        1 / ((M : ℝ) * q) := by
      rw [le_div_iff₀ hMq_pos]
      nlinarith
    refine hdiv.trans ?_
    have htele : (1 : ℝ) / ((t : ℝ) - 1) - 1 / (t : ℝ) = 1 / ((t : ℝ) * ((t : ℝ) - 1)) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      field_simp
      ring
    rw [htele]
    simp only [q]
    have hsimp : 1 / ((M : ℝ) * (((t : ℝ) * ((t : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1)))) =
        ((m : ℝ) * ((m : ℝ) - 1) / (M : ℝ)) * (1 / ((t : ℝ) * ((t : ℝ) - 1))) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      field_simp
    rw [hsimp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ hM_pos.le
    nlinarith
  -- Sum the tail probabilities `𝔼[steps] = ∑_{t=0}^{m-1} Pr[t < steps]` splitting at `T`.
  have htail_sum : ∀ π : Equiv.Perm (Fin m),
      (steps π : ℝ) = ∑ t ∈ Finset.range m, if t < steps π then (1 : ℝ) else 0 := by
    intro π
    rw [Finset.sum_boole]
    have hfilt : (Finset.range m).filter (fun t => t < steps π) = Finset.range (steps π) := by
      ext t
      simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hsteps_le π), h⟩⟩
    rw [hfilt, card_range]
  simp_rw [htail_sum]
  rw [Finset.expect_sum_comm]
  let T : ℕ := max 2 (Nat.ceil ((m : ℝ) / Real.sqrt (M : ℝ)) + 1)
  have hT_ge2 : 2 ≤ T := le_max_left _ _
  have hT_le : (T : ℝ) ≤ (m : ℝ) / Real.sqrt (M : ℝ) + 3 := by
    have hceil : (Nat.ceil ((m : ℝ) / Real.sqrt (M : ℝ)) : ℝ) <
        (m : ℝ) / Real.sqrt (M : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hT_cases : (T : ℝ) = max (2 : ℝ) ((Nat.ceil ((m : ℝ) / Real.sqrt (M : ℝ)) : ℝ) + 1) := by
      unfold T
      push_cast
      rfl
    rw [hT_cases]
    have hq_nn : (0 : ℝ) ≤ (m : ℝ) / Real.sqrt (M : ℝ) := by positivity
    exact max_le (by linarith) (by linarith)
  by_cases hTm : m ≤ T
  · calc ∑ t ∈ Finset.range m, 𝔼 (π : Equiv.Perm (Fin m)),
          (if t < steps π then (1 : ℝ) else 0)
        ≤ ∑ _t ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by
            calc _ ≤ 𝔼 (_ : Equiv.Perm (Fin m)), (1 : ℝ) :=
                  Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
              _ = 1 := Fintype.expect_const _
      _ = (m : ℝ) := by simp
      _ ≤ (T : ℝ) := by exact_mod_cast hTm
      _ ≤ 2 * (m : ℝ) / Real.sqrt (M : ℝ) + 3 := by
          have hq_nn : (0 : ℝ) ≤ (m : ℝ) / Real.sqrt (M : ℝ) := by positivity
          have h2eq : 2 * (m : ℝ) / Real.sqrt (M : ℝ) = 2 * ((m : ℝ) / Real.sqrt (M : ℝ)) := by
            ring
          linarith
  · push Not at hTm
    have hsplit : Finset.range m = Finset.range T ∪ Finset.Ico T m := by
      ext t
      simp only [mem_range, mem_union, mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range T) (Finset.Ico T m) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [mem_range] at ht1
      rw [mem_Ico] at ht2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ t ∈ Finset.range T,
        𝔼 (π : Equiv.Perm (Fin m)), (if t < steps π then (1 : ℝ) else 0) ≤ (T : ℝ) := by
      calc _ ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by
              calc _ ≤ 𝔼 (_ : Equiv.Perm (Fin m)), (1 : ℝ) :=
                    Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
                _ = 1 := Fintype.expect_const _
        _ = (T : ℝ) := by simp
    have htail_Ico : ∑ t ∈ Finset.Ico T m,
        𝔼 (π : Equiv.Perm (Fin m)), (if t < steps π then (1 : ℝ) else 0) ≤
        ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1)) := by
      calc ∑ t ∈ Finset.Ico T m,
            𝔼 (π : Equiv.Perm (Fin m)), (if t < steps π then (1 : ℝ) else 0)
          ≤ ∑ t ∈ Finset.Ico T m,
            ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) :=
            Finset.sum_le_sum fun t ht =>
              htail t (le_trans hT_ge2 (mem_Ico.1 ht).1) (mem_Ico.1 ht).2.le
        _ = ((m : ℝ) ^ 2 / (M : ℝ)) *
            ∑ t ∈ Finset.Ico T m, (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            -- Telescoping sum over `Ico T m`.
            have htele_sum : ∀ k : ℕ, 2 ≤ T →
                ∑ t ∈ Finset.Ico T (T + k), (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) =
                  1 / ((T : ℝ) - 1) - 1 / (((T + k : ℕ) : ℝ) - 1) := by
              intro k hT2
              induction k with
              | zero => simp
              | succ k ih =>
                rw [show T + (k + 1) = (T + k) + 1 by omega,
                  Finset.sum_Ico_succ_top (by omega), ih]
                push_cast
                ring
            have hkm : m = T + (m - T) := by omega
            rw [hkm, htele_sum (m - T) hT_ge2]
            have hpos_end : (0 : ℝ) < (((T + (m - T) : ℕ) : ℝ) - 1) := by
              have h2end : (2 : ℝ) ≤ ((T + (m - T) : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 2 ≤ T + (m - T))
              linarith
            have : (0 : ℝ) ≤ 1 / (((T + (m - T) : ℕ) : ℝ) - 1) := by positivity
            linarith
    have hTsub : (m : ℝ) / Real.sqrt (M : ℝ) ≤ (T : ℝ) - 1 := by
      have hle : Nat.ceil ((m : ℝ) / Real.sqrt (M : ℝ)) + 1 ≤ T := le_max_right _ _
      have hleR : (Nat.ceil ((m : ℝ) / Real.sqrt (M : ℝ)) : ℝ) + 1 ≤ (T : ℝ) := by
        exact_mod_cast hle
      linarith [Nat.le_ceil ((m : ℝ) / Real.sqrt (M : ℝ))]
    have hTsub_pos : (0 : ℝ) < (T : ℝ) - 1 := by
      have : (2 : ℝ) ≤ T := by exact_mod_cast hT_ge2
      linarith
    have htail_bd : ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1)) ≤
        (m : ℝ) / Real.sqrt (M : ℝ) := by
      have hinv : 1 / ((T : ℝ) - 1) ≤ Real.sqrt (M : ℝ) / (m : ℝ) := by
        rw [div_le_div_iff₀ hTsub_pos hm_pos]
        have := (div_le_iff₀ (Real.sqrt_pos.2 hM_pos)).1 hTsub
        linarith
      calc ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1))
          ≤ ((m : ℝ) ^ 2 / (M : ℝ)) * (Real.sqrt (M : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (m : ℝ) / Real.sqrt (M : ℝ) := by
            have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
              Real.mul_self_sqrt hM_pos.le
            have hs_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.2 hM_pos).ne'
            field_simp [hs_ne, hm_pos.ne', hM_pos.ne']
            nlinarith
    have h2eq : 2 * (m : ℝ) / Real.sqrt (M : ℝ) = 2 * ((m : ℝ) / Real.sqrt (M : ℝ)) := by ring
    linarith

end LasVegasCombinatorics

section LasVegasAlgorithm

/-- Coin-toss space for `r` remaining Las Vegas elimination rounds: one uniform permutation of
`Fin m` per round. -/
private def LVCoins (m : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => Equiv.Perm (Fin m) × LVCoins m r

private instance instFintypeLVCoins (m : ℕ) : (r : ℕ) → Fintype (LVCoins m r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
    letI := instFintypeLVCoins m r
    inferInstanceAs (Fintype (Equiv.Perm (Fin m) × LVCoins m r))

private instance instNonemptyLVCoins (m : ℕ) : (r : ℕ) → Nonempty (LVCoins m r)
  | 0 => ⟨()⟩
  | r + 1 =>
    letI := instNonemptyLVCoins m r
    inferInstanceAs (Nonempty (Equiv.Perm (Fin m) × LVCoins m r))

private def lvCoinsEquiv (m r : ℕ) :
    LVCoins m (r + 1) ≃ Equiv.Perm (Fin m) × LVCoins m r :=
  Equiv.refl _

/-- Scan rows `π 0, π 1, ..., π (m - 1)` of column `a ∈ A` starting from step `step`, maintaining
the set `seen` of already observed target columns outside `A`, stopping at the first zero-error
elimination witness. -/
private def lvScanRows (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) :
    (rem : ℕ) → (step : ℕ) → (hsum : step + rem = m) → Finset (Fin (m + 1)) →
      DecisionTree (Fin (pointerBits m)) (Finset (Fin (m + 1)))
  | 0, _, _, _ => .leaf (A.erase a)
  | rem + 1, step, hsum, seen =>
    (probeRowTree m A seen a (π ⟨step, by omega⟩)).bind fun res =>
      match res with
      | Sum.inl e => .leaf (A.erase e)
      | Sum.inr c => lvScanRows m A a π rem (step + 1) (by omega) (insert c seen)

/-- Pure step counter (number of `probeRowTree` calls executed by `lvScanRows`). -/
private def lvScanSteps (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    (rem : ℕ) → (step : ℕ) → (hsum : step + rem = m) → Finset (Fin (m + 1)) → ℕ
  | 0, _, _, _ => 0
  | rem + 1, step, hsum, seen =>
    match (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | Sum.inl _ => 1
    | Sum.inr c => 1 + lvScanSteps m A a π x rem (step + 1) (by omega) (insert c seen)

private theorem cost_lvScanRows_le (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      (lvScanRows m A a π rem step hsum seen).cost x ≤
        lvScanSteps m A a π x rem step hsum seen * (cellBits m + 1)
  | 0, _, _, _ => by simp [lvScanRows, lvScanSteps]
  | rem + 1, step, hsum, seen => by
    simp only [lvScanRows, lvScanSteps, DecisionTree.cost, weightedCost_bind]
    have hp : (probeRowTree m A seen a (π ⟨step, by omega⟩)).cost x ≤ cellBits m + 1 :=
      cost_probeRowTree_le m A seen a _ x
    cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl e =>
      simp only [weightedCost_leaf, add_zero, one_mul]
      exact hp
    | inr c =>
      have ih := cost_lvScanRows_le m A a π x rem (step + 1) (by omega) (insert c seen)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hp ih

private theorem card_eval_lvScanRows {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    (ha : a ∈ A) (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      ((lvScanRows m A a π rem step hsum seen).eval x).card = A.card - 1
  | 0, _, _, _ => by simp [lvScanRows, card_erase_of_mem ha]
  | rem + 1, step, hsum, seen => by
    simp only [lvScanRows, eval_bind]
    cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl e =>
      have he : e ∈ A := probeRowTree_inl_mem ha h
      simp only [eval_leaf, card_erase_of_mem he]
    | inr c =>
      exact card_eval_lvScanRows ha π x rem (step + 1) (by omega) (insert c seen)

/-- **Zero-error soundness of `lvScanRows`**: when `|A| ≥ 2` and `j* ∈ A` is valid, `lvScanRows`
never eliminates `j*` (the `rem = 0` fallback is unreachable by pigeonhole on `seen ⊆ univ \ A`).
-/
private theorem valid_mem_eval_lvScanRows {m : ℕ} {A : Finset (Fin (m + 1))} {a jstar : Fin (m + 1)}
    {π : Equiv.Perm (Fin m)} {x : BitString (pointerBits m)}
    (hA2 : 2 ≤ A.card) (hv : IsValidCol x jstar) (hjA : jstar ∈ A) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      seen ⊆ Finset.univ \ A →
      seen.card = step →
      (∀ c ∈ seen, ∃ t : Fin m, t.val < step ∧ cellColPtr x (π t) a = c) →
      jstar ∈ (lvScanRows m A a π rem step hsum seen).eval x
  | 0, step, hsum, seen, hsub, hscard, _ => by
    -- Impossible by pigeonhole: `seen.card = m`, whereas `(univ \ A).card ≤ m - 1`.
    exfalso
    have hle : seen.card ≤ (Finset.univ \ A).card := card_le_card hsub
    have hdiff : (Finset.univ \ A).card = m + 1 - A.card := by
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    have hAle : A.card ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
    omega
  | rem + 1, step, hsum, seen, hsub, hscard, hseen => by
    simp only [lvScanRows, eval_bind]
    cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl e =>
      have hne_e : jstar ≠ e := by
        intro heq
        refine probeRowTree_inl_not_valid (fun c hc => ?_) (heq ▸ h) hv
        obtain ⟨t, htlt, htc⟩ := hseen c hc
        refine ⟨π t, fun hpi => ?_, htc⟩
        have hteq := π.injective hpi
        have : t.val = step := congrArg Fin.val hteq
        omega
      simp only [eval_leaf, mem_erase]
      exact ⟨hne_e, hjA⟩
    | inr c =>
      obtain ⟨rfl, _, hcA, hcseen⟩ := probeRowTree_inr_spec h
      refine valid_mem_eval_lvScanRows hA2 hv hjA rem (step + 1) (by omega)
        (insert (cellColPtr x (π ⟨step, by omega⟩) a) seen) ?_ ?_ ?_
      · exact insert_subset_iff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hcA⟩, hsub⟩
      · rw [card_insert_of_notMem hcseen, hscard]
      · intro c' hc'
        rcases mem_insert.1 hc' with rfl | hc'seen
        · exact ⟨⟨step, by omega⟩, Nat.lt_succ_self step, rfl⟩
        · obtain ⟨t, htlt, htc⟩ := hseen c' hc'seen
          exact ⟨t, Nat.lt_succ_of_lt htlt, htc⟩

private theorem lvScanSteps_le_rem (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      lvScanSteps m A a π x rem step hsum seen ≤ rem
  | 0, _, _, _ => le_rfl
  | rem + 1, step, hsum, seen => by
    simp only [lvScanSteps]
    cases (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl _ => dsimp only; omega
    | inr c =>
      dsimp only
      have ih := lvScanSteps_le_rem m A a π x rem (step + 1) (by omega) (insert c seen)
      omega

/-- If some row `π t` (`t < step + k`) is an instant-stop row (`val = false` or `colPtr ∈ A`),
then `lvScanSteps` stops within `t - step + 1` further steps. -/
private theorem lvScanSteps_le_of_stop {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    {π : Equiv.Perm (Fin m)} {x : BitString (pointerBits m)} :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))) (t : Fin m),
      step ≤ t.val →
      (cellVal x (π t) a = false ∨ cellColPtr x (π t) a ∈ A) →
      lvScanSteps m A a π x rem step hsum seen ≤ t.val - step + 1
  | 0, step, hsum, _, t, hle, _ => by omega
  | rem + 1, step, hsum, seen, t, hle, hstop => by
    simp only [lvScanSteps]
    by_cases hteq : t.val = step
    · have hfin : (⟨step, by omega⟩ : Fin m) = t := Fin.ext hteq.symm
      rw [hfin]
      obtain ⟨e, he⟩ := probeRowTree_isInl_of_stop (seen := seen)
        (hstop.imp_right Or.inl)
      rw [he]
      dsimp only
      omega
    · cases (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
      | inl _ => dsimp only; omega
      | inr c =>
        dsimp only
        have ih := lvScanSteps_le_of_stop rem (step + 1) (by omega) (insert c seen) t
          (by omega) hstop
        omega

/-- If two distinct indices `t₁ < t₂` have the same column pointer `cellColPtr x (π t₁) a =
cellColPtr x (π t₂) a`, then `lvScanSteps` stops by step `t₂ + 1`. -/
private theorem lvScanSteps_le_of_collision {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    {π : Equiv.Perm (Fin m)} {x : BitString (pointerBits m)} :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))) (t₁ t₂ : Fin m),
      t₁.val < t₂.val →
      cellColPtr x (π t₁) a = cellColPtr x (π t₂) a →
      (t₁.val < step → cellColPtr x (π t₁) a ∈ seen) →
      step ≤ t₂.val →
      lvScanSteps m A a π x rem step hsum seen ≤ t₂.val - step + 1
  | 0, step, hsum, _, _, t₂, _, _, _, hle => by omega
  | rem + 1, step, hsum, seen, t₁, t₂, hlt, hcol, hmem, hle => by
    simp only [lvScanSteps]
    by_cases ht2eq : t₂.val = step
    · have hfin : (⟨step, by omega⟩ : Fin m) = t₂ := Fin.ext ht2eq.symm
      rw [hfin]
      have hseen2 : cellColPtr x (π t₂) a ∈ seen := hcol ▸ hmem (by omega)
      obtain ⟨e, he⟩ := probeRowTree_isInl_of_stop (seen := seen) (Or.inr (Or.inr hseen2))
      rw [he]
      dsimp only
      omega
    · cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
      | inl _ => dsimp only; omega
      | inr c =>
        dsimp only
        obtain ⟨rfl, -, -, -⟩ := probeRowTree_inr_spec h
        have ih := lvScanSteps_le_of_collision (A := A) rem (step + 1) (by omega)
          (insert (cellColPtr x (π ⟨step, by omega⟩) a) seen) t₁ t₂ hlt hcol
          (fun ht1lt => by
            by_cases ht1eq : t₁.val = step
            · have hfin : (⟨step, by omega⟩ : Fin m) = t₁ := Fin.ext ht1eq.symm
              rw [hfin]
              exact mem_insert_self ..
            · exact mem_insert_of_mem (hmem (by omega)))
          (by omega)
        omega

/-- **Per-round expected probe bound**: for any active set `A` with `|A| = k ≥ 2`, the expected
number of `probeRowTree` calls in a random-permutation scan of `a = min A` is at most
`4 * (m + 1) / √k + 3` when `k ≥ 5` (and at most `m` trivially for `2 ≤ k ≤ 4`). -/
private theorem expect_lvScanSteps_le {m : ℕ} (hm : 0 < m)
    (A : Finset (Fin (m + 1))) (a : Fin (m + 1)) (x : BitString (pointerBits m))
    (hA5 : 5 ≤ A.card) :
    𝔼 (π : Equiv.Perm (Fin m)), (lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ : ℝ) ≤
      4 * ((m : ℝ) + 1) / Real.sqrt (A.card : ℝ) + 3 := by
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    cellVal x i a = false ∨ cellColPtr x i a ∈ A
  let G : Finset (Fin m) := Finset.univ \ B
  have hdisj : Disjoint B G := disjoint_sdiff
  have hBG : B.card + G.card = m := by
    rw [← card_union_of_disjoint hdisj, union_sdiff_of_subset (subset_univ B),
      card_univ, Fintype.card_fin]
  have hm4 : 4 ≤ m := by
    have : A.card ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
    omega
  let k : ℕ := A.card
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hB : k ≤ 4 * B.card
  · -- Case 1: `|B| ≥ k / 4` → hypergeometric first-hit bound `(m + 1) / (|B| + 1)`.
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hB
      omega
    have hstep_le : ∀ π : Equiv.Perm (Fin m),
        (lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ : ℝ) ≤
          1 + ∑ g ∈ G, if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0 := by
      intro π
      obtain ⟨b₀, hb₀B, hb₀min⟩ := B.exists_min_image (fun b => π.symm b) hBne
      have hstop0 : lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ ≤ (π.symm b₀).val + 1 := by
        have hb₀_prop := (mem_filter.1 hb₀B).2
        have h1 := lvScanSteps_le_of_stop (A := A) (a := a) (π := π) (x := x)
          m 0 (Nat.zero_add m) ∅ (π.symm b₀) (Nat.zero_le _) (by simpa using hb₀_prop)
        omega
      -- Every index `j < (π.symm b₀).val` gives `π j ∈ G` preceding all of `B`.
      have hcnt : (π.symm b₀).val ≤
          (G.filter fun g => ∀ b ∈ B, π.symm g < π.symm b).card := by
        have hcard_lt : (Finset.univ.filter fun j : Fin m => j < π.symm b₀).card =
            (π.symm b₀).val := by
          have h1 : (Finset.univ.filter fun j : Fin m => j < π.symm b₀).card =
              (Finset.range (π.symm b₀).val).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; exact mem_range.2 (mem_filter.1 hj).2
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro n hn
              exact ⟨⟨n, lt_trans (mem_range.1 hn) (π.symm b₀).isLt⟩,
                mem_filter.2 ⟨mem_univ _, mem_range.1 hn⟩, rfl⟩
          rw [h1, card_range]
        rw [← hcard_lt]
        refine Finset.card_le_card_of_injOn (fun j => π j) ?_ (fun _ _ _ _ h => π.injective h)
        intro j hj
        have hjlt : j < π.symm b₀ := (mem_filter.1 hj).2
        have hnotB : π j ∉ B := by
          intro hmemB
          have hle := hb₀min (π j) hmemB
          simp only [Equiv.symm_apply_apply] at hle
          exact not_lt_of_ge hle hjlt
        refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hnotB⟩, fun b hb => ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact lt_of_lt_of_le hjlt (hb₀min b hb)
      have hsum : (∑ g ∈ G, if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) =
          ((G.filter fun g => ∀ b ∈ B, π.symm g < π.symm b).card : ℝ) := by
        rw [Finset.sum_boole]
      rw [hsum]
      have : lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ ≤
          1 + (G.filter fun g => ∀ b ∈ B, π.symm g < π.symm b).card := by omega
      exact_mod_cast this
    calc 𝔼 (π : Equiv.Perm (Fin m)), (lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ : ℝ)
        ≤ 𝔼 (π : Equiv.Perm (Fin m)),
            (1 + ∑ g ∈ G, if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun π _ => hstep_le π
      _ = 1 + ∑ g ∈ G, 𝔼 (π : Equiv.Perm (Fin m)),
            (if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) := by
          rw [expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm]
      _ = 1 + ∑ _g ∈ G, (1 / ((B.card : ℝ) + 1)) := by
          congr 1
          refine Finset.sum_congr rfl fun g hg =>
            expect_perm_before_set (mem_sdiff.1 hg).2
      _ = ((m : ℝ) + 1) / ((B.card : ℝ) + 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hBG_R : (B.card : ℝ) + (G.card : ℝ) = (m : ℝ) := by exact_mod_cast hBG
          have hden : (0 : ℝ) < (B.card : ℝ) + 1 := by positivity
          field_simp
          linarith
      _ ≤ 4 * ((m : ℝ) + 1) / (k : ℝ) := by
          have hB_R : (k : ℝ) ≤ 4 * (B.card : ℝ) := by exact_mod_cast hB
          rw [div_le_div_iff₀ (by positivity) hk_pos]
          nlinarith
      _ ≤ 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) + 3 := by
          have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
              have : 5 ≤ k := hA5
              have : (5 : ℝ) ≤ k := by exact_mod_cast this
              linarith
            calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ = (k : ℝ) := Real.sqrt_sq hk_pos.le
          have hdiv : 4 * ((m : ℝ) + 1) / (k : ℝ) ≤
              4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hk_pos) hsq
          linarith
  · -- Case 2: `4 * |B| < k` → extract `M ≥ k / 4 ≥ 1` disjoint colliding pairs in `G`.
    push Not at hB
    let Y : Finset (Fin (m + 1)) := Finset.univ \ A
    have hYcard : Y.card = m + 1 - k := by
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    have hfY : ∀ g ∈ G, cellColPtr x g a ∈ Y := by
      intro g hg
      have hnotB := (mem_sdiff.1 hg).2
      simp only [B, mem_filter, mem_univ, true_and, not_or] at hnotB
      exact mem_sdiff.2 ⟨mem_univ _, hnotB.2⟩
    obtain ⟨M, p, hM_card, hp_inj, hp_spec⟩ :=
      exists_disjoint_colliding_pairs G Y (fun i => cellColPtr x i a) hfY
    have h4M : k ≤ 4 * M := by
      have : k ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
      omega
    have hM_pos : 0 < M := by omega
    have hbd := expect_birthday_hit_le (m := m) (M := M) (by omega) hM_pos p hp_inj
      (fun π => lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅)
      (fun π => lvScanSteps_le_rem m A a π x m 0 (Nat.zero_add m) ∅)
      (fun π t ⟨r, h0, h1⟩ => by
        have hneq : p r 0 ≠ p r 1 := fun heq => by
          have h01 : (0 : Fin 2) = 1 :=
            congrArg Prod.snd (hp_inj (a₁ := (r, 0)) (a₂ := (r, 1)) heq)
          exact absurd h01 (by decide)
        have hsymm_ne : π.symm (p r 0) ≠ π.symm (p r 1) := fun heq =>
          hneq (π.symm.injective heq)
        have hcol : cellColPtr x (π (π.symm (p r 0))) a =
            cellColPtr x (π (π.symm (p r 1))) a := by
          simp only [Equiv.apply_symm_apply]
          exact (hp_spec r).2.2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsymm_ne) with hlt | hgt
        · have hle := lvScanSteps_le_of_collision (A := A) (a := a) (π := π) (x := x)
            m 0 (Nat.zero_add m) ∅ (π.symm (p r 0)) (π.symm (p r 1)) hlt hcol
            (fun h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
          omega
        · have hle := lvScanSteps_le_of_collision (A := A) (a := a) (π := π) (x := x)
            m 0 (Nat.zero_add m) ∅ (π.symm (p r 1)) (π.symm (p r 0)) hgt hcol.symm
            (fun h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
          omega)
    refine hbd.trans ?_
    have hsqrt_le : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (M : ℝ) := by
      have h4M_R : (k : ℝ) / 4 ≤ (M : ℝ) := by
        have : (k : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h4M
        linarith
      have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (k : ℝ) / 2
          = Real.sqrt ((k : ℝ) / 4) := by
            rw [Real.sqrt_div hk_pos.le, hsqrt4]
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt h4M_R
    have hdiv : 2 * (m : ℝ) / Real.sqrt (M : ℝ) ≤ 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) := by
      calc 2 * (m : ℝ) / Real.sqrt (M : ℝ)
          ≤ 2 * (m : ℝ) / (Real.sqrt (k : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_le
        _ = 4 * (m : ℝ) / Real.sqrt (k : ℝ) := by ring
        _ ≤ 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- Run `r` Las Vegas elimination rounds on active set `A` (`|A| = r + 1`), then deterministically
verify the last surviving column. -/
private def lvRun (m : ℕ) : (r : ℕ) → Finset (Fin (m + 1)) → LVCoins m r →
    DecisionTree (Fin (pointerBits m)) Bool
  | 0, A, _ =>
    if hA : A.Nonempty then verifyColTree m (A.min' hA) else .leaf false
  | r + 1, A, (π, tail) =>
    if hA : A.Nonempty then
      (lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).bind fun A' => lvRun m r A' tail
    else
      .leaf false

/-- The deterministic tree of `lvPointerAlg` for fixed permutations `coins : LVCoins m m`. -/
private def lvTree (m : ℕ) (coins : LVCoins m m) : DecisionTree (Fin (pointerBits m)) Bool :=
  lvRun m m Finset.univ coins

/-- Every tree in `lvRun` computes `pointerFn m` with **zero error** whenever `A` contains the valid
column (if any) and `|A| = r + 1`. -/
private theorem eval_lvRun_eq {m : ℕ} (x : BitString (pointerBits m)) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))) (coins : LVCoins m r),
      A.card = r + 1 →
      (∀ jstar : Fin (m + 1), IsValidCol x jstar → jstar ∈ A) →
      (lvRun m r A coins).eval x = pointerFn m x
  | 0, A, _, hcard, hcont => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    simp only [lvRun, hA, ↓reduceDIte, eval_verifyColTree]
    cases hx : pointerFn m x with
    | false =>
      have hnv : ¬ IsValidCol x (A.min' hA) := fun hv =>
        Bool.noConfusion (hx.symm.trans ((pointerFn_eq_true_iff x).2 ⟨_, hv⟩))
      simp [hnv]
    | true =>
      obtain ⟨jstar, hv⟩ := (pointerFn_eq_true_iff x).1 hx
      have hjA := hcont jstar hv
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
      have h1 : jstar = c := mem_singleton.1 (hc ▸ hjA)
      have h2 : A.min' hA = c := mem_singleton.1 (hc ▸ min'_mem A hA)
      rw [h2, ← h1]
      simp [hv]
  | r + 1, A, (π, tail), hcard, hcont => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    simp only [lvRun, hA, ↓reduceDIte, eval_bind]
    refine eval_lvRun_eq x r _ tail ?_ ?_
    · rw [card_eval_lvScanRows (min'_mem A hA) π x, hcard]
      omega
    · intro jstar hv
      exact valid_mem_eval_lvScanRows (by omega) hv (hcont jstar hv)
        m 0 (Nat.zero_add m) ∅ (empty_subset _) rfl (by simp)

/-- Per-round probe budget summed over `r` rounds: `m` for `k ≤ 4` and `4(m+1)/√k + 3` for `k ≥ 5`.
-/
private noncomputable def lvRoundBound (m k : ℕ) : ℝ :=
  if 5 ≤ k then 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) + 3 else (m : ℝ)

private theorem expect_cost_lvRun_le {m : ℕ} (hm : 0 < m) (x : BitString (pointerBits m)) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))), A.card = r + 1 →
      𝔼 (coins : LVCoins m r), ((lvRun m r A coins).cost x : ℝ) ≤
        ((m : ℝ) + ∑ j ∈ Finset.range r, lvRoundBound m (j + 2)) *
          ((cellBits m + 1 : ℕ) : ℝ)
  | 0, A, hcard => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    have hconst : ∀ coins : LVCoins m 0,
        ((lvRun m 0 A coins).cost x : ℝ) = ((verifyColTree m (A.min' hA)).cost x : ℝ) := by
      intro coins
      simp only [lvRun, hA, ↓reduceDIte]
    simp_rw [hconst]
    rw [Fintype.expect_const]
    simp only [range_zero, sum_empty, add_zero]
    exact_mod_cast cost_verifyColTree_le m (A.min' hA) x
  | r + 1, A, hcard => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    have hprod : 𝔼 (coins : LVCoins m (r + 1)), ((lvRun m (r + 1) A coins).cost x : ℝ) =
        𝔼 (π : Equiv.Perm (Fin m)),
          ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).cost x : ℝ) +
        𝔼 (π : Equiv.Perm (Fin m)),
          𝔼 (tail : LVCoins m r),
            ((lvRun m r ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).eval x)
              tail).cost x : ℝ) := by
      rw [Fintype.expect_equiv (lvCoinsEquiv m r) _
        (fun p => ((lvRun m (r + 1) A ((lvCoinsEquiv m r).symm p)).cost x : ℝ))
        (fun c => by rw [Equiv.symm_apply_apply]), ← univ_product_univ, expect_product]
      have hsplit : ∀ π : Equiv.Perm (Fin m),
          𝔼 (tail : LVCoins m r),
              ((lvRun m (r + 1) A ((lvCoinsEquiv m r).symm (π, tail))).cost x : ℝ) =
            ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).cost x : ℝ) +
            𝔼 (tail : LVCoins m r),
              ((lvRun m r ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).eval x)
                tail).cost x : ℝ) := by
        intro π
        have hrew : ∀ tail : LVCoins m r,
            ((lvRun m (r + 1) A ((lvCoinsEquiv m r).symm (π, tail))).cost x : ℝ) =
              ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).cost x : ℝ) +
              ((lvRun m r ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).eval x)
                tail).cost x : ℝ) := by
          intro tail
          change ((lvRun m (r + 1) A (π, tail)).cost x : ℝ) = _
          simp only [lvRun, hA, ↓reduceDIte, DecisionTree.cost, weightedCost_bind, Nat.cast_add]
        simp_rw [hrew]
        rw [expect_add_distrib, Fintype.expect_const]
      simp_rw [hsplit]
      rw [expect_add_distrib]
    rw [hprod]
    have hhead : 𝔼 (π : Equiv.Perm (Fin m)),
        ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).cost x : ℝ) ≤
        lvRoundBound m (r + 2) * ((cellBits m + 1 : ℕ) : ℝ) := by
      calc _ ≤ 𝔼 (π : Equiv.Perm (Fin m)),
            ((lvScanSteps m A (A.min' hA) π x m 0 (Nat.zero_add m) ∅ : ℝ) *
              ((cellBits m + 1 : ℕ) : ℝ)) :=
            Finset.expect_le_expect fun π _ => by
              exact_mod_cast cost_lvScanRows_le m A (A.min' hA) π x m 0 (Nat.zero_add m) ∅
        _ = (𝔼 (π : Equiv.Perm (Fin m)),
              (lvScanSteps m A (A.min' hA) π x m 0 (Nat.zero_add m) ∅ : ℝ)) *
              ((cellBits m + 1 : ℕ) : ℝ) := by
            rw [← Finset.expect_mul]
        _ ≤ lvRoundBound m (r + 2) * ((cellBits m + 1 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            unfold lvRoundBound
            split_ifs with h5
            · have hbd := expect_lvScanSteps_le hm A (A.min' hA) x (by omega)
              have hcardR : (A.card : ℝ) = ((r + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
              rwa [hcardR] at hbd
            · calc _ ≤ 𝔼 (_ : Equiv.Perm (Fin m)), (m : ℝ) :=
                    Finset.expect_le_expect fun π _ => by
                      exact_mod_cast lvScanSteps_le_rem m A (A.min' hA) π x m 0 (Nat.zero_add m) ∅
                _ = (m : ℝ) := Fintype.expect_const _
    have htail : 𝔼 (π : Equiv.Perm (Fin m)),
        𝔼 (tail : LVCoins m r),
          ((lvRun m r ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).eval x)
            tail).cost x : ℝ) ≤
        ((m : ℝ) + ∑ j ∈ Finset.range r, lvRoundBound m (j + 2)) *
          ((cellBits m + 1 : ℕ) : ℝ) := by
      calc _ ≤ 𝔼 (_ : Equiv.Perm (Fin m)),
            (((m : ℝ) + ∑ j ∈ Finset.range r, lvRoundBound m (j + 2)) *
              ((cellBits m + 1 : ℕ) : ℝ)) := by
            refine Finset.expect_le_expect fun π _ => ?_
            have hcard' : ((lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).eval x).card =
                r + 1 := by
              rw [card_eval_lvScanRows (min'_mem A hA) π x, hcard]
              omega
            exact expect_cost_lvRun_le hm x r _ hcard'
        _ = _ := Fintype.expect_const _
    rw [Finset.sum_range_succ]
    linarith

/-- Telescoping bound `∑_{k=1}^N 1 / √k ≤ 2 * √N`. -/
private theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) := by
      have hpos : (0 : ℝ) < Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.succ_pos N))
      have hle : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
      have hdiff : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
        have h1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = ((N + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        push_cast at h1 ⊢
        nlinarith
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

/-- The zero-error Las Vegas randomized decision tree for `pointerFn m`. -/
noncomputable def lvPointerAlg (m : ℕ) :
    RandomizedDecisionTree (Fin (pointerBits m)) Bool :=
  uniformMixture (lvTree m)

/-- `lvPointerAlg m` computes `pointerFn m` with zero error (`Computes 0`). -/
theorem lvPointerAlg_computes (m : ℕ) :
    (lvPointerAlg m).Computes 0 (pointerFn m) := by
  refine computes_uniformMixture fun coins x => ?_
  exact eval_lvRun_eq x m Finset.univ coins (by simp) (fun _ _ => mem_univ _)

/-- **Zero-error Las Vegas query upper bound** on `pointerFn m`:
`R₀(pointerFn m) ≤ (8 * (m + 1) * √(m + 1) + 7 * m) * (cellBits m + 1)` for every `m ≥ 1`. -/
theorem zeroErrorComplexity_pointerFn_le {m : ℕ} (hm : 0 < m) :
    zeroErrorComplexity (pointerFn m) ≤
      (8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 7 * (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) := by
  refine zeroErrorComplexity_le (lvPointerAlg_computes m) fun x => ?_
  unfold lvPointerAlg
  rw [expectedCost_uniformMixture]
  have hbd := expect_cost_lvRun_le hm x m Finset.univ (by simp)
  refine hbd.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- Bound `∑_{j=0}^{m-1} lvRoundBound m (j + 2)`.
  have hsum_le : ∑ j ∈ Finset.range m, lvRoundBound m (j + 2) ≤
      (∑ j ∈ Finset.range m, (if j < 3 then (m : ℝ) else 0)) +
      (∑ j ∈ Finset.range m, (4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) + 3)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold lvRoundBound
    by_cases hj : j < 3
    · have hnot5 : ¬ (5 ≤ j + 2) := by omega
      simp only [hnot5, hj, ↓reduceIte]
      have : (0 : ℝ) ≤ 4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) + 3 := by positivity
      linarith
    · have h5 : 5 ≤ j + 2 := by omega
      simp only [h5, hj, ↓reduceIte, zero_add, le_rfl]
  have hfirst3 : ∑ j ∈ Finset.range m, (if j < 3 then (m : ℝ) else 0) ≤ 3 * (m : ℝ) := by
    have hsub : (Finset.range m).filter (fun j => j < 3) ⊆ Finset.range 3 := fun j hj =>
      mem_range.2 (mem_filter.1 hj).2
    have hcard : ((Finset.range m).filter (fun j => j < 3)).card ≤ 3 :=
      (card_le_card hsub).trans_eq (card_range 3)
    have hrew : ∑ j ∈ Finset.range m, (if j < 3 then (m : ℝ) else 0) =
        (((Finset.range m).filter (fun j => j < 3)).card : ℝ) * (m : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg m)
  have hinv_sqrt : ∑ j ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((j + 2 : ℕ) : ℝ) ≤
      2 * Real.sqrt ((m : ℝ) + 1) := by
    have hle : ∑ j ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((j + 2 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ) := by positivity
      linarith
    refine hle.trans ?_
    simpa [Nat.cast_add, Nat.cast_one] using sum_inv_sqrt_le (m + 1)
  have hmain : ∑ j ∈ Finset.range m,
      (4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) + 3) ≤
      8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 3 * (m : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    have hmul : ∑ j ∈ Finset.range m, 4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) =
        4 * ((m : ℝ) + 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((j + 2 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    have hprod := mul_le_mul_of_nonneg_left hinv_sqrt (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) + 1))
    linarith
  linarith

end LasVegasAlgorithm

/-! ### Part C: Asymptotic separations and formal refutation of Saks–Wigderson (1986) -/

section AsymptoticSeparations

/-- Helper: `Nat.log 2 (m + 1) ≤ 4 * Real.log m` and `1 ≤ Real.log m` for `m ≥ 16`. -/
private theorem log_bounds_of_ge_16 {m : ℕ} (hm16 : 16 ≤ m) :
    (1 : ℝ) ≤ Real.log (m : ℝ) ∧
    (Nat.log 2 (m + 1) : ℝ) ≤ 4 * Real.log (m : ℝ) ∧
    ((cellBits m + 1 : ℕ) : ℝ) ≤ 12 * Real.log (m : ℝ) := by
  have hm16R : (16 : ℝ) ≤ m := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog2 : (Nat.log 2 (m + 1) : ℝ) ≤ Real.log ((m : ℝ) + 1) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (m + 1) ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0)
    have hlog_le := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog_le
  have hlog2_pos : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (m : ℝ) := by
    have h1 : (m : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    simpa using h2
  have hlog2_le : (Nat.log 2 (m + 1) : ℝ) ≤ 4 * Real.log (m : ℝ) := by
    calc (Nat.log 2 (m + 1) : ℝ)
        ≤ Real.log ((m : ℝ) + 1) / Real.log 2 := hlog2
      _ ≤ (2 * Real.log (m : ℝ)) / (1 / 2) :=
          div_le_div₀ (by positivity) hlog_m1 (by positivity) hlog2_pos.le
      _ = 4 * Real.log (m : ℝ) := by ring
  have hcb : ((cellBits m + 1 : ℕ) : ℝ) ≤ 12 * Real.log (m : ℝ) := by
    have hnat : cellBits m + 1 ≤ 4 + 2 * Nat.log 2 (m + 1) := by
      have h1 : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
      have h2 : Nat.clog 2 (m + 1) ≤ Nat.log 2 (m + 1) + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) (m + 1)).le
      unfold cellBits
      omega
    have hreal : ((cellBits m + 1 : ℕ) : ℝ) ≤ 4 + 2 * (Nat.log 2 (m + 1) : ℝ) := by
      exact_mod_cast hnat
    linarith
  exact ⟨hlog_ge1, hlog2_le, hcb⟩

/-- Helper: `m ^ (2 * α₀) / 2 ≤ (D(pointerFn m) : ℝ) ^ α` for `m ≥ 16` and `0 < α₀ ≤ min α 1`. -/
private theorem pow_div_two_le_complexity_rpow {m : ℕ} (hm16 : 16 ≤ m) {α₀ α : ℝ}
    (hα₀_pos : 0 ≤ α₀) (hα₀_le1 : α₀ ≤ 1) (hα₀_le : α₀ ≤ α) :
    (m : ℝ) ^ (2 * α₀) / 2 ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  have hm16R : (16 : ℝ) ≤ m := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < m := by linarith
  have hD_nat : m * m ≤ 2 * DecisionTree.complexity (pointerFn m) := by
    have hD := le_complexity_pointerFn m
    have hmul : m * m ≤ 2 * (m * (m + 3) / 2) := by
      have hm3 : m * (m + 3) = m * m + 3 * m := by rw [Nat.mul_add, Nat.mul_comm m 3]
      omega
    omega
  have hD_real : (m : ℝ) ^ 2 / 2 ≤ (DecisionTree.complexity (pointerFn m) : ℝ) := by
    have hD' : (m : ℝ) * (m : ℝ) ≤ 2 * (DecisionTree.complexity (pointerFn m) : ℝ) := by
      exact_mod_cast hD_nat
    nlinarith
  have hD_ge1 : (1 : ℝ) ≤ (DecisionTree.complexity (pointerFn m) : ℝ) := by nlinarith
  have hD_rpow : ((m : ℝ) ^ 2 / 2) ^ α₀ ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α₀ :=
    Real.rpow_le_rpow (by positivity) hD_real hα₀_pos
  have hD_mono : (DecisionTree.complexity (pointerFn m) : ℝ) ^ α₀ ≤
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hD_ge1 hα₀_le
  have hsplit : ((m : ℝ) ^ 2 / 2) ^ α₀ = (m : ℝ) ^ (2 * α₀) / (2 : ℝ) ^ α₀ := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (m : ℝ) 2,
      ← Real.rpow_mul hm_pos.le]
    norm_num
  have h2le : (2 : ℝ) ^ α₀ ≤ 2 := by
    calc (2 : ℝ) ^ α₀ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₀_le1
      _ = 2 := Real.rpow_one 2
  calc (m : ℝ) ^ (2 * α₀) / 2
      ≤ (m : ℝ) ^ (2 * α₀) / (2 : ℝ) ^ α₀ :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
    _ = ((m : ℝ) ^ 2 / 2) ^ α₀ := hsplit.symm
    _ ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α₀ := hD_rpow
    _ ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := hD_mono

/-- **Tight quadratic separation between deterministic and bounded-error randomized query
complexity** [GoosPitassiWatson2018] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]: for every
exponent `α > 1 / 2`, there exists `m` such that
`(R_{1/3}(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem exists_randomizedComplexity_lt_complexity_rpow {α : ℝ} (hα : 1 / 2 < α) :
    ∃ m : ℕ, (randomizedComplexity (1 / 3 : ℝ≥0) (pointerFn m) : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  set α₀ : ℝ := min α 1
  have hα₀_gt : 1 / 2 < α₀ := lt_min hα (by norm_num)
  have hα₀_le1 : α₀ ≤ 1 := min_le_right α 1
  have hα₀_le : α₀ ≤ α := min_le_left α 1
  set δ : ℝ := (2 * α₀ - 1) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ δ) Filter.atTop (nhds 0) :=
    isLittleO_log_rpow_atTop hδ_pos |>.tendsto_div_nhds_zero
  have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 10))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let m : ℕ := max 16 (Nat.ceil M)
  have hm16 : 16 ≤ m := le_max_left 16 (Nat.ceil M)
  have hmM : M ≤ m := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 16 (Nat.ceil M))
  have hm_pos : (0 : ℝ) < m := by
    have : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    linarith
  have hlog_bd : Real.log (m : ℝ) / (m : ℝ) ^ δ < 1 / 10 := hM m hmM
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ δ := Real.rpow_pos_of_pos hm_pos δ
  have hlog_lt : 10 * Real.log (m : ℝ) < (m : ℝ) ^ δ := by
    rw [div_lt_iff₀ hpow_pos] at hlog_bd
    linarith
  have hlog_cube : 1000 * (Real.log (m : ℝ)) ^ 3 < (m : ℝ) ^ (2 * α₀ - 1) := by
    have hcub : (10 * Real.log (m : ℝ)) ^ 3 < ((m : ℝ) ^ δ) ^ 3 :=
      pow_lt_pow_left₀ hlog_lt (by positivity) (by omega)
    have hrpow : ((m : ℝ) ^ δ) ^ 3 = (m : ℝ) ^ (2 * α₀ - 1) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ δ) 3, ← Real.rpow_mul hm_pos.le]
      congr 1
      simp only [δ]
      ring
    linarith [show (10 * Real.log (m : ℝ)) ^ 3 = 1000 * (Real.log (m : ℝ)) ^ 3 by ring]
  obtain ⟨hlog_ge1, hlog2_le, hcb⟩ := log_bounds_of_ge_16 hm16
  have hR_bd := randomizedComplexity_pointerFn_le (m := m) (by omega)
  have hR_real : (randomizedComplexity (1 / 3 : ℝ≥0) (pointerFn m) : ℝ) ≤
      264 * (m : ℝ) * (Real.log (m : ℝ)) ^ 3 := by
    have hlog2_plus : ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) ≤ 7 * Real.log (m : ℝ) := by
      push_cast; linarith
    have h2log : 2 + Real.log (m : ℝ) ≤ 3 * Real.log (m : ℝ) := by linarith
    have hprod_log : (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) ≤
        21 * (Real.log (m : ℝ)) ^ 2 := by
      have hmul := mul_le_mul h2log hlog2_plus (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have h1 : (m : ℝ) * (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) + (m : ℝ) ≤
        22 * (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
      have hsq : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
      nlinarith
    have h2 : ((m : ℝ) * (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) + (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) ≤
        (22 * (m : ℝ) * (Real.log (m : ℝ)) ^ 2) * (12 * Real.log (m : ℝ)) :=
      mul_le_mul h1 hcb (Nat.cast_nonneg _) (by positivity)
    linarith [hR_bd.trans h2]
  have hlow := pow_div_two_le_complexity_rpow hm16 (by linarith) hα₀_le1 hα₀_le
  have hm2α : (m : ℝ) ^ (2 * α₀) = (m : ℝ) * (m : ℝ) ^ (2 * α₀ - 1) := by
    rw [← Real.rpow_one_add' hm_pos.le (by linarith : 1 + (2 * α₀ - 1) ≠ 0)]
    congr 1; ring
  refine ⟨m, ?_⟩
  rw [hm2α] at hlow
  nlinarith

/-- **Zero-error separation `R₀ = Õ(D^{3/4})`** on `pointerFn m`: for every exponent `α > 3 / 4`
and every constant `c > 0`, there exists `m` such that
`zeroErrorComplexity (pointerFn m) < c * (D(pointerFn m) : ℝ) ^ α`. -/
theorem exists_zeroErrorComplexity_lt_mul_complexity_rpow {α c : ℝ} (hα : 3 / 4 < α) (hc : 0 < c) :
    ∃ m : ℕ, zeroErrorComplexity (pointerFn m) <
      c * (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  set α₀ : ℝ := min α 1
  have hα₀_gt : 3 / 4 < α₀ := lt_min hα (by norm_num)
  have hα₀_le1 : α₀ ≤ 1 := min_le_right α 1
  have hα₀_le : α₀ ≤ α := min_le_left α 1
  have hgap : (0 : ℝ) < 2 * α₀ - 3 / 2 := by linarith
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (2 * α₀ - 3 / 2))
      Filter.atTop (nhds 0) :=
    isLittleO_log_rpow_atTop hgap |>.tendsto_div_nhds_zero
  have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 1000))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let m : ℕ := max 16 (Nat.ceil M)
  have hm16 : 16 ≤ m := le_max_left 16 (Nat.ceil M)
  have hmM : M ≤ m := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 16 (Nat.ceil M))
  have hm16R : (16 : ℝ) ≤ m := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlog_bd : Real.log (m : ℝ) / (m : ℝ) ^ (2 * α₀ - 3 / 2) < c / 1000 := hM m hmM
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (2 * α₀ - 3 / 2) := Real.rpow_pos_of_pos hm_pos _
  have hlog_mul : 1000 * Real.log (m : ℝ) < c * (m : ℝ) ^ (2 * α₀ - 3 / 2) := by
    rw [div_lt_iff₀ hpow_pos] at hlog_bd
    linarith
  obtain ⟨-, -, hcb⟩ := log_bounds_of_ge_16 hm16
  have hR0_bd := zeroErrorComplexity_pointerFn_le (m := m) (by omega)
  have hsqrt_le : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by
    have h1 : (m : ℝ) + 1 ≤ 4 * (m : ℝ) := by linarith
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt (m : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), hsqrt4]
  have hR0_real : zeroErrorComplexity (pointerFn m) ≤
      468 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.log (m : ℝ) := by
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
      simpa using Real.sqrt_le_sqrt h1
    have h1 : 8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 7 * (m : ℝ) ≤
        39 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hm1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      have hterm1 : 8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) ≤
          32 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        have ha : 8 * ((m : ℝ) + 1) ≤ 16 * (m : ℝ) := by linarith
        have := mul_le_mul ha hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        linarith
      have hterm2 : 7 * (m : ℝ) ≤ 7 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by nlinarith
      linarith
    have h2 : (8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 7 * (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) ≤
        (39 * ((m : ℝ) * Real.sqrt (m : ℝ))) * (12 * Real.log (m : ℝ)) :=
      mul_le_mul h1 hcb (Nat.cast_nonneg _) (by positivity)
    linarith [hR0_bd.trans h2]
  have hlow := pow_div_two_le_complexity_rpow hm16 (by linarith) hα₀_le1 hα₀_le
  have hm32 : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have hm2α : (m : ℝ) ^ (2 * α₀) =
      ((m : ℝ) * Real.sqrt (m : ℝ)) * (m : ℝ) ^ (2 * α₀ - 3 / 2) := by
    rw [hm32, ← Real.rpow_add hm_pos]
    congr 1; ring
  refine ⟨m, ?_⟩
  rw [hm2α] at hlow
  have hmsq_pos : 0 < (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
  have hclow : c * (((m : ℝ) * Real.sqrt (m : ℝ)) * (m : ℝ) ^ (2 * α₀ - 3 / 2) / 2) ≤
      c * (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
    mul_le_mul_of_nonneg_left hlow hc.le
  nlinarith

/-- For every exponent `α > 3 / 4`, there exists `m` with
`R₀(pointerFn m) < D(pointerFn m) ^ α`. -/
theorem exists_zeroErrorComplexity_lt_complexity_rpow {α : ℝ} (hα : 3 / 4 < α) :
    ∃ m : ℕ, zeroErrorComplexity (pointerFn m) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  simpa only [one_mul] using exists_zeroErrorComplexity_lt_mul_complexity_rpow hα zero_lt_one

/-- The pointer-function zero-error exponent `3 / 4 = 0.75` is strictly smaller than the
Saks–Wigderson NAND-tree exponent `log₂ ((1 + √33) / 4) ≈ 0.75373`. -/
theorem three_quarters_lt_logb_directionalRate :
    (3 / 4 : ℝ) < Real.logb 2 NandTree.directionalRate := by
  have h2 := NandTree.two_mul_directionalRate_sq
  have h32 := NandTree.three_halves_lt_directionalRate
  have hα_gt : (28 : ℝ) / 17 < NandTree.directionalRate := by nlinarith
  have hα4 : (8 : ℝ) < NandTree.directionalRate ^ 4 := by
    have h4 : 8 * NandTree.directionalRate ^ 4 = 17 * NandTree.directionalRate + 36 := by
      have hsq : (2 * NandTree.directionalRate ^ 2) ^ 2 = (NandTree.directionalRate + 4) ^ 2 := by
        rw [h2]
      nlinarith
    linarith
  have hlog : Real.logb 2 (8 : ℝ) < Real.logb 2 (NandTree.directionalRate ^ 4) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) hα4
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog8, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- **Refutation of the Saks–Wigderson (1986) conjecture** [SaksWigderson1986]
[MukhopadhyaySanyal2015] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]: for every constant `c > 0`,
there exists `m` such that
`R₀(pointerFn m) < c * D(pointerFn m) ^ (log₂ directionalRate)`. -/
theorem exists_zeroErrorComplexity_lt_mul_rpow_directionalRate {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, zeroErrorComplexity (pointerFn m) <
      c * (DecisionTree.complexity (pointerFn m) : ℝ) ^
        Real.logb 2 NandTree.directionalRate :=
  exists_zeroErrorComplexity_lt_mul_complexity_rpow three_quarters_lt_logb_directionalRate hc

/-- Direct negation of the Saks–Wigderson (1986) conjecture: no positive constant `c > 0` satisfies
`c * D(f) ^ (log₂ ((1 + √33) / 4)) ≤ R₀(f)` for all total Boolean functions `f`. -/
theorem not_saksWigderson_conjecture :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : BooleanFunction n),
        c * (DecisionTree.complexity f : ℝ) ^ Real.logb 2 NandTree.directionalRate ≤
          zeroErrorComplexity f := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨m, hm⟩ := exists_zeroErrorComplexity_lt_mul_rpow_directionalRate hc
  exact not_le_of_gt hm (hbound (pointerBits m) (pointerFn m))

end AsymptoticSeparations

end Cslib.QueryComplexity
