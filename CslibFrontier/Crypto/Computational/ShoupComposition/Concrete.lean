/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShoupComposition
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete security and sharpness for Shoup XOR-masking composition

This module pairs Shoup's XOR-masking domain extension (`shoupComposeEval`, `shoupComposeKeyLen`
in `CslibFrontier.Crypto.Computational.ShoupComposition`, after `[Shoup2000]` and `[HHRVW2020]`,
Section 5.1.4, Lemma 5.7, pp. 29–30) with concrete `Game.SuccWithin` bounds and tight adversarial
lower bounds:

1. **Concrete `Game.SuccWithin` transfers**:
   - `shoupCompose_succWithin_of_reduction_le`: conditional step helper lifting any caller resource
     predicate and `Game.SuccWithin` bound on base step `h` across `shoupComposeAdversary` with
     multiplicative loss `(dyadicSize (t n) : ℝ≥0)` (`≤ 2 * (t n + 1)`).
   - `shoupCompose_succWithin_isPPT`: unconditional uniform-PPT concrete transfer via
     `isPPT_shoupComposeAdversary`, lifting any uniform concrete bound `ε : ℕ → ℝ≥0` against
     `TargetCollisionFinder.IsPPT` on `h` to `(dyadicSize (t n) : ℝ≥0) * ε n` on `shoupComposeEval`
     (with additive polynomial time overhead in `isPPT_shoupComposeAdversary`, making no `(t, q, ε)`
     clock-bound overclaim).
   - `targetCollisionResistantOn_shoupCompose_of_succWithin`: asymptotic bridge back to
     `TargetCollisionResistantOn` via `Game.SuccWithin.indistinguishable_pure_false`.
2. **Concrete length-boundary attack (`shoupOverflowFinder`)**:
   when `outLen n + t n * s n < L n`, `shoupComposeEval` reads only the first
   `outLen n + t n * s n` bits of any message for **every** base compression function `h`, so
   `shoupOverflowFinder` achieves exact success probability `1` (`isPPT_shoupOverflowFinder`) and
   refutes `Game.SuccWithin` over any `{Within}` admitting it whenever `ε n r < 1`.
3. **Concrete weak-key prefix attack (`shoupPrefixFlipFinder`, `shoupPrefixWeakStep`)**:
   inside the valid regime `1 ≤ outLen n ≤ L n`, `1 ≤ t n`, and `d n ≤ baseKeyLen n`,
   `shoupPrefixFlipFinder` breaks `shoupComposeEval ... (shoupPrefixWeakStep outLen d)` with exact
   concrete success probability `((2 : ℝ≥0)⁻¹) ^ (d n)` and refutes `Game.SuccWithin` below
   `((2 : ℝ≥0)⁻¹) ^ (d n)` over any `{Within}` admitting `shoupPrefixFlipFinder L`.

## Main definitions

* `Cslib.Crypto.shoupOverflowFinder`: certified strict-PPT target-collision finder exploiting the
  `outLen n + t n * s n < L n` cascade length boundary.
* `Cslib.Crypto.shoupPrefixFlipFinder`: certified strict-PPT target-collision finder flipping bit
  `0` of `L n`-bit all-zero messages.
* `Cslib.Crypto.shoupPrefixWeakStep`: parameterized `d n`-bit weak-key compression step.

## Main results

* `Cslib.Crypto.shoupCompose_succWithin_of_reduction_le`: conditional concrete `Game.SuccWithin`
  step helper with multiplicative loss `(dyadicSize (t n) : ℝ≥0)`.
* `Cslib.Crypto.shoupCompose_succWithin_isPPT`: unconditional uniform-PPT `Game.SuccWithin`
  transfer for `shoupComposeEval`.
* `Cslib.Crypto.targetCollisionResistantOn_shoupCompose_of_succWithin`: asymptotic corollary from a
  negligible concrete bound via `Game.SuccWithin.indistinguishable_pure_false`.
* `Cslib.Crypto.succProbability_targetCollisionGame_shoupCompose_overflow_eq_one`,
  `Cslib.Crypto.not_shoupCompose_succWithin_overflow`: exact `1` length-overflow break and
  `Game.SuccWithin` refutation for arbitrary compression functions.
* `Cslib.Crypto.succProbability_targetCollisionGame_shoupCompose_prefixWeakStep_eq`,
  `Cslib.Crypto.not_shoupCompose_succWithin_prefixWeakStep`: exact `2 ^ (-(d n))` weak-key
  collision probability and `Game.SuccWithin` refutation inside the valid cascade regime.

## References

* [V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*, EUROCRYPT 2000,
  LNCS 1807, pp. 445–452][Shoup2000]
* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*, Section 5.1.4, Lemma 5.7, pp. 29–30][HHRVW2020]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Finset ProbComp Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete `Game.SuccWithin` transfers for `shoupComposeEval` -/

/-- Step helper (after `[Shoup2000]` and `[HHRVW2020]`, Section 5.1.4, Lemma 5.7, pp. 29–30),
not the cited asymptotic theorem: lifts a caller-supplied concrete target-collision bound
`hBase : Game.SuccWithin ... Within ε` on base compression `h` and resource-preservation premise
`hWithin` for `shoupComposeAdversary` to `shoupComposeEval` with multiplicative loss
`(dyadicSize (t n) : ℝ≥0)` (`≤ 2 * (t n + 1)`). -/
theorem shoupCompose_succWithin_of_reduction_le
    {Resource TargetResource : Type*}
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hs_pos : ∀ n, 1 ≤ s n)
    (hb_le : ∀ n, outLen n ≤ L n)
    (hL_le : ∀ n, L n ≤ outLen n + t n * s n)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hBase : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame baseKeyLen h (fun m w => w.length == outLen m + s m) A n))
      Within ε)
    (mapRes : ℕ → TargetResource → Resource)
    (hWithin : ∀ n r A, TargetWithin n r A →
      Within n (mapRes n r) (shoupComposeAdversary baseKeyLen outLen s t h A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) A n))
      TargetWithin
      (fun n r => (dyadicSize (t n) : ℝ≥0) * ε n (mapRes n r)) := by
  have hred := Game.SuccWithin.of_reduction hBase
    (shoupComposeAdversary baseKeyLen outLen s t h) mapRes
    (fun n _ => (dyadicSize (t n) : ℝ≥0)) (fun _ _ => 0) hWithin
    fun n _ A _ => by
      simpa only [add_zero] using succProbability_targetCollisionGame_shoupCompose_le
        A n (hs_pos n) (hb_le n) (hL_le n) (h_len n)
  exact hred.mono fun _ _ => by simp only [add_zero, le_rfl]

/-- Concrete uniform-PPT `Game.SuccWithin` transfer for Shoup's cascade (`[Shoup2000]`;
`[HHRVW2020]`, Section 5.1.4, Lemma 5.7, pp. 29–30): whenever the parameter schedules and `h` are
plain polynomial time and `h` has uniform concrete collision bound `ε n` against all
`TargetCollisionFinder.IsPPT` adversaries, `shoupComposeEval` satisfies `Game.SuccWithin` against
`TargetCollisionFinder.IsPPT` with bound `(dyadicSize (t n) : ℝ≥0) * ε n` (incurring the additive
polynomial runtime overhead of `isPPT_shoupComposeAdversary`, with no running-time clock claim). -/
theorem shoupCompose_succWithin_isPPT
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    {ε : ℕ → ℝ≥0}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hb_le : ∀ n, outLen n ≤ L n)
    (hL_le : ∀ n, L n ≤ outLen n + t n * s n)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hBase : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame baseKeyLen h (fun m w => w.length == outLen m + s m) A n))
      (fun _ (_ : Unit) A => A.IsPPT) (fun n _ => ε n)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) A n))
      (fun _ (_ : Unit) A => A.IsPPT)
      (fun n _ => (dyadicSize (t n) : ℝ≥0) * ε n) :=
  shoupCompose_succWithin_of_reduction_le hs_pos hb_le hL_le h_len hBase (fun _ r => r)
    fun _ _ _ ha => isPPT_shoupComposeAdversary hbase hout hs ht hh h_len ha

/-- Asymptotic corollary bridging `shoupCompose_succWithin_isPPT` back to
`TargetCollisionResistantOn` (via `Game.SuccWithin.indistinguishable_pure_false`): a uniform
negligible concrete `Game.SuccWithin` bound on `h` implies `TargetCollisionResistantOn` of
`shoupComposeEval` (`targetCollisionResistantOn_shoupCompose`). -/
theorem targetCollisionResistantOn_shoupCompose_of_succWithin
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    {ε : ℕ → ℝ≥0}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hb_le : ∀ n, outLen n ≤ L n)
    (hL_le : ∀ n, L n ≤ outLen n + t n * s n)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hBase : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame baseKeyLen h (fun m w => w.length == outLen m + s m) A n))
      (fun _ (_ : Unit) A => A.IsPPT) (fun n _ => ε n))
    (hneg : Negligible ε) :
    TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) := by
  refine Game.SuccWithin.indistinguishable_pure_false (fun _ : ℕ → Unit => True)
    (shoupCompose_succWithin_isPPT hbase hout hs ht hh hs_pos hb_le hL_le h_len hBase)
    (fun A hA => ⟨fun _ => (), trivial, fun _ => hA⟩) fun _ _ => ?_
  have hloss : PolynomiallyBounded (fun n => dyadicSize (t n)) :=
    dyadicSize_polynomiallyBounded.comp ht.polynomiallyBounded
  simpa only [mul_comm] using hneg.polynomiallyBounded_mul hloss

/-! ### Sharpness at the input-length boundary (`outLen n + t n * s n < L n`) -/

/-- Target-collision finder exploiting messages longer than `bound n`: chooses `0^{L n}` before
seeing the key and returns the `L n`-bit word differing only at bit index `bound n`. -/
@[expose] def shoupOverflowFinder (L bound : ℕ → ℕ) : TargetCollisionFinder where
  choose n := pure (List.replicate (L n) false, [])
  find n _ _ :=
    pure (List.replicate (bound n) false ++ [true] ++ List.replicate (L n - (bound n + 1)) false)

/-- `shoupOverflowFinder L bound` is uniformly strict PPT whenever `L` and `bound` are plain
polynomial time. -/
theorem isPPT_shoupOverflowFinder {L bound : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hbound : ComputableInPolyTime bound encUnary encUnary) :
    (shoupOverflowFinder L bound).IsPPT := by
  refine ⟨?_, ?_⟩
  · dsimp only [shoupOverflowFinder]
    ppt
  · dsimp only [shoupOverflowFinder]
    ppt

private theorem listRow_zero_eq_of_lt {b : ℕ} {x₀ x₁ : List Bool}
    (hagree : ∀ j < b, x₀.getD j false = x₁.getD j false) :
    BitString.listRow b 0 x₀ = BitString.listRow b 0 x₁ := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [BitString.length_listRow] at hj
  rw [BitString.getElem_listRow hj, BitString.getElem_listRow hj, Nat.zero_mul, Nat.zero_add]
  exact hagree j hj

private theorem shoupChunk_eq_of_lt {b s t k : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t)
    {x₀ x₁ : List Bool}
    (hagree : ∀ j < b + t * s, x₀.getD j false = x₁.getD j false) :
    shoupChunk b s k x₀ = shoupChunk b s k x₁ := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [length_shoupChunk] at hj
  have hgetD (l : List Bool) (i : ℕ) : (l.drop b).getD i false = l.getD (b + i) false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [shoupChunk]
  rw [BitString.getElem_listRow hj, BitString.getElem_listRow hj, hgetD, hgetD]
  apply hagree
  have hkm : (k - 1) * s + s ≤ t * s := by
    have : k - 1 + 1 ≤ t := by omega
    calc (k - 1) * s + s = (k - 1 + 1) * s := by ring
      _ ≤ t * s := Nat.mul_le_mul_right s this
  omega

private theorem shoupState_eq_of_prefix_agree {b s t : ℕ}
    (step : List Bool → List Bool) (masks x₀ x₁ : List Bool)
    (hagree : ∀ j < b + t * s, x₀.getD j false = x₁.getD j false) :
    ∀ k ≤ t, shoupState b s step masks x₀ k = shoupState b s step masks x₁ k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact listRow_zero_eq_of_lt fun j hj => hagree j (hj.trans_le (Nat.le_add_right _ _))
  | succ k ih =>
    intro hk
    simp only [shoupState, shoupStepInput]
    rw [ih (Nat.le_of_succ_le hk),
      shoupChunk_eq_of_lt (Nat.succ_pos k) hk hagree]

/-- For every compression function `h`, `shoupComposeEval` ignores all bits at indices
`≥ outLen n + t n * s n`: if `outLen n + t n * s n < L n`, `shoupOverflowFinder` wins
`targetCollisionGame` with exact probability `1`. -/
theorem succProbability_targetCollisionGame_shoupCompose_overflow_eq_one
    (baseKeyLen outLen s t L : ℕ → ℕ)
    (h : ℕ → List Bool → List Bool → List Bool)
    {n : ℕ} (hgt : outLen n + t n * s n < L n) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m)
          (shoupOverflowFinder L (fun m => outLen m + t m * s m)) n)) = 1 := by
  let bound := outLen n + t n * s n
  let x₀ := List.replicate (L n) false
  let x₁ := List.replicate bound false ++ [true] ++ List.replicate (L n - (bound + 1)) false
  have hx₁_len : x₁.length = L n := by
    simp only [x₁, bound, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hne : x₀ ≠ x₁ := fun heq => by
    have hget := congrArg (fun l : List Bool => l.getD bound false) heq
    have h0 : x₀.getD bound false = false := by
      simp only [x₀, bound, List.getD_eq_getElem?_getD, List.getElem?_replicate, hgt, ↓reduceIte,
        Option.getD_some]
    have h1 : x₁.getD bound false = true := by
      simp only [x₁, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [h0, h1] at hget
    cases hget
  have hcol : ∀ K : List Bool,
      shoupComposeEval baseKeyLen outLen s t h n K x₀ =
        shoupComposeEval baseKeyLen outLen s t h n K x₁ := fun K => by
    apply shoupState_eq_of_prefix_agree _ _ _ _ fun j hj => by
      have hjL : j < L n := hj.trans hgt
      have h0 : x₀.getD j false = false := by
        simp only [x₀, List.getD_eq_getElem?_getD, List.getElem?_replicate, hjL, ↓reduceIte,
          Option.getD_some]
      have h1 : x₁.getD j false = false := by
        have hj' : j < (List.replicate bound false).length := by simp [bound, hj]
        simp only [x₁, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hj', List.getElem?_replicate, bound, hj, ↓reduceIte,
          Option.getD_some]
      exact h0.trans h1.symm
    exact le_rfl
  have hwin : ∀ K : List Bool,
      isCollision (shoupComposeEval baseKeyLen outLen s t h n) (fun m x => x.length == L m) n
        K x₀ x₁ = true := fun K =>
    isCollision_eq_true_iff.mpr ⟨by simp [x₀], by simp [hx₁_len], hne, hcol K⟩
  have hev : ProbComp.eval
      (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
        (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m)
        (shoupOverflowFinder L (fun m => outLen m + t m * s m)) n) = PMF.pure true := by
    simp only [targetCollisionGame, shoupOverflowFinder, BitString.eval_sampleList, pmf_norm]
    rw [← PMF.bind_const (BitString.uniformList (shoupComposeKeyLen baseKeyLen outLen t n))
      (PMF.pure true)]
    exact PMF.bind_congr_on_support _ _ _ fun K _ => congrArg PMF.pure (hwin K)
  rw [hev]
  simp [Game.succProbability]

/-- Whenever `outLen n + t n * s n < L n`, `shoupOverflowFinder` refutes `Game.SuccWithin` over
any `{Within}` admitting it with bound `ε n r < 1`, for **every** base compression function `h`. -/
theorem not_shoupCompose_succWithin_overflow
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (baseKeyLen outLen s t L : ℕ → ℕ)
    (h : ℕ → List Bool → List Bool → List Bool)
    {n : ℕ} {r : Resource}
    (hgt : outLen n + t n * s n < L n)
    (hA : Within n r (shoupOverflowFinder L (fun m => outLen m + t m * s m)))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) A m))
      Within ε := by
  intro hsec
  have hle := hsec n r _ hA
  rw [succProbability_targetCollisionGame_shoupCompose_overflow_eq_one baseKeyLen outLen s t L h
    hgt] at hle
  exact not_le.mpr (hle.trans_lt hε) le_rfl

/-- If `outLen n + t n * s n < L n` at every `n` with polynomial-time schedules, `shoupComposeEval`
fails `TargetCollisionResistantOn` for **every** base compression function `h`. -/
theorem not_targetCollisionResistantOn_shoupCompose_overflow
    {baseKeyLen outLen s t L : ℕ → ℕ}
    (h : ℕ → List Bool → List Bool → List Bool)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hgt : ∀ n, outLen n + t n * s n < L n) :
    ¬ TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) := by
  have hbound : ComputableInPolyTime (fun m => outLen m + t m * s m) encUnary encUnary := by
    fun_prop
  refine not_targetCollisionResistantOn_of_le_succProbability one_ne_zero
    (shoupOverflowFinder L (fun m => outLen m + t m * s m))
    (isPPT_shoupOverflowFinder hL hbound) fun n => ?_
  exact (succProbability_targetCollisionGame_shoupCompose_overflow_eq_one
    baseKeyLen outLen s t L h (hgt n)).ge

/-! ### Exact weak-key concrete break inside the valid cascade regime -/

/-- Target-collision finder flipping bit `0` of the all-zero `L n`-bit message (`0^{L n}` vs
`true :: 0^{L n - 1}`). -/
@[expose] def shoupPrefixFlipFinder (L : ℕ → ℕ) : TargetCollisionFinder where
  choose n := pure (List.replicate (L n) false, [])
  find n _ _ := pure (true :: List.replicate (L n - 1) false)

/-- `shoupPrefixFlipFinder L` is uniformly strict PPT whenever `L` is plain polynomial time. -/
theorem isPPT_shoupPrefixFlipFinder {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) :
    (shoupPrefixFlipFinder L).IsPPT := by
  refine ⟨?_, ?_⟩
  · dsimp only [shoupPrefixFlipFinder]
    ppt
  · dsimp only [shoupPrefixFlipFinder]
    ppt

/-- Compression step with a `d n`-bit weak key prefix: returns `0^{outLen n}` whenever
`k.take (d n) = 0^{d n}`, and otherwise returns the `outLen n`-bit chaining prefix `listRow` of
`w`. -/
@[expose] def shoupPrefixWeakStep (outLen d : ℕ → ℕ) (n : ℕ) (k w : List Bool) : List Bool :=
  if k.take (d n) == List.replicate (d n) false then
    List.replicate (outLen n) false
  else
    BitString.listRow (outLen n) 0 w

@[simp]
theorem length_shoupPrefixWeakStep (outLen d : ℕ → ℕ) (n : ℕ) (k w : List Bool) :
    (shoupPrefixWeakStep outLen d n k w).length = outLen n := by
  dsimp only [shoupPrefixWeakStep]
  split_ifs <;> simp

/-- `shoupPrefixWeakStep outLen d` is computable in plain polynomial time whenever `outLen` and `d`
are plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_shoupPrefixWeakStep {outLen d : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      shoupPrefixWeakStep outLen d p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  let hp := ComputableInPolyTime.id' (encIn := encKeyedInput encBits)
  have hn := hp.fst'
  have hk := hp.snd'.fst'
  have hw := hp.snd'.snd'
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      p.2.1.take (d p.1) == List.replicate (d p.1) false) (encKeyedInput encBits) encBool :=
    (ComputableInPolyTime.bitsTakeWithInput hk (hd.comp hn)).beq
      ((ComputableInPolyTime.bitsReplicate false).comp (hd.comp hn))
  exact ComputableInPolyTime.ite hcond
    ((ComputableInPolyTime.bitsReplicate false).comp (hout.comp hn))
    (ComputableInPolyTime.bitsRowWithInput (hout.comp hn) (.const 0) hw)

private theorem shoupComposeEval_prefixWeakStep_true {baseKeyLen outLen s t d : ℕ → ℕ}
    {n : ℕ} (ht : 1 ≤ t n) (hout : 1 ≤ outLen n)
    {K x₀ x₁ : List Bool}
    (hdrop : x₀.drop (outLen n) = x₁.drop (outLen n))
    (hweak : (BitString.listRow (baseKeyLen n) 0 K).take (d n) = List.replicate (d n) false) :
    shoupComposeEval baseKeyLen outLen s t (shoupPrefixWeakStep outLen d) n K x₀ =
      shoupComposeEval baseKeyLen outLen s t (shoupPrefixWeakStep outLen d) n K x₁ := by
  have hk_step : ∀ w : List Bool,
      shoupPrefixWeakStep outLen d n (BitString.listRow (baseKeyLen n) 0 K) w =
        List.replicate (outLen n) false := fun w => by
    simp [shoupPrefixWeakStep, hweak]
  have hstep : ∀ k, 1 ≤ k → ∀ x,
      shoupState (outLen n) (s n)
        (shoupPrefixWeakStep outLen d n (BitString.listRow (baseKeyLen n) 0 K))
        (K.drop (baseKeyLen n)) x k =
      List.replicate (outLen n) false := by
    intro k hk x
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp only [shoupState, hk_step]
  have _ := hout
  have _ := hdrop
  dsimp only [shoupComposeEval, shoupCascade]
  rw [hstep (t n) ht x₀, hstep (t n) ht x₁]

private theorem shoupState_prefixWeakStep_inj {outLen s d : ℕ → ℕ} {n : ℕ}
    {k masks x₀ x₁ : List Bool}
    (hstrong : k.take (d n) ≠ List.replicate (d n) false) :
    ∀ stepIdx,
      shoupState (outLen n) (s n) (shoupPrefixWeakStep outLen d n k) masks x₀ stepIdx =
        shoupState (outLen n) (s n) (shoupPrefixWeakStep outLen d n k) masks x₁ stepIdx →
      BitString.listRow (outLen n) 0 x₀ = BitString.listRow (outLen n) 0 x₁ := by
  intro stepIdx
  induction stepIdx with
  | zero => exact id
  | succ m ih =>
    intro heq
    have hstep : ∀ w, shoupPrefixWeakStep outLen d n k w = BitString.listRow (outLen n) 0 w :=
      fun w => by
        simp only [shoupPrefixWeakStep, beq_iff_eq, hstrong, ↓reduceIte]
    simp only [shoupState, hstep, shoupStepInput] at heq
    have hrow : ∀ (a : List Bool), a.length = outLen n → ∀ c,
        BitString.listRow (outLen n) 0 (a ++ c) = a := fun a ha c => by
      simp only [BitString.listRow, Nat.zero_mul, List.drop_zero, List.append_assoc]
      exact List.take_left' ha
    rw [hrow _ (BitString.length_listXor _ _) _,
      hrow _ (BitString.length_listXor _ _) _] at heq
    have hlen (u : List Bool) :
        (shoupState (outLen n) (s n) (shoupPrefixWeakStep outLen d n k) masks u m).length =
          outLen n := by
      cases m with
      | zero => exact BitString.length_listRow _ _ _
      | succ _ => exact length_shoupPrefixWeakStep _ _ _ _ _
    have hinj := (BitString.listXor_pair_left_inj (hlen x₀) (hlen x₁)
      (BitString.listRow (outLen n) (padicValNat 2 (m + 1)) masks)).mp heq
    exact ih hinj

private theorem uniformList_take_replicate_false (d : ℕ) :
    ((BitString.uniformList d).map (fun p => decide (p = List.replicate d false))) true =
      (1 : ENNReal) / 2 ^ d := by
  have heq : (BitString.uniformList d).map (fun p => decide (p = List.replicate d false)) =
      (PMF.uniformOfFintype (Fin d → Bool)).map
        (fun r => decide (List.ofFn r = List.replicate d false)) := by
    simp only [BitString.uniformList, PMF.map_comp, Function.comp_def]
  rw [heq, PMF.map_apply, tsum_fintype]
  have huniq : Finset.univ.filter (fun r : Fin d → Bool =>
      decide (List.ofFn r = List.replicate d false) = true) = {fun _ => false} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have := congrArg (fun l : List Bool => l.getD i.val false) h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
        Option.getD_some, List.getElem?_replicate] at this
      exact this
    · intro h
      subst h
      exact List.ext_getElem (by simp) fun i hi _ => by simp
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
  · intro r _ hr
    have hne : decide (List.ofFn r = List.replicate d false) ≠ true := by
      intro h
      exact hr (by
        have : r ∈ Finset.univ.filter (fun r : Fin d → Bool =>
            decide (List.ofFn r = List.replicate d false) = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [huniq, Finset.mem_singleton] at this
        exact this)
    simp [hne]
  · intro h; simp at h

private theorem isCollision_prefixWeakStep_iff
    (baseKeyLen outLen s t L d : ℕ → ℕ)
    {n : ℕ} (ht : 1 ≤ t n) (hout : 1 ≤ outLen n) (hb_le : outLen n ≤ L n)
    (hd : d n ≤ baseKeyLen n)
    {K : List Bool} (hK : K.length = shoupComposeKeyLen baseKeyLen outLen t n) :
    isCollision (shoupComposeEval baseKeyLen outLen s t (shoupPrefixWeakStep outLen d) n)
      (fun m x => x.length == L m) n K
      (List.replicate (L n) false) (true :: List.replicate (L n - 1) false) =
    decide (K.take (d n) = List.replicate (d n) false) := by
  let x₀ := List.replicate (L n) false
  let x₁ := true :: List.replicate (L n - 1) false
  have hx₀_len : x₀.length = L n := List.length_replicate
  have hx₁_len : x₁.length = L n := by
    simp only [x₁, List.length_cons, List.length_replicate]
    omega
  have hne : x₀ ≠ x₁ := fun heq => by
    have h0 := congrArg (fun l : List Bool => l.getD 0 false) heq
    cases hL : L n with
    | zero => omega
    | succ m =>
      simp only [x₀, x₁, hL, List.replicate_succ, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some] at h0
      cases h0
  have hx_row_ne : BitString.listRow (outLen n) 0 x₀ ≠ BitString.listRow (outLen n) 0 x₁ := by
    intro heq
    have h0 := congrArg (fun l : List Bool => l.getD 0 false) heq
    rw [BitString.getD_listRow hout, BitString.getD_listRow hout, Nat.zero_mul, Nat.zero_add] at h0
    cases hL : L n with
    | zero => omega
    | succ m =>
      simp only [x₀, x₁, hL, List.replicate_succ, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some] at h0
      cases h0
  have hrow_k : (BitString.listRow (baseKeyLen n) 0 K).take (d n) = K.take (d n) := by
    have hdK : d n ≤ K.length := by
      rw [hK]
      exact hd.trans (Nat.le_add_right _ _)
    simp only [BitString.listRow, Nat.zero_mul, List.drop_zero, List.take_take, min_eq_left hd,
      List.take_append_of_le_length hdK]
  by_cases hweak : K.take (d n) = List.replicate (d n) false
  · rw [decide_eq_true hweak, isCollision_eq_true_iff]
    refine ⟨by rw [hx₀_len, beq_self_eq_true], by rw [hx₁_len, beq_self_eq_true], hne, ?_⟩
    exact shoupComposeEval_prefixWeakStep_true ht hout
      (by
        have h0 : x₀.drop (outLen n) = List.replicate (L n - outLen n) false := by
          simp [x₀, List.drop_replicate]
        have h1 : x₁.drop (outLen n) = List.replicate (L n - outLen n) false := by
          obtain ⟨o', ho'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : outLen n ≠ 0)
          rw [ho']
          simp only [x₁, List.drop_succ_cons, List.drop_replicate]
          congr 1
          omega
        rw [h0, h1])
      (hrow_k.symm ▸ hweak)
  · rw [decide_eq_false hweak, Bool.eq_false_iff, ne_eq, isCollision_eq_true_iff]
    rintro ⟨_, _, _, hcol⟩
    exact hx_row_ne (shoupState_prefixWeakStep_inj (hrow_k ▸ hweak) (t n) hcol)

/-- Exact concrete collision probability `((2 : ℝ≥0)⁻¹) ^ (d n)` of `shoupPrefixFlipFinder L`
against `shoupComposeEval` over `shoupPrefixWeakStep outLen d` when `1 ≤ t n`, `1 ≤ outLen n ≤ L n`,
and `d n ≤ baseKeyLen n`. -/
theorem succProbability_targetCollisionGame_shoupCompose_prefixWeakStep_eq
    (baseKeyLen outLen s t L d : ℕ → ℕ)
    {n : ℕ} (ht : 1 ≤ t n) (hout : 1 ≤ outLen n) (hb_le : outLen n ≤ L n)
    (hd : d n ≤ baseKeyLen n) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t (shoupPrefixWeakStep outLen d))
          (fun m x => x.length == L m) (shoupPrefixFlipFinder L) n)) =
      ((2 : ℝ≥0)⁻¹) ^ (d n) := by
  have hkey_len : d n ≤ shoupComposeKeyLen baseKeyLen outLen t n :=
    hd.trans (Nat.le_add_right _ _)
  have heval : ProbComp.eval
      (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
        (shoupComposeEval baseKeyLen outLen s t (shoupPrefixWeakStep outLen d))
        (fun m x => x.length == L m) (shoupPrefixFlipFinder L) n) =
      (BitString.uniformList (d n)).map (fun p => decide (p = List.replicate (d n) false)) := by
    simp only [targetCollisionGame, shoupPrefixFlipFinder, BitString.eval_sampleList, pmf_norm]
    have hsplit : BitString.uniformList (shoupComposeKeyLen baseKeyLen outLen t n) =
        (BitString.uniformList (d n)).bind fun p =>
          (BitString.uniformList (shoupComposeKeyLen baseKeyLen outLen t n - d n)).map
            (p ++ ·) := by
      conv_lhs => rw [show shoupComposeKeyLen baseKeyLen outLen t n =
        d n + (shoupComposeKeyLen baseKeyLen outLen t n - d n) by omega,
        BitString.uniformList_add]
    calc (BitString.uniformList (shoupComposeKeyLen baseKeyLen outLen t n)).bind
          (fun K => PMF.pure (isCollision
            (shoupComposeEval baseKeyLen outLen s t (shoupPrefixWeakStep outLen d) n)
            (fun m x => x.length == L m) n K
            (List.replicate (L n) false) (true :: List.replicate (L n - 1) false)))
        = (BitString.uniformList (shoupComposeKeyLen baseKeyLen outLen t n)).map
            (fun K => decide (K.take (d n) = List.replicate (d n) false)) := by
          simp only [PMF.map]
          refine PMF.bind_congr_on_support _ _ _ fun K hK => ?_
          rw [isCollision_prefixWeakStep_iff baseKeyLen outLen s t L d ht hout hb_le hd
            (BitString.length_of_mem_support_uniformList hK)]
          rfl
      _ = _ := by
          rw [hsplit, PMF.map_bind]
          simp only [Function.comp_def, PMF.map]
          refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
          have hp_len := BitString.length_of_mem_support_uniformList hp
          simp only [PMF.bind_bind, PMF.pure_bind]
          rw [← PMF.bind_const (BitString.uniformList _)
            (PMF.pure (decide (p = List.replicate (d n) false)))]
          refine PMF.bind_congr_on_support _ _ _ fun q _ => ?_
          simp [List.take_left' hp_len]
  rw [Game.succProbability, heval, uniformList_take_replicate_false, one_div,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat, inv_pow]

/-- Inside the valid cascade regime (`1 ≤ t n`, `1 ≤ outLen n ≤ L n`, `d n ≤ baseKeyLen n`),
`shoupPrefixFlipFinder L` refutes `Game.SuccWithin` for `shoupComposeEval` with
`shoupPrefixWeakStep outLen d` over any `{Within}` admitting it whenever
`ε n r < ((2 : ℝ≥0)⁻¹) ^ (d n)`. -/
theorem not_shoupCompose_succWithin_prefixWeakStep
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (baseKeyLen outLen s t L d : ℕ → ℕ)
    {n : ℕ} {r : Resource}
    (ht : 1 ≤ t n) (hout : 1 ≤ outLen n) (hb_le : outLen n ≤ L n) (hd : d n ≤ baseKeyLen n)
    (hA : Within n r (shoupPrefixFlipFinder L))
    (hε : ε n r < ((2 : ℝ≥0)⁻¹) ^ (d n)) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t (shoupPrefixWeakStep outLen d))
          (fun m x => x.length == L m) A m))
      Within ε := by
  intro hsec
  have hle := hsec n r _ hA
  rw [succProbability_targetCollisionGame_shoupCompose_prefixWeakStep_eq
    baseKeyLen outLen s t L d ht hout hb_le hd] at hle
  exact not_le.mpr (hle.trans_lt hε) le_rfl

end Cslib.Crypto
