/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Crypto.Computational.OneWay.LengthPreserving
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# A one-way function whose iterates are not one-way

If one-way functions exist, then some **length-preserving** one-way function `f`
(`|f x| = |x|`) has iterates `x ↦ f^[k |x|] x` that are polynomial-time computable
(`ComputableInPolyTime`) yet inverted with non-negligible probability by a uniform strict-PPT
inverter (and hence not one-way), for every count `k` with `k n ≥ 2` for all large `n`
([AroraBarak07], Chapter 10, Exercise 4). In particular this holds for `k n = ⌈n ^ c⌉` with any
real `c > 0`. By contrast, iterating a one-way *permutation* by an efficiently computable count
that is eventually positive gives a one-way permutation; a count of zero gives the identity.

The length-preserving construction (`Cslib.Crypto.IterateCounterexample.collapsePreserving`) starts
from a length-preserving one-way function `g` (`OneWay.exists_lengthPreserving`). Call a word
*low-zero* when its first `⌊|w| / 2⌋` bits are all `false` (this holds automatically when
`|w| < 2`, since `⌊|w| / 2⌋ = 0`). Then

* `f x = 0^|x|` when `x` is low-zero (including `|x| < 2`), and
* `f x = 0^(⌊|x| / 2⌋) ++ 1 :: g x₂` otherwise, where `x = x₁ ++ b :: x₂` with
  `|x₁| = ⌊|x| / 2⌋` and `|x₂| = |x| - ⌊|x| / 2⌋ - 1`.

Both branches have length `|x|`, and every image is low-zero, so `f^[j + 2] x = 0^|x|` for every
`j` and `x`. Because `x ↦ f^[k |x|] x` agrees with `x ↦ 0^|x|` for all sufficiently long `x`
(and coincides with a fixed constant iterate at each shorter length), the iterate is computable in
polynomial time for every eventually-`≥ 2` count `k`, and the constant inverter answering `0^n`
succeeds with probability `1` at every large length. Inverting `f` itself at length
`2 m + 1 + even.toNat` reduces to inverting `g` at length `m` via `splitInverter`, up to the
probability `2^-(⌊n / 2⌋)` of a low-zero input.

The file also retains the length-expanding variant `Cslib.Crypto.IterateCounterexample.collapse`
(`|collapse g x| = |x| + 2 |g x| + 1`), which applies to any fixed-output-length `g` and is reused
by downstream hash-chain separations; note that its super-logarithmic iterates have superpolynomial
output length.

## Main definitions

* `Cslib.Crypto.IterateCounterexample.collapsePreserving`: the length-preserving one-way function
  `f` built from a length-preserving `g`.
* `Cslib.Crypto.IterateCounterexample.splitInverter`: the parity-indexed inverter reduction for
  `collapsePreserving`.
* `Cslib.Crypto.IterateCounterexample.collapse`: the length-expanding variant for general
  fixed-output-length `g`.

## Main results

* `Cslib.Crypto.IterateCounterexample.oneWay_collapsePreserving`: `collapsePreserving g` is one-way
  when `g` is one-way, through the strict-PPT reduction `splitInverter` (`isPPT_splitInverter`).
* `Cslib.Crypto.IterateCounterexample.length_collapsePreserving`,
  `Cslib.Crypto.IterateCounterexample.iterate_collapsePreserving`: exact length preservation and
  collapse to `0^|x|` from two steps onward.
* `Cslib.Crypto.IterateCounterexample.computableInPolyTime_iterate_collapsePreserving`,
  `Cslib.Crypto.IterateCounterexample.not_negligible_inversionGame_iterate_collapsePreserving`,
  `Cslib.Crypto.IterateCounterexample.not_oneWay_iterate_collapsePreserving`: every iterate with
  eventually at least two steps is polynomial-time computable, inverted with non-negligible
  probability by `0^n`, and hence not one-way.
* `Cslib.Crypto.IterateCounterexample.oneWay_collapse`,
  `Cslib.Crypto.IterateCounterexample.length_collapse`,
  `Cslib.Crypto.IterateCounterexample.iterate_collapse_eq`,
  `Cslib.Crypto.IterateCounterexample.not_oneWay_iterate_collapse`: the corresponding results for
  the length-expanding variant `collapse`.
* `Cslib.Crypto.exists_oneWay_not_oneWay_iterate`,
  `Cslib.Crypto.exists_oneWay_not_oneWay_iterate_ceil_rpow`: the exercise, with a length-preserving
  witness whose iterates are polynomial-time computable yet fail inversion security.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07], Chapter 10, Exercise 4, printed p. 204 (PDF p. 220).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace IterateCounterexample

/-- A word is low-zero when its first `⌊|w| / 2⌋` bits are all `false`. -/
def lowZero (w : List Bool) : Bool :=
  decide (w.take (w.length / 2) = List.replicate (w.length / 2) false)

/-- The length-preserving marked image of a value `w` after `half` leading zeros:
`0^half ++ true :: w`. -/
def markPreserving (half : ℕ) (w : List Bool) : List Bool :=
  List.replicate half false ++ true :: w

/-- The length-expanding marked image of a value `w` at input length `n`: `n + |w|` zeros, a
`true` marker, then `w`. -/
def mark (n : ℕ) (w : List Bool) : List Bool :=
  List.replicate (n + w.length) false ++ true :: w

/-- The length-expanding one-way function whose iterates collapse: on a low-zero input `x`, the
all-zero word of the marked image's length `|x| + 2 |g x| + 1`; otherwise the marked image of
`g x`. Super-logarithmic iterates of this variant have superpolynomial output length; see
`collapsePreserving` for the length-preserving construction. -/
def collapse (g : List Bool → List Bool) (x : List Bool) : List Bool :=
  if lowZero x then List.replicate (x.length + 2 * (g x).length + 1) false
  else mark x.length (g x)

private theorem lowZero_replicate (n : ℕ) : lowZero (List.replicate n false) = true := by
  simp [lowZero, List.take_replicate, Nat.div_le_self]

private theorem lowZero_uniformList_le (n : ℕ) :
    (BitString.uniformList n).bind (fun x => PMF.pure (lowZero x)) true ≤
      ((1 / 2 : ℝ≥0) ^ (n / 2) : ℝ≥0) := by
  have hcongr : (BitString.uniformList n).bind (fun x => PMF.pure (lowZero x)) =
      ((BitString.uniformList n).map (List.take (n / 2))).bind
        (fun w => PMF.pure (decide (w = List.replicate (n / 2) false))) := by
    rw [PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun x hx => by
      rw [Function.comp_apply, lowZero, BitString.length_of_mem_support_uniformList hx]
  rw [hcongr, PMF.bind_pure_decide_eq_apply_true',
    BitString.uniformList_take (Nat.div_le_self n 2)]
  refine (BitString.uniformList_apply_le _ _).trans_eq ?_
  rw [ENNReal.coe_pow, one_div, one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
    ENNReal.inv_pow]

private theorem eq_of_markPreserving_eq {p q : ℕ} {u v : List Bool}
    (h : markPreserving p u = markPreserving q v) : p = q ∧ u = v := by
  unfold markPreserving at h
  induction p generalizing q <;> cases q <;> simp_all [List.replicate_succ]

private theorem lowZero_mark (n : ℕ) (w : List Bool) : lowZero (mark n w) = true := by
  have hle : (mark n w).length / 2 ≤ (List.replicate (n + w.length) false).length := by
    simp only [mark, List.length_append, List.length_replicate, List.length_cons]
    omega
  simp only [lowZero, decide_eq_true_eq]
  unfold mark at hle ⊢
  rw [List.take_append_of_le_length hle, List.take_replicate,
    Nat.min_eq_left (by simpa using hle)]

/-- Every image of `collapse g` is low-zero. -/
private theorem lowZero_collapse (g : List Bool → List Bool) (x : List Bool) :
    lowZero (collapse g x) = true := by
  unfold collapse
  split
  · exact lowZero_replicate _
  · exact lowZero_mark _ _

/-- A marked image determines its value. -/
private theorem eq_of_mark_eq {n m : ℕ} {u v : List Bool} (h : mark n u = mark m v) : u = v :=
  (eq_of_markPreserving_eq (p := n + u.length) (q := m + v.length) h).2

private theorem collapse_of_lowZero (g : List Bool → List Bool) {w : List Bool}
    (hw : lowZero w = true) :
    collapse g w = List.replicate (w.length + 2 * (g w).length + 1) false := by
  rw [collapse, ite_eq_left hw]

/-- Both branches of `collapse g` have length `|x| + 2 |g x| + 1`. With `g` of fixed output
length, `collapse g` therefore has fixed output length too. -/
theorem length_collapse (g : List Bool → List Bool) (x : List Bool) :
    (collapse g x).length = x.length + 2 * (g x).length + 1 := by
  unfold collapse mark
  split <;> simp only [List.length_replicate, List.length_append, List.length_cons]
  omega

/-- **Second images coincide.** If `g` has fixed output length, then at least two steps of
`collapse g` send all inputs of the same length to the same word. -/
theorem iterate_collapse_eq {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ input, (g input).length = length input.length) (j : ℕ) {x y : List Bool}
    (hxy : x.length = y.length) : (collapse g)^[j + 2] x = (collapse g)^[j + 2] y := by
  have hfirst : (collapse g x).length = (collapse g y).length := by
    rw [length_collapse, length_collapse, hlen, hlen, hxy]
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  exact congrArg _ (show collapse g (collapse g x) = collapse g (collapse g y) by
    rw [collapse_of_lowZero g (lowZero_collapse g x), collapse_of_lowZero g (lowZero_collapse g y),
      hlen, hlen, hfirst])

/-- **Iterates of `collapse g` are not one-way.** For `g` of fixed output length and a count `k`
with `k n ≥ 2` for all large `n`, the constant inverter answering `0^n` inverts
`x ↦ (collapse g)^[k |x|] x` with probability one at every such length. -/
theorem not_oneWay_iterate_collapse {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ input, (g input).length = length input.length) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, 2 ≤ k n) :
    ¬ OneWay (fun x => (collapse g)^[k x.length] x) := by
  intro hf
  refine not_negligible_const one_ne_zero
    ((hf.inversion_negligible (fun n _ => pure (List.replicate n false)) (by realize_ppt)).congr'
      ?_)
  filter_upwards [hk] with n hn
  obtain ⟨j, hj⟩ : ∃ j, k n = j + 2 := ⟨k n - 2, by omega⟩
  have hgame : ProbComp.eval (inversionGame (fun x => (collapse g)^[k x.length] x)
      (fun n _ => pure (List.replicate n false)) n) = PMF.pure true := by
    refine (by simp [inversionGame, inversionExperiment] : _ = (BitString.uniformList n).map
      fun x => (collapse g)^[k (List.replicate n false).length] (List.replicate n false) ==
        (collapse g)^[k x.length] x).trans
      (Cslib.Probability.PMF.map_eq_pure_iff.mpr fun x hx => ?_)
    have hxn : x.length = n := BitString.length_of_mem_support_uniformList hx
    rw [List.length_replicate, hxn, hj, iterate_collapse_eq hlen j (x := List.replicate n false)
      (y := x) (by rw [List.length_replicate, hxn]), beq_self_eq_true]
  simp [Game.succProbability, hgame]

/-- The inverter for `g` built from an inverter for `collapse g`: mark the challenge. -/
def markInverter (adversary : Inverter) : Inverter :=
  fun n w => adversary n (mark n w)

/-- `markInverter adversary` is uniform strict PPT when `adversary` is. -/
theorem isPPT_markInverter {adversary : Inverter} (hadversary : IsPPT encBits adversary) :
    IsPPT encBits (markInverter adversary) := by
  realize_ppt [markInverter, mark]

/-- Inverting `collapse g` succeeds at most as often as inverting `g` with the marked challenge,
plus the probability `2^-(n / 2)` of a low-zero input. -/
theorem succProbability_inversionGame_collapse_le (g : List Bool → List Bool)
    (adversary : Inverter) (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame (collapse g) adversary n)) ≤
      Game.succProbability (ProbComp.eval (inversionGame g (markInverter adversary) n)) +
        (1 / 2) ^ (n / 2) := by
  refine le_trans ?_
    (add_le_add le_rfl (Game.succProbability_le_iff_apply_true_le.mpr (lowZero_uniformList_le n)))
  simp only [inversionGame, inversionExperiment, markInverter, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList]
  refine Game.succProbability_bind_le_add_on_support _ fun x hx => ?_
  have hxn : x.length = n := BitString.length_of_mem_support_uniformList hx
  by_cases hzx : lowZero x = true
  · rw [hzx]
    exact le_add_left ((Game.succProbability_le_one _).trans_eq (by simp [Game.succProbability]))
  · refine le_add_right ?_
    rw [collapse, ite_eq_right hzx, hxn]
    refine Game.succProbability_bind_mono_on_support _ fun candidate _ => ?_
    cases hwin : (collapse g candidate == mark n (g x))
    · simp [Game.succProbability]
    · have heq := beq_iff_eq.1 hwin
      unfold collapse at heq
      split at heq
      · exact False.elim (by simpa [mark] using congrArg (true ∈ ·) heq)
      · simp [eq_of_mark_eq heq]

/-- **`collapse g` is one-way** when `g` is one-way. -/
theorem oneWay_collapse {g : List Bool → List Bool} (hg : OneWay g) : OneWay (collapse g) := by
  refine OneWay.of_inversion_negligible (by realize_ppt [collapse, lowZero, mark]) fun A hA => ?_
  have _ := hg.inversion_negligible _ (isPPT_markInverter hA)
  negligible using succProbability_inversionGame_collapse_le g A

/-! ### Length-preserving collapse construction -/

/-- The length-preserving one-way function whose iterates collapse: on a low-zero input `x`
(including `|x| < 2`, where `|x| / 2 = 0`), output `0^|x|`; otherwise split `x = x₁ ++ b :: x₂`
with `|x₁| = |x| / 2` and `|x₂| = |x| - |x| / 2 - 1` and output `0^|x₁| ++ true :: g x₂`. -/
def collapsePreserving (g : List Bool → List Bool) (x : List Bool) : List Bool :=
  if lowZero x then List.replicate x.length false
  else markPreserving (x.length / 2) (g (x.drop (x.length / 2 + 1)))

private theorem two_le_length_of_lowZero_eq_false {w : List Bool} (hw : lowZero w = false) :
    2 ≤ w.length := by
  by_contra h
  have hdiv : w.length / 2 = 0 := by omega
  simp [lowZero, hdiv] at hw

private theorem collapsePreserving_of_lowZero (g : List Bool → List Bool) {w : List Bool}
    (hw : lowZero w = true) :
    collapsePreserving g w = List.replicate w.length false := by
  rw [collapsePreserving, ite_eq_left hw]

/-- When `g` is length-preserving, `collapsePreserving g` preserves input length on every word. -/
theorem length_collapsePreserving {g : List Bool → List Bool}
    (hlen : ∀ w, (g w).length = w.length) (x : List Bool) :
    (collapsePreserving g x).length = x.length := by
  unfold collapsePreserving markPreserving
  split
  · simp
  · rename_i hx
    have h2 : 2 ≤ x.length := two_le_length_of_lowZero_eq_false (Bool.eq_false_iff.mpr hx)
    simp only [List.length_append, List.length_replicate, List.length_cons, hlen, List.length_drop]
    omega

private theorem lowZero_collapsePreserving {g : List Bool → List Bool}
    (hlen : ∀ w, (g w).length = w.length) (x : List Bool) :
    lowZero (collapsePreserving g x) = true := by
  by_cases hx : lowZero x = true
  · rw [collapsePreserving_of_lowZero g hx]
    exact lowZero_replicate _
  · have hlenx : (markPreserving (x.length / 2) (g (x.drop (x.length / 2 + 1)))).length =
        x.length := by
      simpa only [collapsePreserving, ite_eq_right hx] using length_collapsePreserving hlen x
    rw [collapsePreserving, ite_eq_right hx, lowZero, decide_eq_true_eq, hlenx, markPreserving,
      List.take_append_of_le_length (by simp), List.take_replicate, Nat.min_self]

/-- **Second and later iterates collapse to `0^|x|`.** When `g` is length-preserving, applying
`collapsePreserving g` at least twice sends every input `x` to the all-zero word of length `|x|`. -/
theorem iterate_collapsePreserving {g : List Bool → List Bool}
    (hlen : ∀ w, (g w).length = w.length) (j : ℕ) (x : List Bool) :
    (collapsePreserving g)^[j + 2] x = List.replicate x.length false := by
  induction j with
  | zero =>
    change collapsePreserving g (collapsePreserving g x) = List.replicate x.length false
    rw [collapsePreserving_of_lowZero g (lowZero_collapsePreserving hlen x),
      length_collapsePreserving hlen x]
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, Function.iterate_succ_apply', ih,
      collapsePreserving_of_lowZero g (lowZero_replicate _), List.length_replicate]

/-- **Every eventually-`≥ 2` iterate is polynomial-time computable.** Because
`(collapsePreserving g)^[k |x|] x = 0^|x|` for all sufficiently long `x` and agrees with a fixed
constant iterate of `collapsePreserving g` at each shorter length, the iterate is
`ComputableInPolyTime` even when `k` itself carries no computability certificate. -/
theorem computableInPolyTime_iterate_collapsePreserving {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) (hlen : ∀ w, (g w).length = w.length)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, 2 ≤ k n) :
    ComputableInPolyTime (fun x => (collapsePreserving g)^[k x.length] x) encBits encBits := by
  have hf : ComputableInPolyTime (collapsePreserving g) encBits encBits := by
    realize_ppt [collapsePreserving, lowZero, markPreserving]
  have hfixed : ∀ r : ℕ, ComputableInPolyTime (collapsePreserving g)^[r] encBits encBits := by
    intro r
    induction r with
    | zero => exact ComputableInPolyTime.id'
    | succ r ih => simpa only [Function.iterate_succ'] using hf.comp ih
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hk
  suffices ∀ M (k' : ℕ → ℕ), (∀ n, M ≤ n → 2 ≤ k' n) →
      ComputableInPolyTime (fun x => (collapsePreserving g)^[k' x.length] x) encBits encBits from
    this N k hN
  intro M
  induction M with
  | zero =>
    intro k' hk'
    have heq : (fun x : List Bool => (collapsePreserving g)^[k' x.length] x) =
        fun x => List.replicate x.length false := funext fun x => by
      obtain ⟨j, hj⟩ : ∃ j, k' x.length = j + 2 :=
        ⟨k' x.length - 2, by have := hk' x.length (Nat.zero_le _); omega⟩
      rw [hj, iterate_collapsePreserving hlen]
    rw [heq]
    realize_ppt
  | succ M ih =>
    intro k' hk'
    let k'' : ℕ → ℕ := fun n => if n = M then 2 else k' n
    have hk'' : ComputableInPolyTime (fun x => (collapsePreserving g)^[k'' x.length] x)
        encBits encBits := ih k'' fun n hn => by
      simp only [k'']
      split
      · exact le_rfl
      · exact hk' n (by omega)
    have hcond : ComputableInPolyTime (fun x : List Bool => x.length == M)
        encBits encBool := by realize_ppt
    have hite := ComputableInPolyTime.ite' hcond (hfixed (k' M)) hk''
    convert hite using 1
    funext x
    by_cases hx : x.length = M
    · simp [hx]
    · simp [k'', hx]

/-- **Explicit PPT inversion failure for iterates of `collapsePreserving g`.** For length-preserving
`g` and any count `k` with `k n ≥ 2` for all large `n`, the constant inverter answering `0^n`
inverts `x ↦ (collapsePreserving g)^[k |x|] x` with probability `1` at every such length. -/
theorem not_negligible_inversionGame_iterate_collapsePreserving {g : List Bool → List Bool}
    (hlen : ∀ w, (g w).length = w.length) {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, 2 ≤ k n) :
    ¬ Negligible fun n =>
      Game.succProbability (ProbComp.eval (inversionGame
        (fun x => (collapsePreserving g)^[k x.length] x)
        (fun n _ => pure (List.replicate n false)) n)) := by
  intro hneg
  refine not_negligible_const one_ne_zero (hneg.congr' ?_)
  filter_upwards [hk] with n hn
  obtain ⟨j, hj⟩ : ∃ j, k n = j + 2 := ⟨k n - 2, by omega⟩
  have hgame : ProbComp.eval (inversionGame (fun x => (collapsePreserving g)^[k x.length] x)
      (fun n _ => pure (List.replicate n false)) n) = PMF.pure true := by
    refine (by simp [inversionGame, inversionExperiment] : _ = (BitString.uniformList n).map
      fun x => (collapsePreserving g)^[k (List.replicate n false).length]
        (List.replicate n false) == (collapsePreserving g)^[k x.length] x).trans
      (Cslib.Probability.PMF.map_eq_pure_iff.mpr fun x hx => ?_)
    have hxn : x.length = n := BitString.length_of_mem_support_uniformList hx
    rw [List.length_replicate, hxn, hj, iterate_collapsePreserving hlen j,
      iterate_collapsePreserving hlen j, List.length_replicate, hxn, beq_self_eq_true]
  simp [Game.succProbability, hgame]

/-- **Iterates of `collapsePreserving g` are not one-way.** -/
theorem not_oneWay_iterate_collapsePreserving {g : List Bool → List Bool}
    (hlen : ∀ w, (g w).length = w.length) {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, 2 ≤ k n) :
    ¬ OneWay (fun x => (collapsePreserving g)^[k x.length] x) := fun hf =>
  not_negligible_inversionGame_iterate_collapsePreserving hlen hk
    (hf.inversion_negligible _ (by realize_ppt))

/-- The inverter for `g` built from an inverter for `collapsePreserving g` at parity `even`:
on `(m, w)`, mark `w` with `m + even.toNat` leading zeros and a `true` bit, run `adversary` at
length `2 * m + 1 + even.toNat`, and drop the first `m + even.toNat + 1` bits of its candidate. -/
def splitInverter (even : Bool) (adversary : Inverter) : Inverter :=
  fun m w => List.drop (m + even.toNat + 1) <$>
    adversary (2 * m + 1 + even.toNat) (markPreserving (m + even.toNat) w)

/-- `splitInverter even adversary` is uniform strict PPT when `adversary` is. -/
theorem isPPT_splitInverter (even : Bool) {adversary : Inverter}
    (hadversary : IsPPT encBits adversary) :
    IsPPT encBits (splitInverter even adversary) := by
  cases even <;> realize_ppt [splitInverter, markPreserving]

/-- Inverting `collapsePreserving g` at length `2 * m + 1 + even.toNat` succeeds at most as often
as inverting `g` at length `m` via `splitInverter even adversary`, plus the probability
`2^-(m + even.toNat)` of a low-zero input. -/
theorem succProbability_inversionGame_collapsePreserving_le (g : List Bool → List Bool)
    (adversary : Inverter) (even : Bool) (m : ℕ) :
    Game.succProbability
        (ProbComp.eval (inversionGame (collapsePreserving g) adversary
          (2 * m + 1 + even.toNat))) ≤
      Game.succProbability
        (ProbComp.eval (inversionGame g (splitInverter even adversary) m)) +
        (1 / 2) ^ (m + even.toNat) := by
  have hdiv : (2 * m + 1 + even.toNat) / 2 = m + even.toNat := by
    cases even <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hadd : (m + even.toNat + 1) + m = 2 * m + 1 + even.toNat := by omega
  have hlow : (BitString.uniformList (2 * m + 1 + even.toNat)).bind
        (fun x => PMF.pure (lowZero x)) true ≤
      ((1 / 2 : ℝ≥0) ^ (m + even.toNat) : ℝ≥0) := by
    simpa only [hdiv] using lowZero_uniformList_le (2 * m + 1 + even.toNat)
  refine le_trans ?_ (add_le_add le_rfl (Game.succProbability_le_iff_apply_true_le.mpr hlow))
  simp only [inversionGame, inversionExperiment, splitInverter, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList]
  rw [← BitString.uniformList_drop (m + even.toNat + 1) m, hadd, PMF.bind_map]
  refine Game.succProbability_bind_le_add_on_support _ fun x hx => ?_
  have hxn : x.length = 2 * m + 1 + even.toNat := BitString.length_of_mem_support_uniformList hx
  by_cases hzx : lowZero x = true
  · rw [hzx]
    exact le_add_left
      ((Game.succProbability_le_one _).trans_eq (by simp [Game.succProbability]))
  · refine le_add_right ?_
    rw [collapsePreserving, ite_eq_right hzx, hxn, hdiv, Function.comp_apply, PMF.bind_map]
    refine Game.succProbability_bind_mono_on_support _ fun candidate _ => ?_
    cases hwin : (collapsePreserving g candidate ==
        markPreserving (m + even.toNat) (g (x.drop (m + even.toNat + 1))))
    · simp [Game.succProbability]
    · have heq := beq_iff_eq.1 hwin
      unfold collapsePreserving at heq
      split at heq
      · exact False.elim (by simpa [markPreserving] using congrArg (true ∈ ·) heq)
      · obtain ⟨hhalf, hval⟩ := eq_of_markPreserving_eq heq
        rw [hhalf] at hval
        simp [Function.comp_apply, hval]

/-- **`collapsePreserving g` is one-way** when `g` is one-way. -/
theorem oneWay_collapsePreserving {g : List Bool → List Bool} (hg : OneWay g) :
    OneWay (collapsePreserving g) := by
  refine OneWay.of_inversion_negligible
    (by realize_ppt [collapsePreserving, lowZero, markPreserving]) fun A hA => ?_
  have hidx : Filter.Tendsto (fun n : ℕ => (n - 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M => ⟨2 * M + 1, fun n hn => by omega⟩
  have hbound : ∀ᶠ n : ℕ in Filter.atTop, n ≤ 2 * ((n - 1) / 2) + 2 :=
    Filter.Eventually.of_forall fun n => by omega
  have hodd : Negligible fun n =>
      Game.succProbability
        (ProbComp.eval (inversionGame g (splitInverter false A) ((n - 1) / 2))) :=
    (hg.inversion_negligible _ (isPPT_splitInverter false hA)).comp_of_polynomial_bound
      (bound := fun k => 2 * k + 2) hidx (by fun_prop) hbound
  have heven : Negligible fun n =>
      Game.succProbability
        (ProbComp.eval (inversionGame g (splitInverter true A) ((n - 1) / 2))) :=
    (hg.inversion_negligible _ (isPPT_splitInverter true hA)).comp_of_polynomial_bound
      (bound := fun k => 2 * k + 2) hidx (by fun_prop) hbound
  have hlow : Negligible fun n => ((1 / 2 : ℝ≥0) ^ (n / 2)) :=
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).div_const two_pos
  refine negligible_of_eventually_le ((hodd.add heven).add hlow) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  by_cases hpar : n % 2 = 0
  · have hn' : 2 * ((n - 1) / 2) + 1 + true.toNat = n := by simp only [Bool.toNat_true]; omega
    have hk' : (n - 1) / 2 + true.toNat = n / 2 := by simp only [Bool.toNat_true]; omega
    have hle := succProbability_inversionGame_collapsePreserving_le g A true ((n - 1) / 2)
    rw [hn', hk'] at hle
    exact hle.trans (add_le_add (le_add_left le_rfl) le_rfl)
  · have hn' : 2 * ((n - 1) / 2) + 1 + false.toNat = n := by simp only [Bool.toNat_false]; omega
    have hk' : (n - 1) / 2 + false.toNat = n / 2 := by simp only [Bool.toNat_false]; omega
    have hle := succProbability_inversionGame_collapsePreserving_le g A false ((n - 1) / 2)
    rw [hn', hk'] at hle
    exact hle.trans (add_le_add (le_add_right le_rfl) le_rfl)

end IterateCounterexample

open IterateCounterexample

/-- **Iterates of one-way functions need not be one-way** ([AroraBarak07], Chapter 10,
Exercise 4). If a one-way function exists, then some length-preserving one-way function `f`
(`|f x| = |x|`) has `x ↦ f^[k |x|] x` computable in polynomial time yet inverted with
non-negligible probability by a uniform strict-PPT inverter (and hence not one-way) for every count
`k` with `k n ≥ 2` for all large `n`. -/
theorem exists_oneWay_not_oneWay_iterate (h : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧ (∀ x, (f x).length = x.length) ∧
      ∀ k : ℕ → ℕ, (∀ᶠ n in Filter.atTop, 2 ≤ k n) →
        ComputableInPolyTime (fun x => f^[k x.length] x) encBits encBits ∧
        (∃ adversary : Inverter, IsPPT encBits adversary ∧
          ¬ Negligible fun n =>
            Game.succProbability
              (ProbComp.eval (inversionGame (fun x => f^[k x.length] x) adversary n))) ∧
        ¬ OneWay (fun x => f^[k x.length] x) := by
  obtain ⟨g₀, hg₀⟩ := h
  obtain ⟨g, hg, hlen⟩ := hg₀.exists_lengthPreserving
  refine ⟨collapsePreserving g, oneWay_collapsePreserving hg, length_collapsePreserving hlen,
    fun k hk => ⟨computableInPolyTime_iterate_collapsePreserving hg.polyTime hlen hk,
      ⟨fun n _ => pure (List.replicate n false), by realize_ppt,
        not_negligible_inversionGame_iterate_collapsePreserving hlen hk⟩,
      not_oneWay_iterate_collapsePreserving hlen hk⟩⟩

/-- **The exercise's counts** ([AroraBarak07], Chapter 10, Exercise 4): if a one-way function
exists, then some length-preserving one-way function `f` has `x ↦ f^[⌈|x| ^ c⌉] x` computable in
polynomial time yet inverted with non-negligible probability by a uniform strict-PPT inverter (and
hence not one-way) for every real `c > 0`. -/
theorem exists_oneWay_not_oneWay_iterate_ceil_rpow (h : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧ (∀ x, (f x).length = x.length) ∧
      ∀ c : ℝ, 0 < c →
        ComputableInPolyTime (fun x => f^[⌈(x.length : ℝ) ^ c⌉₊] x) encBits encBits ∧
        (∃ adversary : Inverter, IsPPT encBits adversary ∧
          ¬ Negligible fun n =>
            Game.succProbability (ProbComp.eval
              (inversionGame (fun x => f^[⌈(x.length : ℝ) ^ c⌉₊] x) adversary n))) ∧
        ¬ OneWay (fun x => f^[⌈(x.length : ℝ) ^ c⌉₊] x) := by
  obtain ⟨f, hf, hlen, hiter⟩ := exists_oneWay_not_oneWay_iterate h
  refine ⟨f, hf, hlen, fun c hc => hiter (fun n => ⌈(n : ℝ) ^ c⌉₊) ?_⟩
  filter_upwards [((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with n hn
  exact_mod_cast hn.trans (Nat.le_ceil _)

end Cslib.Crypto
