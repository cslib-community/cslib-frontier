/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HardCore.Concrete
public import CslibFrontier.Crypto.Computational.HardCore.NoUniversal
public import CslibFrontier.Crypto.Computational.Stretch
public import CslibFrontier.Crypto.Computational.Stretch.Prefix
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Finite step-budget security transfers for PRG length extension, prefixes, and truncation

This module lifts the quantitative hybrid reductions of `PRGStretch` (`PRGStretch.advantage_eq`,
`PRGStretch.advantage_le`) and `Stretch.Prefix` (`indistinguishable_take_forwardIterate`) as well
as PRG output truncation (`PseudorandomGenerator.truncate`) to resource-indexed concrete security
over `Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.WithinTimeUpTo`, with
explicit polynomial machine step overheads and no reduction-time premises.

**Finite-transfer scope (`#5285`, `#11120`):** `Game.WithinTimeUpTo` constrains halting transition
counts without bounding finite-control state count or description size. These theorems are
therefore **finite conditional resource transfers** at fixed `(n, t)` rather than standalone
asymptotic recoveries of `PseudorandomGenerator`. For uniform strict-PPT asymptotic security, use
`PRGStretch.pseudorandomGenerator`, `PRGStretch.pseudorandomGenerator_take_forwardIterate`, and
`PseudorandomGenerator.truncate`.

## Main definitions

* `Cslib.Crypto.PRGStretch.stretchReductionTime`: step budget charged to `PRGStretch.reduction`.
* `Cslib.Crypto.PRGStretch.stretchPrefixTime`: step budget charged to emitted-prefix tests.
* `Cslib.Crypto.PseudorandomGenerator.stretchTruncateTime`: step budget charged to truncated-PRG
  tests.

## Main results

* `Cslib.Crypto.PRGStretch.exists_stretchReduction_stepOverhead`: explicit step-bound transfer for
  `PRGStretch.reduction` over arbitrary halting distinguishers.
* `Cslib.Crypto.PRGStretch.stretch_indistinguishableWithin_upTo_two_mul`: finite step-budget PRG
  length extension losing at most `2 * count n`.
* `Cslib.Crypto.PRGStretch.take_forwardIterate_indistinguishableWithin_upTo`: finite step-budget
  stream prefix security from concrete `stretch` security.
* `Cslib.Crypto.PseudorandomGenerator.truncate_indistinguishableWithin_upTo`: finite step-budget
  preservation under prefix truncation `target n ≤ length n`.
* `Cslib.Crypto.PRGStretch.hardCore_stretch_indistinguishableWithin_upTo`: end-to-end finite
  step-budget stretched PRG security from a hard-core predicate bound.

## References

* [B. Barak, *Pseudorandomness*, CS 127][Barak2016PRG], length extension for PRGs.
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, March 2007 draft
  `r4.pdf`][Goldreich2007DraftR4], Construction 8.7 and Proposition 8.8, p. 328.
-/

@[expose] public section

namespace Cslib.Crypto.PRGStretch

open Probability BitString Turing.MultiTapeTM
open scoped NNReal

/-- Step bound charged to `PRGStretch.reduction` at parameter `n` when the outer distinguisher
runs within `t` steps on `(n + count n)`-bit words. -/
def stretchReductionTime (c d n t : ℕ) : ℕ :=
  c * (n + 1) ^ d + 2 * t

/-- Step bound charged when preprocessing a word via `(forwardIterate ...).take (count n)` into a
distinguisher for `stretch generator count`. -/
def stretchPrefixTime (c d n t : ℕ) : ℕ :=
  c * (n + 1) ^ d + t

private noncomputable def reductionBody (generator : List Bool → List Bool) (count : ℕ → ℕ)
    (adversary : Distinguisher) : ℕ × List Bool → ProbComp Bool := fun p => do
  let i ← ProbComp.sampleBoundedIndex (count p.1)
  let suffix ← BitString.sampleList (if i < count p.1 then i else 0)
  let b ← adversary p.1 (iterate generator p.1 (count p.1 - (i + 1)) (p.2 ++ suffix))
  return decide (i < count p.1) && b

private theorem eval_reductionBody (generator : List Bool → List Bool) (count : ℕ → ℕ)
    (adversary : Distinguisher) (n : ℕ) (challenge : List Bool) :
    ProbComp.eval (reduction generator count adversary n challenge) =
      ProbComp.eval (reductionBody generator count adversary (n, challenge)) := by
  simp only [reduction, reductionBody, hop, ProbComp.eval_bind]
  congr 1 with i : 1
  by_cases hi : i < count n
  · simp only [hi, ↓reduceIte, decide_true, Bool.true_and, ProbComp.eval_bind, ProbComp.eval_pure]
    congr 1 with suffix : 1
    exact (PMF.bind_pure _).symm
  · simp only [hi, ↓reduceIte, decide_false, Bool.false_and, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList_zero, PMF.bind_const]

private theorem exists_reductionPrefix_steps (count : ℕ → ℕ)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ c₁ d₁ c₂ d₂ : ℕ,
      ComputesInTimeOn (encProd encUnary encBits) (encProd (encProd encUnary encBits) encUnary)
        (fun p => c₁ * ((encProd encUnary encBits p).length + 1) ^ d₁)
        (fun p => (fun i => (p, i)) <$> ProbComp.sampleBoundedIndex (count p.1)) ∧
      ComputesInTimeOn (encProd (encProd encUnary encBits) encUnary)
        (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
        (fun q => c₂ * ((encProd (encProd encUnary encBits) encUnary q).length + 1) ^ d₂)
        (fun q => (fun s => (q, s)) <$>
          BitString.sampleList (if q.2 < count q.1.1 then q.2 else 0)) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleBoundedIndex (count p.1)) :=
    isPPTOn_sampleBoundedIndex (hcount.comp (ComputableInPolyTime.fst encUnary encBits))
  obtain ⟨t₁, ht₁, hcomp₁⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hsamp
  obtain ⟨c₁k, d₁k, hkeep₁⟩ := exists_computesInTimeOn_keepInput
    (ComputableInPolyTime.id' (encIn := encProd encUnary encBits))
  obtain ⟨c₁p, d₁p, hle₁⟩ := ht₁.exists_le
  have hlenCond : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => if q.2 < count q.1.1 then q.2 else 0)
      (encProd (encProd encUnary encBits) encUnary) encUnary :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd _ _)
        (hcount.comp (ComputableInPolyTime.fst _ _).fst'))
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 0)
  have hsl : IsPPTOn (encProd (encProd encUnary encBits) encUnary) encBits
      (fun q : (ℕ × List Bool) × ℕ =>
        BitString.sampleList (if q.2 < count q.1.1 then q.2 else 0)) :=
    isPPTOn_sampleList.preprocess hlenCond
  obtain ⟨t₂, ht₂, hcomp₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hsl
  obtain ⟨c₂k, d₂k, hkeep₂⟩ := exists_computesInTimeOn_keepInput
    (ComputableInPolyTime.id' (encIn := encProd (encProd encUnary encBits) encUnary))
  obtain ⟨c₂p, d₂p, hle₂⟩ := ht₂.exists_le
  refine ⟨c₁k + c₁p, max d₁k d₁p, c₂k + c₂p, max d₂k d₂p, (hkeep₁ hcomp₁).mono fun p => ?_,
    (hkeep₂ hcomp₂).mono fun q => ?_⟩
  · have hA := Nat.mul_le_mul_left c₁k
      (Nat.pow_le_pow_right (Nat.le_add_left 1 ((encProd encUnary encBits p).length))
        (le_max_left d₁k d₁p))
    have hB := (hle₁ p).trans (Nat.mul_le_mul_left c₁p
      (Nat.pow_le_pow_right (Nat.le_add_left 1 ((encProd encUnary encBits p).length))
        (le_max_right d₁k d₁p)))
    rw [Nat.add_mul]
    exact Nat.add_le_add hA hB
  · have hA := Nat.mul_le_mul_left c₂k
      (Nat.pow_le_pow_right
        (Nat.le_add_left 1 ((encProd (encProd encUnary encBits) encUnary q).length))
        (le_max_left d₂k d₂p))
    have hB := (hle₂ q).trans (Nat.mul_le_mul_left c₂p
      (Nat.pow_le_pow_right
        (Nat.le_add_left 1 ((encProd (encProd encUnary encBits) encUnary q).length))
        (le_max_right d₂k d₂p)))
    rw [Nat.add_mul]
    exact Nat.add_le_add hA hB

private theorem exists_reductionPrefix_time (count : ℕ → ℕ)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ c d : ℕ, ComputesInTimeOn (encProd encUnary encBits)
      (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
      (fun p => c * (p.1 + p.2.length + 1) ^ d)
      (fun p => do
        let i ← ProbComp.sampleBoundedIndex (count p.1)
        let suffix ← BitString.sampleList (if i < count p.1 then i else 0)
        pure ((p, i), suffix)) := by
  obtain ⟨c₁, d₁, c₂, d₂, hstep1, hstep2⟩ := exists_reductionPrefix_steps count hcount
  obtain ⟨cc, dc, hlec⟩ := polynomiallyBounded_iff_le.mp hcount.polynomiallyBounded
  let bound : ℕ → ℕ := fun m =>
    2 * (c₁ * (2 * (m + 1)) ^ d₁) + c₂ * (2 * (2 * (m + 1)) + cc * (m + 1) ^ dc + 2) ^ d₂ + 4
  have hpoly : PolynomiallyBounded bound := by dsimp [bound]; fun_prop
  obtain ⟨c, d, hleB⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, d, ((hstep1.bind hstep2 (t₂' := fun p =>
    c₂ * (2 * (2 * (p.1 + p.2.length + 1)) + cc * (p.1 + 1) ^ dc + 2) ^ d₂)
    fun ⟨n, w⟩ q hq => ?_).congr ?_).mono fun ⟨n, w⟩ => ?_⟩
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.eval_sampleBoundedIndex] at hq
    rcases hq with ⟨i, ⟨k, _, hk⟩, hq⟩
    rw [← hq, ← hk]
    have hki : min (count n) k.val ≤ count n := min_le_left _ _
    have hcnt : count n ≤ cc * (n + 1) ^ dc := hlec n
    have hlenQ : (encProd (encProd encUnary encBits) encUnary ((n, w), min (count n) k.val)).length
        + 1 ≤ 2 * (2 * (n + w.length + 1)) + cc * (n + 1) ^ dc + 2 := by
      enc_len
    exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hlenQ d₂)
  · intro p
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def]
    congr 1 with x : 1
  · have hlenP : (encProd encUnary encBits (n, w)).length + 1 ≤ 2 * (n + w.length + 1) := by
      enc_len
    have hA := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hlenP d₁)
    have hB : c₂ * (2 * (2 * (n + w.length + 1)) + cc * (n + 1) ^ dc + 2) ^ d₂ ≤
        c₂ * (2 * (2 * (n + w.length + 1)) + cc * (n + w.length + 1) ^ dc + 2) ^ d₂ :=
      Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by gcongr; omega) d₂)
    have hC := hleB (n + w.length)
    dsimp [bound] at hC
    dsimp only
    omega

private theorem exists_reductionTail_components {generator : List Bool → List Bool}
    {count : ℕ → ℕ} (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    let encW := encProd (encProd (encProd encUnary encBits) encUnary) encBits
    (∃ tP : ℕ → ℕ, (∃ cp dp, ∀ m, tP m ≤ cp * (m + 1) ^ dp) ∧
      ∃ sP, ComputableInTimeAndSpaceOfLength (fun w : ((ℕ × List Bool) × ℕ) × List Bool =>
        (w.1.1.1, iterate generator w.1.1.1 (count w.1.1.1 - (w.1.2 + 1)) (w.1.1.2 ++ w.2)))
        encW (encProd encUnary encBits) tP sP) ∧
    (∃ ck dk : ℕ, ∀ {β : Type} {right : β ↪ List Bool}
      {program : ((ℕ × List Bool) × ℕ) × List Bool → ProbComp β}
      {tp : ((ℕ × List Bool) × ℕ) × List Bool → ℕ},
      ComputesInTimeOn encW right tp program →
      ComputesInTimeOn encW (encProd encBool right)
        (fun a => ck * ((encW a).length + 1) ^ dk + tp a)
        fun a => (fun b => (decide (a.1.2 < count a.1.1.1), b)) <$> program a) ∧
    (∃ tAnd : ℕ → ℕ, ∃ cand : ℕ,
      (∀ p : Bool × Bool, tAnd (encProd encBool encBool p).length ≤ cand) ∧
      ∃ sAnd, ComputableInTimeAndSpaceOfLength (fun p : Bool × Bool => p.1 && p.2)
        (encProd encBool encBool) encBool tAnd sAnd) := by
  let encW := encProd (encProd (encProd encUnary encBits) encUnary) encBits
  have hn : ComputableInPolyTime (fun w : ((ℕ × List Bool) × ℕ) × List Bool => w.1.1.1)
      encW encUnary :=
    ((ComputableInPolyTime.fst (encProd (encProd encUnary encBits) encUnary) encBits).fst').fst'
  have hch : ComputableInPolyTime (fun w : ((ℕ × List Bool) × ℕ) × List Bool => w.1.1.2)
      encW encBits :=
    ((ComputableInPolyTime.fst (encProd (encProd encUnary encBits) encUnary) encBits).fst').snd'
  have hi : ComputableInPolyTime (fun w : ((ℕ × List Bool) × ℕ) × List Bool => w.1.2)
      encW encUnary :=
    (ComputableInPolyTime.fst (encProd (encProd encUnary encBits) encUnary) encBits).snd'
  have hsuf : ComputableInPolyTime (fun w : ((ℕ × List Bool) × ℕ) × List Bool => w.2)
      encW encBits :=
    ComputableInPolyTime.snd (encProd (encProd encUnary encBits) encUnary) encBits
  have hprep : ComputableInPolyTime
      (fun w : ((ℕ × List Bool) × ℕ) × List Bool =>
        (w.1.1.1, iterate generator w.1.1.1 (count w.1.1.1 - (w.1.2 + 1)) (w.1.1.2 ++ w.2)))
      encW (encProd encUnary encBits) := by
    have hgen' := hgenerator.comp (ComputableInPolyTime.snd encW encBits)
    have hcnt' := ComputableInPolyTime.unary_sub.comp
      ((hcount.comp hn).prod (ComputableInPolyTime.unary_succ.comp hi))
    exact hn.prod (polyTime_iterate hgen' hn hcnt' (hch.bitsAppend hsuf))
  obtain ⟨tP, sP, htP, _, hcompP⟩ := hprep.exists_bounds
  have hflag : ComputableInPolyTime
      (fun w : ((ℕ × List Bool) × ℕ) × List Bool => decide (w.1.2 < count w.1.1.1))
      encW encBool :=
    ComputableInPolyTime.unary_lt' hi (hcount.comp hn)
  have handPoly : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encProd encBool encBool) encBool := ComputableInPolyTime.of_finite _
  obtain ⟨tAnd, sAnd, _, _, hcompAnd⟩ := handPoly.exists_bounds
  refine ⟨⟨tP, polynomiallyBounded_iff_le.mp htP, sP, hcompP⟩,
    exists_computesInTimeOn_keepInput hflag,
    ⟨tAnd, Finset.sup Finset.univ (fun p => tAnd (encProd encBool encBool p).length),
      fun p => Finset.le_sup (f := fun p : Bool × Bool => tAnd (encProd encBool encBool p).length)
        (Finset.mem_univ p), sAnd, hcompAnd⟩⟩

private theorem exists_reductionTail_time {generator : List Bool → List Bool} {count : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = s.length + 1)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ c d : ℕ, ∀ (adversary : Distinguisher) (T : ℕ → ℕ → ℕ),
      ComputesInTime encBool T adversary →
      ComputesInTimeOn (encProd (encProd (encProd encUnary encBits) encUnary) encBits) encBool
        (fun w => c * (w.1.1.1 + w.1.1.2.length + w.1.2 + w.2.length + 1) ^ d +
          2 * T w.1.1.1 (w.1.1.2.length + w.2.length + (count w.1.1.1 - (w.1.2 + 1))))
        (fun w => do
          let b ← adversary w.1.1.1
            (iterate generator w.1.1.1 (count w.1.1.1 - (w.1.2 + 1)) (w.1.1.2 ++ w.2))
          return decide (w.1.2 < count w.1.1.1) && b) := by
  let encW := encProd (encProd (encProd encUnary encBits) encUnary) encBits
  obtain ⟨⟨tP, ⟨cp, dp, hlep⟩, sP, hcompP⟩, ⟨ck, dk, hkeep⟩, ⟨tAnd, cand, hcand, sAnd, hcompAnd⟩⟩ :=
    exists_reductionTail_components hgenerator hcount
  let bound : ℕ → ℕ := fun m =>
    2 * (ck * (8 * (m + 1)) ^ dk + 2 * (cp * (8 * (m + 1)) ^ dp) + 4) + cand + 4
  have hpoly : PolynomiallyBounded bound := by dsimp [bound]; fun_prop
  obtain ⟨c, d, hleB⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, d, fun adversary T hT => ?_⟩
  have hadv : ComputesInTimeOn encW encBool
      (fun w => 2 * tP (encW w).length +
        T w.1.1.1 (w.1.1.2.length + w.2.length + (count w.1.1.1 - (w.1.2 + 1))) + 4)
      (fun w => adversary w.1.1.1
        (iterate generator w.1.1.1 (count w.1.1.1 - (w.1.2 + 1)) (w.1.1.2 ++ w.2))) := by
    refine (hT.on.preprocess hcompP).mono fun w => ?_
    simp only [length_iterate hlen, List.length_append]
    rfl
  have hand : ComputesInTimeOn encW encBool
      (fun w => 2 * (ck * ((encW w).length + 1) ^ dk +
          (2 * tP (encW w).length +
            T w.1.1.1 (w.1.1.2.length + w.2.length + (count w.1.1.1 - (w.1.2 + 1))) + 4)) +
        cand + 4)
      (fun w => do
        let b ← adversary w.1.1.1
          (iterate generator w.1.1.1 (count w.1.1.1 - (w.1.2 + 1)) (w.1.1.2 ++ w.2))
        return decide (w.1.2 < count w.1.1.1) && b) := by
    refine ((hkeep hadv).map hcompAnd (tf' := fun _ => cand)
      fun _ p _ => hcand p).congr fun w => ?_
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_comp,
      Function.comp_def]
    rfl
  refine hand.mono fun w => ?_
  have hlenW : (encW w).length + 1 ≤ 8 * (w.1.1.1 + w.1.1.2.length + w.1.2 + w.2.length + 1) := by
    dsimp [encW]; enc_len
  have h1 := Nat.mul_le_mul_left ck (Nat.pow_le_pow_left hlenW dk)
  have h2 := (hlep _).trans (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left hlenW dp))
  have h3 := hleB (w.1.1.1 + w.1.1.2.length + w.1.2 + w.2.length)
  dsimp [bound] at h3
  omega

private theorem stretchReduction_step_support {count : ℕ → ℕ}
    (hpos : ∀ n, 0 < count n) (T : ℕ → ℕ → ℕ) (c₂ d₂ : ℕ) (k : ℕ) (ch : List Bool)
    {w : ((ℕ × List Bool) × ℕ) × List Bool}
    (hw : w ∈ (ProbComp.eval (do
      let i ← ProbComp.sampleBoundedIndex (count k)
      let suffix ← BitString.sampleList (if i < count k then i else 0)
      pure (((k, ch), i), suffix))).support) :
    c₂ * (w.1.1.1 + w.1.1.2.length + w.1.2 + w.2.length + 1) ^ d₂ +
        2 * T w.1.1.1 (w.1.1.2.length + w.2.length + (count w.1.1.1 - (w.1.2 + 1))) ≤
      c₂ * (k + ch.length + 2 * count k + 1) ^ d₂ +
        2 * Finset.sup (Finset.range (ch.length + count k)) (T k) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_sampleBoundedIndex,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hw
  rcases hw with ⟨i, ⟨u, _, hu⟩, s, hsU, hsw⟩
  rw [hsw]
  have hi : i ≤ count k := by rw [← hu]; exact min_le_left _ _
  have hsl : s.length = if i < count k then i else 0 := BitString.mem_support_uniformList_iff.mp hsU
  have hArg : ch.length + s.length + (count k - (i + 1)) < ch.length + count k := by
    have hk := hpos k
    split_ifs at hsl <;> omega
  have hSup : T k (ch.length + s.length + (count k - (i + 1))) ≤
      Finset.sup (Finset.range (ch.length + count k)) (T k) :=
    Finset.le_sup (Finset.mem_range.mpr hArg)
  have hPow : c₂ * (k + ch.length + i + s.length + 1) ^ d₂ ≤
      c₂ * (k + ch.length + 2 * count k + 1) ^ d₂ :=
    Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)
  exact Nat.add_le_add hPow (Nat.mul_le_mul_left 2 hSup)

/-- Universal fixed-generator overhead constants `(c, d)` charging `PRGStretch.reduction`
across arbitrary halting distinguishers on `(n + 1)`-bit challenge inputs. -/
theorem exists_stretchReduction_stepOverhead {generator : List Bool → List Bool} {count : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = s.length + 1)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 0 < count n) :
    ∃ c d : ℕ, ∀ (adversary : Distinguisher) (n t : ℕ),
      Game.WithinTimeUpTo encBool (fun n => n + count n) n t adversary →
      Game.WithinTimeUpTo encBool (fun n => n + 1) n (stretchReductionTime c d n t)
        (reduction generator count adversary) := by
  obtain ⟨c₁, d₁, hpre⟩ := exists_reductionPrefix_time count hcount
  obtain ⟨c₂, d₂, htail⟩ := exists_reductionTail_time hgenerator hlen hcount
  obtain ⟨cc, dc, hlec⟩ := polynomiallyBounded_iff_le.mp hcount.polynomiallyBounded
  let overhead : ℕ → ℕ := fun n =>
    2 * (c₁ * (2 * n + 2) ^ d₁) +
      c₂ * (2 * n + 1 + 2 * (cc * (n + 1) ^ dc) + 1) ^ d₂ + 4
  have hpoly : PolynomiallyBounded overhead := by dsimp [overhead]; fun_prop
  obtain ⟨c, d, hleO⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, d, fun adversary n t ⟨T, hTle, hT⟩ => ?_⟩
  let stepBound : ℕ → ℕ → ℕ := fun k m =>
    2 * (c₁ * (k + m + 1) ^ d₁) +
      (c₂ * (k + m + 2 * count k + 1) ^ d₂ +
        2 * Finset.sup (Finset.range (m + count k)) (T k)) + 4
  refine ⟨stepBound, fun m hm => ?_, ?_⟩
  · dsimp only at hm hTle
    have hA : c₁ * (n + m + 1) ^ d₁ ≤ c₁ * (2 * n + 2) ^ d₁ :=
      Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)
    have hB : c₂ * (n + m + 2 * count n + 1) ^ d₂ ≤
        c₂ * (2 * n + 1 + 2 * (cc * (n + 1) ^ dc) + 1) ^ d₂ :=
      Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by have := hlec n; omega) d₂)
    have hSup : Finset.sup (Finset.range (m + count n)) (T n) ≤ t :=
      Finset.sup_le fun j hj =>
        hTle j (Nat.lt_succ_iff.mp (by have := Finset.mem_range.mp hj; omega))
    have hO := hleO n
    dsimp [overhead] at hO
    simp only [stretchReductionTime, stepBound]
    omega
  · refine ((hpre.bind (htail adversary T hT) (t₂' := fun p =>
      c₂ * (p.1 + p.2.length + 2 * count p.1 + 1) ^ d₂ +
        2 * Finset.sup (Finset.range (p.2.length + count p.1)) (T p.1))
      fun ⟨k, ch⟩ w hw => stretchReduction_step_support hpos T c₂ d₂ k ch hw).congr
        fun ⟨k, ch⟩ => ?_).mono fun _ => le_rfl
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [eval_reductionBody]
    simp only [reductionBody, ProbComp.eval_bind, ProbComp.eval_pure]

private theorem stretch_indistinguishableWithin_dyadic
    {generator : List Bool → List Bool} {count : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = s.length + 1)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 0 < count n) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + 1) adversary n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε) :
    ∃ c d : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (stretch generator count) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => n + count n))
        (fun n t => (2 ^ (Nat.log 2 (count n) + 1) : ℕ) * ε n (stretchReductionTime c d n t)) := by
  obtain ⟨c, d, hover⟩ := exists_stretchReduction_stepOverhead hgenerator hlen hcount hpos
  refine ⟨c, d, fun n t adversary hw => ?_⟩
  rw [advantage_eq generator count adversary n]
  exact mul_le_mul_of_nonneg_left
    (hPRG n (stretchReductionTime c d n t) (reduction generator count adversary)
      (hover adversary n t hw)) zero_le

/-- **Concrete PRG length extension (`2 * count n` factor):** any `(WithinTimeUpTo, ε)` 1-bit PRG
bound transfers with proved reduction cost (no reduction-time premise; finite-transfer scope per the
module note) to `stretch generator count`, losing at most `2 * count n` when `0 < count n`. -/
theorem stretch_indistinguishableWithin_upTo_two_mul
    {generator : List Bool → List Bool} {count : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = s.length + 1)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 0 < count n) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + 1) adversary n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε) :
    ∃ c d : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (stretch generator count) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => n + count n))
        (fun n t => (2 * count n : ℕ) * ε n (stretchReductionTime c d n t)) := by
  obtain ⟨c, d, hStretch⟩ := stretch_indistinguishableWithin_dyadic hgenerator hlen hcount hpos hPRG
  refine ⟨c, d, fun n t adversary hw => (hStretch n t adversary hw).trans ?_⟩
  have hpow : 2 ^ (Nat.log 2 (count n) + 1) ≤ 2 * count n :=
    pow_succ' 2 _ ▸ Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (hpos n).ne')
  exact mul_le_mul_of_nonneg_right (mod_cast hpow) zero_le

private theorem computesInTime_bounded_map {g : ℕ → List Bool → List Bool} {cap : ℕ → ℕ}
    {tP sP : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {adversary : Distinguisher}
    (hlen : ∀ k w, (g k w).length ≤ cap k)
    (hcompP : ComputableInTimeAndSpace (fun p : ℕ × List Bool => (p.1, g p.1 p.2))
      (encProd encUnary encBits) (encProd encUnary encBits)
      (fun p => tP (encProd encUnary encBits p).length)
      (fun p => sP (encProd encUnary encBits p).length))
    (hT : ComputesInTime encBool T adversary) :
    ComputesInTime encBool
      (fun k m => 2 * tP ((encProd encUnary encBits (k, List.replicate m false)).length) +
        Finset.sup (Finset.range (cap k + 1)) (T k) + 4)
      (fun k w => adversary k (g k w)) := by
  refine (hT.on.preprocess hcompP).mono fun ⟨k, w⟩ => ?_
  have hlenE : (encProd encUnary encBits (k, w)).length =
      (encProd encUnary encBits (k, List.replicate w.length false)).length := by enc_len
  have hSup : T k (g k w).length ≤ Finset.sup (Finset.range (cap k + 1)) (T k) :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen k w)))
  simp only [hlenE]
  omega

private theorem exists_stretchPrefix_stepOverhead (count : ℕ → ℕ)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ c d : ℕ, ∀ (adversary : Distinguisher) (n t : ℕ),
      Game.WithinTimeUpTo encBool count n t adversary →
      Game.WithinTimeUpTo encBool (fun n => n + count n) n (stretchPrefixTime c d n t)
        (fun k w => adversary k (w.reverse.take (count k))) := by
  have hp : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, p.2.reverse.take (count p.1)))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    have hn := ComputableInPolyTime.fst encUnary encBits
    have hw := ComputableInPolyTime.snd encUnary encBits
    exact hn.prod (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsReverse.comp hw) (hcount.comp hn))
  obtain ⟨tP, sP, htP, _, hcompP⟩ := hp.exists_bounds
  obtain ⟨cp, dp, hlep⟩ := polynomiallyBounded_iff_le.mp htP
  obtain ⟨cc, dc, hlec⟩ := polynomiallyBounded_iff_le.mp hcount.polynomiallyBounded
  let over : ℕ → ℕ := fun n => 2 * (cp * (3 * n + cc * (n + 1) ^ dc + 2) ^ dp) + 4
  have hoverPoly : PolynomiallyBounded over := by dsimp [over]; fun_prop
  obtain ⟨c, d, hleO⟩ := polynomiallyBounded_iff_le.mp hoverPoly
  refine ⟨c, d, fun adversary n t ⟨T, hTle, hT⟩ => ?_⟩
  refine ⟨_, fun m hm => ?_,
    computesInTime_bounded_map (fun _ _ => List.length_take_le _ _) hcompP hT⟩
  dsimp only at hm
  have hcnt := hlec n
  have h1 : (encProd encUnary encBits (n, List.replicate m false)).length + 1 ≤
      3 * n + cc * (n + 1) ^ dc + 2 := by enc_len
  have h2 := (hlep _).trans (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left h1 dp))
  have hSup : Finset.sup (Finset.range (count n + 1)) (T n) ≤ t :=
    Finset.sup_le fun j hj => hTle j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hO := hleO n
  dsimp [over] at hO
  simp only [stretchPrefixTime]
  omega

/-- **Concrete emitted-prefix stream security.** A concrete `(WithinTimeUpTo, ε)` bound for
`stretch generator count` transfers with proved reduction cost (no reduction-time premise;
finite-transfer scope per the module note) to the emitted prefix
`(forwardIterate generator (count n) seed).take (count n)` against `uniformList (count n)`. -/
theorem take_forwardIterate_indistinguishableWithin_upTo
    {generator : List Bool → List Bool} {count : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = s.length + 1)
    (hcount : ComputableInPolyTime count encUnary encUnary) {ε : ℕ → ℕ → ℝ≥0}
    (hStretch : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame (stretch generator count) adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n))
      (Game.WithinTimeUpTo encBool (fun n => n + count n)) ε) :
    ∃ c d : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame ((BitString.uniformList n).map
          (fun seed => (forwardIterate generator (count n) seed).take (count n))) (adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame count adversary n))
        (Game.WithinTimeUpTo encBool count)
        (fun n t => ε n (stretchPrefixTime c d n t)) := by
  obtain ⟨c, d, hover⟩ := exists_stretchPrefix_stepOverhead count hcount
  refine ⟨c, d, fun n t adversary hw => ?_⟩
  let D : Distinguisher := fun k w => adversary k (w.reverse.take (count k))
  have hReal : distinguishingGame ((uniformList n).map
      (fun seed => (forwardIterate generator (count n) seed).take (count n))) (adversary n) =
      ProbComp.eval (prgRealGame (stretch generator count) D n) := by
    rw [eval_prgRealGame, generatorEnsemble, distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
    simp only [D, Function.comp_def, stretch]
    rw [← reverse_forwardIterate_eq_iterate_of_forall hlen, List.reverse_reverse,
      length_of_mem_support_uniformList hseed]
  have hIdeal : ProbComp.eval (prgIdealGame count adversary n) =
      ProbComp.eval (prgIdealGame (fun k => k + count k) D n) := by
    rw [eval_prgIdealGame, eval_prgIdealGame, distinguishingGame_eq_bind,
      distinguishingGame_eq_bind]
    have hU : uniformList (count n) = (uniformList (n + count n)).map
        (fun w => w.reverse.take (count n)) := by
      change uniformList (count n) =
        (uniformList (n + count n)).map (List.take (count n) ∘ List.reverse)
      rw [← PMF.map_comp,
        uniformList_map_of_bijective List.reverse List.reverse_involutive.bijective
        (fun _ => List.length_reverse), uniformList_take (by omega)]
    rw [hU]
    exact PMF.bind_map _ _ _
  simpa only [hReal, hIdeal] using
    hStretch n (stretchPrefixTime c d n t) D (hover adversary n t hw)

/-- **End-to-end concrete stretched PRG from a hard-core predicate.** Composes
`hardCore_prg_indistinguishableWithin_upTo` with `stretch_indistinguishableWithin_upTo_two_mul`. -/
theorem hardCore_stretch_indistinguishableWithin_upTo
    {f : List Bool → List Bool} {predicate : List Bool → Bool} {count : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hp : ComputableInPolyTime predicate encBits encBool)
    (hlen : ∀ word, (f word).length = word.length)
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 0 < count n) {ε : ℕ → ℕ → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (predictionGame f predicate adversary n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool id) ε) :
    ∃ c₁ d₁ c₀ c₂ d₂ : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval
          (prgRealGame (stretch (fun s => f s ++ [predicate s]) count) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + count n) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => n + count n))
        (fun n t => (2 * count n : ℕ) *
          ε n (hardCorePredictorTime c₁ d₁ c₀ n n (stretchReductionTime c₂ d₂ n t))) := by
  obtain ⟨c₁, d₁, c₀, hOneBit⟩ := hardCore_prg_indistinguishableWithin_upTo huniform hPred
  have hgen : ComputableInPolyTime (fun s => f s ++ [predicate s]) encBits encBits :=
    hf.bitsAppend (hp.bitsCons (ComputableInPolyTime.const []))
  have hlen1 : ∀ s, (f s ++ [predicate s]).length = s.length + 1 := fun s => by
    simp [hlen s]
  obtain ⟨c₂, d₂, hStretch⟩ :=
    stretch_indistinguishableWithin_upTo_two_mul hgen hlen1 hcount hpos hOneBit
  exact ⟨c₁, d₁, c₀, c₂, d₂, hStretch⟩

end Cslib.Crypto.PRGStretch

namespace Cslib.Crypto.PseudorandomGenerator

open Probability BitString Turing.MultiTapeTM
open scoped NNReal

/-- Step bound charged when preprocessing a word via `take (target n)` into a distinguisher for a
longer PRG of output-length bound `m`. -/
def stretchTruncateTime (c d n m t : ℕ) : ℕ :=
  2 * (c * (2 * n + m + 2) ^ d) + t + 4

/-- **Concrete PRG truncation.** Any concrete `(WithinTimeUpTo, ε)` PRG bound at output length
`length` transfers with proved reduction cost (no reduction-time premise; finite-transfer scope per
the module note) to any efficiently computed sub-length `target n ≤ length n`. -/
theorem truncate_indistinguishableWithin_upTo
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (target : ℕ → ℕ) (htarget : ComputableInPolyTime target encUnary encUnary)
    (hle : ∀ n, target n ≤ length n) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame length adversary n))
      (Game.WithinTimeUpTo encBool length) ε) :
    ∃ c d : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval
          (prgRealGame (fun seed => (generator seed).take (target seed.length)) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame target adversary n))
        (Game.WithinTimeUpTo encBool target)
        (fun n t => ε n (stretchTruncateTime c d n (length n) t)) := by
  have hp : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, p.2.take (target p.1)))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd _ _) (htarget.comp (ComputableInPolyTime.fst _ _)))
  obtain ⟨tP, sP, htP, _, hcompP⟩ := hp.exists_bounds
  obtain ⟨c, d, hlep⟩ := polynomiallyBounded_iff_le.mp htP
  refine ⟨c, d, fun n t adversary ⟨T, hTle, hT⟩ => ?_⟩
  let D : Distinguisher := fun k w => adversary k (w.take (target k))
  have hD : Game.WithinTimeUpTo encBool length n
      (stretchTruncateTime c d n (length n) t) D := by
    refine ⟨_, fun m hm => ?_,
      PRGStretch.computesInTime_bounded_map (fun _ _ => List.length_take_le _ _) hcompP hT⟩
    have hlen : (encProd encUnary encBits (n, List.replicate m false)).length + 1 ≤
        2 * n + length n + 2 := by enc_len
    have h1 := (hlep _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d))
    have hSup : Finset.sup (Finset.range (target n + 1)) (T n) ≤ t :=
      Finset.sup_le fun j hj => hTle j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    simp only [stretchTruncateTime]
    omega
  have hReal : ProbComp.eval
      (prgRealGame (fun seed => (generator seed).take (target seed.length)) adversary n) =
      ProbComp.eval (prgRealGame generator D n) := by
    rw [eval_prgRealGame, eval_prgRealGame, generatorEnsemble_postprocess generator
      (fun k w => w.take (target k)), distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    exact PMF.bind_map _ _ _
  have hIdeal : ProbComp.eval (prgIdealGame target adversary n) =
      ProbComp.eval (prgIdealGame length D n) := by
    rw [eval_prgIdealGame, eval_prgIdealGame, distinguishingGame_eq_bind,
      distinguishingGame_eq_bind, ← BitString.uniformList_take (hle n)]
    exact PMF.bind_map _ _ _
  simpa only [hReal, hIdeal] using
    hPRG n (stretchTruncateTime c d n (length n) t) D hD

end Cslib.Crypto.PseudorandomGenerator
