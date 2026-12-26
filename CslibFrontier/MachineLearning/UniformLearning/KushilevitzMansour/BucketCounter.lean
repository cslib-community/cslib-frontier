/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.QueryTime
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Countdown
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# A streaming oracle machine for estimating one Fourier bucket weight

The state contains two masks, a mode bit, a round count and binary counters. When the
Hoeffding budget reaches the number of possible triples, enumerate them all.
Thus even at arbitrarily high confidence the counters have length O(n).

## Main results

* `BucketCounter.time_estimate` certifies preparation and the countdown loop.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Cslib.Probability Turing.MultiTapeTM

/-- State of the two-query bucket estimator. -/
structure BucketCounter where
  /-- Indicator of the coordinates fixed by the bucket. -/
  fixedMask : List Bool
  /-- Indicator of the parity within those coordinates. -/
  parityMask : List Bool
  /-- Use the indexed triple in place of a random one. -/
  exhaustive : Bool
  /-- Total number of votes, retained for decoding the final tally. -/
  rounds : ℕ
  /-- Rounds left. -/
  remaining : ℕ
  /-- Number of negative votes so far. -/
  negatives : ℕ

/-- Framed masks, mode bit and binary counts, with the negative count unframed. -/
enc_structure encBucketCounter : BucketCounter where
  fixedMask : encBits, parityMask : encBits, exhaustive : encBool,
  rounds : encNat, remaining : encNat, negatives : encNat

namespace BucketCounter

/-- Enumerate the three n-bit words by the base-2^n digits of j. -/
@[expose] def indexed (n j : ℕ) : KMTriplet :=
  let b := 2 ^ n
  (lowBits n (j / (b * b)), lowBits n ((j % (b * b)) / b), lowBits n (j % (b * b) % b))

/-- Choose each bit of x or z according to the corresponding mask bit. -/
@[expose] def splice (w x z : List Bool) : List Bool :=
  (w.zipWith Bool.and x).zipWith Bool.or (w.zipWith (fun a b => !a && b) z)

/-- Update both counters using the sign of a single vote. -/
@[expose] def tick (s : BucketCounter) (v : Bool) : BucketCounter :=
  { s with remaining := s.remaining - 1, negatives := if v then s.negatives + 1 else s.negatives }

/-- Use one random triple or, in exhaustive mode, the next triple in descending order. -/
@[expose] def chooseWords (s : BucketCounter) (t : KMTriplet) :=
  if s.exhaustive then indexed s.fixedMask.length (s.remaining - 1) else t

/-- Query the two recombinations and count a negative product. -/
@[expose] noncomputable def step (s : BucketCounter) : FunctionOracleComp Unit BucketCounter := do
  let t ← ProbOracleComp.sample (sampleWords s.fixedMask.length)
  let (x, y, z) := s.chooseWords t
  let a ← List.take 1 <$> ProbOracleComp.query ((), splice s.fixedMask x z)
  let b ← List.take 1 <$> ProbOracleComp.query ((), splice s.fixedMask y z)
  pure (s.tick ((a.headD false ^^ listDot x s.parityMask) ^^
    (b.headD false ^^ listDot y s.parityMask)))

/-- Run down the counter, returning the final state including the tally. -/
@[expose] noncomputable def run (s : BucketCounter) : FunctionOracleComp Unit BucketCounter :=
  OracleComp.iterate s.remaining step s

private abbrev encTriple := encProd encBits (encProd encBits encBits)

open ComputableInPolyTime in
private theorem indexed_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => indexed p.1 p.2)
      (encProd encUnary encNat) encTriple := by
  have hn := fst encUnary encNat
  have hb := binary_two_pow.comp hn
  have hbb := binary_mul.comp (hb.prod hb)
  have hj := snd encUnary encNat
  have hr := binary_mod' hj hbb
  exact (bitsLow hn (binary_div' hj hbb)).prod
    ((bitsLow hn (binary_div' hr hb)).prod (bitsLow hn (binary_mod' hr hb)))

open ComputableInPolyTime in
private theorem choose_poly :
    ComputableInPolyTime (fun p : BucketCounter × KMTriplet => p.1.chooseWords p.2)
      (encProd encBucketCounter encTriple) encTriple := by
  unfold chooseWords
  apply ComputableInPolyTime.ite (encC := encBool) (by polytime) _ (snd _ _)
  exact indexed_poly.comp ((by polytime : ComputableInPolyTime
    (fun p : BucketCounter × KMTriplet => p.1.fixedMask.length)
    (encProd encBucketCounter encTriple) encUnary).prod (binary_sub' (by polytime) (const 1)))

private theorem step_ppt : IsOraclePPTOn encBucketCounter encBucketCounter step := by
  have hsample := isPPTOn_sampleWords
  have hread : IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun x => List.take 1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hc := choose_poly
  unfold encTriple at hc
  have ht : ComputableInPolyTime (fun p : BucketCounter × Bool => p.1.tick p.2)
      (encProd encBucketCounter encBool) encBucketCounter := by
    unfold tick
    polytime
  unfold step splice
  realize_ppt

private theorem step_support (s t : BucketCounter) (h : t ∈ OracleComp.support (step s)) :
    ∃ v, t = s.tick v := by
  supp_cases h [step] with ⟨x, _, a, _, b, _, rfl⟩
  exact ⟨_, rfl⟩

/-- Bound for every intermediate state, allowing the negative tally to
increase by the number of remaining rounds. -/
@[expose] def width (s : BucketCounter) :=
  (encBucketCounter s).length + (encNat s.remaining).length + 1

/-- Size of the space of ordered triples. -/
@[expose] def population (n : ℕ) : ℕ := 2 ^ n * (2 ^ n * 2 ^ n)

/-- Two indicator masks followed by inverse accuracy and logarithmic confidence. -/
abbrev Request := List Bool × List Bool × ℕ × ℕ

/-- The accuracy parameter is unary and the confidence parameter is binary. -/
abbrev encRequest := encProd encBits (encProd encBits (encProd encUnary encNat))

/-- Set the counter from the precisions and choose between sampling and enumeration. -/
@[expose] def prepare (p : Request) : BucketCounter :=
  let (j, s, a, b) := p
  let m := b * (2 * a * a)
  let cap := population j.length
  ⟨j, s, decide (cap ≤ m), min m cap, min m cap, 0⟩

/-- Estimate a bucket weight from the two masks and precisions. -/
@[expose] noncomputable def estimate (p : Request) : FunctionOracleComp Unit BucketCounter :=
  (prepare p).run

open ComputableInPolyTime in
private theorem prepare_poly : ComputableInPolyTime prepare encRequest encBucketCounter := by
  have hn : ComputableInPolyTime (fun p : Request => p.1.length) encRequest encUnary := by
    unfold encRequest
    polytime
  have hb := binary_two_pow.comp hn
  have hc := binary_mul.comp (hb.prod (binary_mul.comp (hb.prod hb)))
  have ha : ComputableInPolyTime (fun p : Request => p.2.2.1) encRequest encUnary := by
    unfold encRequest
    polytime
  have hconf : ComputableInPolyTime (fun p : Request => p.2.2.2) encRequest encNat := by
    unfold encRequest
    polytime
  have hu := unary_to_binary.comp ha
  have hm := binary_mul.comp (hconf.prod (binary_mul.comp ((binary_mul.comp
    ((const 2).prod hu)).prod hu)))
  exact encBucketCounter_mk_polyTime (fst _ _) ((fst _ _).comp (snd _ _))
    (binary_le' hc hm) (binary_min' hm hc) (binary_min' hm hc) (const 0)

/-- One halting oracle machine computes the budget, then runs in time linear
in the capped count times a polynomial in the maximum state width. -/
theorem time_estimate :
    ∃ P Q : ℕ → ℕ, PolynomiallyBounded P ∧ PolynomiallyBounded Q ∧
      ComputesOracleInTimeOn encRequest encBucketCounter
        (fun p => P (encRequest p).length +
          ((prepare p).remaining + 1) * Q (prepare p).width) estimate := by
  refine step_ppt.exists_time_iterate_to_zero (remaining := remaining)
    (size := width) prepare_poly (fun s h => ?_) (by polytime) ?_
    (fun s i t => t.fixedMask = s.fixedMask ∧ t.parityMask = s.parityMask ∧
      t.remaining ≤ s.remaining ∧ t.rounds = s.rounds ∧ t.negatives ≤ s.negatives + i)
    (fun _ => ⟨rfl, rfl, le_rfl, rfl, le_rfl⟩) ?_ ?_
  · have hh := congrArg List.length h
    simp [encBucketCounter_apply, encBucketCounterFields] at hh
  · intro s hs t ht
    obtain ⟨v, rfl⟩ := step_support s t ht
    exact Nat.sub_add_cancel hs
  · intro s i t _ ht u hu
    obtain ⟨v, rfl⟩ := step_support t u hu
    refine ⟨ht.1, ht.2.1, (Nat.sub_le _ _).trans ht.2.2.1, ht.2.2.2.1, ?_⟩
    have h := ht.2.2.2.2
    unfold tick
    dsimp only
    split <;> omega
  · intro s i t _ ht
    have hr := length_encNat_mono ht.2.2.1
    have hv := (length_encNat_mono (show t.negatives ≤ s.negatives + s.remaining by
      have := ht.2.2.2.2
      omega)).trans (length_encNat_add_le_add _ _)
    enc_len [width, encBucketCounter_apply, encBucketCounterFields, ht.1, ht.2.1, ht.2.2.2.1]

end BucketCounter

end Cslib.MachineLearning.UniformLearning
