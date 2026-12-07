/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.VanishingReedSolomon
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.PMF
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checking a vanishing Reed–Solomon word with a quotient verifier

The verifier first runs a supplied Reed–Solomon check on a claimed quotient and its proof.
It then compares the input word with the nodal product of that quotient at one coordinate.
The coordinate can be chosen from the same random seed as the quotient check.

This module proves perfect completeness and the soundness bound for this composition,
the semantic step of [BenSassonSudan2008], Lemma 3.12 (proof in §4.1).
The supplied check is a Boolean function of the quotient oracle, proof, and seed.
The running-time bounds of the PCPP construction are tracked in #8457.

At each fixed seed the same check can be run as an oracle program. It uses at most
two queries in addition to the supplied quotient verifier's budget. The randomized program
uses one tape of `max r l` fair bits, where `r` is the quotient seed length and `l` is the
coordinate seed length.

## Main results

* `Cslib.PCP.vanishingReedSolomonCheck_complete`: a vanishing codeword has an
  honest quotient and proof accepted on every seed.
* `Cslib.PCP.vanishingReedSolomonCheck_rejection_ge`: a word at relative distance
  at least `δ` is rejected with probability at least the smaller of `δ / 2` and
  the quotient check's rejection bound at distance `δ / 2`.
* `Cslib.PCP.evalPure_vanishingReedSolomonOracleCheck`: the fixed-seed program
  implements the Boolean check on fixed oracles.
* `Cslib.PCP.isQueryBounded_vanishingReedSolomonOracleCheck`: the bound counts
  field and auxiliary-proof queries on every reply path.
* `Cslib.PCP.isCostBounded_vanishingReedSolomonRandomCheck`: a joint bound on fair
  bits and external queries.
* `Cslib.PCP.vanishingReedSolomonRandomCheck_rejection_ge`: the shared prefixes
  preserve the rejection bound when coordinate decoding is uniform.
-/

public section

namespace Cslib.PCP

open Cslib.Code
open scoped Polynomial

variable {F ι Seed Proof : Type*} [Field F] [DecidableEq F]
  {α : ι → F} {H : Finset F} {k : ℕ}

/-- Run the supplied quotient check and compare the input with the nodal product at
the coordinate selected by the seed. The product check reads one value from each word. -/
@[expose] noncomputable def vanishingReedSolomonCheck (α : ι → F) (H : Finset F)
    (coordinate : Seed → ι) (checkQuotient : (ι → F) → Proof → Seed → Bool)
    (word quotient : ι → F) (proof : Proof) (seed : Seed) : Bool :=
  checkQuotient quotient proof seed &&
    decide (word (coordinate seed) = (Lagrange.nodal H id).eval (α (coordinate seed)) *
      quotient (coordinate seed))

/-- A vanishing word has an honest quotient and proof that pass on every seed if the
supplied quotient check has perfect completeness. -/
theorem vanishingReedSolomonCheck_complete
    (coordinate : Seed → ι) (checkQuotient : (ι → F) → Proof → Seed → Bool)
    (hcomplete : ∀ v ∈ reedSolomon α (k - H.card), ∃ p, ∀ seed, checkQuotient v p seed = true)
    {word : ι → F} (hword : word ∈ vanishingReedSolomon α H k) :
    ∃ quotient proof, ∀ seed,
      vanishingReedSolomonCheck α H coordinate checkQuotient word quotient proof seed = true := by
  obtain ⟨v, hv, rfl⟩ := mem_vanishingReedSolomon_iff_quotient.mp hword
  obtain ⟨p, hp⟩ := hcomplete v hv
  exact ⟨v, p, fun seed => by simp [vanishingReedSolomonCheck, hp seed]⟩

/-- If the input is at relative distance at least `δ` from the vanishing code, the combined
check rejects with probability at least `min s (δ / 2)`, where `s` is the quotient check's
rejection bound for the supplied quotient and proof at relative distance `δ / 2`.
Only the product-check coordinate needs to have a uniform marginal. -/
theorem vanishingReedSolomonCheck_rejection_ge [Fintype ι] [Nonempty ι]
    (coins : PMF Seed) (coordinate : Seed → ι)
    (huniform : coins.map coordinate = Cslib.Probability.PMF.uniformOfFintype ι)
    (checkQuotient : (ι → F) → Proof → Seed → Bool) {δ s : ℝ}
    (word quotient : ι → F) (proof : Proof)
    (hsound :
      (∀ q ∈ reedSolomon α (k - H.card),
        δ / 2 ≤ (hammingDist quotient q : ℝ) / Fintype.card ι) →
      s ≤ (coins.toOuterMeasure {seed | checkQuotient quotient proof seed = false}).toReal)
    (hfar : ∀ w ∈ vanishingReedSolomon α H k, δ ≤ (hammingDist word w : ℝ) / Fintype.card ι) :
    min s (δ / 2) ≤
      (coins.toOuterMeasure
        {seed | vanishingReedSolomonCheck α H coordinate checkQuotient
          word quotient proof seed = false}).toReal := by
  classical
  let rejected : Set Seed := {seed | vanishingReedSolomonCheck α H coordinate checkQuotient
    word quotient proof seed = false}
  have hmono {event : Set Seed} (h : event ⊆ rejected) :
      (coins.toOuterMeasure event).toReal ≤ (coins.toOuterMeasure rejected).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono coins h
  by_cases hquotient :
      ∀ q ∈ reedSolomon α (k - H.card), δ / 2 ≤ (hammingDist quotient q : ℝ) / Fintype.card ι
  · refine (min_le_left _ _).trans ((hsound hquotient).trans (hmono ?_))
    intro seed hseed
    change checkQuotient quotient proof seed = false at hseed
    simp [rejected, vanishingReedSolomonCheck, hseed]
  · push Not at hquotient
    obtain ⟨q, hq, hclose⟩ := hquotient
    let product : ι → F := fun i => (Lagrange.nodal H id).eval (α i) * quotient i
    obtain ⟨w, hw, hdist⟩ :=
      exists_mem_vanishingReedSolomon_hammingDist_le_of_quotient word quotient hq
    have hdist' : (hammingDist word w : ℝ) ≤ hammingDist word product + hammingDist quotient q := by
      exact_mod_cast hdist
    have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hproduct : δ / 2 ≤ (hammingDist word product : ℝ) / Fintype.card ι := by
      rw [le_div_iff₀ hn] at ⊢
      rw [div_lt_iff₀ hn] at hclose
      have hwfar := (le_div_iff₀ hn).mp (hfar w hw)
      linarith
    let mismatch : Set ι := {i | word i ≠ product i}
    have hprob : (coins.toOuterMeasure (coordinate ⁻¹' mismatch)).toReal =
        (hammingDist word product : ℝ) / Fintype.card ι := by
      rw [← PMF.toOuterMeasure_map_apply, huniform,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      congr 2
    refine (min_le_right _ _).trans (hproduct.trans (hprob.symm.le.trans (hmono ?_)))
    intro seed hseed
    change word (coordinate seed) ≠ product (coordinate seed) at hseed
    simp [rejected, vanishingReedSolomonCheck, show
      word (coordinate seed) ≠ (Lagrange.nodal H id).eval (α (coordinate seed)) *
        quotient (coordinate seed) from hseed]

section OracleQueries

open OracleComp

variable {F ι κ Seed : Type} [Field F] [DecidableEq F] {proofSpec : OracleSpec κ}

/-- With the seed fixed, run the quotient verifier on the right oracle (quotient and auxiliary
proof), and on acceptance read the word on the left and the quotient on the right at the
selected coordinate. -/
noncomputable def vanishingReedSolomonOracleCheck (α : ι → F) (H : Finset F)
    (coordinate : Seed → ι)
    (checkQuotient : Seed → OracleComp ((fun _ : ι => F) ⊕ₒ proofSpec) Bool) (seed : Seed) :
    OracleComp ((fun _ : ι => F) ⊕ₒ (fun _ : ι => F) ⊕ₒ proofSpec) Bool := do
  if ← liftRight (checkQuotient seed) then
    let i := coordinate seed
    let value ← query (.inl i)
    let quotientValue ← query (.inr (.inl i))
    return decide (value = (Lagrange.nodal H id).eval (α i) * quotientValue)
  else
    return false

/-- With deterministic word, quotient, and auxiliary-proof replies, the query program
evaluates to the Boolean check used in the completeness and soundness theorems. -/
theorem evalPure_vanishingReedSolomonOracleCheck (α : ι → F) (H : Finset F)
    (coordinate : Seed → ι)
    (checkQuotient : Seed → OracleComp ((fun _ : ι => F) ⊕ₒ proofSpec) Bool)
    (word quotient : ι → F) (proof : (q : κ) → proofSpec q) (seed : Seed) :
    evalPure (sumPure word (sumPure quotient proof))
        (vanishingReedSolomonOracleCheck α H coordinate checkQuotient seed) =
      vanishingReedSolomonCheck α H coordinate
        (fun v p r => evalPure (sumPure v p) (checkQuotient r)) word quotient proof seed := by
  simp only [vanishingReedSolomonOracleCheck, evalPure_bind, evalPure_liftRight]
  cases h : evalPure (sumPure quotient proof) (checkQuotient seed)
  · simp [h, vanishingReedSolomonCheck]
  · rw [vanishingReedSolomonCheck, h, Bool.true_and]
    simp only [↓reduceIte, bind_pure_comp, evalPure_bind, evalPure_query, sumPure_inl,
      evalPure_map, sumPure_inr]
    exact decide_eq_decide.mpr Iff.rfl

/-- At a fixed seed the combined verifier uses at most `q + 2` field or auxiliary-proof
queries on any reply path, provided the quotient verifier uses at most `q`. -/
theorem isQueryBounded_vanishingReedSolomonOracleCheck (α : ι → F) (H : Finset F)
    (coordinate : Seed → ι)
    (checkQuotient : Seed → OracleComp ((fun _ : ι => F) ⊕ₒ proofSpec) Bool) (seed : Seed)
    {q : ℕ} (hq : (checkQuotient seed).IsQueryBounded q) :
    (vanishingReedSolomonOracleCheck α H coordinate checkQuotient seed).IsQueryBounded (q + 2) := by
  unfold vanishingReedSolomonOracleCheck
  refine (IsCostBounded.liftRight hq fun _ => le_rfl).bind fun accept => ?_
  cases accept
  · exact .pure false 2
  · exact (IsCostBounded.query (Sum.inl (coordinate seed))).bind fun _ =>
      (IsCostBounded.query (Sum.inr (Sum.inl (coordinate seed)))).bind fun _ => .pure _ 0

/-- Sample one tape, giving its `r`-bit prefix to the quotient verifier and its `l`-bit prefix
to the coordinate decoder. Both prefixes come from the same `max r l` fair bits. -/
noncomputable def vanishingReedSolomonRandomCheck (α : ι → F) (H : Finset F) (r l : ℕ)
    (coordinate : List Bool → ι)
    (checkQuotient : List Bool → OracleComp ((fun _ : ι => F) ⊕ₒ proofSpec) Bool) :
    ProbOracleComp ((fun _ : ι => F) ⊕ₒ (fun _ : ι => F) ⊕ₒ proofSpec) Bool := do
  let tape ← ProbOracleComp.sample (BitString.sampleList (max r l))
  liftRight (vanishingReedSolomonOracleCheck α H (fun t => coordinate (t.take l))
    (fun t => checkQuotient (t.take r)) tape)

/-- All sampled choices are fair bits, and the program uses at most `max r l` such samples and
`q + 2` external queries. The bound allows an arbitrary price on private samples and a common
price for external queries. In the query-count model the coordinate decoder is pure. -/
theorem isCostBounded_vanishingReedSolomonRandomCheck (α : ι → F) (H : Finset F) (r l : ℕ)
    (coordinate : List Bool → ι)
    (checkQuotient : List Bool → OracleComp ((fun _ : ι => F) ⊕ₒ proofSpec) Bool)
    {q : ℕ} (hq : ∀ seed, (checkQuotient seed).IsQueryBounded q)
    (coinPrice : ℕ → ℕ) (queryPrice : ℕ) :
    IsCostBounded (Sum.elim coinPrice (fun _ => queryPrice))
      (vanishingReedSolomonRandomCheck α H r l coordinate checkQuotient)
      (max r l * coinPrice 1 + (q + 2) * queryPrice) := by
  rw [vanishingReedSolomonRandomCheck, ProbOracleComp.sample_eq_liftLeft]
  refine ((BitString.isCostBounded_sampleList coinPrice (max r l)).liftLeft
    fun _ => le_rfl).bind fun tape => ?_
  have h := isQueryBounded_vanishingReedSolomonOracleCheck α H (fun t => coordinate (t.take l))
    (fun t => checkQuotient (t.take r)) tape (hq (tape.take r))
  exact (h.isCostBounded_mul_of_forall_le (cost := fun _ => queryPrice)
    fun _ => le_rfl).liftRight fun _ => le_rfl

/-- For fixed word, quotient, and proof replies, the sampled program has the law of applying the
Boolean check to the two prefixes of one uniform tape. -/
theorem evalWith_vanishingReedSolomonRandomCheck (α : ι → F) (H : Finset F) (r l : ℕ)
    (coordinate : List Bool → ι)
    (checkQuotient : List Bool → OracleComp ((fun _ : ι => F) ⊕ₒ proofSpec) Bool)
    (word quotient : ι → F) (proof : (p : κ) → proofSpec p) :
    evalWith (sumHandler ProbComp.unifOracle (fun i => PMF.pure (sumPure word
      (sumPure quotient proof) i)))
        (vanishingReedSolomonRandomCheck α H r l coordinate checkQuotient) =
      (BitString.uniformList (max r l)).map
        (vanishingReedSolomonCheck α H (fun t => coordinate (t.take l))
          (fun v p t => evalPure (sumPure v p) (checkQuotient (t.take r)))
          word quotient proof) := by
  simp only [vanishingReedSolomonRandomCheck, evalWith_bind, ProbOracleComp.sample_eq_liftLeft,
    evalWith_sumHandler_liftLeft, ← ProbComp.eval_eq_evalWith, BitString.eval_sampleList,
    evalWith_sumHandler_liftRight, evalWith_pure_oracle,
    evalPure_vanishingReedSolomonOracleCheck]
  rfl

/-- The shared tape preserves the rejection bound for the supplied quotient and proof
at distance `δ / 2` and the coordinate's uniform law. This is the soundness step of
[BenSassonSudan2008], §4.1, with the coordinate law supplied by a decoder on `l` bits. -/
theorem vanishingReedSolomonRandomCheck_rejection_ge [Fintype ι] [Nonempty ι]
    {α : ι → F} {H : Finset F} {k r l : ℕ} {δ s : ℝ}
    (coordinate : List Bool → ι)
    (huniform : (BitString.uniformList l).map coordinate =
      Cslib.Probability.PMF.uniformOfFintype ι)
    (checkQuotient : List Bool → OracleComp ((fun _ : ι => F) ⊕ₒ proofSpec) Bool)
    (word quotient : ι → F) (proof : (p : κ) → proofSpec p)
    (hsound :
      (∀ q ∈ reedSolomon α (k - H.card),
        δ / 2 ≤ (hammingDist quotient q : ℝ) / Fintype.card ι) →
      s ≤ ((BitString.uniformList r).toOuterMeasure
        {seed | evalPure (sumPure quotient proof) (checkQuotient seed) = false}).toReal)
    (hfar : ∀ w ∈ vanishingReedSolomon α H k, δ ≤ (hammingDist word w : ℝ) / Fintype.card ι) :
    min s (δ / 2) ≤ ((evalWith (sumHandler ProbComp.unifOracle
      (fun i => PMF.pure (sumPure word (sumPure quotient proof) i)))
        (vanishingReedSolomonRandomCheck α H r l coordinate checkQuotient)).toOuterMeasure
          {b | b = false}).toReal := by
  rw [evalWith_vanishingReedSolomonRandomCheck, PMF.toOuterMeasure_map_apply]
  refine vanishingReedSolomonCheck_rejection_ge (BitString.uniformList (max r l))
    (coordinate ∘ List.take l) ?_ (fun v p t => evalPure (sumPure v p) (checkQuotient (t.take r)))
    word quotient proof ?_ hfar
  · rw [← PMF.map_comp, BitString.uniformList_take (le_max_right r l), huniform]
  · intro h
    let rejected : Set (List Bool) :=
      {seed | evalPure (sumPure quotient proof) (checkQuotient seed) = false}
    change s ≤ ((BitString.uniformList (max r l)).toOuterMeasure (List.take r ⁻¹' rejected)).toReal
    rw [← PMF.toOuterMeasure_map_apply (List.take r),
      BitString.uniformList_take (le_max_left r l)]
    exact hsound h

end OracleQueries

end Cslib.PCP
