/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.DigestReduction
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.OuterReduction
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.TaggedDomain
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Primitives.PRF.PMAC0.InnerSwitch

/-!
# The PMAC0 outer challenger games

The outer reduction implements the switch after the inner PMAC0 table has been
made uniform ([BonehShoup2023], v0.6, §7.3, printed pp. 263–264, and §7.3.3,
printed p. 265).
A real outer challenger reproduces the lazy inner-table experiment. An ideal
outer challenger gives two independent tables, one on tagged blocks and one on
digests.

## Main results

* `Cslib.Crypto.PRF.eval_prfRealGame_pmac0OuterReduction`: the real outer experiment
  reproduces the lazy ideal inner experiment.
* `Cslib.Crypto.PRF.eval_prfIdealGame_pmac0OuterReduction`: the ideal outer experiment
  samples independent uniform inner and outer tables.
* `Cslib.Crypto.PRF.advantage_prfIdealGame_pmac0OuterReduction_le`: the adaptive collision
  bound when switching to a uniform function on valid messages.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability
open scoped ENNReal NNReal

/-- The real outer challenger reproduces the lazy ideal inner experiment. In both games
the outer key is sampled independently, the inner table is shared across valid messages,
and malformed messages get the empty reply. -/
theorem eval_prfRealGame_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGame digestWidth outer
      (pmac0OuterReduction p ℓ width digestWidth outWidth A) n) =
      (ProbComp.eval (hashThenPRFWordIdealRun digestWidth
        (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k))
        (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) (n, []))).map Prod.fst := by
  let tagOracle (request : Unit × List Bool) :=
    memoize (fun _ => BitString.sampleList (digestWidth n)) request.2
  have hguard :
      ((pmac0DigestReduction p ℓ width digestWidth outWidth outer A n []).runState
        tagOracle).run [] =
      hashThenPRFWordIdealRun digestWidth
        (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k))
        (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) (n, []) := by
    unfold hashThenPRFWordIdealRun
    apply congrArg (fun run : StateT (List (List Bool × List Bool)) ProbComp Bool => run.run [])
    refine runState_cachedSamplerOracle_congr (valid := fun _ => true)
      (BitString.sampleList (digestWidth n)) ?_
    exact (queriesSatisfy_pmac0DigestReduction_tagged p ℓ width digestWidth outWidth outer A n
      []).mono fun _ h => h.1.symm
  rw [← hguard, ← ProbComp.eval_map]
  congr 1
  simp only [prfRealGame, runState_pmac0DigestReduction, StateT.run_bind, StateT.run_lift,
    map_bind, bind_assoc, pure_bind, tagOracle]
  congr 1 with key
  rw [run_pmac0OuterReduction p ℓ width digestWidth outWidth A n []
    (fun digest => pure (prfOracle outer (digestWidth n) key digest))]
  apply congrArg (Functor.map Prod.fst)
  apply congrArg (fun run : StateT (List (List Bool × List Bool)) ProbComp Bool => run.run [])
  apply congrArg ((A n []).runState)
  funext request
  split_ifs
  · let digestRun := (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) request.2).runState
      (fun q => memoize (fun _ => BitString.sampleList (digestWidth n)) q.2)
    let reply (digest : List Bool) := (prfOracle outer (digestWidth n) key digest).take (outWidth n)
    funext cache
    change (do
      let digest ← digestRun
      StateT.lift (pure (reply digest))).run cache = (reply <$> digestRun).run cache
    simp [StateT.run_bind, StateT.run_lift, StateT.run_map, bind_pure_comp]
  · rfl

/-- The ideal outer experiment first chooses an independent tagged inner table and
a uniform function on digests. It evaluates the composed table on each valid message
and returns the empty word on malformed messages. -/
theorem eval_prfIdealGame_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGame digestWidth outWidth
      (pmac0OuterReduction p ℓ width digestWidth outWidth A) n) =
      (PMF.uniformOfFintype (BitString (ℓ n + width n) → BitString (digestWidth n))).bind
        fun innerTable =>
          (PMF.uniformOfFintype (BitString (digestWidth n) → BitString (outWidth n))).bind
            fun outerTable => ProbComp.eval ((A n []).run fun q =>
              pure (if pmac0MessageWordValid (p n) (ℓ n) (width n) q.2 then
                List.ofFn (outerTable (pmac0DigestFromTable (ℓ n) (width n) innerTable q.2))
                else [])) := by
  let reply (table : BitString (digestWidth n) → BitString (outWidth n)) :=
    randomFunctionOracle (digestWidth n) table
  have hlaw (table : BitString (digestWidth n) → BitString (outWidth n)) :
      ProbComp.eval ((pmac0OuterReduction p ℓ width digestWidth outWidth A n []).run
        fun q => pure (reply table q.2)) =
      ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth
        (pmac0DigestReduction p ℓ width digestWidth outWidth (fun _ => reply table) A) n) := by
    have hreal := eval_prfRealGame_pmac0OuterReduction p ℓ width digestWidth outWidth
      (fun _ => reply table) A n
    rw [eval_pmac0DigestReduction_idealRun, prfRealGame, ProbComp.eval_bind] at hreal
    have hreply (key query : List Bool) :
        prfOracle (fun _ => reply table) (digestWidth n) key query = reply table query := by
      by_cases h : query.length = digestWidth n <;>
        simp [prfOracle, reply, randomFunctionOracle, h]
    simpa only [hreply, PMF.bind_const] using hreal
  simp only [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  congr 1 with table
  rw [hlaw table, prfIdealGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform,
    run_pmac0DigestReduction_randomFunctionOracle, reply, take_randomFunctionOracle_ofFn,
    PMF.bind_const]

/-- Replacing the ideal outer experiment by a uniform function on the valid messages
costs at most one digest-collision probability per unordered pair of queries. The bound
counts raw queries, and the ideal run caches only distinct valid messages. -/
theorem advantage_prfIdealGame_pmac0OuterReduction_le (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) (n Q : ℕ) (hQ : (A n []).IsQueryBounded Q) :
    (Game.advantage
      (ProbComp.eval (prfIdealGame digestWidth outWidth
        (pmac0OuterReduction p ℓ width digestWidth outWidth A) n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outWidth
        (fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)) A (n, []))).map Prod.fst) :
        ℝ≥0∞) ≤ (Q.choose 2 : ℕ) / (Fintype.card (BitString (digestWidth n)) : ℝ≥0∞) := by
  let valid := fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)
  let hash := fun (_ d : ℕ) => pmac0DigestFromTable (digestWidth := digestWidth d) (ℓ d) (width d)
  let ε : ℝ≥0 := (Fintype.card (BitString (digestWidth n)) : ℝ≥0)⁻¹
  have εne : (Fintype.card (BitString (digestWidth n)) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eval_prfIdealGame_pmac0OuterReduction]
  refine (advantage_hashThenRandomFunctionWord_le_multiQuery valid hash A n).trans ?_
  rw [← Game.coe_succProbability_ennreal]
  have hbound := UHF.succProbability_multiQueryGame_le_of_isUniversalHash
    (fun k => pure k) (fun k _ => valid k) hash
    (fun x => hashThenPRFWordIdealQueries outWidth valid A (x.1, [])) n (Q := Q) (ε := ε)
  have h := hbound (fun d hd m m' hne hm hm' => by
    have heq : d = n := by simpa using hd
    subst d
    have hvalid {word : List Bool} (hw : valid n word = true) :
        boundedBlockWordValid (fun _ => width n) (fun _ => ℓ n) 0 word = true := by
      simp only [valid, pmac0MessageWordValid, Bool.and_eq_true] at hw
      exact hw.1
    simpa only [ε, ENNReal.coe_inv εne, ENNReal.coe_natCast] using
      isUniversalHash_pmac0DigestFromTable (ℓ n) (width n) (digestWidth n)
        ⟨m, hvalid hm⟩ ⟨m', hvalid hm'⟩ (fun h => hne (congrArg Subtype.val h)))
    (fun _ _ _ hs => length_le_of_mem_support_hashThenPRFWordIdealQueries hQ hs)
  simpa only [ε, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv εne, div_eq_mul_inv]
    using ENNReal.coe_le_coe.mpr h

end Cslib.Crypto.PRF
