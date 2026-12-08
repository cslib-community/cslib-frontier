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
import CslibFrontier.Crypto.Primitives.PRF.PMAC0.InnerSwitch
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr

/-!
# The PMAC0 outer challenger games

The outer reduction implements the switch after the inner PMAC0 table has been
made uniform ([BonehShoup2023], v0.6, §7.3, printed pp. 264 and 266).
A real outer challenger reproduces the lazy inner-table experiment. An ideal
outer challenger gives two independent tables, one on tagged blocks and one on
digests.

## Main results

* `Cslib.Crypto.PRF.eval_prfRealGame_pmac0OuterReduction`: the real outer experiment
  reproduces the lazy ideal inner experiment.
* `Cslib.Crypto.PRF.eval_prfIdealGame_pmac0OuterReduction`: the ideal outer experiment
  samples independent uniform inner and outer tables.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability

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
    unfold hashThenPRFWordIdealRun ProbOracleComp.runState
    apply congrArg (fun run : StateT (List (List Bool × List Bool)) ProbComp Bool => run.run [])
    refine OracleComp.QueriesSatisfy.interpret_congr
      (queriesSatisfy_pmac0DigestReduction_tagged p ℓ width digestWidth outWidth outer A n [])
      fun q hq => ?_
    cases q with
    | inl _ => rfl
    | inr request =>
      obtain ⟨hvalid, _⟩ := hq
      change pmac0TaggedWordValid (p n) (ℓ n) (width n) request.2 = true at hvalid
      simp only [OracleComp.sumHandler, tagOracle, cachedRandomFunctionOracle]
      funext cache
      simp [cachedSamplerOracle, hvalid]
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
  have hfull (table : BitString (digestWidth n) → BitString (outWidth n))
      (digest : BitString (digestWidth n)) :
      (reply table (List.ofFn digest)).take (outWidth n) = List.ofFn (table digest) := by
    simp [reply, randomFunctionOracle]
  simp only [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  congr 1 with table
  rw [hlaw table, prfIdealGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform,
    run_pmac0DigestReduction_randomFunctionOracle, hfull, PMF.bind_const]

end Cslib.Crypto.PRF
