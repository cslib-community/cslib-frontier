/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.AggregateMAC.Scheme
public import CslibFrontier.Crypto.Computational.AggregateMAC.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Tests for Word-Level Katz–Lindell Aggregate MAC Security

Executable `decide` checks for word-level tagging, XOR combination, batch verification, and
`hasOddFreshEntry`, wrong-length oracle rejection checks, query-bound instantiations for
`prfToAggMacDistinguisher` and `prfToAggMacMultiDistinguisher`, concrete PPT forger lower bounds
via `succProbability_aggMacEufCmaGame_le`, PRF non-vacuity corollaries, and structural forgery /
zero-width boundary witnesses.
-/

public section

namespace CslibFrontierTests.Crypto.AggregateMACSecurity

open Cslib Cslib.Crypto Cslib.Crypto.AggregateMAC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Hoisted toy function families and forgers -/

/-- Key-ignoring message-echo function family (length-preserving and polynomial-time). -/
@[expose] def echoFamily (_ msg : List Bool) : List Bool := msg

/-- Key-XOR function family distinguishing different keys of the same width. -/
@[expose] def keyXorFamily (key msg : List Bool) : List Bool := List.zipWith xor key msg

/-- Length-preserving constant-zero function family. -/
@[expose] def constZeroFamily (key _ : List Bool) : List Bool := List.replicate key.length false

/-- One-query forger used to check `isQueryBounded_prfToAggMacDistinguisher`. -/
@[expose] def oneQueryAggForger : AggMacForger := fun n _ => do
  let tag ← ProbOracleComp.query ((), List.replicate n false)
  pure ([List.replicate n false, List.replicate n true], tag)

/-- One-query `2`-sender multi-key forger used to check
`isQueryBounded_prfToAggMacMultiDistinguisher`. -/
@[expose] def oneQueryMultiForger : MultiAggMacForger 2 := fun n _ => do
  let tag ← ProbOracleComp.query ((0 : Fin 2), List.replicate n false)
  pure ([(0, List.replicate n false), (1, List.replicate n true)], tag)

/-- Zero-query PPT forger attacking `echoFamily` by returning `[List.replicate n true]` and tag
`List.replicate n true`. -/
@[expose] def zeroQueryEchoForger : AggMacForger :=
  fun n _ => pure ([List.replicate n true], List.replicate n true)

/-! ### Concrete word-level algorithm and freshness tests -/

example : aggMacTagWord echoFamily 2 [true, false] [false, true] = [false, true] := by decide

example : aggMacTagWord echoFamily 2 [true, false] [false] = [] := by decide

example : aggMacCombineWord 2 [[true, false], [false, true]] = [true, true] := by decide

example :
    aggMacVerifyWord echoFamily 2 [true, false] [[false, true], [true, true]] [true, false] =
      true := by
  decide

example :
    aggMacVerifyWord echoFamily 2 [true, false] [[false, true], [true, true]] [true, true] =
      false := by
  decide

example :
    aggMacVerifyWord echoFamily 2 [true, false] [[false, true], [true]] [false, true] =
      false := by
  decide

example :
    aggMacMultiTagWord keyXorFamily 2 [true, false, false, true] ((0 : Fin 2), [true, true]) =
      [false, true] := by
  decide

example :
    aggMacMultiTagWord keyXorFamily 2 [true, false, false, true] ((1 : Fin 2), [true, true]) =
      [true, false] := by
  decide

example :
    aggMacMultiVerifyWord keyXorFamily 2 [true, false, false, true]
        [((0 : Fin 2), [true, true]), ((1 : Fin 2), [true, true])] [true, true] = true := by
  decide

example :
    aggMacMultiVerifyWord keyXorFamily 2 [true, false, false, true]
        [((0 : Fin 2), [true, true]), ((1 : Fin 2), [true, true])] [false, false] = false := by
  decide

example : hasOddFreshEntry [] [[true, false]] = true := by decide

example : hasOddFreshEntry [] [[true, false], [true, false]] = false := by decide

example : hasOddFreshEntry [] [[true, false], [true, false], [true, false]] = true := by decide

example :
    hasOddFreshEntry [[true, false], [false, true]] [[false, true], [true, false]] = false := by
  decide

example :
    hasOddFreshEntry [[true, false]] [[true, false], [false, true], [false, true]] = false := by
  decide

example :
    hasOddFreshEntry [((0 : Fin 2), [true, false])] [((1 : Fin 2), [true, false])] = true := by
  decide

/-! ### Poly-time certificates and wrong-length oracle rejection -/

/-- `aggMacVerifyWord` instantiated with `echoFamily` is polynomial-time computable. -/
theorem computableInPolyTime_aggMacVerifyWord_echo :
    ComputableInPolyTime
      (fun p : AggVerifyInput => aggMacVerifyWord echoFamily p.param p.key p.batch p.tag)
      encAggVerifyInput encBool :=
  computableInPolyTime_aggMacVerifyWord (ComputableInPolyTime.snd _ _)

/-- `aggMacMultiVerifyWord` instantiated with `echoFamily` is polynomial-time computable. -/
theorem computableInPolyTime_aggMacMultiVerifyWord_echo (t : ℕ) :
    ComputableInPolyTime
      (fun p : MultiAggVerifyInput t =>
        aggMacMultiVerifyWord echoFamily p.param p.keys p.batch p.tag)
      (encMultiAggVerifyInput t) encBool :=
  computableInPolyTime_aggMacMultiVerifyWord (t := t) (ComputableInPolyTime.snd _ _)

/-- `aggMacSigningOracle` rejects wrong-length requests without logging them. -/
theorem aggMacSigningOracle_rejects_wrong_len :
    aggMacSigningOracle echoFamily 2 [true, false] ((), [true]) [[false, true]] =
      pure ([], [[false, true]]) := by
  simp [aggMacSigningOracle]

/-- `aggMacMultiSigningOracle` rejects wrong-length requests without logging them. -/
theorem aggMacMultiSigningOracle_rejects_wrong_len :
    aggMacMultiSigningOracle keyXorFamily 2 [true, false, false, true] ((1 : Fin 2), [true])
        [(0, [false, true])] =
      pure ([], [(0, [false, true])]) := by
  simp [aggMacMultiSigningOracle]

/-- `aggMacChannelLogHandler` rejects wrong-length requests without issuing an oracle query or
modifying the logged query list. -/
theorem aggMacChannelLogHandler_rejects_wrong_len :
    aggMacChannelLogHandler Unit 2 ((), [true]) [((), [false, true])] =
      pure ([], [((), [false, true])]) := by
  simp [aggMacChannelLogHandler]

/-! ### Query-bound and quantitative security instantiations -/

/-- Query bound `(Q + L) = 1 + 2` for `prfToAggMacDistinguisher oneQueryAggForger`. -/
theorem oneQueryAggForger_distinguisher_queryBounded (n : ℕ) :
    (prfToAggMacDistinguisher oneQueryAggForger n []).IsQueryBounded (1 + 2) := by
  refine isQueryBounded_prfToAggMacDistinguisher ?_ ?_
  · refine ((ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Unit × List Bool => List Bool) ((), List.replicate n false)).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · intro p hp
    simp only [oneQueryAggForger, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hp
    rcases hp with ⟨_, _, hmem⟩
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp

/-- Query bound `(Q + L) = 1 + 2` for `prfToAggMacMultiDistinguisher 2 oneQueryMultiForger`. -/
theorem oneQueryMultiForger_distinguisher_queryBounded (n : ℕ) :
    (prfToAggMacMultiDistinguisher 2 oneQueryMultiForger n []).IsQueryBounded (1 + 2) := by
  refine isQueryBounded_prfToAggMacMultiDistinguisher ?_ ?_
  · refine ((ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Fin 2 × List Bool => List Bool)
      ((0 : Fin 2), List.replicate n false)).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · intro p hp
    simp only [oneQueryMultiForger, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hp
    rcases hp with ⟨_, _, hmem⟩
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp

/-- `zeroQueryEchoForger` runs in strict oracle-PPT time. -/
theorem isOraclePPT_zeroQueryEchoForger :
    IsOraclePPT encAggForgery zeroQueryEchoForger := by
  apply ComputableInPolyTime.isOraclePPTOn
  have hword : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp (.fst _ _)
  exact ((ComputableInPolyTime.cons encBits).comp
    (hword.prod (ComputableInPolyTime.const []))).prod hword

/-- `zeroQueryEchoForger` is `IsOraclePPT` and breaks `echoFamily` with probability `1`, forcing
the induced PRF distinguishing advantage against `echoFamily` to be at least `1 - 1 / 2 ^ n`. -/
theorem echoFamily_prf_distinguish_lower_bound (n : ℕ) :
    (1 : ℝ≥0) ≤
      Game.advantage
          (ProbComp.eval (prfRealGame id echoFamily
            (prfToAggMacDistinguisher zeroQueryEchoForger) n))
          (ProbComp.eval (prfIdealGame id id
            (prfToAggMacDistinguisher zeroQueryEchoForger) n)) +
        1 / 2 ^ n := by
  have hlen : ∀ key query : List Bool, query.length = key.length →
      (echoFamily key query).length = key.length := fun _ _ h => h
  have hbound := succProbability_aggMacEufCmaGame_le hlen zeroQueryEchoForger n
  have hwin : Game.succProbability
      (ProbComp.eval (aggMacEufCmaGame echoFamily zeroQueryEchoForger n)) = 1 := by
    simp only [aggMacEufCmaGame, zeroQueryEchoForger, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    have htag (key : List Bool) :
        aggMacCombineWord n [aggMacTagWord echoFamily n key (List.replicate n true)] =
          List.replicate n true := by
      have heq : [List.replicate n true] = List.ofFn (fun _ : Fin 1 => List.replicate n true) :=
        rfl
      simp only [aggMacCombineWord, aggMacTagWord, prfOracle, echoFamily, List.length_replicate,
        ↓reduceIte]
      rw [heq, Cslib.BitString.listXor_eq_ofFn_sum, Fin.sum_univ_one]
      exact BitString.ofFn_ofList List.length_replicate
    have hver : ∀ key : List Bool, aggMacVerifyWord echoFamily n key [List.replicate n true]
        (List.replicate n true) = true := by
      intro key
      simpa [aggMacVerifyWord, echoFamily] using htag key
    have hfresh : hasOddFreshEntry ([] : List (List Bool)) [List.replicate n true] = true := by
      simp [hasOddFreshEntry]
    simp_rw [hver, hfresh, Bool.and_self, PMF.bind_const]
    simp [Game.succProbability]
  simpa [hwin] using hbound

/-- Combining `PseudorandomFunction.aggMacEufCma` and `not_aggMacEufCma_constZero` recovers
that `constZeroFamily` is not a `PseudorandomFunction`. -/
theorem not_pseudorandomFunction_constZero : ¬ PseudorandomFunction constZeroFamily := by
  intro hprf
  exact not_aggMacEufCma_constZero.2.2
    (Cslib.Crypto.AggregateMAC.PseudorandomFunction.aggMacEufCma hprf)

/-- Combining `PseudorandomFunction.aggMacMultiEufCma` and `not_aggMacMultiEufCma_constZero`
likewise rejects `constZeroFamily` in the single-sender multi-key case. -/
theorem not_pseudorandomFunction_constZero_multi : ¬ PseudorandomFunction constZeroFamily := by
  intro hprf
  exact not_aggMacMultiEufCma_constZero
    (Cslib.Crypto.AggregateMAC.PseudorandomFunction.aggMacMultiEufCma hprf 1)

/-! ### Structural boundaries and non-vacuity checks -/

/-- Concrete instantiation of the duplicate-message zero-tag boundary for `echoFamily`. -/
theorem aggMac_dup_forgery_echo :
    hasOddFreshEntry [] [[true, false], [true, false]] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList 2
        let ((batch, tag), _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (aggMacSigningOracle echoFamily 2 key))
          (pure ([[true, false], [true, false]], List.replicate 2 false))).run []
        pure (aggMacVerifyWord echoFamily 2 key batch tag))) = 1 :=
  aggMac_dup_forgery_succProbability echoFamily rfl (fun _ _ h => h)

/-- Concrete instantiation of the odd-multiplicity XOR cancellation boundary for `echoFamily`. -/
theorem aggMac_xor_cancel_echo :
    hasOddFreshEntry [[true, false]] [[true, false], [false, true], [false, true]] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList 2
        let ((batch, tag), _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (aggMacSigningOracle echoFamily 2 key))
          (do
            let t₁ ← ProbOracleComp.query ((), [true, false])
            pure ([[true, false], [false, true], [false, true]], t₁))).run []
        pure (aggMacVerifyWord echoFamily 2 key batch tag))) = 1 :=
  aggMac_xor_cancel_forgery echoFamily rfl rfl (by decide) (fun _ _ h => h)

/-- Concrete instantiation of the queried-subset XOR forgery boundary for `echoFamily`. -/
theorem aggMac_subset_xor_echo :
    hasOddFreshEntry [[false, true], [true, false]] [[true, false], [false, true]] = false ∧
      Game.succProbability (ProbComp.eval (do
        let key ← BitString.sampleList 2
        let ((batch, tag), _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (aggMacSigningOracle echoFamily 2 key))
          (do
            let t₁ ← ProbOracleComp.query ((), [true, false])
            let t₂ ← ProbOracleComp.query ((), [false, true])
            pure ([[true, false], [false, true]], aggMacCombineWord 2 [t₁, t₂]))).run []
        pure (aggMacVerifyWord echoFamily 2 key batch tag))) = 1 :=
  aggMac_subset_xor_forgery echoFamily rfl rfl

/-- Zero-width (`n = 0`) boundary check on `echoFamily`: empty-word forgery succeeds with
probability `1`. -/
theorem aggMac_zero_width_echo :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame echoFamily
      (fun _ _ => pure ([[]], [])) 0)) = 1 :=
  aggMac_zero_width_boundary echoFamily

/-- `prfToAggMacDistinguisher zeroQueryEchoForger` is strict oracle-PPT. -/
theorem isOraclePPT_prfToAggMac_zeroQueryEchoForger :
    IsOraclePPT encBool (prfToAggMacDistinguisher zeroQueryEchoForger) :=
  isOraclePPT_prfToAggMacDistinguisher isOraclePPT_zeroQueryEchoForger

/-- On singleton batches, `aggMacVerifyWord` agrees with `(prfMAC echoFamily ...).verify`. -/
theorem aggMacVerifyWord_singleton_echo :
    aggMacVerifyWord echoFamily 2 [true, false] [[false, true]] [false, true] =
      (prfMAC echoFamily (ComputableInPolyTime.snd _ _)).verify
        [true, false] [false, true] [false, true] :=
  aggMacVerifyWord_singleton (ComputableInPolyTime.snd _ _) (fun _ _ h => h) rfl rfl rfl

/-- Duplicate-free fresh batch check via `hasOddFreshEntry_of_nodup`. -/
theorem hasOddFreshEntry_nodup_check :
    hasOddFreshEntry [[true, false]] [[true, false], [false, true]] = true :=
  hasOddFreshEntry_of_nodup (by decide) (e := [false, true]) (by decide) (by decide)

end CslibFrontierTests.Crypto.AggregateMACSecurity
