/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Primitives.PRF.RandPrefixFreeEncoding
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-!
# Randomized prefix-free encodings in the ideal PRF game

The final cache of an ideal word PRF contains at most as many distinct messages as the
program's query budget. An independent encoding key therefore makes a pair of cached messages
prefix-compatible with probability at most `choose(Q, 2) * ε`. This is the ideal-game
bound toward [BonehShoup2023], v0.6, Theorem 6.9, printed p. 238, equation (6.26).
-/

public section

namespace Cslib.Crypto.PRF

open Probability
open scoped ENNReal

/-- The cached ideal-game step toward [BonehShoup2023], v0.6, equation (6.26).
Run an adaptive program against the same lazy random function as `prfIdealGameOn`, then
draw the encoding key independently. Invalid calls leave the cache unchanged and repeated valid
calls reuse their entry. For a program making at most `Q` queries, the probability that the cache
contains distinct messages with prefix-compatible encodings is at most `(Q.choose 2) * ε`.
The guarded real-to-ideal game hops are separate. -/
theorem toOuterMeasure_prefixCompatible_cachedIdealQueries_le {K X : Type*} {α : Type}
    {seed : PMF K} {rpf : K → List Bool → List X} {ε : ℝ≥0∞}
    (h : IsRandPrefixFreeEncoding seed rpf ε) (valid : List Bool → Bool) (outLen : ℕ)
    {program : WordOracleComp Unit α} {Q : ℕ} (hQ : program.IsQueryBounded Q) :
    let queries := (ProbComp.eval ((program.runState fun req =>
      cachedRandomFunctionOracle valid outLen req.2).run [])).map
      (fun result => (result.2.map Prod.fst).toFinset)
    (queries.bind fun s => seed.map (s, ·)).toOuterMeasure
      {outcome | ∃ a ∈ outcome.1, ∃ b ∈ outcome.1, a ≠ b ∧
        PrefixCompatible (rpf outcome.2 a) (rpf outcome.2 b)} ≤ (Q.choose 2 : ℝ≥0∞) * ε := by
  apply h.prob_prefixCompatible_of_independent_messages_le
  intro s hs
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨result, hresult, rfl⟩ := hs
  have hlen : result.2.length ≤ Q := by
    simpa only [List.length_nil, zero_add] using
      ProbOracleComp.measure_runState_le hQ
        (fun req => cachedRandomFunctionOracle valid outLen req.2) List.length
        (fun req cache reply hreply => by
          change reply ∈ (ProbComp.eval
            (cachedRandomFunctionOracle valid outLen req.2 cache)).support at hreply
          rw [cachedRandomFunctionOracle, eval_cachedSamplerOracle,
            BitString.eval_sampleList] at hreply
          by_cases hv : valid req.2 = true
          · simp only [cachedDistOracle, hv, ↓reduceIte] at hreply
            exact RandomOracle.length_le_of_mem_support_memoize _ _ _ hreply
          · simp only [cachedDistOracle, ite_eq_right hv, PMF.mem_support_pure_iff] at hreply
            rw [hreply]
            exact Nat.le_succ _) [] result hresult
  exact (List.toFinset_card_le _).trans (by simpa only [List.length_map] using hlen)

end Cslib.Crypto.PRF
