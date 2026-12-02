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

/-!
# Randomized prefix-free encodings in the ideal PRF game

The final cache of an ideal word PRF contains at most as many distinct messages as the
program's query budget. An independent encoding key therefore makes a pair of cached messages
prefix-compatible with probability at most `choose(Q, 2) * ε`. This is the ideal-game
bound toward [BonehShoup2023], v0.6, Theorem 6.9, printed p. 238, equation (6.26).
The full composition result is tracked in issue #5801.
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
The encoding only needs to be randomized prefix-free on valid words, since those are the
only words cached. The guarded real-to-ideal game hops are tracked in issue #5801. -/
theorem toOuterMeasure_prefixCompatible_cachedIdealQueries_le {K X : Type*} {α : Type}
    {seed : PMF K} {ε : ℝ≥0∞} (valid : List Bool → Bool)
    {rpf : K → {w : List Bool // valid w = true} → List X}
    (h : IsRandPrefixFreeEncoding seed rpf ε) (outLen : ℕ)
    {program : WordOracleComp Unit α} {Q : ℕ} (hQ : program.IsQueryBounded Q) :
    let queries := (ProbComp.eval ((program.runState fun req =>
      cachedRandomFunctionOracle valid outLen req.2).run [])).map
      (fun result => (result.2.map Prod.fst).toFinset.subtype (fun w => valid w = true))
    (queries.bind fun s => seed.map (s, ·)).toOuterMeasure
      {outcome | ∃ a ∈ outcome.1, ∃ b ∈ outcome.1, a ≠ b ∧
        PrefixCompatible (rpf outcome.2 a) (rpf outcome.2 b)} ≤ (Q.choose 2 : ℝ≥0∞) * ε := by
  apply h.prob_prefixCompatible_of_independent_messages_le
  intro s hs
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨result, hresult, rfl⟩ := hs
  have hlen := length_le_of_mem_runState_cachedSamplerOracle hQ hresult
  have hvalid := valid_of_mem_runState_cachedSamplerOracle valid
    (BitString.sampleList outLen) program hresult
  rw [Finset.card_subtype, Finset.filter_true_of_mem (fun w hw => ?_)]
  · exact (List.toFinset_card_le _).trans (by simpa only [List.length_map] using hlen)
  · obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact hvalid entry hentry

end Cslib.Crypto.PRF
