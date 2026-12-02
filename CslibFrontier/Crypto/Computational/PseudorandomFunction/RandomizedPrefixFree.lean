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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
import CslibFrontier.Languages.Probabilistic.RandomOracle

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

private abbrev ReplyCache := List (List Bool × List Bool)

private def prefixConflict (words : List Bool × List Bool) : Bool :=
  (words.1 == words.2.take words.1.length) || (words.2 == words.1.take words.2.length)

private theorem prefixConflict_eq_true (a b : List Bool) :
    prefixConflict (a, b) = true ↔ PrefixCompatible a b := by
  simp only [prefixConflict, PrefixCompatible, Bool.or_eq_true, beq_iff_eq,
    List.prefix_iff_eq_take]

private noncomputable def guardedOracleReply (encode : List Bool → List Bool) (outLen : ℕ)
    (cache : ReplyCache) (msg : List Bool) : WordOracleComp Unit (List Bool) :=
  if cache.any (fun prior => prefixConflict (encode msg, encode prior.1)) then
    ProbOracleComp.sample (BitString.sampleList outLen)
  else
    List.take outLen <$> ProbOracleComp.query ((), encode msg)

/-- For each new valid message, forward its encoding when it is incompatible with all earlier
encodings, and otherwise return a private uniform reply. Cache the reply by the original message,
so a repeated message performs neither a sample nor an external call. -/
private noncomputable def guardedOracleStep (valid : List Bool → Bool)
    (encode : List Bool → List Bool) (outLen : ℕ) (query : List Bool) (cache : ReplyCache) :
    WordOracleComp Unit (List Bool × ReplyCache) :=
  if valid query then
    memoize (guardedOracleReply encode outLen cache) query cache
  else pure ([], cache)

private theorem queriesSatisfy_guardedOracleStep (valid : List Bool → Bool)
    (encode : List Bool → List Bool) (outLen : ℕ) (query : List Bool) (cache : ReplyCache) :
    (guardedOracleStep valid encode outLen query cache).QueriesSatisfy (fun req =>
      valid query = true ∧ req.2 = encode query ∧
        ∀ prior ∈ cache, ¬ PrefixCompatible req.2 (encode prior.1)) := by
  unfold guardedOracleStep
  split
  next hvalid =>
    rw [memoize]
    split
    · exact OracleComp.QueriesSatisfy.pure _
    · refine OracleComp.QueriesSatisfy.bind ?_ (fun _ => OracleComp.QueriesSatisfy.pure _)
      unfold guardedOracleReply
      split
      · exact ProbOracleComp.QueriesSatisfy.sample _
      next hconflict =>
        refine (OracleComp.queriesSatisfy_map_iff _ _).mpr
          (ProbOracleComp.QueriesSatisfy.query ⟨hvalid, rfl, ?_⟩)
        intro prior hprior hprefix
        exact hconflict (List.any_eq_true.mpr
          ⟨prior, hprior, (prefixConflict_eq_true _ _).mpr hprefix⟩)
  next => exact OracleComp.QueriesSatisfy.pure _

/-- The cache retains all earlier entries and records the original message for every forwarded
word. A guarded call forwards at most one word. -/
private theorem guardedOracleStep_log (valid : List Bool → Bool) (encode : List Bool → List Bool)
    (outLen : ℕ) (query : List Bool) (cache : ReplyCache) (oracle : List Bool → List Bool)
    {result : (List Bool × ReplyCache) × List (List Bool)}
    (hresult : result ∈ (wordQueryRunDist oracle
      (guardedOracleStep valid encode outLen query cache)).support) :
    cache ⊆ result.1.2 ∧ result.2.length ≤ 1 ∧
      ∀ word ∈ result.2, ∃ entry ∈ result.1.2, encode entry.1 = word := by
  unfold guardedOracleStep at hresult
  split at hresult
  · rw [memoize] at hresult
    split at hresult
    · simp only [wordQueryRunDist_pure, PMF.mem_support_pure_iff] at hresult
      subst result
      simp
    · simp only [guardedOracleReply] at hresult
      split at hresult
      · simp only [wordQueryRunDist_sample_bind, wordQueryRunDist_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hresult
        obtain ⟨reply, _, rfl⟩ := hresult
        exact ⟨List.subset_cons_self _ _, by simp⟩
      · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind,
          wordQueryRunDist_query_bind, wordQueryRunDist_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hresult
        subst result
        refine ⟨List.subset_cons_self _ _, Nat.le_refl _, ?_⟩
        intro word hword
        rw [List.mem_singleton] at hword
        exact ⟨(query, (oracle (encode query)).take outLen), List.mem_cons_self, hword.symm⟩
  · simp only [wordQueryRunDist_pure, PMF.mem_support_pure_iff] at hresult
    subst result
    simp

open Turing.MultiTapeTM in
open Cslib.Encoding (encProd) in
private theorem isOraclePPTOn_guardedOracleStep {Input : Type} {input : Input ↪ List Bool}
    {valid : Input → List Bool → Bool} {encode : Input → List Bool → List Bool}
    {outLen : Input → ℕ} {query : Input → List Bool} {cache : Input → ReplyCache}
    (hvalid : ComputableInPolyTime (fun a => valid a (query a)) input encBool)
    (hencode : ComputableInPolyTime (fun p : Input × List Bool => encode p.1 p.2)
      (encProd input encBits) encBits)
    (houtLen : ComputableInPolyTime outLen input encUnary)
    (hquery : ComputableInPolyTime query input encBits)
    (hcache : ComputableInPolyTime cache input (encList (encProd encBits encBits))) :
    IsOraclePPTOn input (encProd encBits (encList (encProd encBits encBits)))
      (fun a => guardedOracleStep (valid a) (encode a) (outLen a) (query a) (cache a)) := by
  have hcompare : ComputableInPolyTime prefixConflict (encProd encBits encBits) encBool := by
    unfold prefixConflict
    fun_prop
  have hword : ComputableInPolyTime (fun a => encode a (query a)) input encBits :=
    hencode.comp (ComputableInPolyTime.id'.prod hquery)
  have hguard : ComputableInPolyTime
      (fun a => (cache a).any (fun prior => prefixConflict (encode a (query a), encode a prior.1)))
      input encBool := by
    apply ComputableInPolyTime.anyWithInput hcache
    let entryEncoding := encProd encBits encBits
    have hin := ComputableInPolyTime.fst input entryEncoding
    have hprior := (ComputableInPolyTime.snd input entryEncoding).fst'
    exact hcompare.comp ((hword.comp hin).prod (hencode.comp (hin.prod hprior)))
  have hreply : IsOraclePPTOn input encBits
      (fun a => guardedOracleReply (encode a) (outLen a) (cache a) (query a)) := by
    unfold guardedOracleReply
    exact IsOraclePPTOn.ite hguard (houtLen.sampleList.isOraclePPTOn (Operation := Unit))
      (IsOraclePPTOn.query_take () hword houtLen)
  unfold guardedOracleStep
  exact IsOraclePPTOn.ite hvalid (IsOraclePPTOn.memoize hreply hquery hcache)
    (((ComputableInPolyTime.const ([] : List Bool)).prod hcache).isPPTOn.isOraclePPTOn)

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
