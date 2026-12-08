/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Primitives.PRF.RandPrefixFreeEncoding
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Randomized prefix-free precomposition for word PRFs

The final cache of an ideal word PRF contains at most as many distinct messages as the
program's query budget. An independent encoding key therefore makes a pair of cached messages
prefix-compatible with probability at most `choose(Q, 2) * ε`. This is the ideal-game
bound toward [BonehShoup2023], v0.6, Theorem 6.9, printed p. 238, equation (6.26).
The asymptotic word-model composition theorem applies this bound and two certified prefix-free
reductions. The comparison with the textbook domains and the CMAC instance are tracked in
#5801.

## Main definitions

* `guardedReduction`: output-preserving prefix-free reduction with lazy conflict hiding.
* `guardedConflictDistinguisher`: prefix-free reduction outputting whether a prefix conflict
  occurs.
* `randomizedPrecompositionRealGame`: evaluate the encoded query with independently sampled keys.

## Main results

* `toOuterMeasure_prefixCompatible_cachedIdealQueries_le`: bound the probability of an encoding
  conflict among the valid messages cached by an ideal PRF.
* `advantage_randomizedPrecomposition_le`: fixed-level concrete advantage bound charged explicitly
  to `guardedReduction` and `guardedConflictDistinguisher`.
* `exists_prefixFreeReductions_randomizedPrecomposition`: the concrete advantage bound with
  certified prefix-free reductions.
* `randomizedPrecomposition_indistinguishable`: asymptotic PRF security for randomized
  precomposition in the strict oracle-PPT word model.
* `randomizedBlockPrecomposition_indistinguishable`: the specialization for encoders whose
  outputs are nonempty bounded lists of bit blocks at levels admitting source queries.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open Cslib.Encoding (encProd)
open scoped ENNReal NNReal

private abbrev ReplyCache := List (List Bool × List Bool)

private def prefixConflict (words : List Bool × List Bool) : Bool :=
  (words.1 == words.2.take words.1.length) || (words.2 == words.1.take words.2.length)

private theorem prefixConflict_eq_true (a b : List Bool) :
    prefixConflict (a, b) = true ↔ PrefixCompatible a b := by
  simp only [prefixConflict, PrefixCompatible, Bool.or_eq_true, beq_iff_eq,
    List.prefix_iff_eq_take]

private theorem computableInPolyTime_prefixConflict :
    ComputableInPolyTime prefixConflict (encProd encBits encBits) encBool := by
  unfold prefixConflict
  fun_prop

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

/-- The cache retains all earlier entries and records the original message for every forwarded
word. Forwarded words are pairwise incompatible and avoid every encoding in the initial cache. -/
private theorem guardedOracleStep_log (valid : List Bool → Bool) (encode : List Bool → List Bool)
    (outLen : ℕ) (query : List Bool) (cache : ReplyCache) (oracle : List Bool → List Bool)
    {result : (List Bool × ReplyCache) × List (List Bool)}
    (hresult : result ∈ (wordQueryRunDist oracle
      (guardedOracleStep valid encode outLen query cache)).support) :
    cache ⊆ result.1.2 ∧ result.2.Pairwise (fun a b => ¬ PrefixCompatible a b) ∧
      ∀ word ∈ result.2, (∃ entry ∈ result.1.2, encode entry.1 = word) ∧
        ∀ entry ∈ cache, ¬ PrefixCompatible (encode entry.1) word := by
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
      · rename_i hconflict
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind,
          wordQueryRunDist_query_bind, wordQueryRunDist_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hresult
        subst result
        refine ⟨List.subset_cons_self _ _, List.pairwise_singleton _ _, ?_⟩
        intro word hword
        rw [List.mem_singleton] at hword
        subst word
        refine ⟨⟨(query, (oracle (encode query)).take outLen), List.mem_cons_self, rfl⟩, ?_⟩
        intro entry hentry hprefix
        exact hconflict (List.any_eq_true.mpr ⟨entry, hentry, (prefixConflict_eq_true _ _).mpr
          ((prefixCompatible_comm _ _).mp hprefix)⟩)
  · simp only [wordQueryRunDist_pure, PMF.mem_support_pure_iff] at hresult
    subst result
    simp

/-- Sequential execution appends the two chronological external query logs. -/
private theorem wordQueryRunDist_bind {α β : Type} (oracle : List Bool → List Bool)
    (first : WordOracleComp Unit α) (next : α → WordOracleComp Unit β) :
    wordQueryRunDist oracle (first >>= next) =
      (wordQueryRunDist oracle first).bind fun (a, earlier) =>
        (wordQueryRunDist oracle (next a)).map fun (b, later) => (b, earlier ++ later) := by
  induction first with
  | pure a =>
    change wordQueryRunDist oracle ((pure a : WordOracleComp Unit α) >>= next) = _
    rw [pure_bind]
    change _ = (PMF.pure (a, [])).bind _
    rw [PMF.pure_bind]
    exact (PMF.map_id _).symm
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change (ProbComp.unifOracle k).bind
        (fun c => wordQueryRunDist oracle (cont c >>= next)) =
        ((ProbComp.unifOracle k).bind (fun c => wordQueryRunDist oracle (cont c))).bind _
      simp only [ih, PMF.bind_bind]
    | inr request =>
      change (wordQueryRunDist oracle (cont (oracle request.2) >>= next)).map
        (fun (b, log) => (b, request.2 :: log)) =
        ((wordQueryRunDist oracle (cont (oracle request.2))).map
          (fun (a, log) => (a, request.2 :: log))).bind _
      simp only [ih, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
        List.cons_append]

private noncomputable def guardedOracleRun {α : Type} (valid : List Bool → Bool)
    (encode : List Bool → List Bool) (outLen : ℕ) (program : WordOracleComp Unit α) :
    StateT ReplyCache (WordOracleComp Unit) α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
    (fun request => guardedOracleStep valid encode outLen request.2)) program

/-- Across an adaptive run, every forwarded word avoids all earlier forwarded words and the
encodings of messages already in the initial cache. -/
private theorem guardedOracleRun_log {α : Type} (valid : List Bool → Bool)
    (encode : List Bool → List Bool) (outLen : ℕ) (oracle : List Bool → List Bool)
    (program : WordOracleComp Unit α) (cache : ReplyCache)
    {result : (α × ReplyCache) × List (List Bool)}
    (hresult : result ∈ (wordQueryRunDist oracle
      ((guardedOracleRun valid encode outLen program).run cache)).support) :
    result.2.Pairwise (fun a b => ¬ PrefixCompatible a b) ∧
      ∀ word ∈ result.2, ∀ entry ∈ cache, ¬ PrefixCompatible (encode entry.1) word := by
  induction program generalizing cache result with
  | pure a =>
    change result ∈ (wordQueryRunDist oracle (pure (a, cache))).support at hresult
    simp only [wordQueryRunDist_pure, PMF.mem_support_pure_iff] at hresult
    subst result
    simp
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change result ∈ (wordQueryRunDist oracle (do
        let (coin, state) ← (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run cache
        (guardedOracleRun valid encode outLen (cont coin)).run state)).support at hresult
      simp only [StateT.run_lift, bind_assoc, pure_bind, wordQueryRunDist_sample_bind,
        PMF.mem_support_bind_iff] at hresult
      obtain ⟨coin, _, hrest⟩ := hresult
      exact ih coin cache hrest
    | inr request =>
      change result ∈ (wordQueryRunDist oracle (do
        let (reply, state) ← guardedOracleStep valid encode outLen request.2 cache
        (guardedOracleRun valid encode outLen (cont reply)).run state)).support at hresult
      simp only [wordQueryRunDist_bind, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff] at hresult
      obtain ⟨⟨⟨reply, middle⟩, earlier⟩, hfirst, ⟨later, hrest, rfl⟩⟩ := hresult
      obtain ⟨hsub, hearlier, hentries⟩ :=
        guardedOracleStep_log valid encode outLen request.2 cache oracle hfirst
      obtain ⟨hlater, hnew⟩ := ih reply middle hrest
      refine ⟨List.pairwise_append.mpr ⟨hearlier, hlater, ?_⟩, ?_⟩
      · intro a ha b hb
        obtain ⟨entry, hentry, rfl⟩ := (hentries a ha).1
        exact hnew b hb entry hentry
      · intro word hword entry hentry
        obtain he | hl := List.mem_append.mp hword
        · exact (hentries word he).2 entry hentry
        · exact hnew word hl entry (hsub hentry)

/-- Starting with an empty cache, the guarded reduction is admissible for the prefix-free game. -/
private theorem isPrefixFreeOn_guardedOracleRun {α β : Type} (valid targetValid : List Bool → Bool)
    (encode : List Bool → List Bool) (outLen targetOutLen : ℕ)
    (program : WordOracleComp Unit α) (finish : α × ReplyCache → β) :
    IsPrefixFreeOn targetValid targetOutLen
      (finish <$> (guardedOracleRun valid encode outLen program).run []) := by
  intro oracle _ _ result hresult
  simp only [map_eq_bind_pure_comp, wordQueryRunDist_bind, wordQueryRunDist_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff,
    Function.comp_def] at hresult
  obtain ⟨first, hfirst, _, rfl, rfl⟩ := hresult
  have hpair := (guardedOracleRun_log valid encode outLen oracle program [] hfirst).1
  let : Std.Symm (fun a b : List Bool => ¬ PrefixCompatible a b) :=
    ⟨fun a b h hprefix => h ((prefixCompatible_comm _ _).mp hprefix)⟩
  change WordPrefixFree targetValid (first.2 ++ [])
  rw [List.append_nil]
  intro a ha _ b hb _ hne hprefix
  exact hpair.forall ha hb hne (Or.inl hprefix)

private theorem isOraclePPTOn_guardedOracleStep {Input : Type} {input : Input ↪ List Bool}
    {valid : Input → List Bool → Bool} {encode : Input → List Bool → List Bool}
    {outLen : Input → ℕ} {query : Input → List Bool} {cache : Input → ReplyCache}
    (hvalid : ComputableInPolyTime (fun a => valid a (query a)) input encBool)
    (hencode : ComputableInPolyTime (fun p : Input × List Bool => encode p.1 p.2)
      (encProd input encBits) encBits)
    (houtLen : ComputableInPolyTime outLen input encUnary)
    (hquery : ComputableInPolyTime query input encBits)
    (hcache : ComputableInPolyTime cache input (encMemoCache encBits encBits)) :
    IsOraclePPTOn input (encProd encBits (encMemoCache encBits encBits))
      (fun a => guardedOracleStep (valid a) (encode a) (outLen a) (query a) (cache a)) := by
  have hword : ComputableInPolyTime (fun a => encode a (query a)) input encBits :=
    hencode.comp (ComputableInPolyTime.id'.prod hquery)
  have hguard : ComputableInPolyTime
      (fun a => (cache a).any (fun prior => prefixConflict (encode a (query a), encode a prior.1)))
      input encBool := by
    apply ComputableInPolyTime.anyWithInput hcache
    let entryEncoding := encProd encBits encBits
    have hin := ComputableInPolyTime.fst input entryEncoding
    have hprior := (ComputableInPolyTime.snd input entryEncoding).fst'
    exact computableInPolyTime_prefixConflict.comp
      ((hword.comp hin).prod (hencode.comp (hin.prod hprior)))
  have hreply : IsOraclePPTOn input encBits
      (fun a => guardedOracleReply (encode a) (outLen a) (cache a) (query a)) := by
    unfold guardedOracleReply
    exact IsOraclePPTOn.ite hguard (houtLen.sampleList.isOraclePPTOn (Operation := Unit))
      (IsOraclePPTOn.query_take () hword houtLen)
  unfold guardedOracleStep
  exact IsOraclePPTOn.ite hvalid (IsOraclePPTOn.memoize hreply hquery hcache)
    (((ComputableInPolyTime.const ([] : List Bool)).prod hcache).isPPTOn.isOraclePPTOn)

/-- Guarded calls keep replies within the declared width, even for arbitrarily long external
replies, and charge the full encoding of any added cache entry. -/
private theorem guardedOracleStep_size_le {valid : List Bool → Bool}
    {encode : List Bool → List Bool} {outLen : ℕ} {query : List Bool} {cache : ReplyCache}
    (hcache : ∀ entry ∈ cache, entry.2.length ≤ outLen) {result : List Bool × ReplyCache}
    (hresult : result ∈ OracleComp.support (guardedOracleStep valid encode outLen query cache)) :
    (∀ entry ∈ result.2, entry.2.length ≤ outLen) ∧ result.1.length ≤ outLen ∧
      (encMemoCache encBits encBits result.2).length ≤
        (encMemoCache encBits encBits cache).length + (4 * query.length + 2 * outLen + 3) := by
  unfold guardedOracleStep at hresult
  split at hresult
  · have hreply (value : List Bool)
        (hvalue : value ∈ OracleComp.support (guardedOracleReply encode outLen cache query)) :
        (encBits value).length ≤ outLen := by
      rw [encBits_apply]
      unfold guardedOracleReply at hvalue
      split at hvalue
      · rw [ProbOracleComp.support_sample, BitString.eval_sampleList] at hvalue
        exact (BitString.length_of_mem_support_uniformList hvalue).le
      · obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hvalue
        exact List.length_take_le _ raw
    obtain ⟨hwidth, hentries, hgrowth⟩ := ProbOracleComp.memoize_call_size_le encBits encBits
      (guardedOracleReply encode outLen cache) query cache outLen
      (by simpa only [encBits_apply] using hcache) hreply hresult
    exact ⟨by simpa only [encBits_apply] using hentries,
      by simpa only [encBits_apply] using hwidth,
      by simpa only [encBits_apply, Nat.add_assoc] using hgrowth⟩
  · rw [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hresult
    subst result
    exact ⟨hcache, Nat.zero_le _, Nat.le_add_right _ _⟩

private noncomputable def guardedReductionWith (seed : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher)
    (finish : ℕ → List Bool → Bool × ReplyCache → Bool) : OracleDistinguisher := fun n aux => do
  let key ← ProbOracleComp.sample (seed n)
  finish n key <$> (guardedOracleRun (valid n) (encode n key) (outLen n) (A n aux)).run []

private theorem isQueryBounded_guardedReductionWith (seed : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher)
    (finish : ℕ → List Bool → Bool × ReplyCache → Bool) {n Q : ℕ} {aux : List Bool}
    (hQ : (A n aux).IsQueryBounded Q) :
    (guardedReductionWith seed valid encode outLen A finish n aux).IsQueryBounded Q := by
  unfold guardedReductionWith
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := Q) fun key => ?_).mono (by simp)
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  unfold guardedOracleRun
  refine ProbOracleComp.IsCostBounded.run_interpret (fun request cache => ?_) hQ []
  change (guardedOracleStep (valid n) (encode n key) (outLen n) request.2 cache).IsQueryBounded 1
  unfold guardedOracleStep memoize
  split
  · split
    · exact .pure _ 1
    · unfold guardedOracleReply
      split
      · exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0).mono (by decide)
      · simp only [bind_pure_comp, OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.IsQueryBounded.query ((), encode n key request.2)
  · exact .pure _ 1

/-- Guarded precomposition reduction returning the source distinguisher's output bit while hiding
encodings that conflict with a prior cached query. -/
noncomputable def guardedReduction (seed : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) : OracleDistinguisher :=
  guardedReductionWith seed valid encode outLen A (fun _ _ => Prod.fst)

/-- `guardedReduction` preserves the source distinguisher's external query budget. -/
theorem isQueryBounded_guardedReduction (seed : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) {n Q : ℕ} {aux : List Bool}
    (hQ : (A n aux).IsQueryBounded Q) :
    (guardedReduction seed valid encode outLen A n aux).IsQueryBounded Q :=
  isQueryBounded_guardedReductionWith seed valid encode outLen A _ hQ

/-- The entire guarded reduction is strict oracle PPT, including the encoding key sampler and the
state carried across adaptive queries. -/
private theorem isOraclePPT_guardedReductionWith {seed : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    {finish : ℕ → List Bool → Bool × ReplyCache → Bool}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hfinish : ComputableInPolyTime (fun p => finish p.1.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encBits) encBits)
        (encProd encBool (encMemoCache encBits encBits))) encBool)
    (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (guardedReductionWith seed valid encode outLen A finish) := by
  let input := encProd encUnary encBits
  let callerEncoding := encProd input encBits
  let cacheEncoding := encMemoCache encBits encBits
  let callEncoding := encHandlerCall callerEncoding (encFinEnum Unit) cacheEncoding
  let requestStateEncoding := encProd (encProd (encFinEnum Unit) encBits) cacheEncoding
  have hCaller := ComputableInPolyTime.fst callerEncoding requestStateEncoding
  have hRequestState := ComputableInPolyTime.snd callerEncoding requestStateEncoding
  have hN := hCaller.fst'.fst'
  have hKey := hCaller.snd'
  have hQuery := hRequestState.fst'.snd'
  have hCache := hRequestState.snd'
  have hStep : IsOraclePPTOn callEncoding (encProd encBits cacheEncoding)
      (fun p => guardedOracleStep (valid p.1.1.1) (encode p.1.1.1 p.1.2) (outLen p.1.1.1)
        p.2.1.2 p.2.2) := by
    refine isOraclePPTOn_guardedOracleStep (input := callEncoding)
      (valid := fun p => valid p.1.1.1) (encode := fun p => encode p.1.1.1 p.1.2)
      (hvalid.comp (hN.prod hQuery)) ?_ (houtLen.comp hN) hQuery hCache
    exact hencode.comp ((hN.comp (ComputableInPolyTime.fst _ _)).prod
      ((hKey.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have hRun : IsOraclePPTOn callerEncoding (encProd encBool cacheEncoding)
      (fun p => (guardedOracleRun (valid p.1.1) (encode p.1.1 p.2) (outLen p.1.1)
        (A p.1.1 p.1.2)).run []) := by
    unfold guardedOracleRun
    refine hA.run_interpret_preprocess_open (operationEncoding := encFinEnum Unit)
      (prepare := Prod.fst) (resources := fun p query => 4 * query.length + 2 * outLen p.1.1 + 3)
      (ComputableInPolyTime.fst _ _) hStep (.const [])
      (fun p cache => ∀ entry ∈ cache, entry.2.length ≤ outLen p.1.1) (by simp) (by fun_prop) ?_
    intro p request cache hc result hresult
    obtain ⟨hentries, hreply, hsize⟩ := guardedOracleStep_size_le hc hresult
    exact ⟨hentries, by omega, hsize⟩
  have hSample := hseed.preprocess (ComputableInPolyTime.fst encUnary encBits)
  exact (hSample.isOraclePPTOn.bind_with (hRun.map_with hfinish)).isOraclePPT

/-- The randomized reduction is admissible against a prefix-free secure PRF. The initial
encoding-key sample contributes no query, and every possible key gives a prefix-free guarded run. -/
private theorem isPrefixFreeOraclePPT_guardedReductionWith {seed : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    {finish : ℕ → List Bool → Bool × ReplyCache → Bool}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hfinish : ComputableInPolyTime (fun p => finish p.1.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encBits) encBits)
        (encProd encBool (encMemoCache encBits encBits))) encBool)
    (hA : IsOraclePPT encBool A)
    (targetValid : ℕ → List Bool → Bool) (targetOutLen : ℕ → ℕ) :
    IsPrefixFreeOraclePPT targetValid targetOutLen
      (guardedReductionWith seed valid encode outLen A finish) := by
  refine ⟨isOraclePPT_guardedReductionWith hseed hvalid hencode houtLen hfinish hA, ?_⟩
  intro n oracle hinvalid hwidth result hresult
  rw [guardedReductionWith, wordQueryRunDist_sample_bind, PMF.mem_support_bind_iff] at hresult
  obtain ⟨key, _, hrun⟩ := hresult
  exact isPrefixFreeOn_guardedOracleRun (valid n) (targetValid n) (encode n key)
    (outLen n) (targetOutLen n) (A n []) (finish n key) oracle hinvalid hwidth result hrun

/-- The output-preserving guarded reduction is uniform strict `IsOraclePPT`. -/
theorem isOraclePPT_guardedReduction {seed : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (guardedReduction seed valid encode outLen A) :=
  isOraclePPT_guardedReductionWith (finish := fun _ _ => Prod.fst)
    hseed hvalid hencode houtLen (by fun_prop) hA

/-- The output-preserving guarded reduction is strict oracle PPT and prefix-free. -/
theorem isPrefixFreeOraclePPT_guardedReduction {seed : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsOraclePPT encBool A) (targetValid : ℕ → List Bool → Bool)
    (targetOutLen : ℕ → ℕ) :
    IsPrefixFreeOraclePPT targetValid targetOutLen
      (guardedReduction seed valid encode outLen A) :=
  isPrefixFreeOraclePPT_guardedReductionWith (finish := fun _ _ => Prod.fst)
    hseed hvalid hencode houtLen (by fun_prop) hA targetValid targetOutLen

/-- The guarded real oracle caches answers by the original message. It draws a uniform reply
when a fresh encoding conflicts with a prior one, and otherwise uses the keyed target family. -/
private noncomputable def guardedRealCall (valid : List Bool → Bool)
    (encode oracle : List Bool → List Bool) (width : ℕ) (q : List Bool) (cache : ReplyCache) :
    PMF (List Bool × ReplyCache) :=
  if valid q then
    memoize (fun msg =>
      if cache.any (fun prior => prefixConflict (encode msg, encode prior.1)) then
        BitString.uniformList width
      else PMF.pure ((oracle (encode msg)).take width)) q cache
  else PMF.pure ([], cache)

private theorem runWith_guardedRealCall (valid : List Bool → Bool)
    (encode oracle : List Bool → List Bool) (width : ℕ) (q : List Bool)
    (cache : ReplyCache) (state : Unit) :
    (ProbOracleComp.runWith (fun req s => PMF.pure (oracle req.2, s))
      (guardedOracleStep valid encode width q cache) state).map Prod.fst =
        guardedRealCall valid encode oracle width q cache := by
  by_cases hvalid : valid q = true
  · cases hlookup : cache.lookup q with
    | some reply => simp [guardedOracleStep, guardedRealCall, hvalid, memoize, hlookup]
    | none =>
      by_cases hconflict :
          cache.any (fun prior => prefixConflict (encode q, encode prior.1)) = true
      · simp [guardedOracleStep, guardedRealCall, hvalid, memoize, hlookup, guardedOracleReply,
          hconflict, BitString.eval_sampleList, Function.comp_def, PMF.map]
      · simp [guardedOracleStep, guardedRealCall, hvalid, memoize, hlookup, guardedOracleReply,
          hconflict]
  · simp [guardedOracleStep, guardedRealCall, hvalid]

/-- Fixing the target PRF key turns the open guarded run into a closed cached run. -/
private theorem runWith_guardedReal {α : Type} (valid : List Bool → Bool)
    (encode oracle : List Bool → List Bool) (width : ℕ) (program : WordOracleComp Unit α) :
    (ProbOracleComp.runWith (fun req s => PMF.pure (oracle req.2, s))
      ((guardedOracleRun valid encode width program).run []) ()).map Prod.fst =
    ProbOracleComp.runWith (fun req => guardedRealCall valid encode oracle width req.2)
      program [] := by
  rw [guardedOracleRun, ProbOracleComp.runWith_run_interpret, PMF.map_comp]
  apply ProbOracleComp.runWith_map_state _ _ (Prod.fst : ReplyCache × Unit → ReplyCache)
    ?_ program ([], ())
  intro req state
  rw [PMF.map_comp]
  exact runWith_guardedRealCall valid encode oracle width req.2 state.1 state.2

/-- The target real game on the guarded reduction is the closed guarded experiment with a
uniform target PRF key and an independent encoding key. -/
private theorem eval_prfRealGameOn_guardedReductionWith (seed : ℕ → ProbComp (List Bool))
    (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool → List Bool) (outLen : ℕ → ℕ)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher)
    (finish : ℕ → List Bool → Bool × ReplyCache → Bool) (n : ℕ) :
    ProbComp.eval
      (prfRealGameOn targetValid F
        (guardedReductionWith seed valid encode outLen A finish) n) =
    (BitString.uniformList n).bind fun k => (ProbComp.eval (seed n)).bind fun key =>
      (ProbOracleComp.runWith (fun req =>
        guardedRealCall (valid n) (encode n key) (prfOracleOn (targetValid n) F k)
          (outLen n) req.2) (A n []) []).map (finish n key) := by
  simp only [prfRealGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
  apply congrArg (BitString.uniformList n).bind
  funext k
  let reply := prfOracleOn (targetValid n) F k
  let reduced := guardedReductionWith seed valid encode outLen A finish n []
  have hrun :
      ProbComp.eval (reduced.run fun req => pure (reply req.2)) =
        (ProbOracleComp.runWith (fun req s => PMF.pure (reply req.2, s)) reduced ()).map
          Prod.fst := by
    rw [ProbOracleComp.runWith_pure_state (fun req : Unit × List Bool => reply req.2), PMF.map_comp,
      ProbOracleComp.eval_run, ← OracleComp.evalWith_eq_interpret]
    exact (PMF.map_id _).symm
  rw [hrun]
  simp only [reduced, guardedReductionWith, ProbOracleComp.runWith_sample_bind,
    PMF.map_bind, ProbOracleComp.runWith_map, PMF.map_comp]
  apply congrArg (ProbComp.eval (seed n)).bind
  funext key
  rw [← runWith_guardedReal (valid n) (encode n key) reply (outLen n) (A n []), PMF.map_comp]
  rfl

/-- A bad cache contains two distinct messages with compatible encodings. -/
private def GuardedBad (encode : List Bool → List Bool) (cache : ReplyCache) : Prop :=
  ∃ a ∈ cache, ∃ b ∈ cache, a.1 ≠ b.1 ∧ PrefixCompatible (encode a.1) (encode b.1)

private def hasPrefixConflict (encode : List Bool → List Bool) (cache : ReplyCache) : Bool :=
  cache.any fun a => cache.any fun b => (a.1 != b.1) && prefixConflict (encode a.1, encode b.1)

private theorem hasPrefixConflict_eq_true (encode : List Bool → List Bool) (cache : ReplyCache) :
    hasPrefixConflict encode cache = true ↔ GuardedBad encode cache := by
  simp only [hasPrefixConflict, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    prefixConflict_eq_true, GuardedBad]

private theorem computableInPolyTime_hasPrefixConflict {Input : Type} {input : Input ↪ List Bool}
    {encode : Input → List Bool → List Bool} {cache : Input → ReplyCache}
    (hencode : ComputableInPolyTime (fun p : Input × List Bool => encode p.1 p.2)
      (encProd input encBits) encBits)
    (hcache : ComputableInPolyTime cache input (encMemoCache encBits encBits)) :
    ComputableInPolyTime (fun a => hasPrefixConflict (encode a) (cache a)) input encBool := by
  unfold hasPrefixConflict
  let entryEncoding := encProd encBits encBits
  let outerEncoding := encProd input entryEncoding
  have hInput := ComputableInPolyTime.fst outerEncoding entryEncoding
  have hOriginal := hInput.fst'
  have hLeft := hInput.snd'.fst'
  have hRight := (ComputableInPolyTime.snd outerEncoding entryEncoding).fst'
  refine ComputableInPolyTime.anyWithInput hcache
    (ComputableInPolyTime.anyWithInput (hcache.comp (ComputableInPolyTime.fst _ _)) ?_)
  exact (hLeft.bne hRight).bool_and'
    (computableInPolyTime_prefixConflict.comp ((hencode.comp (hOriginal.prod hLeft)).prod
      (hencode.comp (hOriginal.prod hRight))))

/-- Guarded precomposition reduction returning whether the private query cache recorded two
distinct valid messages with prefix-compatible encodings. -/
noncomputable def guardedConflictDistinguisher (seed : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) : OracleDistinguisher :=
  guardedReductionWith seed valid encode outLen A
    (fun n key result => hasPrefixConflict (encode n key) result.2)

/-- `guardedConflictDistinguisher` preserves the source distinguisher's external query budget. -/
theorem isQueryBounded_guardedConflictDistinguisher (seed : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) {n Q : ℕ} {aux : List Bool}
    (hQ : (A n aux).IsQueryBounded Q) :
    (guardedConflictDistinguisher seed valid encode outLen A n aux).IsQueryBounded Q :=
  isQueryBounded_guardedReductionWith seed valid encode outLen A _ hQ

/-- The Boolean conflict event can itself be observed by a strict oracle-PPT prefix-free
distinguisher. The scan is on the final private cache and contributes no external calls. -/
theorem isPrefixFreeOraclePPT_guardedConflictDistinguisher
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsOraclePPT encBool A) (targetValid : ℕ → List Bool → Bool)
    (targetOutLen : ℕ → ℕ) :
    IsPrefixFreeOraclePPT targetValid targetOutLen
      (guardedConflictDistinguisher seed valid encode outLen A) := by
  refine isPrefixFreeOraclePPT_guardedReductionWith hseed hvalid hencode houtLen ?_ hA
    targetValid targetOutLen
  let callerEncoding := encProd (encProd encUnary encBits) encBits
  let resultEncoding := encProd encBool (encMemoCache encBits encBits)
  let finishEncoding := encProd callerEncoding resultEncoding
  have hCaller := ComputableInPolyTime.fst callerEncoding resultEncoding
  have hN := hCaller.fst'.fst'
  have hKey := hCaller.snd'
  have hCache := (ComputableInPolyTime.snd callerEncoding resultEncoding).snd'
  exact computableInPolyTime_hasPrefixConflict
    (input := finishEncoding) (encode := fun p => encode p.1.1.1 p.1.2)
    (hencode.comp ((hN.comp (ComputableInPolyTime.fst _ _)).prod
      ((hKey.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))))
    hCache

/-- The guarded conflict distinguisher is uniform strict `IsOraclePPT`. -/
theorem isOraclePPT_guardedConflictDistinguisher {seed : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (guardedConflictDistinguisher seed valid encode outLen A) :=
  (isPrefixFreeOraclePPT_guardedConflictDistinguisher hseed hvalid hencode houtLen hA
    (fun _ _ => true) (fun _ => 0)).1

private theorem GuardedBad.mono {encode : List Bool → List Bool} {cache next : ReplyCache}
    (h : GuardedBad encode cache) (hsub : cache ⊆ next) : GuardedBad encode next := by
  obtain ⟨a, ha, b, hb, hne, hprefix⟩ := h
  exact ⟨a, hsub ha, b, hsub hb, hne, hprefix⟩

private theorem guardedBad_cons_of_conflict (encode : List Bool → List Bool)
    (cache : ReplyCache) (q reply : List Bool) (hlookup : cache.lookup q = none)
    (hconflict : cache.any (fun prior => prefixConflict (encode q, encode prior.1)) = true) :
    GuardedBad encode ((q, reply) :: cache) := by
  obtain ⟨prior, hprior, hprefix⟩ := List.any_eq_true.mp hconflict
  exact ⟨(q, reply), List.mem_cons_self, prior, List.mem_cons_of_mem _ hprior,
    bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlookup prior hprior),
    (prefixConflict_eq_true _ _).mp hprefix⟩

private noncomputable def unguardedRealCall (valid : List Bool → Bool)
    (encode oracle : List Bool → List Bool) (width : ℕ) (q : List Bool) (cache : ReplyCache) :
    PMF (List Bool × ReplyCache) :=
  if valid q then memoize (fun msg => PMF.pure ((oracle (encode msg)).take width)) q cache
  else PMF.pure ([], cache)

/-- The guarded and unguarded real experiments agree up to the first compatible pair. Bound the
output distance by the probability that the guarded cache ends with such a pair. -/
private theorem closeTo_guardedReal_unguardedReal {α : Type} (valid : List Bool → Bool)
    (encode oracle : List Bool → List Bool) (width : ℕ) (program : WordOracleComp Unit α) :
    CloseTo
      ((ProbOracleComp.runWith (fun req => guardedRealCall valid encode oracle width req.2)
        program []).map Prod.fst)
      ((ProbOracleComp.runWith (fun req => unguardedRealCall valid encode oracle width req.2)
        program []).map Prod.fst)
      ((ProbOracleComp.runWith (fun req => guardedRealCall valid encode oracle width req.2)
        program []).toOuterMeasure {r | GuardedBad encode r.2}) := by
  refine CloseTo.map (f := Prod.fst) ?_
  refine ProbOracleComp.closeTo_runWith_of_untilBad_inv (State := ReplyCache)
    (spec := fun _ : Unit × List Bool => List Bool)
    (fun req => guardedRealCall valid encode oracle width req.2)
    (fun req => unguardedRealCall valid encode oracle width req.2)
    (fun _ => True) (GuardedBad encode) (fun _ _ _ _ _ _ _ _ => trivial)
    ?_ ?_ program (s₀ := []) trivial ?_
  · intro req cache hbad result hresult
    unfold guardedRealCall at hresult
    split at hresult
    · rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hresult with hhit | hmiss
      · exact hhit.2 ▸ hbad
      · exact hmiss.2.2 ▸ hbad.mono (List.subset_cons_self _ _)
    · rw [PMF.mem_support_pure_iff] at hresult
      simpa only [hresult]
  · intro req cache _ _ reply next hnext
    by_cases hvalid : valid req.2 = true
    · cases hlookup : cache.lookup req.2 with
      | some value => simp [guardedRealCall, unguardedRealCall, hvalid, memoize, hlookup]
      | none =>
        by_cases hconflict :
            cache.any (fun prior => prefixConflict (encode req.2, encode prior.1)) = true
        · have hzero (distribution : PMF (List Bool)) :
              (distribution.map (fun r => (r, (req.2, r) :: cache))) (reply, next) = 0 := by
            apply (PMF.apply_eq_zero_iff _ _).mpr
            intro hmem
            rw [PMF.mem_support_map_iff] at hmem
            obtain ⟨r, _, heq⟩ := hmem
            have heq' : (req.2, r) :: cache = next := congrArg Prod.snd heq
            exact hnext (heq' ▸ guardedBad_cons_of_conflict encode cache req.2 r hlookup hconflict)
          simp only [guardedRealCall, unguardedRealCall, hvalid, ite_true, memoize, hlookup,
            hconflict, bind_pure_comp, PMF.monad_map_eq_map, hzero]
        · simp [guardedRealCall, unguardedRealCall, hvalid, memoize, hlookup, hconflict]
    · simp [guardedRealCall, unguardedRealCall, hvalid]
  · simp [GuardedBad]

/-- Memoizing a deterministic oracle leaves its output distribution unchanged. -/
private theorem runWith_unguardedReal {α : Type} (valid : List Bool → Bool)
    (encode oracle : List Bool → List Bool) (width : ℕ) (program : WordOracleComp Unit α) :
    (ProbOracleComp.runWith (fun req => unguardedRealCall valid encode oracle width req.2)
      program []).map Prod.fst =
    ProbComp.eval (program.run fun req =>
      pure (if valid req.2 then (oracle (encode req.2)).take width else [])) := by
  let reply := fun q => (oracle (encode q)).take width
  let answer := fun q : Unit × List Bool => if valid q.2 then reply q.2 else []
  have hsim := ProbOracleComp.runWith_map_fst_of_invariant
    (fun req => unguardedRealCall valid encode oracle width req.2)
    (fun req (_ : Unit) => PMF.pure (answer req, ())) (fun _ => ())
    (fun cache => ∀ entry ∈ cache, entry.2 = reply entry.1)
    (by
      intro req cache hc value next hnext
      by_cases hvalid : valid req.2 = true
      · simp only [unguardedRealCall, hvalid, ite_true] at hnext
        rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hnext with hhit | hmiss
        · have heq : next = cache := hhit.2
          exact heq ▸ hc
        · obtain ⟨_, hvalue, hcache⟩ := hmiss
          have heq : next = (req.2, value) :: cache := hcache
          have hreply : value = reply req.2 := (PMF.mem_support_pure_iff _ _).mp hvalue
          rw [heq, hreply]
          exact fun _ he => (List.mem_cons.mp he).elim (· ▸ rfl) (hc _)
      · simp only [unguardedRealCall, ite_eq_right hvalid, PMF.mem_support_pure_iff] at hnext
        have heq : next = cache := congrArg Prod.snd hnext
        exact heq ▸ hc)
    (by
      intro req cache hc
      by_cases hvalid : valid req.2 = true
      · cases hlookup : cache.lookup req.2 with
        | none => simp [unguardedRealCall, answer, reply, hvalid, memoize, hlookup]
        | some value =>
          obtain ⟨_, _, hlist, -⟩ := List.lookup_eq_some_iff.mp hlookup
          have hvalue : value = (oracle (encode req.2)).take width :=
            hc (req.2, value) (by simp [hlist])
          simp [unguardedRealCall, answer, reply, hvalid, memoize, hlookup, hvalue]
      · simp [unguardedRealCall, answer, hvalid])
    program [] (by simp)
  rw [hsim]
  rw [ProbOracleComp.runWith_pure_state answer, PMF.map_comp, ProbOracleComp.eval_run,
    ← OracleComp.evalWith_eq_interpret]
  exact PMF.map_id _

/-- The real game for randomized precomposition draws the two keys independently, applies the
target PRF to the encoding of each valid word, and returns the empty word for invalid calls. -/
@[expose] noncomputable def randomizedPrecompositionRealGame (seed : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let key ← seed n
  (A n []).run fun req => pure <|
    if valid n req.2 then F k (encode n key req.2) else []

/-- On valid encodings the target domain check and truncation used by the reduction preserve the
source real game's reply. -/
private theorem eval_randomizedPrecompositionRealGame (seed : ℕ → ProbComp (List Bool))
    (valid targetValid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool → List Bool)
    (outLen : ℕ → ℕ) (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (htarget : ∀ key ∈ (ProbComp.eval (seed n)).support,
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hwidth : ∀ k q, k.length = n → targetValid n q = true → (F k q).length ≤ outLen n) :
    ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n) =
      (BitString.uniformList n).bind fun k => (ProbComp.eval (seed n)).bind fun key =>
        ProbComp.eval ((A n []).run fun req => pure <|
          if valid n req.2 then
            (prfOracleOn (targetValid n) F k (encode n key req.2)).take (outLen n)
          else []) := by
  simp only [randomizedPrecompositionRealGame, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  apply congrArg (fun oracle => ProbComp.eval ((A n []).run oracle))
  funext req
  by_cases hv : valid n req.2 = true
  · have hkeyLen := BitString.length_of_mem_support_uniformList hk
    have hq := htarget key hkey req.2 hv
    have hw : (F k (encode n key req.2)).length ≤ outLen n :=
      hwidth k (encode n key req.2) hkeyLen hq
    simp [hv, prfOracleOn, hq, List.take_of_length_le hw]
  · simp [hv]

/-- Averaging the fixed-key real-game comparison charges exactly the real acceptance of the
prefix-conflict distinguisher. -/
private theorem advantage_real_guardedReduction_le (seed : ℕ → ProbComp (List Bool))
    (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool → List Bool) (outLen : ℕ → ℕ)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (htarget : ∀ key ∈ (ProbComp.eval (seed n)).support,
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hwidth : ∀ k q, k.length = n → targetValid n q = true → (F k q).length ≤ outLen n) :
    Game.advantage
      (ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (ProbComp.eval (prfRealGameOn targetValid F (guardedReduction seed valid encode outLen A) n))
      ≤ Game.succProbability (ProbComp.eval
        (prfRealGameOn targetValid F
          (guardedConflictDistinguisher seed valid encode outLen A) n)) := by
  rw [guardedReduction, eval_prfRealGameOn_guardedReductionWith,
    guardedConflictDistinguisher, eval_prfRealGameOn_guardedReductionWith]
  rw [eval_randomizedPrecompositionRealGame _ _ _ _ _ _ _ _ htarget hwidth]
  refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun k => ?_
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun key => ?_
  have h := closeTo_guardedReal_unguardedReal (valid n) (encode n key)
    (prfOracleOn (targetValid n) F k) (outLen n) (A n [])
  rw [runWith_unguardedReal] at h
  have hevent :
      (fun result : Bool × ReplyCache => hasPrefixConflict (encode n key) result.2) ⁻¹' {true} =
        {r | GuardedBad (encode n key) r.2} := by
    ext result
    exact hasPrefixConflict_eq_true (encode n key) result.2
  refine ⟨?_, ?_⟩
  · simpa only [← PMF.toOuterMeasure_apply_singleton (_ : PMF Bool) true,
      PMF.toOuterMeasure_map_apply, hevent] using h.symm {true}
  · simpa only [← PMF.toOuterMeasure_apply_singleton (_ : PMF Bool) true,
      PMF.toOuterMeasure_map_apply, hevent] using h {true}

/-- Every query recorded by the outer oracle came from a message in the inner cache. -/
private def GuardedIdealInvariant (encode : List Bool → List Bool)
    (state : ReplyCache × ReplyCache) : Prop :=
  ∀ entry ∈ state.2, ∃ prior ∈ state.1, encode prior.1 = entry.1

private noncomputable def guardedIdealCall (valid targetValid : List Bool → Bool)
    (encode : List Bool → List Bool) (width : ℕ) (q : List Bool)
    (state : ReplyCache × ReplyCache) : PMF (List Bool × ReplyCache × ReplyCache) :=
  (ProbOracleComp.runWith (fun req : Unit × List Bool =>
      cachedDistOracle targetValid (BitString.uniformList width) req.2)
    (guardedOracleStep valid encode width q state.1) state.2).map
      (fun ⟨⟨reply, inner⟩, outer⟩ => (reply, inner, outer))

/-- Forgetting the external cache gives one call of the cached ideal PRF. In the forwarding
case the prefix test implies freshness in that external cache. Both fresh-reply cases have
the same uniform reply law. -/
private theorem guardedIdealCall_projection {valid targetValid : List Bool → Bool}
    {encode : List Bool → List Bool} {width : ℕ}
    (htarget : ∀ q, valid q = true → targetValid (encode q) = true)
    (q : List Bool) (state : ReplyCache × ReplyCache)
    (hinv : GuardedIdealInvariant encode state) :
    ((guardedIdealCall valid targetValid encode width q state).map
        (fun ⟨reply, inner, _⟩ => (reply, inner)) =
      cachedDistOracle valid (BitString.uniformList width) q state.1) ∧
    ∀ result ∈ (guardedIdealCall valid targetValid encode width q state).support,
      GuardedIdealInvariant encode result.2 := by
  by_cases hvalid : valid q = true
  · cases hlookup : state.1.lookup q with
    | some reply =>
      have hcall : guardedIdealCall valid targetValid encode width q state =
          PMF.pure (reply, state) := by
        simp [guardedIdealCall, guardedOracleStep, hvalid, memoize, hlookup]
      simp only [hcall, PMF.pure_map, PMF.mem_support_pure_iff]
      exact ⟨by simp [cachedDistOracle, hvalid, memoize, hlookup], fun _ h => h ▸ hinv⟩
    | none =>
      by_cases hconflict :
          state.1.any (fun prior => prefixConflict (encode q, encode prior.1)) = true
      · have hcall : guardedIdealCall valid targetValid encode width q state =
            (BitString.uniformList width).map
              (fun reply => (reply, (q, reply) :: state.1, state.2)) := by
          simp [guardedIdealCall, guardedOracleStep, hvalid, memoize, hlookup, guardedOracleReply,
            hconflict, BitString.eval_sampleList, PMF.map_comp, Function.comp_def]
        rw [hcall]
        refine ⟨by simp [cachedDistOracle, hvalid, memoize, hlookup,
          Function.comp_def, PMF.map], ?_⟩
        intro result hresult
        rw [PMF.mem_support_map_iff] at hresult
        obtain ⟨reply, _, rfl⟩ := hresult
        intro entry he
        obtain ⟨prior, hp, heq⟩ := hinv entry he
        exact ⟨prior, List.mem_cons_of_mem _ hp, heq⟩
      · have hfresh : state.2.lookup (encode q) = none := by
          apply List.lookup_eq_none_iff.mpr
          intro entry hentry
          apply bne_iff_ne.mpr
          intro heq
          obtain ⟨prior, hprior, hpriorEq⟩ := hinv entry hentry
          apply hconflict
          exact List.any_eq_true.mpr ⟨prior, hprior, (prefixConflict_eq_true _ _).mpr
            (Or.inl (List.prefix_iff_eq_take.mpr (by rw [hpriorEq, heq]; simp)))⟩
        have hcall : guardedIdealCall valid targetValid encode width q state =
            (BitString.uniformList width).map
              (fun reply => (reply, (q, reply) :: state.1, (encode q, reply) :: state.2)) := by
          simp only [guardedIdealCall, guardedOracleStep, hvalid, ite_true, memoize, hlookup,
            guardedOracleReply, ite_eq_right hconflict, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, cachedDistOracle, htarget q hvalid,
            bind_pure_comp, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def, hfresh]
          refine PMF.map_congr_on_support _ _ _ fun reply hreply => ?_
          change (reply.take width, (q, reply.take width) :: state.1,
            (encode q, reply) :: state.2) = _
          rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hreply).le]
        rw [hcall]
        refine ⟨by simp [cachedDistOracle, hvalid, memoize, hlookup,
          Function.comp_def, PMF.map], ?_⟩
        intro result hresult
        rw [PMF.mem_support_map_iff] at hresult
        obtain ⟨reply, _, rfl⟩ := hresult
        intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | hentry
        · exact ⟨(q, reply), List.mem_cons_self, rfl⟩
        · obtain ⟨prior, hprior, heq⟩ := hinv entry hentry
          exact ⟨prior, List.mem_cons_of_mem _ hprior, heq⟩
  · have hcall : guardedIdealCall valid targetValid encode width q state =
        PMF.pure ([], state) := by
      simp [guardedIdealCall, guardedOracleStep, hvalid]
    simp only [hcall, PMF.pure_map, PMF.mem_support_pure_iff]
    exact ⟨by simp [cachedDistOracle, hvalid], fun _ h => h ▸ hinv⟩

/-- Against a cached ideal target, the guarded run reproduces the source ideal joint law of
output and inner cache, for every encoding that maps valid words to valid words. -/
private theorem runWith_guardedIdeal {α : Type} {valid targetValid : List Bool → Bool}
    {encode : List Bool → List Bool} {width : ℕ}
    (htarget : ∀ q, valid q = true → targetValid (encode q) = true)
    (program : WordOracleComp Unit α) :
    (ProbOracleComp.runWith (fun req : Unit × List Bool =>
        cachedDistOracle targetValid (BitString.uniformList width) req.2)
      ((guardedOracleRun valid encode width program).run []) []).map Prod.fst =
    ProbOracleComp.runWith (fun req : Unit × List Bool =>
        cachedDistOracle valid (BitString.uniformList width) req.2) program [] := by
  rw [guardedOracleRun, ProbOracleComp.runWith_run_interpret, PMF.map_comp]
  exact ProbOracleComp.runWith_map_state_of_invariant _ _ Prod.fst (GuardedIdealInvariant encode)
    (fun req state hstate reply next hres =>
      (guardedIdealCall_projection htarget req.2 state hstate).2 (reply, next) hres)
    (fun req state hstate => (guardedIdealCall_projection htarget req.2 state hstate).1)
    program ([], []) (by simp [GuardedIdealInvariant])

/-- In the ideal game the guarded wrapper evaluates its final Boolean on the same joint state as
the ordinary source ideal run, independently of the encoding key. -/
private theorem eval_prfIdealGameOn_guardedReductionWith (seed : ℕ → ProbComp (List Bool))
    (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool → List Bool) (outLen : ℕ → ℕ)
    (A : OracleDistinguisher) (finish : ℕ → List Bool → Bool × ReplyCache → Bool) (n : ℕ)
    (htarget : ∀ key ∈ (ProbComp.eval (seed n)).support,
      ∀ q, valid n q = true → targetValid n (encode n key q) = true) :
    ProbComp.eval
      (prfIdealGameOn targetValid outLen
        (guardedReductionWith seed valid encode outLen A finish) n) =
    (ProbComp.eval (seed n)).bind fun key =>
      (ProbComp.eval (((A n []).runState fun req =>
        cachedRandomFunctionOracle (valid n) (outLen n) req.2).run [])).map (finish n key) := by
  simp only [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.eval_runState, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
    BitString.eval_sampleList, guardedReductionWith, ProbOracleComp.runWith_sample_bind,
    PMF.map_bind, ProbOracleComp.runWith_map, PMF.map_comp]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  rw [← runWith_guardedIdeal (htarget key hkey) (A n []), PMF.map_comp]
  rfl

/-- The reduction that returns the original bit recovers the ideal game of the source. -/
private theorem eval_prfIdealGameOn_guardedReduction (seed : ℕ → ProbComp (List Bool))
    (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool → List Bool) (outLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ)
    (htarget : ∀ key ∈ (ProbComp.eval (seed n)).support,
      ∀ q, valid n q = true → targetValid n (encode n key q) = true) :
    ProbComp.eval
      (prfIdealGameOn targetValid outLen (guardedReduction seed valid encode outLen A) n) =
        ProbComp.eval (prfIdealGameOn valid outLen A n) := by
  rw [guardedReduction, eval_prfIdealGameOn_guardedReductionWith _ _ _ _ _ _ _ _ htarget,
    PMF.bind_const]
  exact (ProbComp.eval_map Prod.fst _).symm

/-- The cached ideal-game step toward [BonehShoup2023], v0.6, equation (6.26).
Run an adaptive program against the same lazy random function as `prfIdealGameOn`, then
draw the encoding key independently. Invalid calls leave the cache unchanged and repeated valid
calls reuse their entry. For a program making at most `Q` queries, the probability that the cache
contains distinct messages with prefix-compatible encodings is at most `(Q.choose 2) * ε`.
The encoding only needs to be randomized prefix-free on valid words, since those are the
only words cached. This bound is used in `randomizedPrecomposition_indistinguishable`. -/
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

/-- Acceptance of the conflict distinguisher in the target ideal game is bounded by the number
of unordered pairs of distinct valid queries times the encoding error. -/
private theorem ideal_guardedConflictDistinguisher_le (seed : ℕ → ProbComp (List Bool))
    (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool → List Bool) (outLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n Q : ℕ) (ε : ℝ≥0∞)
    (hencode : IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) ε)
    (htarget : ∀ key ∈ (ProbComp.eval (seed n)).support,
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hQ : (A n []).IsQueryBounded Q) :
    ProbComp.eval
      (prfIdealGameOn targetValid outLen (guardedConflictDistinguisher seed valid encode outLen A)
        n) true ≤ (Q.choose 2 : ℝ≥0∞) * ε := by
  let event : Set (Finset {w : List Bool // valid n w = true} × List Bool) :=
    {outcome | ∃ a ∈ outcome.1, ∃ b ∈ outcome.1, a ≠ b ∧
      PrefixCompatible (encode n outcome.2 a.val) (encode n outcome.2 b.val)}
  have hbound := toOuterMeasure_prefixCompatible_cachedIdealQueries_le
    (valid n) hencode (outLen n) hQ
  change PMF.toOuterMeasure _ event ≤ _ at hbound
  rw [guardedConflictDistinguisher,
    eval_prfIdealGameOn_guardedReductionWith _ _ _ _ _ _ _ _ htarget,
    ← PMF.toOuterMeasure_apply_singleton]
  let run := ProbComp.eval (((A n []).runState fun req =>
    cachedRandomFunctionOracle (valid n) (outLen n) req.2).run [])
  change ((ProbComp.eval (seed n)).bind fun key =>
    run.bind fun result => PMF.pure (hasPrefixConflict (encode n key) result.2)).toOuterMeasure
      {true} ≤ _
  rw [PMF.bind_comm]
  change (run.bind fun result =>
    (ProbComp.eval (seed n)).map (fun key => hasPrefixConflict (encode n key) result.2)
    ).toOuterMeasure {true} ≤ _
  simp only [PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
    Function.comp_def] at hbound ⊢
  refine le_trans (le_of_eq (PMF.tsum_mul_congr_support run ?_)) hbound
  intro result hresult
  have hvalid := valid_of_mem_runState_cachedSamplerOracle (valid n)
    (BitString.sampleList (outLen n)) (A n []) hresult
  congr 1
  ext key
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hasPrefixConflict_eq_true, event,
    Set.mem_ofPred_eq, Finset.mem_subtype, List.mem_toFinset, List.mem_map, GuardedBad]
  constructor
  · rintro ⟨a, ha, b, hb, hne, hprefix⟩
    exact ⟨⟨a.1, hvalid a ha⟩, ⟨a, ha, rfl⟩, ⟨b.1, hvalid b hb⟩,
      ⟨b, hb, rfl⟩, fun h => hne (congrArg Subtype.val h), hprefix⟩
  · rintro ⟨_, ⟨a, ha, hea⟩, _, ⟨b, hb, heb⟩, hne, hprefix⟩
    exact ⟨a, ha, b, hb, fun h => hne (Subtype.ext (hea.symm.trans (h.trans heb))),
      by simpa only [hea, heb] using hprefix⟩

/-- Fixed-level concrete advantage bound for randomized prefix-free precomposition toward
[BonehShoup2023], v0.6, Theorem 6.9, printed p. 237, equation (6.22), charged explicitly to
`guardedReduction` and `guardedConflictDistinguisher` for any distinguisher making at most `Q`
queries at level `n`. -/
theorem advantage_randomizedPrecomposition_le {seed : ℕ → ProbComp (List Bool)}
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} (ε : ℝ≥0)
    {A : OracleDistinguisher} {n Q : ℕ}
    (hencode : IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε : ℝ≥0∞))
    (htarget : ∀ key ∈ (ProbComp.eval (seed n)).support,
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hwidth : ∀ k q, k.length = n → targetValid n q = true → (F k q).length ≤ outLen n)
    (hQ : (A n []).IsQueryBounded Q) :
    Game.advantage
      (ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (ProbComp.eval (prfIdealGameOn valid outLen A n)) ≤
      Game.advantage
          (ProbComp.eval (prfRealGameOn targetValid F
            (guardedReduction seed valid encode outLen A) n))
          (ProbComp.eval (prfIdealGameOn targetValid outLen
            (guardedReduction seed valid encode outLen A) n)) +
        Game.advantage
          (ProbComp.eval (prfRealGameOn targetValid F
            (guardedConflictDistinguisher seed valid encode outLen A) n))
          (ProbComp.eval (prfIdealGameOn targetValid outLen
            (guardedConflictDistinguisher seed valid encode outLen A) n)) +
        (Q.choose 2 : ℝ≥0) * ε := by
  let B := guardedReduction seed valid encode outLen A
  let C := guardedConflictDistinguisher seed valid encode outLen A
  have hreal := advantage_real_guardedReduction_le seed valid targetValid encode outLen F A n
    htarget hwidth
  have hideal :
      Game.succProbability (ProbComp.eval (prfIdealGameOn targetValid outLen C n)) ≤
        (Q.choose 2 : ℝ≥0) * ε := by
    apply ENNReal.coe_le_coe.mp
    rw [Game.coe_succProbability_ennreal, ENNReal.coe_mul, ENNReal.coe_natCast]
    exact ideal_guardedConflictDistinguisher_le seed valid targetValid encode outLen A n Q ε
      hencode htarget hQ
  have hconflict := Game.advantage_triangle
    (ProbComp.eval (prfRealGameOn targetValid F C n))
    (ProbComp.eval (prfIdealGameOn targetValid outLen C n)) (PMF.pure false)
  simp only [Game.advantage_pure_false] at hconflict
  rw [← eval_prfIdealGameOn_guardedReduction seed valid targetValid encode outLen A n htarget]
  have htriangle := Game.advantage_triangle
    (ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
    (ProbComp.eval (prfRealGameOn targetValid F B n))
    (ProbComp.eval (prfIdealGameOn targetValid outLen B n))
  exact htriangle.trans (by
    have h := add_le_add (hreal.trans (hconflict.trans (add_le_add le_rfl hideal)))
      (le_refl (Game.advantage (ProbComp.eval (prfRealGameOn targetValid F B n))
        (ProbComp.eval (prfIdealGameOn targetValid outLen B n))))
    simpa only [add_assoc, add_left_comm, add_comm] using h)

/-- Concrete word-model step toward [BonehShoup2023], v0.6, Theorem 6.9, printed p. 237,
equation (6.22), with `Q.choose 2 * ε n` counting unordered pairs of queries. The guarded
output and conflict distinguishers are strict oracle-PPT and prefix-free. The same programs
work at every level and query cap, and each preserves the source's external query budget.
The seed and the uniform PRF key are sampled independently. The bounded-block specialization,
the CMAC instance, and independent source checking and registration are tracked in #5801. -/
theorem exists_prefixFreeReductions_randomizedPrecomposition
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hencode : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε n : ℝ≥0∞))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher, IsPrefixFreeOraclePPT targetValid outLen B ∧
      IsPrefixFreeOraclePPT targetValid outLen C ∧
      ∀ n Q, (A n []).IsQueryBounded Q →
        (B n []).IsQueryBounded Q ∧ (C n []).IsQueryBounded Q ∧
        Game.advantage
          (ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
          (ProbComp.eval (prfIdealGameOn valid outLen A n)) ≤
          Game.advantage (ProbComp.eval (prfRealGameOn targetValid F B n))
              (ProbComp.eval (prfIdealGameOn targetValid outLen B n)) +
            Game.advantage (ProbComp.eval (prfRealGameOn targetValid F C n))
              (ProbComp.eval (prfIdealGameOn targetValid outLen C n)) +
            (Q.choose 2 : ℝ≥0) * ε n := by
  refine ⟨guardedReduction seed valid encode outLen A,
    guardedConflictDistinguisher seed valid encode outLen A,
    isPrefixFreeOraclePPT_guardedReduction hseed hvalid heval houtLen hA targetValid outLen,
    isPrefixFreeOraclePPT_guardedConflictDistinguisher hseed hvalid heval houtLen hA
      targetValid outLen, ?_⟩
  intro n Q hQ
  refine ⟨isQueryBounded_guardedReduction seed valid encode outLen A hQ,
    isQueryBounded_guardedConflictDistinguisher seed valid encode outLen A hQ, ?_⟩
  exact advantage_randomizedPrecomposition_le (ε n) (hencode n) (htarget n)
    (fun k q hk hq => by simpa only [hk] using (hwidth k q (by simpa only [hk] using hq)).le)
    hQ

/-- Asymptotic randomized precomposition in the strict oracle-PPT word model, toward
[BonehShoup2023], v0.6, Theorem 6.9, pp. 237–238. The real game implements (6.21) with a
uniform `n`-bit PRF key and an independent efficiently samplable encoding key. Validity
predicates describe the source and target word domains, with malformed queries getting empty
replies. Valid encodings must lie in the target query domain, and randomized prefix-freeness
is required only on the source domain. The two certified reductions give the concrete pair
factor `Q.choose 2 * ε` in place of the coarser factor in (6.22). The textbook's bounded
block-domain specialization and the CMAC instance are tracked in #5801. -/
theorem randomizedPrecomposition_indistinguishable
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hencode : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε n : ℝ≥0∞))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hε : Negligible ε) (hF : PrefixFreePseudorandomFunctionOn targetValid outLen F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  intro A hA
  obtain ⟨B, C, hB, hC, hbound⟩ := exists_prefixFreeReductions_randomizedPrecomposition
    hseed hvalid heval houtLen hencode htarget hF.length_eq hA
  obtain ⟨c, d, hbudget⟩ := hA.query_bounds
  let Q (n : ℕ) := c * (n + 2) ^ d
  have hQpoly : PolynomiallyBounded Q := by
    unfold Q
    fun_prop
  have herror : Negligible (fun n => (Q n).choose 2 * ε n) := by
    simpa only [mul_comm] using hε.mul_polynomiallyBounded hQpoly.choose_two
  refine negligible_of_le (((hF.secure B hB).add (hF.secure C hC)).add herror) fun n => ?_
  exact (hbound n (Q n) (by simpa only [Q, List.length_nil, Nat.add_zero]
    using (hbudget n []).1)).2.2

/-- Lifting a bounded-block randomized prefix-free encoder to flattened bit lists preserves
randomized prefix-freeness whenever positive block width holds on valid source queries. -/
theorem isRandPrefixFreeEncoding_flatMap_ofFn {seed : PMF (List Bool)} {valid : List Bool → Bool}
    {blockWidth maxBlocks : ℕ} {ε : ℝ≥0∞}
    (hwidth : ∀ q, valid q = true → 0 < blockWidth)
    {rpf : List Bool → {w : List Bool // valid w = true} →
      {blocks : List (BitString blockWidth) // blocks.length ≤ maxBlocks}}
    {encode : List Bool → List Bool → List Bool}
    (hrpf : IsRandPrefixFreeEncoding seed (fun key msg => (rpf key msg).val) ε)
    (hencode : ∀ key msg, encode key msg.val = (rpf key msg).val.flatMap List.ofFn) :
    IsRandPrefixFreeEncoding seed
      (fun key (msg : {w : List Bool // valid w = true}) => encode key msg.val) ε := by
  by_cases hn : 0 < blockWidth
  · simpa only [hencode] using hrpf.flatMap_ofFn hn
  · exact ⟨fun _ msg => (hn (hwidth msg.val msg.property)).elim,
      fun {msg _} _ => (hn (hwidth msg.val msg.property)).elim⟩

/-- Any flattened output of a bounded-block randomized prefix-free encoder on a valid message is
nonempty, block-aligned, and within the maximum bit width. -/
theorem targetValid_flatMap_ofFn {seed : PMF (List Bool)} {valid : ℕ → List Bool → Bool}
    {blockWidth maxBlocks : ℕ → ℕ} {ε : ℝ≥0∞} {n : ℕ}
    {rpf : List Bool → {w : List Bool // valid n w = true} →
      {blocks : List (BitString (blockWidth n)) // blocks.length ≤ maxBlocks n}}
    {encode : List Bool → List Bool → List Bool}
    (henc : IsRandPrefixFreeEncoding seed
      (fun key (msg : {w : List Bool // valid n w = true}) => encode key msg.val) ε)
    (hencode : ∀ key msg, encode key msg.val = (rpf key msg).val.flatMap List.ofFn)
    (key msg : List Bool) (hmsg : valid n msg = true) :
    (decide (0 < (encode key msg).length) &&
      boundedBlockWordValid blockWidth maxBlocks n (encode key msg)) = true := by
  have hlen := List.length_pos_iff.mpr (henc.ne_nil key ⟨msg, hmsg⟩)
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hlen, ?_⟩
  rw [show encode key msg = _ from hencode key ⟨msg, hmsg⟩]
  simpa [boundedBlockWordValid, List.length_flatMap] using
    Nat.mul_le_mul_right (blockWidth n) (rpf key ⟨msg, hmsg⟩).property

/-- Bounded-block composition in the strict oracle-PPT word model, a step toward
[BonehShoup2023], v0.6, Theorem 6.9, pp. 237–238. The evaluator concatenates at most
`maxBlocks n` bit blocks on valid source queries, and randomized prefix-freeness ensures
the output is nonempty. The target PRF accepts nonempty aligned words within the cap.
Width zero is allowed at levels where the source domain is empty. The independent source
check and registration are tracked in #5801. -/
theorem randomizedBlockPrecomposition_indistinguishable
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {blockWidth maxBlocks outLen : ℕ → ℕ}
    (hwidth : ∀ n q, valid n q = true → 0 < blockWidth n)
    {rpf : ∀ n, List Bool → {w : List Bool // valid n w = true} →
      {blocks : List (BitString (blockWidth n)) // blocks.length ≤ maxBlocks n}}
    {encode : ℕ → List Bool → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key msg => (rpf n key msg).val) (ε n : ℝ≥0∞))
    (hencode : ∀ n key msg, encode n key msg.val =
      (rpf n key msg).val.flatMap List.ofFn)
    (hε : Negligible ε)
    (hF : PrefixFreePseudorandomFunctionOn (fun n word =>
      decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word) outLen F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  have hflat (n : ℕ) : IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (msg : {w : List Bool // valid n w = true}) => encode n key msg.val)
      (ε n : ℝ≥0∞) :=
    isRandPrefixFreeEncoding_flatMap_ofFn (hwidth n) (hrpf n) (hencode n)
  exact randomizedPrecomposition_indistinguishable hseed hvalid heval houtLen hflat
    (fun n key _ msg hmsg => targetValid_flatMap_ofFn (hflat n) (hencode n) key msg hmsg)
    hε hF

end Cslib.Crypto.PRF
