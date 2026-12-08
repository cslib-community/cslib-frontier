/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
public import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding
public import CslibFrontier.Foundations.Data.BitString.Pad10Star
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Pseudorandom functions under injective precomposition

An efficiently computable injection into the valid query domain of a secure word PRF preserves
pseudorandomness. The reduction forwards valid queries and rejects malformed requests. Its
ideal oracle rekeys the memo table, preserving the answers to repeated queries.

## Main definitions

* `Cslib.Crypto.PRF.reduction`: explicit query-translating word-oracle precomposition reduction.
* `Cslib.Crypto.PRF.boundedBitWordValid`, `Cslib.Crypto.PRF.boundedBlockWordValid`: bit-length
  and aligned block-count word domain predicates.

## Main results

* `Cslib.Crypto.PRF.isQueryBounded_reduction`, `Cslib.Crypto.PRF.isPrefixFreeOn_reduction`,
  `Cslib.Crypto.PRF.isOraclePPT_reduction`, `Cslib.Crypto.PRF.ideal_reduction`,
  `Cslib.Crypto.PRF.real_reduction`: query-budget preservation, prefix-free query certificate,
  uniform strict oracle-PPT certificate, and real/ideal game identities for `PRF.reduction`.
* `Cslib.Crypto.PRF.boundedBlockWordValid_pad10star`: padding validity into aligned blocks.
* `Cslib.Crypto.PseudorandomFunctionOn.precompose_injective`: security over a general word domain.
* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_prefixFreeEncoding`:
  deterministic prefix-free encoding composition.
* `Cslib.Crypto.PseudorandomFunctionOn.toBitwise`: Theorem 6.10 ([BonehShoup2023], Version 0.6,
  §6.8, printed pp. 239–240) in the word model with bit blocks.

The key and output widths may differ from the block width. The security parameter is the key
length. Block sequences are represented by their concatenated bits, with a positive block width
and at most the prescribed number of blocks. The source's example padding adds a `true` bit and
enough `false` bits to reach the next block boundary.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open Cslib.Encoding (encProd)

private abbrev Cache := List (List Bool × List Bool)

private def rekey (encode : List Bool → List Bool) : Cache → Cache :=
  List.map (fun entry => (encode entry.1, entry.2))

private theorem lookup_rekey (encode : List Bool → List Bool) (valid : List Bool → Bool)
    (hi : Set.InjOn encode {q | valid q = true}) (query : List Bool) (hq : valid query = true)
    (cache : Cache) (hc : ∀ entry ∈ cache, valid entry.1 = true) :
    (rekey encode cache).lookup (encode query) = cache.lookup query := by
  have hfind : cache.find? (fun e => encode query == encode e.1) =
      cache.find? (fun e => query == e.1) := by
    refine List.find?_congr rfl fun entry he => ?_
    exact Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq]
      exact ⟨hi hq (hc entry he), congrArg encode⟩)
  simp only [rekey, List.lookup_eq_map_find?, List.find?_map, Function.comp_def, hfind,
    Option.map_map]

private theorem cachedDistOracle_rekey (encode : List Bool → List Bool)
    (valid targetValid : List Bool → Bool) (dist : PMF (List Bool))
    (hi : Set.InjOn encode {q | valid q = true})
    (ht : ∀ query, valid query = true → targetValid (encode query) = true)
    (query : List Bool) (cache : Cache) (hc : ∀ entry ∈ cache, valid entry.1 = true) :
    (cachedDistOracle valid dist query cache).map
        (fun (answer, next) => (answer, rekey encode next)) =
      if valid query then cachedDistOracle targetValid dist (encode query) (rekey encode cache)
      else PMF.pure ([], rekey encode cache) := by
  by_cases hq : valid query = true
  · simp only [cachedDistOracle, hq, ht query hq, ite_true]
    have hl := lookup_rekey encode valid hi query hq cache hc
    unfold memoize
    rw [hl]
    cases cache.lookup query <;>
      simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, rekey]
  · simp [cachedDistOracle, hq, PMF.pure_map]

private theorem cachedDistOracle_support_invariant (valid : List Bool → Bool)
    (dist : PMF (List Bool)) (width : ℕ)
    (hsample : ∀ reply ∈ dist.support, reply.length = width)
    (query : List Bool) (cache : Cache)
    (hc : ∀ entry ∈ cache, valid entry.1 = true ∧ entry.2.length = width)
    (result : List Bool × Cache)
    (hresult : result ∈ (cachedDistOracle valid dist query cache).support) :
    result.1.length ≤ width ∧
      ∀ entry ∈ result.2, valid entry.1 = true ∧ entry.2.length = width := by
  by_cases hq : valid query = true
  · simp only [cachedDistOracle, hq, ite_true] at hresult
    obtain ⟨hanswer, hcache⟩ := RandomOracle.memoize_invariant _
      (fun key reply => valid key = true ∧ reply.length = width) query cache hc
      (fun reply hreply => ⟨hq, hsample reply hreply⟩) result hresult
    exact ⟨hanswer.2.le, hcache⟩
  · simp only [cachedDistOracle, ite_eq_right hq, PMF.mem_support_pure_iff] at hresult
    rw [hresult]
    exact ⟨Nat.zero_le _, hc⟩

private def forward (valid : List Bool → Bool) (encode : List Bool → List Bool)
    (width : ℕ) (request : Unit × List Bool) : WordOracleComp Unit (List Bool) :=
  if valid request.2 then List.take width <$> ProbOracleComp.query ((), encode request.2)
  else pure []

private theorem runWith_injective_cachedDistOracle_take {α : Type}
    (encode : List Bool → List Bool) (valid targetValid : List Bool → Bool)
    (dist : PMF (List Bool)) (width : ℕ)
    (hsample : ∀ reply ∈ dist.support, reply.length = width)
    (hi : Set.InjOn encode {q | valid q = true})
    (ht : ∀ query, valid query = true → targetValid (encode query) = true)
    (program : ProbOracleComp (fun _ : Unit × List Bool => List Bool) α) :
    (ProbOracleComp.runWith (fun req => cachedDistOracle valid dist req.2) program []).map
        Prod.fst =
      (ProbOracleComp.runWith (fun req : Unit × List Bool =>
        cachedDistOracle targetValid dist req.2)
        (ProbOracleComp.simulate (forward valid encode width) program) []).map Prod.fst := by
  rw [ProbOracleComp.runWith_simulate]
  change _ = (ProbOracleComp.runWith _ program (rekey encode [])).map Prod.fst
  apply ProbOracleComp.runWith_map_fst_of_invariant
    _ _ (rekey encode) (fun cache => ∀ entry ∈ cache, valid entry.1 = true ∧ entry.2.length = width)
  · exact fun req cache hc answer next hnext =>
      (cachedDistOracle_support_invariant valid dist width hsample req.2 cache hc
        (answer, next) hnext).2
  · intro request cache hc
    have hstep := cachedDistOracle_rekey encode valid targetValid dist hi ht request.2 cache
      (fun entry he => (hc entry he).1)
    by_cases hq : valid request.2 = true
    · simp only [forward, hq, ite_true, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query] at hstep ⊢
      rw [← hstep, PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun result hr => ?_
      have hlen :=
        (cachedDistOracle_support_invariant valid dist width hsample request.2 cache hc result hr).1
      simp [List.take_of_length_le hlen]
    · simpa only [forward, ite_eq_right hq, ProbOracleComp.runWith_pure] using hstep
  · simp


/-- Query-translating word-oracle precomposition reduction: forwards valid requests via
`encode n` (truncating replies to `outLen n` bits) and answers invalid requests with `[]`. -/
def reduction (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (forward (valid n) (encode n) (outLen n)) (A n aux)

/-- `reduction` preserves every per-call external query bound `q`. -/
theorem isQueryBounded_reduction (valid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (A : OracleDistinguisher)
    {n q : ℕ} {aux : List Bool} (hq : (A n aux).IsQueryBounded q) :
    (reduction valid encode outLen A n aux).IsQueryBounded q := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) hq
  unfold forward
  split_ifs
  · simpa only [OracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encode n req.2)
  · exact .pure _ 1

private theorem queriesSatisfy_forward (valid : List Bool → Bool)
    (encode : List Bool → List Bool) (width : ℕ) (request : Unit × List Bool) :
    (forward valid encode width request).QueriesSatisfy
      (fun q => ∃ input, valid input = true ∧ encode input = q.2) := by
  unfold forward
  split
  next hvalid =>
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (ProbOracleComp.QueriesSatisfy.query ⟨request.2, hvalid, rfl⟩)
  next => exact OracleComp.QueriesSatisfy.pure []

/-- When `encode n` is prefix-free on `{w | valid n w = true}`, `reduction` issues only
prefix-free valid queries on `targetValid n`, unconditionally for any adversary `A`. -/
theorem isPrefixFreeOn_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (A : OracleDistinguisher)
    (n : ℕ) (aux : List Bool)
    (henc : IsPrefixFreeEncoding (fun q : {w // valid n w = true} => encode n q.val)) :
    IsPrefixFreeOn (targetValid n) (outLen n) (reduction valid encode outLen A n aux) := by
  intro oracle _ _ result hr x hx _ y hy _ hne hpre
  have hQueries := ProbOracleComp.queriesSatisfy_simulate
    (queriesSatisfy_forward (valid n) (encode n) (outLen n)) (A n aux)
  obtain ⟨a, ha, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hr hx
  obtain ⟨b, hb, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hr hy
  exact hne (henc.isPrefixFree_range _ ⟨⟨a, ha⟩, rfl⟩ _ ⟨⟨b, hb⟩, rfl⟩ hpre)

private theorem eval_prfIdealGameOn_runWith (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn valid outLen A n) =
      (ProbOracleComp.runWith
        (fun req => cachedDistOracle (valid n) (BitString.uniformList (outLen n)) req.2)
        (A n []) []).map Prod.fst := by
  rw [prfIdealGameOn, ProbComp.eval_map]
  change (ProbComp.eval (((A n []).runState
    fun req => cachedRandomFunctionOracle (valid n) (outLen n) req.2).run [])).map Prod.fst = _
  simp only [ProbOracleComp.eval_runState, cachedRandomFunctionOracle,
    eval_cachedSamplerOracle, BitString.eval_sampleList]

/-- Under domain inclusion and injectivity on `{q | valid n q = true}`, the ideal PRF game on
`valid` equals the target ideal game against `reduction`. -/
theorem ideal_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ)
    (hi : Set.InjOn (encode n) {q | valid n q = true})
    (ht : ∀ query, valid n query = true → targetValid n (encode n query) = true) :
    ProbComp.eval (prfIdealGameOn valid outLen A n) =
      ProbComp.eval (prfIdealGameOn targetValid outLen (reduction valid encode outLen A) n) := by
  simp only [eval_prfIdealGameOn_runWith, reduction]
  exact runWith_injective_cachedDistOracle_take (encode n) (valid n) (targetValid n)
    (BitString.uniformList (outLen n)) (outLen n)
    (fun _ h => BitString.length_of_mem_support_uniformList h) hi ht (A n [])

/-- Under domain inclusion and target output-length fit at key length `n`, the real PRF game of a
precomposed family equals the target real PRF game against `reduction`. -/
theorem real_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (F : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ)
    (ht : ∀ query, valid n query = true → targetValid n (encode n query) = true)
    (hF : ∀ key query, key.length = n → valid n query = true →
      (F key (encode n query)).length ≤ outLen n) :
    ProbComp.eval (prfRealGameOn valid (fun key q => F key (encode key.length q)) A n) =
      ProbComp.eval (prfRealGameOn targetValid F (reduction valid encode outLen A) n) := by
  simp only [prfRealGameOn, reduction, ProbOracleComp.run_simulate, ProbComp.eval_bind,
    BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkeyMem => ?_
  have hkey := BitString.length_of_mem_support_uniformList hkeyMem
  refine congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_)
  by_cases hq : valid n req.2 = true
  · have htarget := ht req.2 hq
    have htarget' : targetValid key.length (encode n req.2) = true := by
      rwa [hkey]
    have hwidth := hF key req.2 hkey hq
    simp only [prfOracleOn, forward, hq, htarget, hkey, ite_true, ProbOracleComp.run_map,
      ProbOracleComp.run_query, map_pure, List.take_of_length_le hwidth]
  · simp only [prfOracleOn, forward, ite_eq_right hq, ProbOracleComp.run_pure]

/-- Polynomial-time domain checking, encoding, and output width certify `reduction` as uniform
strict `IsOraclePPT`. -/
theorem isOraclePPT_reduction {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (reduction valid encode outLen A) := by
  let E := encProd encUnary encBits
  let ERequest := encProd (encFinEnum Unit) encBits
  let en := (ComputableInPolyTime.fst E ERequest).fst'
  let emsg := (ComputableInPolyTime.snd E ERequest).snd'
  have hhandler : IsOraclePPTOn (encProd E ERequest) encBits
      (fun p => forward (valid p.1.1) (encode p.1.1) (outLen p.1.1) p.2) := by
    unfold forward
    exact IsOraclePPTOn.ite (hvalid.comp (en.prod emsg))
      (IsOraclePPTOn.query_take () (hencode.comp (en.prod emsg)) (houtLen.comp en))
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.isOraclePPTOn
  apply IsOraclePPTOn.isOraclePPT
  simp only [reduction, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact IsOraclePPTOn.interpret_preprocess_open' (operationEncoding := encFinEnum Unit)
    (prepare := id) (resources := fun (p : ℕ × List Bool) _ => outLen p.1)
    hA.on .id' hhandler
    (houtLen.comp (ComputableInPolyTime.fst E encBits).fst') (by
      intro p request reply hreply
      unfold forward at hreply
      split_ifs at hreply
      · obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
        exact List.length_take_le _ raw
      · rw [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hreply
        simp [hreply])

private theorem precompose {Admissible : OracleDistinguisher → Prop}
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hpolyTime : ComputableInPolyTime (fun pair => F pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, targetValid key.length query = true →
      (F key query).length = outLen key.length)
    (hsecure : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfRealGameOn targetValid F adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn targetValid outLen adversary n))
      Admissible)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hi : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (hB : ∀ A, IsOraclePPT encBool A → Admissible (reduction valid encode outLen A)) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) where
  polyTime := hpolyTime.comp
    ((ComputableInPolyTime.fst encBits encBits).prod (hencode.comp
      ((ComputableInPolyTime.fst encBits encBits).length_bits_comp.prod
        (ComputableInPolyTime.snd encBits encBits))))
  length_eq key query hquery := hlen key _ (ht key.length query hquery)
  secure := by
    intro A hA
    refine negligible_of_le (hsecure _ (hB A hA)) fun n => ?_
    dsimp only
    rw [real_reduction valid targetValid encode outLen F A n (ht n)
        (fun key query hkey hq => by
          simpa only [← hkey] using (hlen key _ (by simpa only [← hkey] using ht n query hq)).le),
      ideal_reduction valid targetValid encode outLen A n (hi n) (ht n)]

/-- An efficient injection from a recognized word domain to the valid query domain of a PRF
preserves pseudorandomness. The strict oracle-PPT simulation rejects invalid queries with empty
replies and gives repeated queries consistent answers. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.precompose_injective
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hi : ∀ n, Set.InjOn (encode n) {query | valid n query = true}) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) :=
  precompose hF.polyTime hF.length_eq hF.secure hencode ht hi
    (fun _ => isOraclePPT_reduction hvalid hencode houtLen)

/-- Word-model composition lemma toward [BonehShoup2023], v0.6, §6.6, Theorem 6.8
(printed p. 235). The independent source check and registration of the cited result are tracked
in #5801.

Encode each valid message into a nonempty word in the target domain, representing a block
sequence by its concatenated bits. The reduction forwards only encodings of valid messages, so
its oracle queries are prefix-free. The real and ideal game laws are preserved exactly,
including repeated valid queries and empty replies to malformed queries. -/
theorem _root_.Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_prefixFreeEncoding
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hprefix : ∀ n, IsPrefixFreeEncoding (fun q : {q // valid n q = true} => encode n q.val)) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) := by
  refine precompose hF.polyTime hF.length_eq hF.secure hencode ht ?_ ?_
  · intro n x hx y hy heq
    have hxy : (⟨x, hx⟩ : {q // valid n q = true}) = ⟨y, hy⟩ :=
      (hprefix n).injective heq
    exact congrArg Subtype.val hxy
  · intro A hA
    exact ⟨isOraclePPT_reduction hvalid hencode houtLen hA,
      fun n => isPrefixFreeOn_reduction valid targetValid encode outLen A n [] (hprefix n)⟩

/-- Test whether the bit length fits the block limit. At width zero all words are rejected. -/
@[expose] def boundedBitWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ)
    (word : List Bool) : Bool :=
  decide (0 < blockWidth n ∧ word.length ≤ blockWidth n * maxBlocks n)

/-- Test whether a word consists of at most the prescribed number of complete blocks.
With `blockWidth := id` this is definitionally `Cslib.Crypto.lpBlockValid maxBlocks` from CBC-MAC.
The separate width schedule allows blocks to differ in length from keys. -/
@[expose] def boundedBlockWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ)
    (word : List Bool) : Bool :=
  (word.length % blockWidth n == 0) && decide (word.length ≤ maxBlocks n * blockWidth n)

/-- A valid bounded block word is aligned and respects the bit-length limit. -/
theorem boundedBlockWordValid_spec {width ℓ : ℕ → ℕ} {n : ℕ} {word : List Bool}
    (h : boundedBlockWordValid width ℓ n word = true) :
    width n ∣ word.length ∧ word.length ≤ ℓ n * width n := by
  simpa only [boundedBlockWordValid, Nat.dvd_iff_mod_eq_zero, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] using h

/-- Bounded block validity is decidable in polynomial time from unary width and cap schedules. -/
theorem computableInPolyTime_boundedBlockWordValid {width ℓ : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime (fun p => boundedBlockWordValid width ℓ p.1 p.2)
      (encProd encUnary encBits) encBool := by
  polytime [boundedBlockWordValid]

/-- Appending a whole block preserves alignment and increases the required block cap by one. -/
theorem boundedBlockWordValid_append {width ℓ : ℕ → ℕ} {n : ℕ} {word block : List Bool}
    (hAligned : width n ∣ word.length) (hBlocks : word.length ≤ ℓ n * width n)
    (hBlock : block.length = width n) :
    boundedBlockWordValid width (fun k => ℓ k + 1) n (word ++ block) = true := by
  simp only [boundedBlockWordValid, List.length_append, hBlock, Nat.add_mod_right,
    Nat.mod_eq_zero_of_dvd hAligned, beq_self_eq_true, Bool.true_and, decide_eq_true_eq,
    Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right hBlocks _

/-- `BitString.pad10star` maps valid bounded bit words into `boundedBlockWordValid` with one
extra block. -/
theorem boundedBlockWordValid_pad10star {blockWidth maxBlocks : ℕ → ℕ} {n : ℕ}
    {word : List Bool} (hword : boundedBitWordValid blockWidth maxBlocks n word = true) :
    boundedBlockWordValid blockWidth (fun n => maxBlocks n + 1) n
      (BitString.pad10star (blockWidth n) word) = true := by
  obtain ⟨hpos, hlen⟩ := of_decide_eq_true hword
  simp only [boundedBlockWordValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨Nat.mod_eq_zero_of_dvd (BitString.dvd_length_pad10star hpos word), ?_⟩
  rw [BitString.length_pad10star hpos]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_of_le_mul hlen))

/-- Theorem 6.10 ([BonehShoup2023], v0.6, §6.8, printed pp. 239–240) for concatenated bit
blocks. With positive block width, a secure PRF on aligned words of up to `maxBlocks n + 1`
blocks yields a secure PRF on arbitrary bit words of length at most `blockWidth n * maxBlocks n`.
The block width and limit use unary inputs and outputs. At a parameter with zero block width
the derived game rejects all queries. The encoding uses the delimiter padding from the source. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.toBitwise {blockWidth maxBlocks outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn
      (boundedBlockWordValid blockWidth (fun n => maxBlocks n + 1)) outLen F)
    (hblock : ComputableInPolyTime blockWidth encUnary encUnary)
    (hblocks : ComputableInPolyTime maxBlocks encUnary encUnary) :
    PseudorandomFunctionOn (boundedBitWordValid blockWidth maxBlocks) outLen
      (fun key word => F key (BitString.pad10star (blockWidth key.length) word)) := by
  have heval := hF.polyTime.comp ((ComputableInPolyTime.bitsReplicate false).prod
    (ComputableInPolyTime.const ([] : List Bool)))
  have hout : ComputableInPolyTime outLen encUnary encUnary := by
    refine (ComputableInPolyTime.length_bits.comp heval).of_enc_eq fun n => ?_
    have hwidth := hF.length_eq (List.replicate n false) [] (by simp [boundedBlockWordValid])
    simpa only [List.length_replicate, Function.comp_def] using congrArg encUnary hwidth.symm
  refine hF.precompose_injective ?_ ?_ hout
    (fun _ _ hword => boundedBlockWordValid_pad10star hword)
    (fun n => (BitString.pad10star_injective (blockWidth n)).injOn)
  · unfold boundedBitWordValid
    polytime
  · unfold BitString.pad10star
    polytime

end Cslib.Crypto.PRF
