/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind

/-!
# Guarded PRF games

A word guard restricts the queries sent to the external oracle. When accepted replies fit the
cap, the real game has the same output law as the game on the smaller domain. In the ideal game
the cache supplies consistent replies of the declared width. An injective encoding on the
accepted domain corresponds to rekeying this cache.

## Main definitions

* `Cslib.Crypto.precomposeFunctionOracleQuery`: forward accepted requests after encoding them.

## Main results

* `Cslib.Crypto.eval_prfRealGameOn_simulate_guard`: tightening the domain preserves the real
  game when accepted replies fit the guard cap.
* `Cslib.Crypto.eval_prfIdealGameOn_injective_precomposition`: rekey the ideal cache through an
  injection on the accepted domain.
* `Cslib.Crypto.eval_prfIdealGameOn_simulate_guard`: tightening the domain by query substitution
  preserves the ideal PRF game's output law.
* `Cslib.Crypto.prf_indistinguishable_iff_nonemptyDomainQueries`: requiring all queries to be
  nonempty and in the domain gives the same security test on a domain that excludes the empty word.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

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
    (dist : PMF (List Bool)) (read : List Bool → List Bool)
    (hsample : ∀ reply ∈ dist.support, read reply = reply)
    (query : List Bool) (cache : Cache)
    (hc : ∀ entry ∈ cache, valid entry.1 = true ∧ read entry.2 = entry.2)
    (result : List Bool × Cache)
    (hresult : result ∈ (cachedDistOracle valid dist query cache).support) :
    (valid query = true → read result.1 = result.1) ∧
      ∀ entry ∈ result.2, valid entry.1 = true ∧ read entry.2 = entry.2 := by
  by_cases hq : valid query = true
  · simp only [cachedDistOracle, hq, ite_true] at hresult
    obtain ⟨hanswer, hcache⟩ := RandomOracle.memoize_invariant _
      (fun key reply => valid key = true ∧ read reply = reply) query cache hc
      (fun reply hreply => ⟨hq, hsample reply hreply⟩) result hresult
    exact ⟨fun _ => hanswer.2, hcache⟩
  · simp only [cachedDistOracle, ite_eq_right hq, PMF.mem_support_pure_iff] at hresult
    rw [hresult]
    exact ⟨by simp [hq], hc⟩

/-- Forward an accepted word after encoding it and apply the given reply reader. Answer a
rejected word locally with `[]`. -/
@[expose] def precomposeFunctionOracleQuery (valid : List Bool → Bool)
    (encode : List Bool → List Bool)
    (read : List Bool → List Bool) (request : Unit × List Bool) : FunctionOracleComp Unit
    (List Bool) :=
  if valid request.2 then read <$> ProbOracleComp.query ((), encode request.2)
  else pure []

/-- Every request forwarded by guarded precomposition satisfies the property of its encoding. -/
theorem queriesSatisfy_precomposeFunctionOracleQuery
    {valid : List Bool → Bool} {encode read : List Bool → List Bool}
    {request : Unit × List Bool} {P : List Bool → Prop}
    (h : valid request.2 = true → P (encode request.2)) :
    (precomposeFunctionOracleQuery valid encode read request).QueriesSatisfy (fun q => P q.2) := by
  unfold precomposeFunctionOracleQuery
  split
  next hv =>
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query (h hv))
  next => exact OracleComp.QueriesSatisfy.pure []

private theorem runWith_injective_cachedDistOracle {α : Type}
    (encode : List Bool → List Bool) (valid targetValid : List Bool → Bool)
    (dist : PMF (List Bool)) (read : List Bool → List Bool)
    (hsample : ∀ reply ∈ dist.support, read reply = reply)
    (hi : Set.InjOn encode {q | valid q = true})
    (ht : ∀ query, valid query = true → targetValid (encode query) = true)
    (program : ProbOracleComp (fun _ : Unit × List Bool => List Bool) α) :
    (ProbOracleComp.runWith (fun req => cachedDistOracle valid dist req.2) program []).map
        Prod.fst =
      (ProbOracleComp.runWith (fun req : Unit × List Bool =>
        cachedDistOracle targetValid dist req.2)
        (ProbOracleComp.simulate (precomposeFunctionOracleQuery valid encode read) program) []).map
        Prod.fst := by
  rw [ProbOracleComp.runWith_simulate]
  change _ = (ProbOracleComp.runWith _ program (rekey encode [])).map Prod.fst
  apply ProbOracleComp.runWith_map_fst_of_invariant
    _ _ (rekey encode) (fun cache => ∀ entry ∈ cache, valid entry.1 = true ∧ read entry.2 = entry.2)
  · exact fun req cache hc answer next hnext =>
      (cachedDistOracle_support_invariant valid dist read hsample req.2 cache hc
        (answer, next) hnext).2
  · intro request cache hc
    have hstep := cachedDistOracle_rekey encode valid targetValid dist hi ht request.2 cache
      (fun entry he => (hc entry he).1)
    by_cases hq : valid request.2 = true
    · simp only [precomposeFunctionOracleQuery, hq, ite_true, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query] at hstep ⊢
      rw [← hstep, PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun result hr => ?_
      have hread :=
        (cachedDistOracle_support_invariant valid dist read hsample request.2 cache hc
          result hr).1 hq
      simp only [Function.comp_apply, Prod.map_apply, id_eq, hread]
    · simpa only [precomposeFunctionOracleQuery, ite_eq_right hq, ProbOracleComp.runWith_pure]
        using hstep
  · simp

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

/-- Injective encoding on valid requests preserves the ideal PRF experiment. The rekeyed
cache preserves repeat replies. The reader preserves each reply of the declared width. -/
theorem eval_prfIdealGameOn_injective_precomposition
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {read : ℕ → List Bool → List Bool} {n : ℕ}
    (hi : Set.InjOn (encode n) {q | valid n q = true})
    (ht : ∀ query, valid n query = true → targetValid n (encode n query) = true)
    (hread : ∀ reply, reply.length = outLen n → read n reply = reply)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfIdealGameOn valid outLen adversary n) =
      ProbComp.eval (prfIdealGameOn targetValid outLen (fun m aux => ProbOracleComp.simulate
        (precomposeFunctionOracleQuery (valid m) (encode m) (read m)) (adversary m aux)) n) := by
  simp only [eval_prfIdealGameOn_runWith]
  exact runWith_injective_cachedDistOracle (encode n) (valid n) (targetValid n)
    (BitString.uniformList (outLen n)) (read n)
    (fun reply h => hread reply (BitString.length_of_mem_support_uniformList h))
    hi ht (adversary n [])

private theorem precomposeFunctionOracleQuery_id (valid : List Bool → Bool)
    (read : List Bool → List Bool) :
    precomposeFunctionOracleQuery valid id read = guardFunctionOracleQuery valid read := by
  funext request
  obtain ⟨⟨⟩, word⟩ := request
  rfl

/-- Guarded precomposition preserves the real game when the target rejects exactly the
invalid forwarded messages. The reader preserves valid replies and forwarded rejections. -/
theorem eval_prfRealGameOn_precomposition_of_guard
    {valid guard targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool} {read : ℕ → List Bool → List Bool} {n : ℕ}
    (haccept : ∀ word, valid n word = true → guard n word = true)
    (hreflect : ∀ word, guard n word = true → targetValid n (encode n word) = valid n word)
    (hread : ∀ key word, key.length = n → valid n word = true →
      read n (family key (encode n word)) = family key (encode n word))
    (hreadEmpty : ∀ word, guard n word = true → valid n word = false → read n [] = [])
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfRealGameOn valid (fun key word => family key (encode key.length word))
      adversary n) =
      ProbComp.eval (prfRealGameOn targetValid family (fun m aux => ProbOracleComp.simulate
        (precomposeFunctionOracleQuery (guard m) (encode m) (read m)) (adversary m aux)) n) := by
  simp only [prfRealGameOn, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbOracleComp.run_simulate]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hk : key.length = n := BitString.length_of_mem_support_uniformList hkey
  refine congrArg (fun oracle => ProbComp.eval ((adversary n []).run oracle)) (funext fun req => ?_)
  by_cases hg : guard n req.2 = true
  · by_cases hv : valid n req.2 = true
    · simp [precomposeFunctionOracleQuery, prfOracleOn, hg, hreflect req.2 hg, hv, hk,
        ProbOracleComp.run_map, ProbOracleComp.run_query, hread key req.2 hk hv]
    · simp [precomposeFunctionOracleQuery, prfOracleOn, hg, hreflect req.2 hg, hv,
        ProbOracleComp.run_map, ProbOracleComp.run_query,
        hreadEmpty _ hg (Bool.eq_false_iff.mpr hv)]
  · have hv : valid n req.2 ≠ true := fun h => hg (haccept _ h)
    simp [precomposeFunctionOracleQuery, prfOracleOn, hg, hv]

/-- Encoding valid requests gives the precomposed real game when the target admits their encodings
and the reader preserves their replies. -/
theorem eval_prfRealGameOn_precomposition
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool} {read : ℕ → List Bool → List Bool} {n : ℕ}
    (ht : ∀ word, valid n word = true → targetValid n (encode n word) = true)
    (hread : ∀ key word, key.length = n → valid n word = true →
      read n (family key (encode n word)) = family key (encode n word))
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfRealGameOn valid (fun key word => family key (encode key.length word))
      adversary n) =
      ProbComp.eval (prfRealGameOn targetValid family (fun m aux => ProbOracleComp.simulate
        (precomposeFunctionOracleQuery (valid m) (encode m) (read m)) (adversary m aux)) n) :=
  eval_prfRealGameOn_precomposition_of_guard (guard := valid)
    (fun _ h => h) (fun word h => (ht word h).trans h.symm)
    hread (fun _ ht hf => Bool.noConfusion (ht.symm.trans hf)) adversary

/-- Guarded injective precomposition preserves the ideal game. An invalid word forwarded to
the target returns an empty reply and leaves the memo table unchanged. -/
theorem eval_prfIdealGameOn_injective_precomposition_of_guard
    {valid guard targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {n : ℕ}
    (hi : Set.InjOn (encode n) {q | valid n q = true})
    (haccept : ∀ word, valid n word = true → guard n word = true)
    (hreflect : ∀ word, guard n word = true → targetValid n (encode n word) = valid n word)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfIdealGameOn valid outLen adversary n) =
      ProbComp.eval (prfIdealGameOn targetValid outLen (fun m aux => ProbOracleComp.simulate
        (precomposeFunctionOracleQuery (guard m) (encode m) id) (adversary m aux)) n) := by
  rw [eval_prfIdealGameOn_injective_precomposition (encode := encode)
    (read := fun _ => id) hi (fun word h => (hreflect word (haccept word h)).trans h)
    (fun _ _ => rfl) adversary]
  simp only [eval_prfIdealGameOn_runWith, ProbOracleComp.runWith_simulate]
  congr 2
  funext req cache
  by_cases hv : valid n req.2 = true
  · simp only [precomposeFunctionOracleQuery, hv, haccept _ hv, ite_true]
  · by_cases hg : guard n req.2 = true
    · simp [precomposeFunctionOracleQuery, hg, hv, cachedDistOracle, hreflect _ hg,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    · simp [precomposeFunctionOracleQuery, hg, hv]

/-- Guarding a distinguisher's queries to a smaller domain gives the real game on that domain
when the replies to accepted queries fit the guard's cap at the evaluated security level. -/
theorem eval_prfRealGameOn_simulate_guard
    {valid guard : ℕ → List Bool → Bool} {cap : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hsub : ∀ word, guard n word = true → valid n word = true)
    (hlen : ∀ key word, key.length = n → guard n word = true → (family key word).length ≤ cap n)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfRealGameOn valid family (fun m aux => ProbOracleComp.simulate
      (guardFunctionOracleQuery (guard m) (List.take (cap m))) (adversary m aux)) n) =
    ProbComp.eval (prfRealGameOn guard family adversary n) := by
  simpa only [precomposeFunctionOracleQuery_id, id_eq] using
    (eval_prfRealGameOn_precomposition (valid := guard) (targetValid := valid)
      (encode := fun _ => id) (family := family) (read := fun n => List.take (cap n)) (n := n)
      hsub (fun key word hk hw => List.take_of_length_le (hlen key word hk hw)) adversary).symm

/-- Guarding a distinguisher's queries to a smaller domain gives the ideal game on that domain.
The guard reads at most the ideal reply width and answers other requests with the empty word. -/
theorem eval_prfIdealGameOn_simulate_guard
    {valid guard : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {n : ℕ}
    (hsub : ∀ word, guard n word = true → valid n word = true)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfIdealGameOn valid outLen (fun m aux => ProbOracleComp.simulate
      (guardFunctionOracleQuery (guard m) (List.take (outLen m))) (adversary m aux)) n) =
    ProbComp.eval (prfIdealGameOn guard outLen adversary n) := by
  simpa only [precomposeFunctionOracleQuery_id] using
    (eval_prfIdealGameOn_injective_precomposition (valid := guard) (targetValid := valid)
      (encode := fun _ => id) (outLen := outLen) (read := fun n => List.take (outLen n)) (n := n)
      (fun _ _ _ _ h => h) hsub (fun _ h => List.take_of_length_le h.le) adversary).symm

/-- On a polynomial-time word domain excluding the empty word, prefix-free PRF
indistinguishability is equivalent to testing only adversaries whose queries are structurally
in the nonempty domain. The guard preserves both games using complete accepted replies. -/
theorem prf_indistinguishable_iff_nonemptyDomainQueries
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hvalid : ComputableInPolyTime (fun a : ℕ × List Bool => valid a.1 a.2)
      (encProd encUnary encBits) encBool)
    (hEmpty : ∀ n, valid n [] = false) :
    let real := fun adversary n => ProbComp.eval (prfRealGameOn valid family adversary n)
    let ideal := fun adversary n => ProbComp.eval (prfIdealGameOn valid outLen adversary n)
    Game.Indistinguishable real ideal (IsPrefixFreeOraclePPT valid outLen) ↔
      Game.Indistinguishable real ideal (fun adversary =>
        IsPrefixFreeOraclePPT valid outLen adversary ∧
          ∀ n, (adversary n []).QueriesSatisfy (fun q => valid n q.2 = true ∧ q.2 ≠ [])) := by
  intro real ideal
  refine ⟨fun h => h.of_admissible fun _ hA => hA.1, ?_⟩
  intro h adversary hA
  let guarded : OracleDistinguisher := fun n aux => ProbOracleComp.simulate
    (guardFunctionOracleQuery (valid n) id) (adversary n aux)
  have hguarded := hA.simulate_guard hvalid
  have hqueries (n : ℕ) :
      (guarded n []).QueriesSatisfy (fun q => valid n q.2 = true ∧ q.2 ≠ []) :=
    (hguarded.2 n []).mono fun q hq => ⟨hq, fun he => by simp [he, hEmpty n] at hq⟩
  refine negligible_of_le (h guarded ⟨hguarded.1, hqueries⟩) fun n => ?_
  have hreal : real guarded n = real adversary n := by
    simpa only [real, guarded, precomposeFunctionOracleQuery_id, id_eq] using
      (eval_prfRealGameOn_precomposition (valid := valid) (targetValid := valid)
        (encode := fun _ => id) (read := fun _ => id) (family := family) (n := n)
        (fun _ h => h) (fun _ _ _ _ => rfl) adversary).symm
  have hideal : ideal guarded n = ideal adversary n := by
    simpa only [ideal, guarded, precomposeFunctionOracleQuery_id] using
      (eval_prfIdealGameOn_injective_precomposition (valid := valid) (targetValid := valid)
        (encode := fun _ => id) (read := fun _ => id) (outLen := outLen) (n := n)
        (fun _ _ _ _ h => h) (fun _ h => h) (fun _ _ => rfl) adversary).symm
  rw [hreal, hideal]

end Cslib.Crypto
