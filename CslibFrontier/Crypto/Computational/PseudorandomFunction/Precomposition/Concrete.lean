/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Foundations.Data.BitString.Pad10Star
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of deterministic PRF precomposition

This module gives resource-indexed (`Game.IndistinguishableWithin`) concrete security transfers,
concrete-to-asymptotic bridges, and collision / prefix-extension breaks for deterministic PRF
precomposition (`CslibFrontier/Crypto/Computational/PseudorandomFunction/Precomposition.lean`),
following [BonehShoup2023], Sections 4.6 and 6.5–6.6.

## Main definitions

* `Cslib.Crypto.WithinOraclePPTQueries`: joint uniform strict `IsOraclePPT` and `q`-query concrete
  admissibility predicate for word-oracle distinguishers.
* `Cslib.Crypto.WithinPrefixFreeQueries`: joint `IsPrefixFreeOraclePPT` and `q`-query concrete
  admissibility predicate for prefix-free word-oracle distinguishers.
* `Cslib.Crypto.WithinPrefixFreeOnlyQueries`: query-bounded prefix-free admissibility without a
  computational runtime assumption.
* `Cslib.Crypto.precomposeDistinguisher`: explicit query-translating word-oracle reduction taking
  valid requests `x` to `encode n x` and answering invalid requests locally with `[]`.
* `Cslib.Crypto.twoQueryRelationDistinguisher`: explicit two-query distinguishing attack testing
  whether replies at `(x₀ n, x₁ n)` satisfy `y₁ == ext n y₀`.

## Main results

* `Cslib.Crypto.isQueryBounded_precomposeDistinguisher`,
  `Cslib.Crypto.isPrefixFreeOn_precomposeDistinguisher`,
  `Cslib.Crypto.isOraclePPT_precomposeDistinguisher`,
  `Cslib.Crypto.isPrefixFreeOraclePPT_precomposeDistinguisher`: query-budget, prefix-freeness, and
  uniform strict `IsOraclePPT` certificates for `precomposeDistinguisher`.
* `Cslib.Crypto.precompose_injective_indistinguishableWithin`,
  `Cslib.Crypto.precompose_injective_indistinguishableWithin_queries`,
  `Cslib.Crypto.precompose_injective_indistinguishableWithin_pptQueries`: concrete
  `Game.IndistinguishableWithin` transfers for injective domain precomposition over arbitrary
  `{Within}` classes and standard query predicates.
* `Cslib.Crypto.precompose_prefixFreeEncoding_indistinguishableWithin`,
  `Cslib.Crypto.precompose_prefixFreeEncoding_indistinguishableWithin_queries`,
  `Cslib.Crypto.precompose_prefixFreeEncoding_indistinguishableWithin_pptQueries`: concrete
  upgrades from prefix-free PRFs via deterministic prefix-free encodings.
* `Cslib.Crypto.toBitwise_indistinguishableWithin`,
  `Cslib.Crypto.toBitwise_indistinguishableWithin_queries`,
  `Cslib.Crypto.toBitwise_indistinguishableWithin_pptQueries`: concrete variable-length bitwise
  PRF transfers via `BitString.pad10star`.
* `Cslib.Crypto.precompose_indistinguishable_of_pptQueries`,
  `Cslib.Crypto.precompose_indistinguishable_of_prefixFreeWithin`: concrete-to-asymptotic recovery.
* `Cslib.Crypto.advantage_twoQueryCollision_precompose_eq`,
  `Cslib.Crypto.not_precompose_indistinguishableWithin_of_collision`,
  `Cslib.Crypto.not_precompose_indistinguishableWithin_of_extension`: concrete
  `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹` distinguishing breaks and `¬ Game.IndistinguishableWithin`
  refutations over arbitrary `{Within}` when precomposition collides or when `F` admits an
  extension relation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 4.6, 6.5, and 6.6.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Standard query-bounded concrete PRF predicates -/

/-- At parameter `n`, `A` is a uniform strict oracle-PPT distinguisher making at most `q`
external oracle queries on empty auxiliary input `[]`. -/
@[expose] def WithinOraclePPTQueries (n q : ℕ) (A : OracleDistinguisher) : Prop :=
  IsOraclePPT (Operation := Unit) encBool A ∧ (A n []).IsQueryBounded q

/-- At parameter `n`, `A` is a prefix-free uniform strict oracle-PPT distinguisher on
`(valid, outLen)` making at most `q` external oracle queries on `[]`. -/
@[expose] def WithinPrefixFreeQueries (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (n q : ℕ) (A : OracleDistinguisher) : Prop :=
  IsPrefixFreeOraclePPT valid outLen A ∧ (A n []).IsQueryBounded q

/-- At parameter `n`, `A` is prefix-free on `(valid n, outLen n)` and makes at most `q` queries
on `[]`, without assuming a polynomial-time Turing machine realization. -/
@[expose] def WithinPrefixFreeOnlyQueries (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (n q : ℕ) (A : OracleDistinguisher) : Prop :=
  IsPrefixFreeOn (valid n) (outLen n) (A n []) ∧ (A n []).IsQueryBounded q

/-! ### Query-translating precomposition reduction -/

/-- Explicit precomposition reduction: translates valid queries `x` of `A` into `encode n x` (taking
the first `outLen n` bits of the target oracle's reply), and answers invalid queries with `[]`
without querying the target oracle. -/
@[expose] noncomputable def precomposeDistinguisher (valid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (A : OracleDistinguisher) :
    OracleDistinguisher :=
  fun n aux =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        if valid n req.2 then List.take (outLen n) <$> ProbOracleComp.query ((), encode n req.2)
        else pure [])
      (A n aux)

/-- `precomposeDistinguisher` preserves every per-call external query bound `q`. -/
theorem isQueryBounded_precomposeDistinguisher (valid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (A : OracleDistinguisher)
    {n q : ℕ} {aux : List Bool} (hq : (A n aux).IsQueryBounded q) :
    (precomposeDistinguisher valid encode outLen A n aux).IsQueryBounded q := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) hq
  split_ifs
  · simpa only [OracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encode n req.2)
  · exact .pure _ 1

private theorem mem_wordQueryRunDist_precompose_valid
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool) (outLen n : ℕ)
    (oracle : List Bool → List Bool) (prog : WordOracleComp Unit Bool)
    {result : Bool × List (List Bool)}
    (hmem : result ∈ (wordQueryRunDist oracle
      (ProbOracleComp.simulate (fun req : Unit × List Bool =>
        if valid n req.2 then List.take outLen <$> ProbOracleComp.query ((), encode n req.2)
        else pure []) prog)).support) :
    ∀ x ∈ result.2, ∃ u, valid n u = true ∧ encode n u = x := by
  induction prog using ProbOracleComp.induction generalizing result with
  | pure a =>
    simp only [ProbOracleComp.simulate_pure, wordQueryRunDist_pure,
      PMF.mem_support_pure_iff] at hmem
    subst result
    intro _ hx
    cases hx
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      wordQueryRunDist_sample_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨c, _, hc⟩ := hmem
    exact ih c hc
  | query_bind req cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query] at hmem
    by_cases hv : valid n req.2 = true
    · simp only [hv, ↓reduceIte, bind_map_left, wordQueryRunDist_query_bind,
        PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨a, log⟩, hlog, rfl⟩ := hmem
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨req.2, hv, rfl⟩
      · exact ih _ hlog x hx
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, pure_bind] at hmem
      exact ih [] hmem

/-- When `encode n` is a prefix-free encoding of valid domain words, `precomposeDistinguisher`
issues only prefix-free valid queries on `targetValid n`, unconditionally for any adversary `A`. -/
theorem isPrefixFreeOn_precomposeDistinguisher (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (A : OracleDistinguisher)
    (n : ℕ) (aux : List Bool)
    (henc : PRF.IsPrefixFreeEncoding (fun q : {w // valid n w = true} => encode n q.val)) :
    IsPrefixFreeOn (targetValid n) (outLen n)
      (precomposeDistinguisher valid encode outLen A n aux) := by
  intro oracle _ _ result hmem x hx _ y hy _ hxy hpre
  obtain ⟨u, hu, rfl⟩ :=
    mem_wordQueryRunDist_precompose_valid valid encode (outLen n) n oracle (A n aux) hmem x hx
  obtain ⟨v, hv, rfl⟩ :=
    mem_wordQueryRunDist_precompose_valid valid encode (outLen n) n oracle (A n aux) hmem y hy
  have hne : (⟨u, hu⟩ : {w // valid n w = true}) ≠ ⟨v, hv⟩ := fun heq =>
    hxy (congrArg (fun p : {w // valid n w = true} => encode n p.val) heq)
  exact hne ((PRF.IsPrefixFreeEncoding.iff_forall_prefix.mp henc).2 ⟨u, hu⟩ ⟨v, hv⟩ hpre)

/-- Polynomial-time domain checking, encoding, and output width certify `precomposeDistinguisher`
as uniform strict `IsOraclePPT`. -/
theorem isOraclePPT_precomposeDistinguisher {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsOraclePPT (Operation := Unit) encBool A) :
    IsOraclePPT (Operation := Unit) encBool (precomposeDistinguisher valid encode outLen A) := by
  let inp := encProd encUnary encBits
  let callEnc := encProd inp (encProd (encFinEnum Unit) encBits)
  let handler : ℕ × List Bool → Unit × List Bool → WordOracleComp Unit (List Bool) :=
    fun a req => if valid a.1 req.2 then
      List.take (outLen a.1) <$> ProbOracleComp.query ((), encode a.1 req.2)
    else pure []
  have hhandler : IsOraclePPTOn callEnc encBits (fun pair => handler pair.1 pair.2) :=
    IsOraclePPTOn.ite
      (hvalid.comp (show ComputableInPolyTime (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        (p.1.1, p.2.2)) callEnc inp by dsimp only [callEnc, inp]; fun_prop))
      (IsOraclePPTOn.query_take ()
        (hencode.comp (show ComputableInPolyTime (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
          (p.1.1, p.2.2)) callEnc inp by dsimp only [callEnc, inp]; fun_prop))
        (houtLen.comp (show ComputableInPolyTime (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
          p.1.1) callEnc encUnary by dsimp only [callEnc, inp]; fun_prop)))
      ((ComputableInPolyTime.const ([] : List Bool)).isPPTOn.isOraclePPTOn)
  have hbound : ∀ a req reply, reply ∈ OracleComp.support (handler a req) →
      reply.length ≤ outLen a.1 := by
    intro a req reply hreply
    dsimp only [handler] at hreply
    split_ifs at hreply with hv
    · obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
      exact List.length_take_le _ _
    · rw [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hreply
      subst reply
      exact Nat.zero_le _
  have hres : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => outLen p.1.1)
      (encProd inp encBits) encUnary :=
    houtLen.comp (by dsimp only [inp]; fun_prop)
  have h := hA.on.interpret_preprocess_open' (operationEncoding := encFinEnum Unit)
    (handler := handler) (resources := fun a _ => outLen a.1)
    ComputableInPolyTime.id' hhandler hres hbound
  refine IsOraclePPTOn.isOraclePPT ?_
  convert h using 2 with a
  simp only [precomposeDistinguisher, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    handler]

/-- Combined `IsPrefixFreeOraclePPT` certificate for `precomposeDistinguisher`. -/
theorem isPrefixFreeOraclePPT_precomposeDistinguisher
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (henc : ∀ n, PRF.IsPrefixFreeEncoding (fun q : {w // valid n w = true} => encode n q.val))
    (hA : IsOraclePPT (Operation := Unit) encBool A) :
    IsPrefixFreeOraclePPT targetValid outLen (precomposeDistinguisher valid encode outLen A) :=
  ⟨isOraclePPT_precomposeDistinguisher hvalid hencode houtLen hA,
    fun n => isPrefixFreeOn_precomposeDistinguisher valid targetValid encode outLen A n [] (henc n)⟩

/-! ### Exact real- and ideal-game identities under domain precomposition -/

/-- Under domain inclusion and target output-length consistency, the real PRF game of a precomposed
family equals the target real PRF game of `precomposeDistinguisher`. -/
theorem eval_prfRealGameOn_precomposeDistinguisher
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool} (A : OracleDistinguisher) (n : ℕ)
    (htarget : ∀ q, valid n q = true → targetValid n (encode n q) = true)
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length) :
    ProbComp.eval (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n) =
      ProbComp.eval
        (prfRealGameOn targetValid F (precomposeDistinguisher valid encode outLen A) n) := by
  simp only [prfRealGameOn, precomposeDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hlen_key : key.length = n := BitString.length_of_mem_support_uniformList hkey
  simp only [ProbOracleComp.eval_run, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_interpret]
  congr 1
  funext q
  rcases q with k | ⟨⟨⟩, q⟩
  · exact (ProbComp.eval_unifFin k).symm
  · by_cases hv : valid n q = true
    · have htv : targetValid n (encode n q) = true := htarget q hv
      have hflen : (F key (encode n q)).length = outLen n :=
        (hwidth key (encode n q) (hlen_key.symm ▸ htv)).trans (congrArg outLen hlen_key)
      simp [OracleComp.sumHandler, prfOracleOn, hv, htv, hlen_key,
        List.take_of_length_le hflen.le]
    · simp [OracleComp.sumHandler, prfOracleOn, hv]

private def precomposeCacheAgree (valid : List Bool → Bool) (encode : List Bool → List Bool)
    (outLen : ℕ) (cacheA cacheB : List (List Bool × List Bool)) : Prop :=
  (∀ q, valid q = true → cacheB.lookup (encode q) = cacheA.lookup q) ∧
    (∀ q reply, cacheA.lookup q = some reply → reply.length ≤ outLen)

private theorem precomposeCacheAgree_cons
    {valid : List Bool → Bool} {encode : List Bool → List Bool} {outLen : ℕ}
    {cacheA cacheB : List (List Bool × List Bool)}
    (hinj : Set.InjOn encode {q | valid q = true})
    (hinv : precomposeCacheAgree valid encode outLen cacheA cacheB)
    {q : List Bool} (hq : valid q = true) {y : List Bool} (hy : y.length ≤ outLen) :
    precomposeCacheAgree valid encode outLen ((q, y) :: cacheA) ((encode q, y) :: cacheB) := by
  refine ⟨fun q' hq' => ?_, fun q' reply hlu => ?_⟩
  · by_cases hqq' : encode q' = encode q
    · have heq : q' = q := hinj hq' hq hqq'
      subst q'
      simp
    · have hne : q' ≠ q := fun he => hqq' (he ▸ rfl)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqq', beq_eq_false_iff_ne.mpr hne,
        hinv.1 q' hq']
  · simp only [List.lookup_cons] at hlu
    by_cases hqq' : q' = q
    · simp only [hqq', beq_self_eq_true, Option.some.injEq] at hlu
      exact hlu ▸ hy
    · simp only [beq_eq_false_iff_ne.mpr hqq'] at hlu
      exact hinv.2 q' reply hlu

private theorem eval_cachedRF_some {valid : List Bool → Bool} {outLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)} {reply : List Bool}
    (hv : valid q = true) (hlu : cache.lookup q = some reply) :
    ProbComp.eval (cachedRandomFunctionOracle valid outLen q cache) = PMF.pure (reply, cache) := by
  simp [cachedRandomFunctionOracle, cachedSamplerOracle, hv, memoize, hlu]

private theorem eval_cachedRF_none {valid : List Bool → Bool} {outLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)}
    (hv : valid q = true) (hlu : cache.lookup q = none) :
    ProbComp.eval (cachedRandomFunctionOracle valid outLen q cache) =
      (BitString.uniformList outLen).map fun y => (y, (q, y) :: cache) := by
  simp [cachedRandomFunctionOracle, cachedSamplerOracle, hv, memoize, hlu,
    BitString.eval_sampleList]

private theorem eval_cachedRF_invalid {valid : List Bool → Bool} {outLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)} (hv : valid q = false) :
    ProbComp.eval (cachedRandomFunctionOracle valid outLen q cache) = PMF.pure ([], cache) := by
  simp [cachedRandomFunctionOracle, cachedSamplerOracle, hv]

private theorem runWith_precomposeIdeal_eq
    {valid targetValid : List Bool → Bool} {encode : List Bool → List Bool} {outLen : ℕ}
    (htarget : ∀ q, valid q = true → targetValid (encode q) = true)
    (hinj : Set.InjOn encode {q | valid q = true}) :
    ∀ {α : Type} (prog : WordOracleComp Unit α)
      (cacheA cacheB : List (List Bool × List Bool)),
      precomposeCacheAgree valid encode outLen cacheA cacheB →
      (ProbOracleComp.runWith (fun req : Unit × List Bool => fun s =>
        ProbComp.eval (cachedRandomFunctionOracle valid outLen req.2 s)) prog cacheA).map Prod.fst =
      (ProbOracleComp.runWith (fun req : Unit × List Bool => fun s =>
        ProbComp.eval (cachedRandomFunctionOracle targetValid outLen req.2 s))
        (ProbOracleComp.simulate (fun req : Unit × List Bool =>
          if valid req.2 then
            List.take outLen <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                ((), encode req.2)
          else pure []) prog) cacheB).map Prod.fst := by
  intro α prog
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro cacheA cacheB _
    simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind k cont ih =>
    intro cacheA cacheB hinv
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_unifFin,
      PMF.map_bind, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun c => ih c cacheA cacheB hinv)
  | query_bind req cont ih =>
    intro cacheA cacheB hinv
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rcases req with ⟨⟨⟩, q⟩
    by_cases hv : valid q = true
    · have htv : targetValid (encode q) = true := htarget q hv
      have hlu := hinv.1 q hv
      cases hA : cacheA.lookup q with
      | some reply =>
        have hB : cacheB.lookup (encode q) = some reply := hlu.trans hA
        have hlen := hinv.2 q reply hA
        simp only [hv, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          eval_cachedRF_some hv hA, eval_cachedRF_some htv hB, PMF.pure_map, PMF.pure_bind,
          Prod.map_apply, id_eq, List.take_of_length_le hlen]
        exact ih reply cacheA cacheB hinv
      | none =>
        have hB : cacheB.lookup (encode q) = none := hlu.trans hA
        simp only [hv, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          eval_cachedRF_none hv hA, eval_cachedRF_none htv hB, PMF.bind_map, Function.comp_def,
          Prod.map_apply, id_eq]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
        have hlen := (BitString.length_of_mem_support_uniformList hy).le
        rw [List.take_of_length_le hlen]
        exact ih y ((q, y) :: cacheA) ((encode q, y) :: cacheB)
          (precomposeCacheAgree_cons hinj hinv hv hlen)
    · have hvf : valid q = false := Bool.eq_false_iff.mpr hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte, eval_cachedRF_invalid hvf,
        ProbOracleComp.runWith_pure, PMF.pure_bind]
      exact ih [] cacheA cacheB hinv

/-- When `encode n` maps `valid n`-queries injectively into `targetValid n`, the ideal game against
`A` equals the ideal game on `targetValid` against `precomposeDistinguisher`. -/
theorem eval_prfIdealGameOn_precomposeDistinguisher
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} (A : OracleDistinguisher) (n : ℕ)
    (htarget : ∀ q, valid n q = true → targetValid n (encode n q) = true)
    (hinj : Set.InjOn (encode n) {q | valid n q = true}) :
    ProbComp.eval (prfIdealGameOn valid outLen A n) =
      ProbComp.eval
        (prfIdealGameOn targetValid outLen (precomposeDistinguisher valid encode outLen A) n) := by
  simp only [prfIdealGameOn, precomposeDistinguisher, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  exact runWith_precomposeIdeal_eq htarget hinj (A n []) [] []
    ⟨fun _ _ => rfl, fun _ _ h => by simp at h⟩

/-! ### Concrete `IndistinguishableWithin` transfers -/

/-- **Concrete injective domain precomposition over arbitrary `{Within}`.** If `encode n` maps
`valid n` injectively into `targetValid n` and `precomposeDistinguisher` maps `TargetWithin`
adversaries into `SourceWithin` via `mapRes`, then concrete `(SourceWithin, ε)` security of `F` on
`targetValid` transfers cleanly to `fun k q => F k (encode k.length q)` on `valid` with error
`fun n r => ε n (mapRes n r)`. -/
theorem precompose_injective_indistinguishableWithin
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) SourceWithin ε)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (hinj : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (precomposeDistinguisher valid encode outLen A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  refine (Game.IndistinguishableWithin.of_reduction hF
    (precomposeDistinguisher valid encode outLen) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hmap fun n r A _ => ?_).mono fun _ _ => by simp
  rw [eval_prfRealGameOn_precomposeDistinguisher A n (htarget n) hwidth,
    eval_prfIdealGameOn_precomposeDistinguisher A n (htarget n) (hinj n), one_mul, add_zero]

/-- Pure query-bounded concrete injective precomposition (`Game.WithinQueries`, without any runtime
assumption). -/
theorem precompose_injective_indistinguishableWithin_queries
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) Game.WithinQueries ε)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (hinj : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      Game.WithinQueries ε :=
  precompose_injective_indistinguishableWithin hF htarget hinj hwidth (fun _ q => q)
    fun _ _ A hq => isQueryBounded_precomposeDistinguisher valid encode outLen A hq

/-- Computational query-bounded concrete injective precomposition (`WithinOraclePPTQueries`). -/
theorem precompose_injective_indistinguishableWithin_pptQueries
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) WithinOraclePPTQueries ε)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (hinj : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinOraclePPTQueries ε :=
  precompose_injective_indistinguishableWithin hF htarget hinj hwidth (fun _ q => q)
    fun _ _ _ ⟨hA, hq⟩ => ⟨isOraclePPT_precomposeDistinguisher hvalid hencode houtLen hA,
      isQueryBounded_precomposeDistinguisher valid encode outLen _ hq⟩

/-- **Concrete prefix-free-to-full PRF upgrade over arbitrary `{Within}`.** When `encode n` is a
prefix-free encoding on `valid n`, `precomposeDistinguisher` automatically issues prefix-free
queries on `targetValid n`, lifting concrete security of a prefix-free PRF `F` on `targetValid` to
a full PRF on `valid`. -/
theorem precompose_prefixFreeEncoding_indistinguishableWithin
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) SourceWithin ε)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (henc : ∀ n, PRF.IsPrefixFreeEncoding (fun q : {w // valid n w = true} => encode n q.val))
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (precomposeDistinguisher valid encode outLen A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      TargetWithin (fun n r => ε n (mapRes n r)) :=
  precompose_injective_indistinguishableWithin hF htarget
    (fun n x hx y hy heq =>
      congrArg Subtype.val ((henc n).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq))
    hwidth mapRes hmap

/-- Query-bounded prefix-free-to-full concrete PRF upgrade (`WithinPrefixFreeOnlyQueries` →
`Game.WithinQueries`), without any runtime assumption. -/
theorem precompose_prefixFreeEncoding_indistinguishableWithin_queries
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n))
      (WithinPrefixFreeOnlyQueries targetValid outLen) ε)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (henc : ∀ n, PRF.IsPrefixFreeEncoding (fun q : {w // valid n w = true} => encode n q.val))
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      Game.WithinQueries ε :=
  precompose_prefixFreeEncoding_indistinguishableWithin hF htarget henc hwidth (fun _ q => q)
    fun n _ A hq =>
      ⟨isPrefixFreeOn_precomposeDistinguisher valid targetValid encode outLen A n [] (henc n),
        isQueryBounded_precomposeDistinguisher valid encode outLen A hq⟩

/-- Computational prefix-free-to-full concrete PRF upgrade (`WithinPrefixFreeQueries` →
`WithinOraclePPTQueries`). -/
theorem precompose_prefixFreeEncoding_indistinguishableWithin_pptQueries
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n))
      (WithinPrefixFreeQueries targetValid outLen) ε)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (henc : ∀ n, PRF.IsPrefixFreeEncoding (fun q : {w // valid n w = true} => encode n q.val))
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinOraclePPTQueries ε :=
  precompose_prefixFreeEncoding_indistinguishableWithin hF htarget henc hwidth (fun _ q => q)
    fun _ _ A ⟨hA, hq⟩ =>
      ⟨isPrefixFreeOraclePPT_precomposeDistinguisher hvalid hencode houtLen henc hA,
        isQueryBounded_precomposeDistinguisher valid encode outLen A hq⟩

private theorem pad10star_targetValid {blockWidth maxBlocks : ℕ → ℕ} (n : ℕ) (q : List Bool)
    (hq : PRF.boundedBitWordValid blockWidth maxBlocks n q = true) :
    PRF.boundedBlockWordValid blockWidth (fun m => maxBlocks m + 1) n
      (BitString.pad10star (blockWidth n) q) = true := by
  simp only [PRF.boundedBitWordValid, decide_eq_true_eq] at hq
  rcases hq with ⟨hb, hqlen⟩
  simp only [PRF.boundedBlockWordValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    BitString.length_pad10star hb]
  refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _), Nat.mul_le_mul_right _ ?_⟩
  exact Nat.succ_le_succ (Nat.div_le_of_le_mul hqlen)

/-- **Concrete `toBitwise` transfer over arbitrary `{Within}`.** Concrete security of a
block-aligned PRF on `boundedBlockWordValid blockWidth (fun n => maxBlocks n + 1)` transfers to bit
strings in `boundedBitWordValid blockWidth maxBlocks` via `BitString.pad10star`. -/
theorem toBitwise_indistinguishableWithin
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {blockWidth maxBlocks outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBlockWordValid blockWidth fun m => maxBlocks m + 1) F B n))
      (fun B n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBlockWordValid blockWidth fun m => maxBlocks m + 1) outLen B n))
      SourceWithin ε)
    (hwidth : ∀ k q,
      PRF.boundedBlockWordValid blockWidth (fun m => maxBlocks m + 1) k.length q = true →
      (F k q).length = outLen k.length)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r)
        (precomposeDistinguisher (PRF.boundedBitWordValid blockWidth maxBlocks)
          (fun m => BitString.pad10star (blockWidth m)) outLen A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks)
          (fun k q => F k (BitString.pad10star (blockWidth k.length) q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks) outLen A n))
      TargetWithin (fun n r => ε n (mapRes n r)) :=
  precompose_injective_indistinguishableWithin hF pad10star_targetValid
    (fun n _ _ _ _ h => BitString.pad10star_injective (blockWidth n) h) hwidth mapRes hmap

/-- Pure query-bounded `toBitwise` transfer (`Game.WithinQueries`). -/
theorem toBitwise_indistinguishableWithin_queries
    {blockWidth maxBlocks outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBlockWordValid blockWidth fun m => maxBlocks m + 1) F B n))
      (fun B n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBlockWordValid blockWidth fun m => maxBlocks m + 1) outLen B n))
      Game.WithinQueries ε)
    (hwidth : ∀ k q,
      PRF.boundedBlockWordValid blockWidth (fun m => maxBlocks m + 1) k.length q = true →
      (F k q).length = outLen k.length) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks)
          (fun k q => F k (BitString.pad10star (blockWidth k.length) q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks) outLen A n))
      Game.WithinQueries ε :=
  toBitwise_indistinguishableWithin hF hwidth (fun _ q => q) fun _ _ A hq =>
    isQueryBounded_precomposeDistinguisher _ _ _ A hq

private theorem computableInPolyTime_boundedBitWordValid {blockWidth maxBlocks : ℕ → ℕ}
    (hblock : ComputableInPolyTime blockWidth encUnary encUnary)
    (hmax : ComputableInPolyTime maxBlocks encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => PRF.boundedBitWordValid blockWidth maxBlocks p.1 p.2)
      (encProd encUnary encBits) encBool := by
  dsimp only [PRF.boundedBitWordValid]
  fun_prop

private theorem computableInPolyTime_pad10star {blockWidth : ℕ → ℕ}
    (hblock : ComputableInPolyTime blockWidth encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => BitString.pad10star (blockWidth p.1) p.2)
      (encProd encUnary encBits) encBits := by
  dsimp only [BitString.pad10star]
  fun_prop

/-- Computational query-bounded `toBitwise` transfer (`WithinOraclePPTQueries`). -/
theorem toBitwise_indistinguishableWithin_pptQueries
    {blockWidth maxBlocks outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBlockWordValid blockWidth fun m => maxBlocks m + 1) F B n))
      (fun B n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBlockWordValid blockWidth fun m => maxBlocks m + 1) outLen B n))
      WithinOraclePPTQueries ε)
    (hblock : ComputableInPolyTime blockWidth encUnary encUnary)
    (hmax : ComputableInPolyTime maxBlocks encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hwidth : ∀ k q,
      PRF.boundedBlockWordValid blockWidth (fun m => maxBlocks m + 1) k.length q = true →
      (F k q).length = outLen k.length) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks)
          (fun k q => F k (BitString.pad10star (blockWidth k.length) q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks) outLen A n))
      WithinOraclePPTQueries ε :=
  toBitwise_indistinguishableWithin hF hwidth (fun _ q => q) fun _ _ A ⟨hA, hq⟩ =>
    ⟨isOraclePPT_precomposeDistinguisher (computableInPolyTime_boundedBitWordValid hblock hmax)
        (computableInPolyTime_pad10star hblock) houtLen hA,
      isQueryBounded_precomposeDistinguisher _ _ _ A hq⟩

/-! ### Concrete-to-asymptotic recovery bridges -/

/-- Recover asymptotic `Game.Indistinguishable` against `IsOraclePPT encBool` from any concrete
`WithinOraclePPTQueries` bound whose error is negligible along polynomially bounded query
schedules. -/
theorem precompose_indistinguishable_of_pptQueries
    {game1 game2 : OracleDistinguisher → ℕ → Game} {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin game1 game2 WithinOraclePPTQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    Game.Indistinguishable game1 game2 (IsOraclePPT encBool) := by
  refine h.indistinguishable PolynomiallyBounded (fun A hA => ?_) hneg
  obtain ⟨Q, _, hpoly, hbounds⟩ := hA.exists_computable_queryBound
  exact ⟨Q, hpoly, fun n => ⟨hA, by simpa using (hbounds n []).1⟩⟩

/-- Concrete prefix-free PRF security (`WithinPrefixFreeQueries`) plus prefix-free precomposition
yields asymptotic `Game.Indistinguishable` for the precomposed PRF against `IsOraclePPT`. -/
theorem precompose_indistinguishable_of_prefixFreeWithin
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n))
      (WithinPrefixFreeQueries targetValid outLen) ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n)))
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (henc : ∀ n, PRF.IsPrefixFreeEncoding (fun q : {w // valid n w = true} => encode n q.val))
    (hwidth : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      (IsOraclePPT encBool) :=
  precompose_indistinguishable_of_pptQueries
    (precompose_prefixFreeEncoding_indistinguishableWithin_pptQueries
      hF hvalid hencode houtLen htarget henc hwidth)
    hneg

/-! ### Non-injective collision and prefix-extension breaks -/

/-- Explicit two-query distinguisher: queries `x₀ n` and `x₁ n`, truncating both replies to
`outLen n` bits, and outputs `y₁ == ext n y₀`. Taking `ext := fun _ y => y` gives an equality
collision distinguisher. -/
@[expose] noncomputable def twoQueryRelationDistinguisher (outLen : ℕ → ℕ)
    (x₀ x₁ : ℕ → List Bool) (ext : ℕ → List Bool → List Bool) : OracleDistinguisher :=
  fun n _ => do
    let y₀ ← List.take (outLen n) <$> ProbOracleComp.query ((), x₀ n)
    let y₁ ← List.take (outLen n) <$> ProbOracleComp.query ((), x₁ n)
    return (y₁ == ext n y₀)

/-- `twoQueryRelationDistinguisher` always makes at most `2` oracle queries. -/
theorem isQueryBounded_twoQueryRelationDistinguisher (outLen : ℕ → ℕ)
    (x₀ x₁ : ℕ → List Bool) (ext : ℕ → List Bool → List Bool) (n : ℕ) (aux : List Bool) :
    (twoQueryRelationDistinguisher outLen x₀ x₁ ext n aux).IsQueryBounded 2 := by
  have h1 : ∀ _y₀ : List Bool, (List.take (outLen n) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), x₁ n)).IsQueryBounded 1 :=
    fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), x₀ n))).bind fun y₀ => (h1 y₀).bind fun _ => .pure _ 0).mono (by decide)

/-- Polynomial-time bounds on `outLen`, `x₀`, `x₁`, and `ext` certify
`twoQueryRelationDistinguisher` as uniform strict `IsOraclePPT`. -/
theorem isOraclePPT_twoQueryRelationDistinguisher {outLen : ℕ → ℕ}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hx₁ : ComputableInPolyTime x₁ encUnary encBits)
    (hext : ComputableInPolyTime (fun p : ℕ × List Bool => ext p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsOraclePPT (Operation := Unit) encBool (twoQueryRelationDistinguisher outLen x₀ x₁ ext) := by
  refine IsOraclePPTOn.isOraclePPT ?_
  change IsOraclePPTOn (encProd encUnary encBits) encBool
    (fun p : ℕ × List Bool => do
      let y₀ ← List.take (outLen p.1) <$> ProbOracleComp.query ((), x₀ p.1)
      let y₁ ← List.take (outLen p.1) <$> ProbOracleComp.query ((), x₁ p.1)
      return (y₁ == ext p.1 y₀))
  ppt

private theorem eval_ideal_twoQueryRelation_apply_true
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {x₀ x₁ : ℕ → List Bool}
    {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n) :
    ProbComp.eval
        (prfIdealGameOn valid outLen (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true =
      (BitString.uniformList (outLen n)).bind
        (fun y₀ => (BitString.uniformList (outLen n)).map fun y₁ => y₁ == ext n y₀) true := by
  simp only [prfIdealGameOn, twoQueryRelationDistinguisher, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, cachedRandomFunctionOracle, cachedSamplerOracle, hv₀, hv₁,
    memoize, List.lookup_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, pmf_norm, Function.comp_def, Prod.map_apply, id_eq, List.lookup_cons,
    beq_eq_false_iff_ne.mpr hne.symm]
  refine congrArg (· true) (Probability.PMF.bind_congr_on_support _ _ _ fun y₀ hy₀ =>
    PMF.map_congr_on_support _ _ _ fun y₁ hy₁ => ?_)
  rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hy₀).le,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hy₁).le]

/-- In the ideal PRF game, `twoQueryRelationDistinguisher` accepts with probability at most
`2 ^ (-(outLen n))` on any two distinct valid queries. -/
theorem eval_ideal_twoQueryRelation_true_le
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {x₀ x₁ : ℕ → List Bool}
    {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n) :
    ProbComp.eval
        (prfIdealGameOn valid outLen (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true ≤
      ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by
  rw [eval_ideal_twoQueryRelation_apply_true hv₀ hv₁ hne, PMF.bind_apply]
  calc ∑' y₀ : List Bool, BitString.uniformList (outLen n) y₀ *
        ((BitString.uniformList (outLen n)).map fun y₁ => y₁ == ext n y₀) true
      = ∑' y₀ : List Bool, BitString.uniformList (outLen n) y₀ *
          BitString.uniformList (outLen n) (ext n y₀) := by
        refine tsum_congr fun y₀ => congrArg _ ?_
        rw [PMF.map_apply, tsum_eq_single (ext n y₀) fun y hy => by simp [hy]]
        simp
    _ ≤ ∑' y₀ : List Bool, BitString.uniformList (outLen n) y₀ * ((2 : ℝ≥0∞) ^ outLen n)⁻¹ :=
        tsum_le_tsum fun y₀ => mul_le_mul_right (by
          simpa only [one_div] using BitString.uniformList_apply_le (outLen n) (ext n y₀)) _
    _ = ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- In the ideal PRF game, `twoQueryRelationDistinguisher` with equality relation
`ext := fun _ y => y` accepts with probability exactly `2 ^ (-(outLen n))` on any two distinct
valid queries. -/
theorem eval_ideal_twoQueryCollision_true_eq
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {x₀ x₁ : ℕ → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n) :
    ProbComp.eval (prfIdealGameOn valid outLen
        (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n) true =
      ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by
  refine le_antisymm (eval_ideal_twoQueryRelation_true_le hv₀ hv₁ hne) (le_of_eq ?_)
  rw [eval_ideal_twoQueryRelation_apply_true hv₀ hv₁ hne, PMF.bind_apply]
  have hsingle (y₀ : List Bool) (hy₀ : y₀ ∈ (BitString.uniformList (outLen n)).support) :
      ((BitString.uniformList (outLen n)).map fun y₁ => y₁ == y₀) true =
        ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single y₀ (fun y hy => by simp [hy])]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hlen : y₀.length = outLen n := BitString.length_of_mem_support_uniformList hy₀
    have hcard : (Finset.univ.filter fun r : Fin (outLen n) → Bool => List.ofFn r = y₀).card =
        1 := by
      refine Finset.card_eq_one.mpr ⟨fun i => y₀[i.val]'(hlen.symm ▸ i.isLt), ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
      · have hget : (List.ofFn r)[i.val] = y₀[i.val]'(hlen.symm ▸ i.isLt) := by simp [h]
        simpa using hget
      · subst h
        refine List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
    simpa [PMF.map_id, hcard, div_eq_mul_inv] using
      BitString.uniformList_map_apply id (outLen n) y₀
  calc ((2 : ℝ≥0∞) ^ outLen n)⁻¹
      = ∑' y₀, BitString.uniformList (outLen n) y₀ * ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = ∑' y₀, BitString.uniformList (outLen n) y₀ *
          ((BitString.uniformList (outLen n)).map fun y₁ => y₁ == y₀) true := by
        refine tsum_congr fun y₀ => ?_
        by_cases hy₀ : y₀ ∈ (BitString.uniformList (outLen n)).support
        · rw [hsingle y₀ hy₀]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hy₀, zero_mul, zero_mul]

private theorem eval_real_twoQueryRelation_true_eq
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {G : List Bool → List Bool → List Bool}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true)
    (hlen : ∀ k, k.length = n → (G k (x₀ n)).length ≤ outLen n ∧ (G k (x₁ n)).length ≤ outLen n)
    (hrel : ∀ k, k.length = n → G k (x₁ n) = ext n (G k (x₀ n))) :
    ProbComp.eval
        (prfRealGameOn valid G (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true = 1 := by
  simp only [prfRealGameOn, twoQueryRelationDistinguisher, ProbComp.eval_bind,
    ProbOracleComp.eval_run, prfOracleOn, BitString.eval_sampleList, PMF.bind_apply,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure]
  calc ∑' k, BitString.uniformList n k * _
      = ∑' k, BitString.uniformList n k := tsum_congr fun k => by
        by_cases hk : k ∈ (BitString.uniformList n).support
        · have hklen := BitString.length_of_mem_support_uniformList hk
          have ⟨hl₀, hl₁⟩ := hlen k hklen
          have hl₁' : (ext n (G k (x₀ n))).length ≤ outLen n := hrel k hklen ▸ hl₁
          simp [hv₀, hv₁, List.take_of_length_le hl₀, List.take_of_length_le hl₁',
            hrel k hklen]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul]
    _ = 1 := PMF.tsum_coe _

/-- Any real PRF-like game `realGame` accepting `twoQueryRelationDistinguisher outLen x₀ x₁ ext`
with probability at least `p` on distinct valid queries `(x₀ n, x₁ n)` achieves distinguishing
advantage at least `p - ((2 : ℝ≥0) ^ outLen n)⁻¹` against `prfIdealGameOn valid outLen`. -/
theorem twoQueryRelation_advantage_ge_of_eval_ge
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {realGame : OracleDistinguisher → ℕ → ProbComp Bool}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {p : ℝ≥0} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hreal : (p : ℝ≥0∞) ≤
      ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true) :
    p - ((2 : ℝ≥0) ^ outLen n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n))
        (ProbComp.eval (prfIdealGameOn valid outLen
          (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) := by
  have hreal_nn : p ≤ Game.succProbability
      (ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact hreal
  have hideal_nn : Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) ≤ ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    simpa using eval_ideal_twoQueryRelation_true_le hv₀ hv₁ hne
  rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_sub_def]
  have hr : (p : ℝ) ≤ Game.succProbability
      (ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) := hreal_nn
  have hi : (Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) : ℝ) ≤
      (((2 : ℝ≥0) ^ outLen n)⁻¹ : ℝ≥0) := hideal_nn
  exact max_le (le_trans (by linarith) (le_abs_self _)) (abs_nonneg _)

/-- If `y₁ = ext n y₀` holds identically on `prfRealGameOn valid G` at distinct valid inputs
`(x₀ n, x₁ n)`, then `twoQueryRelationDistinguisher` achieves concrete distinguishing advantage at
least `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹` (`≥ 1 / 2` whenever `1 ≤ outLen n`). -/
theorem twoQueryRelation_advantage_ge
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {G : List Bool → List Bool → List Bool}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hlen : ∀ k, k.length = n → (G k (x₀ n)).length ≤ outLen n ∧ (G k (x₁ n)).length ≤ outLen n)
    (hrel : ∀ k, k.length = n → G k (x₁ n) = ext n (G k (x₀ n))) :
    1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (prfRealGameOn valid G (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n))
        (ProbComp.eval (prfIdealGameOn valid outLen
          (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) :=
  twoQueryRelation_advantage_ge_of_eval_ge hv₀ hv₁ hne
    (by rw [eval_real_twoQueryRelation_true_eq hv₀ hv₁ hlen hrel]; simp)

/-- Exact concrete collision break (`1 - ((2 : ℝ≥0) ^ outLen n)⁻¹`) when precomposition loses
injectivity (`encode n (x₀ n) = encode n (x₁ n)` for distinct valid `x₀ n ≠ x₁ n`). -/
theorem advantage_twoQueryCollision_precompose_eq
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {x₀ x₁ : ℕ → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hcoll : encode n (x₀ n) = encode n (x₁ n))
    (hlen : ∀ k, k.length = n → (F k (encode n (x₀ n))).length ≤ outLen n) :
    Game.advantage
        (ProbComp.eval (prfRealGameOn valid (fun k q => F k (encode k.length q))
          (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n))
        (ProbComp.eval (prfIdealGameOn valid outLen
          (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n)) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hreal_nn : Game.succProbability (ProbComp.eval (prfRealGameOn valid
      (fun k q => F k (encode k.length q))
      (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n)) = 1 := by
    rw [Game.succProbability, eval_real_twoQueryRelation_true_eq hv₀ hv₁
      (fun k hk => ⟨by simpa only [hk] using hlen k hk,
        by simpa only [hk, hcoll] using hlen k hk⟩)
      (fun k hk => by simp only [hk, hcoll])]
    rfl
  have hideal_nn : Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n)) =
      ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
    rw [Game.succProbability, eval_ideal_twoQueryCollision_true_eq hv₀ hv₁ hne]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  rw [← NNReal.coe_inj, Game.coe_advantage, hreal_nn, hideal_nn, NNReal.coe_sub_def,
    abs_of_nonneg (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))),
    max_eq_left (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))))]

/-- **Non-injective precomposition refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing the `2`-query collision distinguisher whenever `ε n r` lies
below `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹` (in particular whenever `1 ≤ outLen n` and `ε n r < 1/2`). -/
theorem not_precompose_indistinguishableWithin_of_collision
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → Resource → ℝ≥0} {x₀ x₁ : ℕ → List Bool} {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hcoll : encode n (x₀ n) = encode n (x₁ n))
    (hlen : ∀ k, k.length = n → (F k (encode n (x₀ n))).length ≤ outLen n)
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)))
    (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prfRealGameOn valid (fun k q => F k (encode k.length q)) A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε := by
  intro hind
  have hle := hind n r _ hw
  have hge := (advantage_twoQueryCollision_precompose_eq (valid := valid) (encode := encode)
    (outLen := outLen) (F := F) hv₀ hv₁ hne hcoll hlen).ge
  exact not_lt_of_ge (hge.trans hle) hlt

/-- **Prefix/relation-extension break refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing the `2`-query extension distinguisher whenever `F k (encode ...)`
satisfies `ext n` between two distinct valid inputs and `ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹`. -/
theorem not_precompose_indistinguishableWithin_of_extension
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → Resource → ℝ≥0} {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool}
    {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hlen : ∀ k, k.length = n →
      (F k (encode n (x₀ n))).length ≤ outLen n ∧ (F k (encode n (x₁ n))).length ≤ outLen n)
    (hext : ∀ k, k.length = n → F k (encode n (x₁ n)) = ext n (F k (encode n (x₀ n))))
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ ext))
    (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prfRealGameOn valid (fun k q => F k (encode k.length q)) A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε := by
  intro hind
  have hle := hind n r _ hw
  have hge := twoQueryRelation_advantage_ge (valid := valid) (outLen := outLen)
    (G := fun k q => F k (encode k.length q)) (x₀ := x₀) (x₁ := x₁) (ext := ext)
    hv₀ hv₁ hne (fun k hk => by simpa only [hk] using hlen k hk)
    (fun k hk => by simpa only [hk] using hext k hk)
  exact not_lt_of_ge (hge.trans hle) hlt

end Cslib.Crypto
