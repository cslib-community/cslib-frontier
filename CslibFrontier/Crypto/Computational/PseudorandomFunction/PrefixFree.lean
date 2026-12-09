/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Prefix-free word-oracle distinguishers

This module records word-oracle queries and expresses prefix-free admissibility against
deterministic oracles of the declared reply width. Invalid queries are ignored by the prefix
condition, and repeated identical valid queries are allowed.

To apply [BonehShoup2023], Definition 4.5 (printed p. 152), one must also show that every query
is nonempty and belongs to the PRF input domain.

## Main definitions

* `Cslib.Crypto.wordQueryRunDist`: the law of the output and chronological query log.
* `Cslib.Crypto.guardWordOracleQuery`: forward accepted requests and process their replies.
* `Cslib.Crypto.IsPrefixFreeOraclePPT`: strict oracle-PPT distinguishers with prefix-free queries.
* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn`: security against that class of distinguishers.

## Main results

* `Cslib.Crypto.wordQueryRunDist_simulate_guard`: guarding calls filters the chronological trace.
* `Cslib.Crypto.isOraclePPT_simulate_guardWordOracleQuery`: a guard that reads capped replies
  preserves strict oracle PPT.
* `Cslib.Crypto.IsPrefixFreeOraclePPT.simulate_guard`: preserve uniform prefix-free admissibility
  and restrict every forwarded query to the input domain.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Definition 4.5, printed p. 152.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- A query list is prefix-free on `valid` when no valid query is a prefix of a distinct valid query
([BonehShoup2023], Section 4.6.1, Definition 4.5, printed p. 152). Repeated identical queries are
allowed. -/
@[expose]
def WordPrefixFree (valid : List Bool → Bool) (queries : List (List Bool)) : Prop :=
  ∀ x ∈ queries, valid x = true → ∀ y ∈ queries, valid y = true → x ≠ y → ¬ x.IsPrefix y

/-- Distribution of `(output, query_log)` pairs when `program` interacts with a deterministic word
oracle `oracle`, recording word requests in chronological order. -/
@[expose]
noncomputable def wordQueryRunDist {α : Type} (oracle : List Bool → List Bool) :
    WordOracleComp Unit α → PMF (α × List (List Bool))
  | .pure a => PMF.pure (a, [])
  | .liftBind (.inl k) cont =>
    (ProbComp.unifOracle k).bind fun c => wordQueryRunDist oracle (cont c)
  | .liftBind (.inr request) cont =>
    (wordQueryRunDist oracle (cont (oracle request.2))).map fun (a, log) =>
      (a, request.2 :: log)

/-- Returning a value records no external queries. -/
@[simp] theorem wordQueryRunDist_pure {α : Type} (oracle : List Bool → List Bool) (a : α) :
    wordQueryRunDist oracle (pure a) = PMF.pure (a, []) :=
  rfl

/-- A private sample affects the continuation but contributes no external query to the log. -/
theorem wordQueryRunDist_sample_bind {α β : Type} (oracle : List Bool → List Bool)
    (sampler : ProbComp α) (next : α → WordOracleComp Unit β) :
    wordQueryRunDist oracle (do
      let a ← ProbOracleComp.sample sampler
      next a) =
      (ProbComp.eval sampler).bind (fun a => wordQueryRunDist oracle (next a)) := by
  induction sampler with
  | pure a => simp [ProbOracleComp.sample_pure, ProbComp.eval_pure]
  | liftBind k cont ih =>
    change (ProbComp.unifOracle k).bind
      (fun c => wordQueryRunDist oracle (ProbOracleComp.sample (cont c) >>= next)) =
      ((ProbComp.unifOracle k).bind (fun c => ProbComp.eval (cont c))).bind
        (fun a => wordQueryRunDist oracle (next a))
    simp only [PMF.bind_bind, ih]

/-- An external word query adds its request to the front of the continuation's log. -/
theorem wordQueryRunDist_query_bind {α : Type} (oracle : List Bool → List Bool)
    (word : List Bool) (next : List Bool → WordOracleComp Unit α) :
    wordQueryRunDist oracle (do
      let reply ← ProbOracleComp.query ((), word)
      next reply) =
      (wordQueryRunDist oracle (next (oracle word))).map
        (fun (a, log) => (a, word :: log)) :=
  rfl

/-- Forward an accepted word request and process the reply. Answer a rejected word with `[]`
without querying the external oracle. -/
@[expose] def guardWordOracleQuery (valid : List Bool → Bool) (read : List Bool → List Bool)
    (req : Unit × List Bool) : WordOracleComp Unit (List Bool) :=
  if valid req.2 then read <$> ProbOracleComp.query req else pure []

/-- A guarded handler only forwards accepted requests. -/
theorem queriesSatisfy_guardWordOracleQuery (valid : List Bool → Bool)
    (read : List Bool → List Bool) (req : Unit × List Bool) :
    (guardWordOracleQuery valid read req).QueriesSatisfy (fun q => valid q.2 = true) := by
  unfold guardWordOracleQuery
  split
  next h =>
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query h)
  next => exact OracleComp.QueriesSatisfy.pure []

/-- Guarding requests preserves the output law against the corresponding guarded oracle.
The forwarded requests are exactly the accepted words of the original log, in order. -/
theorem wordQueryRunDist_simulate_guard {α : Type} (valid : List Bool → Bool)
    (read oracle : List Bool → List Bool) (program : WordOracleComp Unit α) :
    wordQueryRunDist oracle (ProbOracleComp.simulate (guardWordOracleQuery valid read) program) =
      (wordQueryRunDist (fun word => if valid word then read (oracle word) else []) program).map
        (fun (output, log) => (output, log.filter valid)) := by
  induction program with
  | pure a => simp [ProbOracleComp.simulate_pure, wordQueryRunDist_pure]
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change wordQueryRunDist oracle (ProbOracleComp.simulate _
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) = _
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        wordQueryRunDist_sample_bind, ProbComp.eval_unifFin, wordQueryRunDist,
        PMF.map_bind, ProbComp.unifOracle, ih]
    | inr req =>
      obtain ⟨⟨⟩, word⟩ := req
      change wordQueryRunDist oracle (ProbOracleComp.simulate _
        ((ProbOracleComp.query ((), word) : WordOracleComp Unit (List Bool)) >>= cont)) = _
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, guardWordOracleQuery]
      by_cases h : valid word = true
      · simp only [h, ite_true, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
          wordQueryRunDist_query_bind, wordQueryRunDist, ih, PMF.map_comp, List.filter_cons]
      · simp [h, wordQueryRunDist, ih, PMF.map_comp, Function.comp_def]

/-- Filtering word requests and reading at most the scheduled reply cap preserves strict
uniform oracle PPT, even when the external oracle returns arbitrarily long replies. -/
theorem isOraclePPT_simulate_guardWordOracleQuery {result : Type} {output : result ↪ List Bool}
    {program : ℕ → List Bool → WordOracleComp Unit result} (hprogram : IsOraclePPT output program)
    {valid : ℕ → List Bool → Bool} {cap : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun a : ℕ × List Bool => valid a.1 a.2)
      (encProd encUnary encBits) encBool)
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsOraclePPT output (fun n aux => ProbOracleComp.simulate
      (guardWordOracleQuery (valid n) (List.take (cap n))) (program n aux)) := by
  simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact hprogram.interpret_wordGuard hvalid
    (IsOraclePPTOn.query_take () (ComputableInPolyTime.snd encUnary encBits)
      (hcap.comp (ComputableInPolyTime.fst encUnary encBits))) (fun _ _ => rfl)

/-- Forgetting the query log gives the ordinary run against the deterministic oracle. -/
theorem map_fst_wordQueryRunDist {α : Type} (oracle : List Bool → List Bool)
    (program : WordOracleComp Unit α) :
    (wordQueryRunDist oracle program).map Prod.fst =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun req => PMF.pure (oracle req.2))) program := by
  induction program with
  | pure a => simp [wordQueryRunDist, OracleComp.interpret, PFunctor.FreeM.liftM]
  | liftBind op cont ih =>
    cases op with
    | inl k => simp only [wordQueryRunDist, PMF.map_bind, ih]; rfl
    | inr req =>
      simp only [wordQueryRunDist, PMF.map_comp, Function.comp_def, ih]
      exact (PMF.pure_bind _ fun reply => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (oracle q.2)))
        (cont reply)).symm

/-- The probability of a particular output and query log depends only on how the oracle answers
the queries in that log, even when further queries depend on earlier replies. -/
theorem wordQueryRunDist_apply_eq_of_agree {α : Type} {oracle oracle' : List Bool → List Bool}
    (program : WordOracleComp Unit α) (result : α × List (List Bool))
    (hagree : ∀ query ∈ result.2, oracle query = oracle' query) :
    wordQueryRunDist oracle program result = wordQueryRunDist oracle' program result := by
  classical
  induction program generalizing result with
  | pure a => rfl
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      simp only [wordQueryRunDist, PMF.bind_apply]
      exact tsum_congr fun coin =>
        congrArg ((ProbComp.unifOracle k coin) * ·) (ih coin result hagree)
    | inr req =>
      simp only [wordQueryRunDist, PMF.map_apply]
      apply tsum_congr
      rintro ⟨answer, log⟩
      by_cases heq : result = (answer, req.2 :: log)
      · subst result
        simp only [↓reduceIte]
        rw [hagree req.2 (List.mem_cons_self ..)]
        exact ih (oracle' req.2) (answer, log) (fun q hq =>
          hagree q (List.mem_cons_of_mem _ hq))
      · simp [heq]

/-- Querying a fixed list of words records exactly that list. Against a deterministic oracle,
processing the replies and then returning a value is also deterministic. -/
theorem wordQueryRunDist_mapM_query_pure {α β : Type} (oracle : List Bool → List Bool)
    (queries : List (List Bool)) (read : List Bool → β) (finish : List β → α) :
    wordQueryRunDist oracle (do
      let replies ← queries.mapM fun word => read <$> ProbOracleComp.query ((), word)
      return finish replies) =
    PMF.pure (finish (queries.map (read ∘ oracle)), queries) := by
  induction queries generalizing finish with
  | nil => simp only [List.mapM_nil, pure_bind, List.map_nil, wordQueryRunDist_pure]
  | cons query queries ih =>
    have htail := ih (fun replies => finish (read (oracle query) :: replies))
    simp only [map_eq_bind_pure_comp, Function.comp_def] at htail
    simp only [List.mapM_cons, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def, wordQueryRunDist_query_bind, htail, PMF.pure_map, List.map_cons]

/-- Every word in a supported query log satisfies a structural predicate on the program's
external queries. -/
theorem mem_wordQueryRunDist_of_queriesSatisfy {α : Type} {p : Unit × List Bool → Prop}
    (oracle : List Bool → List Bool) {program : WordOracleComp Unit α}
    (hp : program.QueriesSatisfy p) {result : α × List (List Bool)}
    (hmem : result ∈ (wordQueryRunDist oracle program).support) {word : List Bool}
    (hw : word ∈ result.2) : p ((), word) := by
  induction program generalizing result with
  | pure a =>
    simp only [wordQueryRunDist, PMF.mem_support_pure_iff] at hmem
    subst result
    cases hw
  | liftBind op cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    cases op with
    | inl k =>
      simp only [wordQueryRunDist, PMF.mem_support_bind_iff] at hmem
      obtain ⟨c, _, hc⟩ := hmem
      exact ih c (hcont c) hc hw
    | inr request =>
      simp only [wordQueryRunDist, PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨a, log⟩, hlog, rfl⟩ := hmem
      rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨⟨⟩, request⟩ := request
        exact hq
      · exact ih _ (hcont _) hlog hw

/-- `IsPrefixFreeOn valid outLen program` holds when, against every deterministic word oracle that
maps valid words to `outLen`-bit replies and invalid words to `[]`, every supported query log of
`program` satisfies `WordPrefixFree valid`. This is the domain-relative prefix condition from
[BonehShoup2023], Definition 4.5 (printed p. 152), which additionally requires every query to be
nonempty and in the input domain. -/
@[expose]
def IsPrefixFreeOn {α : Type} (valid : List Bool → Bool) (outLen : ℕ)
    (program : WordOracleComp Unit α) : Prop :=
  ∀ oracle : List Bool → List Bool,
    (∀ w, valid w = false → oracle w = []) →
    (∀ w, valid w = true → (oracle w).length = outLen) →
    ∀ result ∈ (wordQueryRunDist oracle program).support,
      WordPrefixFree valid result.2

private theorem IsPrefixFreeOn.simulate_guard {α : Type} {valid : List Bool → Bool}
    {outLen : ℕ} {program : WordOracleComp Unit α}
    (hprefix : IsPrefixFreeOn valid outLen program) :
    IsPrefixFreeOn valid outLen
      (ProbOracleComp.simulate (guardWordOracleQuery valid id) program) := by
  intro oracle hbad hwidth result hresult
  rw [wordQueryRunDist_simulate_guard] at hresult
  have horacle : (fun word => if valid word then id (oracle word) else []) = oracle := by
    funext word
    by_cases hw : valid word = true
    · simp [hw]
    · simp [hw, hbad word (Bool.eq_false_iff.mpr hw)]
  rw [horacle] at hresult
  obtain ⟨⟨output, log⟩, hlog, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hresult
  intro x hx hvalidX y hy hvalidY
  exact hprefix oracle hbad hwidth (output, log) hlog x (List.mem_filter.mp hx).1 hvalidX
    y (List.mem_filter.mp hy).1 hvalidY

/-- Uniform strict oracle-PPT distinguishers whose queries are prefix-free on `valid n` with
`outLen n`-bit valid replies at every security parameter `n`, in the sense of `IsPrefixFreeOn`. -/
@[expose]
def IsPrefixFreeOraclePPT (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) : Prop :=
  IsOraclePPT encBool adversary ∧ ∀ n, IsPrefixFreeOn (valid n) (outLen n) (adversary n [])

/-- Guard a uniform domain-relative prefix-free adversary. The wrapper retains its strict
oracle-PPT and prefix-free certificates and forwards only in-domain requests at any auxiliary
input. It returns the full reply to accepted requests. -/
theorem IsPrefixFreeOraclePPT.simulate_guard {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {adversary : OracleDistinguisher} (hA : IsPrefixFreeOraclePPT valid outLen adversary)
    (hvalid : ComputableInPolyTime (fun a : ℕ × List Bool => valid a.1 a.2)
      (encProd encUnary encBits) encBool) :
    let guarded : OracleDistinguisher := fun n aux => ProbOracleComp.simulate
      (guardWordOracleQuery (valid n) id) (adversary n aux)
    IsPrefixFreeOraclePPT valid outLen guarded ∧ ∀ n aux,
      (guarded n aux).QueriesSatisfy (fun q => valid n q.2 = true) := by
  refine ⟨⟨?_, fun n => (hA.2 n).simulate_guard⟩, fun n aux => ?_⟩
  · have hproj : ComputableInPolyTime
        (fun a : (ℕ × List Bool) × (Unit × List Bool) => (a.1.1, a.2.2))
        (encProd (encProd encUnary encBits) (encProd encUnit encBits))
        (encProd encUnary encBits) := by fun_prop
    have h := hA.1.on.simulate_guardedQueries (hvalid.comp hproj)
      (ComputableInPolyTime.snd (encProd encUnary encBits) (encProd encUnit encBits))
    apply IsOraclePPTOn.isOraclePPT
    change IsOraclePPTOn (encProd encUnary encBits) encBool (fun a =>
      ProbOracleComp.simulate (guardWordOracleQuery (valid a.1) id) (adversary a.1 a.2))
    convert h using 1
    funext a
    congr 1
  · exact ProbOracleComp.queriesSatisfy_simulate
      (queriesSatisfy_guardWordOracleQuery (valid n) id) (adversary n aux)

/-- Every program is prefix-free on a fixed-length domain, since equal-length prefixes are equal. -/
theorem isPrefixFreeOn_of_fixedLength {α : Type} {valid : List Bool → Bool} {outLen : ℕ}
    (heqLen : ∀ x y, valid x = true → valid y = true → x.length = y.length)
    (program : WordOracleComp Unit α) :
    IsPrefixFreeOn valid outLen program := by
  intro _ _ _ _ _ x _ hx y _ hy hxy hpre
  exact hxy (hpre.eq_of_length (heqLen x y hx hy))

private theorem length_snd_le_of_mem_support_wordQueryRunDist {α : Type}
    (oracle : List Bool → List Bool) {program : WordOracleComp Unit α} {q : ℕ}
    (hq : program.IsQueryBounded q) {result : α × List (List Bool)}
    (hmem : result ∈ (wordQueryRunDist oracle program).support) :
    result.2.length ≤ q := by
  induction program generalizing q result with
  | pure a =>
    simp only [wordQueryRunDist, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact Nat.zero_le q
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    cases op with
    | inl m =>
      simp only [wordQueryRunDist, PMF.mem_support_bind_iff] at hmem
      obtain ⟨c, _, hc⟩ := hmem
      simpa only [Sum.elim_inl, Nat.sub_zero] using ih c (hcont c) hc
    | inr req =>
      simp only [wordQueryRunDist, PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨a, log⟩, hc, rfl⟩ := hmem
      have hlen := ih (oracle req.2) (hcont (oracle req.2)) hc
      simp only [Sum.elim_inr] at hle hlen
      simp only [List.length_cons]
      omega

/-- Every program making at most one query is prefix-free on every domain. -/
theorem isPrefixFreeOn_of_isQueryBounded_one {α : Type} (valid : List Bool → Bool) (outLen : ℕ)
    {program : WordOracleComp Unit α} (hq : program.IsQueryBounded 1) :
    IsPrefixFreeOn valid outLen program := by
  intro oracle _ _ result hmem x hx _ y hy _ hxy
  have hlen := length_snd_le_of_mem_support_wordQueryRunDist oracle hq hmem
  rcases result with ⟨_, _ | ⟨w, _ | ⟨w', _⟩⟩⟩
  · cases hx
  · simp only [List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · simp only [List.length_cons] at hlen
    omega

/-- Prefix-free uniform computational pseudorandom function over `valid` ([BonehShoup2023],
Section 4.6.1, Definition 4.5, printed p. 152, and Section 6.4, printed p. 226): deterministic
polynomial-time evaluation, output length `outLen`, and indistinguishability against
the domain-relative class `IsPrefixFreeOraclePPT valid outLen`. -/
structure PrefixFreePseudorandomFunctionOn (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time evaluation from `(key, query)`. -/
  polyTime : ComputableInPolyTime (fun pair => family pair.1 pair.2)
    (encProd encBits encBits) encBits
  /-- Valid queries under a key receive `outLen key.length`-bit answers. -/
  length_eq : ∀ key query, valid key.length query = true →
    (family key query).length = outLen key.length
  /-- Indistinguishability against uniform strict oracle-PPT prefix-free distinguishers. -/
  secure : Game.Indistinguishable
    (fun adversary n => ProbComp.eval (prfRealGameOn valid family adversary n))
    (fun adversary n => ProbComp.eval (prfIdealGameOn valid outLen adversary n))
    (IsPrefixFreeOraclePPT valid outLen)

end Cslib.Crypto
