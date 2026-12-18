/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Automation.Init
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import CslibFrontier.Languages.Probabilistic.UntilBad
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Automation spine for probability notation, until-bad hops, random oracles, and random permutations

This companion module provides the `ro_simps` simp set and scoped `grind` equations and patterns
across `Notation`, `UntilBad`, `RandomOracle`, and `RandomPermutation`, designed to compose cleanly
with `pmf_norm` and `runWith_norm` without overlapping or looping:

* **Probability notation (`Cslib.Probability`, `Cslib.ProbComp`)**: exact `Pr[e]` pure/bind normal
  forms, event-probability normalization (`Pr[μ, ∅]`, `Pr[μ, Set.univ]`), and `scoped grind` rules
  reusing `PMF.toReal_apply_le_one`, `PMF.toOuterMeasure_toReal_le_one`,
  `PMF.toOuterMeasure_toReal_mono`, and `PMF.toOuterMeasure_toReal_add_compl`.
* **Identical-until-bad (`Cslib.OracleComp`, `Cslib.ProbOracleComp`)**: `scoped grind_pattern`
  registrations for `IdenticalUntilBad` symmetry, bad-event equality, two-sided difference bounds
  (`abs_sub_le`, covering `Pr[·]`), and `CloseTo` lifts, plus `withBadFlag` `ro_simps` rules.
* **Random oracles (`Cslib.RandomOracle`)**: cache lookup/insert/freshness rules (`ofList`,
  `answer`, `memoize`), immediate query idempotence (`answer_repeat`), and query-bounded cache
  length bounds (`length_le_of_mem_support_run_memoize`).
* **Random permutations (`Cslib.RandomPermutation`)**: forward/inverse cancellation and
  injectivity (`evalPerm`), bidirectional cache lookups (`cachedAnswer`, `invLookup`), fresh-answer
  and domain/range cardinality bounds, and per-step cache-growth bounds.

## Main results

* `Cslib.Probability.probability_pure_true`, `Cslib.Probability.probability_pure_false`,
  `Cslib.Probability.PMF.probability_pure_true`, `Cslib.Probability.PMF.probability_pure_false`,
  `Cslib.Probability.PMF.probability_pure`, `Cslib.Probability.PMF.probability_event_empty`,
  `Cslib.Probability.PMF.probability_event_univ`, `Cslib.ProbComp.probability_pure_bind`,
  `Cslib.ProbComp.probability_bind_assoc`, `Cslib.ProbComp.probability_bind_pure`:
  `Pr[·]` pure, event, and monad-law normal forms.
* `Cslib.OracleComp.IdenticalUntilBad.probability_bad_eq`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.probability_bad_eq`: real-valued bad-event probability
  equality under identical-until-bad handlers.
* `Cslib.RandomOracle.ofList_cons_self`, `Cslib.RandomOracle.ofList_cons_of_ne`,
  `Cslib.RandomOracle.ofList_eq_none_of_forall_ne`, `Cslib.RandomOracle.answer_update_self`,
  `Cslib.RandomOracle.answer_ofList_cons_self`, `Cslib.RandomOracle.answer_repeat`,
  `Cslib.RandomOracle.memoize_cons_self`, `Cslib.RandomOracle.memoize_nil`,
  `Cslib.RandomOracle.length_le_of_mem_support_run_memoize`: random-oracle lookup, freshness,
  idempotence, and cache-growth lemmas.
* `Cslib.RandomPermutation.evalPerm_forward_inverse`,
  `Cslib.RandomPermutation.evalPerm_inverse_forward`,
  `Cslib.RandomPermutation.evalPerm_forward_inj`,
  `Cslib.RandomPermutation.evalPerm_inverse_inj`,
  `Cslib.RandomPermutation.cachedAnswer_forward`,
  `Cslib.RandomPermutation.cachedAnswer_inverse`,
  `Cslib.RandomPermutation.cachedAnswer_nil`,
  `Cslib.RandomPermutation.invLookup_cons_self`,
  `Cslib.RandomPermutation.invLookup_cons_of_ne`,
  `Cslib.RandomPermutation.freshAnswers_forward`,
  `Cslib.RandomPermutation.freshAnswers_inverse`,
  `Cslib.RandomPermutation.unusedDomain_nil`,
  `Cslib.RandomPermutation.unusedRange_nil`,
  `Cslib.RandomPermutation.freshAnswers_nil`,
  `Cslib.RandomPermutation.card_unusedDomain_le`,
  `Cslib.RandomPermutation.card_unusedRange_le`,
  `Cslib.RandomPermutation.card_freshAnswers_ge`,
  `Cslib.RandomPermutation.card_freshAnswers_le`,
  `Cslib.RandomPermutation.length_le_of_mem_support_answer`,
  `Cslib.RandomPermutation.length_le_of_mem_support_forgetfulAnswer`: bidirectional permutation
  cancellation, injectivity, lookup, domain-size, and cache-growth laws.
-/

public section

/-! ### `Pr[e]` and `Pr[μ, s]` normal forms and bounds -/

namespace Cslib.Probability

open scoped ENNReal

/-- A program returning `true` succeeds with probability `1`. -/
@[ro_simps, scoped grind =] theorem probability_pure_true :
    Pr[(pure true : ProbComp Bool)] = 1 := by
  simp

/-- A program returning `false` succeeds with probability `0`. -/
@[ro_simps, scoped grind =] theorem probability_pure_false :
    Pr[(pure false : ProbComp Bool)] = 0 := by
  simp

namespace PMF

/-- The point mass at `true` succeeds with probability `1`. -/
@[ro_simps, scoped grind =] theorem probability_pure_true :
    Pr[(_root_.PMF.pure true : _root_.PMF Bool)] = 1 := by
  simp

/-- The point mass at `false` succeeds with probability `0`. -/
@[ro_simps, scoped grind =] theorem probability_pure_false :
    Pr[(_root_.PMF.pure false : _root_.PMF Bool)] = 0 := by
  simp

/-- The point mass at `b : Bool` succeeds with probability `1` if `b` is `true` and `0`
otherwise. -/
theorem probability_pure (b : Bool) :
    Pr[(_root_.PMF.pure b : _root_.PMF Bool)] = if b then 1 else 0 := by
  cases b <;> simp

/-- The empty event has probability `0`. -/
@[ro_simps, scoped grind =] theorem probability_event_empty {α : Type*} (μ : _root_.PMF α) :
    Pr[μ, (∅ : Set α)] = 0 := by
  simp

/-- The whole space has probability `1`. -/
@[ro_simps, scoped grind =] theorem probability_event_univ {α : Type*} (μ : _root_.PMF α) :
    Pr[μ, (Set.univ : Set α)] = 1 := by
  rw [(μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _), ENNReal.toReal_one]

end PMF

end Cslib.Probability

namespace Cslib.ProbComp

open Cslib.Probability

/-- Left identity of `bind` under `Pr[·]`. -/
@[ro_simps] theorem probability_pure_bind {α : Type} (a : α) (k : α → ProbComp Bool) :
    Pr[pure a >>= k] = Pr[k a] := by
  simp only [pmf_norm]

/-- Reassociating `bind` to the right under `Pr[·]`. -/
@[ro_simps] theorem probability_bind_assoc {α β : Type} (p : ProbComp α)
    (f : α → ProbComp β) (g : β → ProbComp Bool) :
    Pr[(p >>= f) >>= g] = Pr[p >>= fun a => f a >>= g] := by
  simp only [pmf_norm]

/-- Right identity of `bind` under `Pr[·]`. -/
@[ro_simps] theorem probability_bind_pure (p : ProbComp Bool) :
    Pr[p >>= pure] = Pr[p] := by
  simp only [pmf_norm]

end Cslib.ProbComp

namespace Cslib.Probability

attribute [scoped grind =]
  ProbComp.probability_pure_bind
  ProbComp.probability_bind_assoc
  ProbComp.probability_bind_pure
  PMF.toOuterMeasure_toReal_add_compl

scoped grind_pattern ENNReal.toReal_nonneg => ENNReal.toReal a
scoped grind_pattern PMF.toReal_apply_le_one => (μ a).toReal
scoped grind_pattern PMF.toOuterMeasure_toReal_le_one => Pr[μ, s]
scoped grind_pattern PMF.toOuterMeasure_toReal_mono => Pr[μ, s], Pr[μ, t]

end Cslib.Probability

/-! ### Identical-until-bad difference-lemma patterns -/

namespace Cslib.OracleComp.IdenticalUntilBad

open Cslib.Probability

variable {ι σ α : Type} {spec : ι → Type}
  {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}

/-- Both handlers reach a bad state with equal real probability `Pr[·, {x | bad x.2}]`. -/
theorem probability_bad_eq (h : IdenticalUntilBad first second bad)
    (program : OracleComp spec α) (s : σ) :
    Pr[(interpret first program).run s, {x | bad x.2}] =
      Pr[(interpret second program).run s, {x | bad x.2}] :=
  congrArg ENNReal.toReal (h.bad_eq program s)

end Cslib.OracleComp.IdenticalUntilBad

namespace Cslib.ProbOracleComp.IdenticalUntilBad

open Cslib.Probability

variable {Query State α : Type} {spec : Query → Type}
  {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}

/-- Both external handlers reach a bad state with equal real probability under
`ProbOracleComp.runWith`. -/
theorem probability_bad_eq (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) :
    Pr[runWith first program s, {x | bad x.2}] =
      Pr[runWith second program s, {x | bad x.2}] :=
  congrArg ENNReal.toReal (h.bad_eq program s)

end Cslib.ProbOracleComp.IdenticalUntilBad

/-! ### Random oracle lookup, insert, freshness, idempotence, and cache-growth laws -/

namespace Cslib.RandomOracle

open Cslib.Probability

universe u

section LookupAndInsert

variable {Query Value : Type u} [BEq Query] [LawfulBEq Query]

/-- Looking up a key just prepended to a list cache hits immediately with its stored value. -/
@[ro_simps, scoped grind =] theorem ofList_cons_self (cache : List (Query × Value))
    (q : Query) (v : Value) :
    ofList ((q, v) :: cache) q = some v := by
  simp [ofList]

/-- Prepending an entry at key `q` leaves `ofList` unchanged at every distinct key `q' ≠ q`. -/
@[ro_simps, scoped grind =] theorem ofList_cons_of_ne (cache : List (Query × Value))
    {q q' : Query} (v : Value) (h : q' ≠ q) :
    ofList ((q, v) :: cache) q' = ofList cache q' := by
  simp [ofList, List.lookup_cons, beq_eq_false_iff_ne.mpr h]

/-- Freshness: a key not appearing as the first component of any cache entry maps to `none`. -/
theorem ofList_eq_none_of_forall_ne {cache : List (Query × Value)} {q : Query}
    (h : ∀ e ∈ cache, e.1 ≠ q) :
    ofList cache q = none := by
  rw [ofList, List.lookup_eq_none_iff]
  intro p hp
  exact bne_iff_ne.mpr (h p hp).symm

/-- Answering a query at a key just prepended to `ofList cache` returns the stored value without
modifying the cache. -/
@[ro_simps, scoped grind =] theorem answer_ofList_cons_self [DecidableEq Query]
    (distribution : (q : Query) → PMF Value) (cache : List (Query × Value))
    (q : Query) (v : Value) :
    answer distribution q (ofList ((q, v) :: cache)) =
      PMF.pure (v, ofList ((q, v) :: cache)) :=
  answer_of_some distribution (ofList ((q, v) :: cache)) q v (ofList_cons_self cache q v)

/-- Calling `memoize` at a key already at the head of the association list returns the cached
value without invoking `compute`. -/
@[ro_simps, scoped grind =] theorem memoize_cons_self {m : Type u → Type*} [Monad m]
    (compute : Query → m Value) (cache : List (Query × Value)) (q : Query) (v : Value) :
    memoize compute q ((q, v) :: cache) = pure (v, (q, v) :: cache) :=
  memoize_of_some compute q ((q, v) :: cache) v (by simp)

omit [LawfulBEq Query] in
/-- Calling `memoize` on an empty cache invokes `compute q` and records `[(q, v)]`. -/
@[ro_simps, scoped grind =] theorem memoize_nil {m : Type u → Type*} [Monad m]
    (compute : Query → m Value) (q : Query) :
    memoize compute q [] = (do
      let v ← compute q
      pure (v, [(q, v)])) :=
  memoize_of_none compute q [] rfl

end LookupAndInsert

section AnswerIdempotence

variable {Query : Type u} {Response : Query → Type u}

/-- Querying `RandomOracle.answer` at a key just updated in the cache returns the stored value
deterministically without changing the cache. -/
@[ro_simps, scoped grind =] theorem answer_update_self [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) (cache : Cache Response)
    (q : Query) (v : Response q) :
    answer distribution q (Function.update cache q (some v)) =
      PMF.pure (v, Function.update cache q (some v)) :=
  answer_of_some distribution _ q v (Function.update_self q (some v) cache)

/-- Idempotence of `RandomOracle.answer`: two consecutive calls at the same query `q` return the
same answer and draw fresh randomness at most once. -/
theorem answer_repeat [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) (q : Query) (cache : Cache Response) :
    (do
      let (first, cache') ← answer distribution q cache
      let (second, cache'') ← answer distribution q cache'
      pure ((first, second), cache'')) =
    (do
      let (value, cache') ← answer distribution q cache
      pure ((value, value), cache')) := by
  cases h : cache q with
  | some v =>
    simp [answer_of_some distribution cache q v h, pmf_norm]
  | none =>
    simp only [answer_of_none distribution cache q h, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
    simp [answer_update_self, pmf_norm]

/-- A `Q`-query-bounded program running against `memoize distribution` increases the list-cache
length by at most `Q`. -/
theorem length_le_of_mem_support_run_memoize {Value α : Type u} [BEq Query]
    (distribution : Query → PMF Value)
    (program : OracleComp (fun _ : Query => Value) α) {calls : ℕ}
    (hcalls : program.IsQueryBounded calls)
    {cache cache' : List (Query × Value)} {result : α}
    (h : (result, cache') ∈
      ((OracleComp.interpret (memoize distribution) program).run cache).support) :
    cache'.length ≤ cache.length + calls :=
  (memoize_cache_bounds distribution program (fun _ => 0) calls 0 hcalls
    (OracleComp.QueriesSatisfy.of_forall (fun _ => Nat.le_refl 0) program)
    cache cache' result h).1

end AnswerIdempotence

end Cslib.RandomOracle

/-! ### Random permutation injectivity, lookup, domain-size, and cache-growth laws -/

namespace Cslib.RandomPermutation

open Cslib.Probability

section BasicLaws

variable {α : Type}

/-- Forward evaluation cancels inverse evaluation of a permutation. -/
@[scoped grind =] theorem evalPerm_forward_inverse (π : Equiv.Perm α) (y : α) :
    evalPerm π (.forward (evalPerm π (.inverse y))) = y :=
  π.apply_symm_apply y

/-- Inverse evaluation cancels forward evaluation of a permutation. -/
@[scoped grind =] theorem evalPerm_inverse_forward (π : Equiv.Perm α) (x : α) :
    evalPerm π (.inverse (evalPerm π (.forward x))) = x :=
  π.symm_apply_apply x

/-- Forward evaluation of a permutation is injective. -/
@[scoped grind =] theorem evalPerm_forward_inj (π : Equiv.Perm α) (x₁ x₂ : α) :
    evalPerm π (.forward x₁) = evalPerm π (.forward x₂) ↔ x₁ = x₂ :=
  π.injective.eq_iff

/-- Inverse evaluation of a permutation is injective. -/
@[scoped grind =] theorem evalPerm_inverse_inj (π : Equiv.Perm α) (y₁ y₂ : α) :
    evalPerm π (.inverse y₁) = evalPerm π (.inverse y₂) ↔ y₁ = y₂ :=
  π.symm.injective.eq_iff

variable [DecidableEq α]

/-- `cachedAnswer` on a forward query is forward list lookup. -/
@[ro_simps, scoped grind =] theorem cachedAnswer_forward (cache : Cache α) (x : α) :
    cachedAnswer cache (.forward x) = cache.lookup x := rfl

/-- `cachedAnswer` on an inverse query is inverse list lookup. -/
@[ro_simps, scoped grind =] theorem cachedAnswer_inverse (cache : Cache α) (y : α) :
    cachedAnswer cache (.inverse y) = invLookup cache y := rfl

/-- Every bidirectional query misses the empty permutation cache. -/
@[ro_simps, scoped grind =] theorem cachedAnswer_nil (q : PermQuery α) :
    cachedAnswer ([] : Cache α) q = none := by
  cases q <;> rfl

/-- Inverse lookup at the output of the head cache entry hits immediately. -/
@[ro_simps, scoped grind =] theorem invLookup_cons_self (x y : α) (cache : Cache α) :
    invLookup ((x, y) :: cache) y = some x := by
  simp [invLookup]

/-- Inverse lookup skips a head entry with a different output. -/
@[ro_simps, scoped grind =] theorem invLookup_cons_of_ne (x y y' : α) (cache : Cache α)
    (h : y' ≠ y) :
    invLookup ((x, y) :: cache) y' = invLookup cache y' := by
  simp [invLookup, List.lookup_cons, beq_eq_false_iff_ne.mpr h]

end BasicLaws

section FiniteLaws

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Fresh answers for a forward query are the unused range elements. -/
@[ro_simps, scoped grind =] theorem freshAnswers_forward (cache : Cache α) (x : α) :
    freshAnswers cache (.forward x) = unusedRange cache := rfl

/-- Fresh answers for an inverse query are the unused domain elements. -/
@[ro_simps, scoped grind =] theorem freshAnswers_inverse (cache : Cache α) (y : α) :
    freshAnswers cache (.inverse y) = unusedDomain cache := rfl

/-- All domain elements are unused in the empty cache. -/
@[ro_simps, scoped grind =] theorem unusedDomain_nil :
    unusedDomain ([] : Cache α) = Finset.univ := by
  ext x
  simp

/-- All range elements are unused in the empty cache. -/
@[ro_simps, scoped grind =] theorem unusedRange_nil :
    unusedRange ([] : Cache α) = Finset.univ := by
  ext y
  simp

/-- All elements of `α` are fresh answers for any query against the empty cache. -/
@[ro_simps, scoped grind =] theorem freshAnswers_nil (q : PermQuery α) :
    freshAnswers ([] : Cache α) q = Finset.univ := by
  cases q <;> simp [freshAnswers_forward, freshAnswers_inverse, unusedDomain_nil, unusedRange_nil]

/-- The number of unused domain elements is at most `|α|`. -/
theorem card_unusedDomain_le (cache : Cache α) :
    (unusedDomain cache).card ≤ Fintype.card α :=
  Finset.card_le_univ _

/-- The number of unused range elements is at most `|α|`. -/
theorem card_unusedRange_le (cache : Cache α) :
    (unusedRange cache).card ≤ Fintype.card α :=
  Finset.card_le_univ _

/-- The number of fresh answers available to any query is at least `|α| - cache.length`. -/
theorem card_freshAnswers_ge (cache : Cache α) (q : PermQuery α) :
    Fintype.card α - cache.length ≤ (freshAnswers cache q).card := by
  cases q with
  | forward _ => exact card_unusedRange_ge cache
  | inverse _ => exact card_unusedDomain_ge cache

/-- The number of fresh answers available to any query is at most `|α|`. -/
theorem card_freshAnswers_le (cache : Cache α) (q : PermQuery α) :
    (freshAnswers cache q).card ≤ Fintype.card α :=
  Finset.card_le_univ _

/-- Each exact lazy permutation step increases the cache length by at most `1`. -/
theorem length_le_of_mem_support_answer [Nonempty α] {q : PermQuery α} {cache : Cache α}
    {r : α × Cache α} (h : r ∈ (answer q cache).support) :
    r.2.length ≤ cache.length + 1 := by
  rcases mem_support_answer h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [hEq]

/-- Each forgetful lazy permutation step increases the cache length by at most `1`. -/
theorem length_le_of_mem_support_forgetfulAnswer [Nonempty α] {q : PermQuery α} {cache : Cache α}
    {r : α × Cache α} (h : r ∈ (forgetfulAnswer q cache).support) :
    r.2.length ≤ cache.length + 1 := by
  rcases mem_support_forgetfulAnswer h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [hEq]

end FiniteLaws

end Cslib.RandomPermutation

/-! ### Tier 4 (`ro_simps`) and Tier 2/3 (`scoped grind`) registrations -/

attribute [ro_simps]
  Cslib.Probability.PMF.probability_map_decide_mem
  Cslib.Probability.PMF.probability_map_beq
  Cslib.ProbComp.probability_map_decide_mem
  Cslib.ProbComp.probability_map_beq
  Cslib.OracleComp.withBadFlag_false
  Cslib.OracleComp.withBadFlag_map_fst
  Cslib.ProbOracleComp.identicalUntilBad_iff
  Cslib.RandomOracle.ofList_nil
  Cslib.RandomOracle.complete_empty
  Cslib.RandomOracle.answer_of_some
  Cslib.RandomOracle.answer_of_none
  Cslib.memoize_of_some
  Cslib.memoize_of_none
  Cslib.ProbComp.eval_memoize
  Cslib.RandomPermutation.evalPerm_forward
  Cslib.RandomPermutation.evalPerm_inverse
  Cslib.RandomPermutation.PermQuery.ofBoolProd_false
  Cslib.RandomPermutation.PermQuery.ofBoolProd_true
  Cslib.RandomPermutation.PermQuery.equivBoolProd_forward
  Cslib.RandomPermutation.PermQuery.equivBoolProd_inverse
  Cslib.RandomPermutation.PermQuery.equivBoolProd_symm_apply
  Cslib.RandomPermutation.PermQuery.toCacheEntry_forward
  Cslib.RandomPermutation.PermQuery.toCacheEntry_inverse
  Cslib.RandomPermutation.invLookup_nil
  Cslib.RandomPermutation.agreesWith_nil
  Cslib.RandomPermutation.agreesWith_cons
  Cslib.RandomPermutation.mem_unusedDomain_iff
  Cslib.RandomPermutation.mem_unusedRange_iff
  Cslib.RandomPermutation.mem_extPerms_iff
  Cslib.RandomPermutation.extPerms_nil
  Cslib.RandomPermutation.complete_nil
  Cslib.RandomPermutation.answer_of_cachedAnswer_eq_some
  Cslib.RandomPermutation.forgetfulAnswer_of_cachedAnswer_eq_some
  Equiv.apply_symm_apply
  Equiv.symm_apply_apply
  Equiv.apply_eq_iff_eq
  ne_eq
  not_false_eq_true

namespace Cslib.OracleComp

open Cslib.Probability

attribute [scoped grind =]
  withBadFlag_false
  withBadFlag_map_fst

scoped grind_pattern IdenticalUntilBad.symm => IdenticalUntilBad first second bad
scoped grind_pattern IdenticalUntilBad.bad_eq =>
  IdenticalUntilBad first second bad, (interpret first program).run s
scoped grind_pattern IdenticalUntilBad.probability_bad_eq =>
  IdenticalUntilBad first second bad, Pr[(interpret first program).run s, {x | bad x.2}]
scoped grind_pattern IdenticalUntilBad.abs_sub_le =>
  IdenticalUntilBad first second bad, (((interpret first program).run s).bind next b).toReal
scoped grind_pattern IdenticalUntilBad.closeTo_run =>
  IdenticalUntilBad first second bad, (interpret first program).run s
scoped grind_pattern IdenticalUntilBad.closeTo_bind =>
  IdenticalUntilBad first second bad, ((interpret first program).run s).bind next

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

open Cslib.Probability

attribute [scoped grind =]
  identicalUntilBad_iff

scoped grind_pattern IdenticalUntilBad.symm =>
  ProbOracleComp.IdenticalUntilBad first second bad
scoped grind_pattern IdenticalUntilBad.bad_eq =>
  ProbOracleComp.IdenticalUntilBad first second bad, runWith first program s
scoped grind_pattern IdenticalUntilBad.probability_bad_eq =>
  ProbOracleComp.IdenticalUntilBad first second bad, Pr[runWith first program s, {x | bad x.2}]
scoped grind_pattern IdenticalUntilBad.abs_sub_le =>
  ProbOracleComp.IdenticalUntilBad first second bad, ((runWith first program s).bind next b).toReal
scoped grind_pattern IdenticalUntilBad.closeTo_run =>
  ProbOracleComp.IdenticalUntilBad first second bad, runWith first program s
scoped grind_pattern IdenticalUntilBad.closeTo_bind =>
  ProbOracleComp.IdenticalUntilBad first second bad, (runWith first program s).bind next

end Cslib.ProbOracleComp

namespace Cslib.RandomOracle

attribute [scoped grind =]
  ofList_nil
  complete_empty
  answer_of_none
  Cslib.memoize_of_none
  Cslib.ProbComp.eval_memoize

scoped grind_pattern length_le_of_mem_support_memoize =>
  result ∈ (Cslib.memoize distribution key cache).support
scoped grind_pattern length_le_of_mem_support_run_memoize =>
  (result, cache') ∈
    ((OracleComp.interpret (Cslib.memoize distribution) program).run cache).support,
  program.IsQueryBounded calls

end Cslib.RandomOracle

namespace Cslib.RandomPermutation

attribute [scoped grind =]
  evalPerm_forward
  evalPerm_inverse
  PermQuery.ofBoolProd_false
  PermQuery.ofBoolProd_true
  PermQuery.equivBoolProd_forward
  PermQuery.equivBoolProd_inverse
  PermQuery.equivBoolProd_symm_apply
  PermQuery.toCacheEntry_forward
  PermQuery.toCacheEntry_inverse
  invLookup_nil
  agreesWith_nil
  agreesWith_cons
  mem_unusedDomain_iff
  mem_unusedRange_iff
  mem_extPerms_iff
  extPerms_nil
  complete_nil

scoped grind_pattern isPartialBijection_nil => IsPartialBijection ([] : Cache α)
scoped grind_pattern card_unusedDomain_ge => (unusedDomain cache).card
scoped grind_pattern card_unusedDomain_le => (unusedDomain cache).card
scoped grind_pattern card_unusedRange_ge => (unusedRange cache).card
scoped grind_pattern card_unusedRange_le => (unusedRange cache).card
scoped grind_pattern card_freshAnswers_ge => (freshAnswers cache q).card
scoped grind_pattern card_freshAnswers_le => (freshAnswers cache q).card
scoped grind_pattern length_le_of_mem_support_answer =>
  r ∈ (answer q cache).support
scoped grind_pattern length_le_of_mem_support_forgetfulAnswer =>
  r ∈ (forgetfulAnswer q cache).support

end Cslib.RandomPermutation

end
