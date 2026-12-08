/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Cache invariants of the lazy random oracle

A run of an oracle program under the lazy random oracle `RandomOracle.answer dist` only extends
its cache, keeps every cached answer in the support of `dist`, and returns what the program
computes against any total oracle extending the final cache
(`OracleComp.mem_support_runWith_answer_invariant`). Completing the final cache to a total oracle
with `OracleComp.cacheOracle` turns facts about deterministic evaluation (`OracleComp.evalPure`)
into facts about the lazy random-oracle run: a program that returns `a` against every oracle drawn
from the pointwise support of `dist` returns `PMF.pure a` under `RandomOracle.answer dist`
(`OracleComp.map_fst_runWith_answer_eq_pure`).

For the association-list implementation `memoize dist`, `RandomOracle.mem_support_memoize_lookup`
and `RandomOracle.mem_support_run_memoize_lookup` provide the analogous first-occurrence
`List.lookup` monotonicity, entry retention, and pure-evaluation invariant on arbitrary initial
association lists without requiring `Nodup` keys or support invariants.

## Main definitions

* `Cslib.OracleComp.cacheOracle`: a total oracle extending a cache, answering uncached queries
  with an element of the support of `dist`.

## Main results

* `Cslib.OracleComp.mem_support_runWith_answer_invariant`: the cache invariant of supported runs.
* `Cslib.OracleComp.map_fst_runWith_answer_eq_pure`: oracle programs that are constant on the
  support of `dist` are deterministic under the lazy random oracle.
* `Cslib.RandomOracle.mem_support_memoize_lookup`,
  `Cslib.RandomOracle.mem_support_run_memoize_lookup`: single-step and multi-step `List.lookup`
  monotonicity, entry retention, and pure simulation for `memoize` on arbitrary initial traces.
-/

@[expose] public section

namespace Cslib

namespace OracleComp

universe u

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}

/-- Single-step invariant of `RandomOracle.answer`: a supported transition binds `q` to the
returned answer, preserves existing cache bindings, and keeps all cached answers in the support
of `dist`. -/
private theorem mem_support_answer_invariant [DecidableEq ι] (dist : (q : ι) → PMF (spec q)) (q : ι)
    {cache cache₁ : RandomOracle.Cache spec} {ans : spec q}
    (hsupp : ∀ q' v', cache q' = some v' → v' ∈ (dist q').support)
    (hmem : (ans, cache₁) ∈ (RandomOracle.answer dist q cache).support) :
    cache₁ q = some ans ∧
      (∀ q' v', cache q' = some v' → cache₁ q' = some v') ∧
      (∀ q' v', cache₁ q' = some v' → v' ∈ (dist q').support) := by
  cases hq : cache q with
  | some v₀ =>
    supp_cases hmem [RandomOracle.answer_of_some dist cache q v₀ hq] with ⟨rfl, rfl⟩
    exact ⟨hq, fun _ _ h => h, hsupp⟩
  | none =>
    supp_cases hmem [RandomOracle.answer_of_none dist cache q hq] with ⟨v, hv, rfl, rfl⟩
    refine ⟨Function.update_self q (some v) cache, fun q' v' hq' => ?_, fun q' v' hq' => ?_⟩
    · have hne : q' ≠ q := by
        rintro rfl
        rw [hq] at hq'
        cases hq'
      rw [Function.update_of_ne hne, hq']
    · by_cases hne : q' = q
      · subst hne
        rw [Function.update_self] at hq'
        cases hq'
        exact hv
      · rw [Function.update_of_ne hne] at hq'
        exact hsupp q' v' hq'

/-- Multi-step invariant of `runWith (RandomOracle.answer dist)`: any outcome `(res, cache')` in
the support of a run from `cache` produces a final cache `cache'` extending `cache` whose entries
lie in `(dist q).support`, and `res = evalPure h prog` for every total function `h` extending
`cache'`. -/
theorem mem_support_runWith_answer_invariant [DecidableEq ι] (dist : (q : ι) → PMF (spec q))
    (prog : OracleComp spec α) {cache cache' : RandomOracle.Cache spec} {res : α}
    (hsupp : ∀ q' v', cache q' = some v' → v' ∈ (dist q').support)
    (hmem : (res, cache') ∈ (runWith (RandomOracle.answer dist) prog cache).support) :
    (∀ q' v', cache q' = some v' → cache' q' = some v') ∧
      (∀ q' v', cache' q' = some v' → v' ∈ (dist q').support) ∧
      (∀ h : (q : ι) → spec q,
        (∀ q' v', cache' q' = some v' → h q' = v') → res = evalPure h prog) := by
  induction prog using OracleComp.induction generalizing cache with
  | pure a =>
    supp_cases hmem [runWith_pure] with ⟨rfl, rfl⟩
    exact ⟨fun _ _ h => h, hsupp, fun _ _ => rfl⟩
  | query_bind q cont ih =>
    rw [runWith_freeMBind, runWith_query] at hmem
    supp_cases hmem with ⟨⟨ans, cache₁⟩, hans, hcont⟩
    obtain ⟨hq_ans, hsub₁, hsupp₁⟩ := mem_support_answer_invariant dist q hsupp hans
    obtain ⟨hsub₂, hsupp', heval⟩ := ih ans hsupp₁ hcont
    refine ⟨fun q' v' h => hsub₂ q' v' (hsub₁ q' v' h), hsupp', fun h hh => ?_⟩
    simp only [PFunctor.FreeM.bind_eq_bind, evalPure_bind, evalPure_query,
      hh q ans (hsub₂ q ans hq_ans)]
    exact heval h hh

/-- Extend a partial cache `cache` to a total deterministic oracle by returning `v` when
`cache q = some v` and otherwise choosing an element in `(dist q).support`. -/
noncomputable def cacheOracle (dist : (q : ι) → PMF (spec q))
    (cache : RandomOracle.Cache spec) (q : ι) : spec q :=
  (cache q).getD (Classical.choose (dist q).support_nonempty)

theorem cacheOracle_eq_of_eq_some (dist : (q : ι) → PMF (spec q))
    (cache : RandomOracle.Cache spec) {q : ι} {v : spec q} (h : cache q = some v) :
    cacheOracle dist cache q = v := by
  simp [cacheOracle, h]

theorem cacheOracle_mem_support (dist : (q : ι) → PMF (spec q))
    {cache : RandomOracle.Cache spec}
    (hsupp : ∀ q' v', cache q' = some v' → v' ∈ (dist q').support) (q : ι) :
    cacheOracle dist cache q ∈ (dist q).support := by
  unfold cacheOracle
  cases h : cache q with
  | none => exact Classical.choose_spec (dist q).support_nonempty
  | some v => exact hsupp q v h

/-- If an oracle program evaluates to `a` under every deterministic oracle drawn from the
point-wise support of `dist`, then running it under the lazy random oracle
`RandomOracle.answer dist` from the empty cache yields `PMF.pure a`. -/
theorem map_fst_runWith_answer_eq_pure [DecidableEq ι] (dist : (q : ι) → PMF (spec q))
    (prog : OracleComp spec α) (a : α)
    (hprog : ∀ h : (q : ι) → spec q, (∀ q, h q ∈ (dist q).support) → evalPure h prog = a) :
    (runWith (RandomOracle.answer dist) prog (fun _ => none)).map Prod.fst = PMF.pure a := by
  refine (Probability.PMF.map_congr_on_support _ Prod.fst (Function.const _ a) ?_).trans
    (PMF.map_const _ a)
  rintro ⟨res, cache'⟩ hmem
  obtain ⟨-, hsupp', heval⟩ := mem_support_runWith_answer_invariant dist prog (by simp) hmem
  have heq := heval (cacheOracle dist cache')
    (fun _ _ h => cacheOracle_eq_of_eq_some dist cache' h)
  exact heq.trans (hprog (cacheOracle dist cache') (cacheOracle_mem_support dist hsupp'))

end OracleComp

namespace RandomOracle

universe u

/-- Single-step lookup preservation and entry retention for `memoize` on arbitrary initial
association lists (without requiring `Nodup` keys or support invariants). -/
theorem mem_support_memoize_lookup {Query Value : Type u} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (q : Query) {tr tr₁ : List (Query × Value)} {ans : Value}
    (hmem : (ans, tr₁) ∈ (memoize dist q tr).support) :
    tr₁.lookup q = some ans ∧
      (∀ k v, tr.lookup k = some v → tr₁.lookup k = some v) ∧
      (∀ e ∈ tr, e ∈ tr₁) := by
  supp_cases hmem [mem_support_memoize_iff] with ⟨hlk, rfl⟩ | ⟨hlk, -, rfl⟩
  · exact ⟨hlk, fun _ _ h => h, fun _ h => h⟩
  · refine ⟨by simp, fun k v hk => ?_, fun _ h => List.mem_cons_of_mem _ h⟩
    have hne : (k == q) = false :=
      beq_eq_false_iff_ne.mpr fun h => by subst h; simp [hlk] at hk
    simpa [List.lookup_cons, hne] using hk

/-- Multi-step lookup monotonicity, entry retention, and pure simulation for `memoize` on
arbitrary initial association lists (without requiring `Nodup` keys or support invariants). -/
theorem mem_support_run_memoize_lookup {Query Value α : Type u} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (prog : OracleComp (fun _ : Query => Value) α)
    {tr tr' : List (Query × Value)} {res : α}
    (hmem : (res, tr') ∈ ((OracleComp.interpret (memoize dist) prog).run tr).support) :
    (∀ k v, tr.lookup k = some v → tr'.lookup k = some v) ∧
      (∀ e ∈ tr, e ∈ tr') ∧
      (∀ h : Query → Value, (∀ k v, tr'.lookup k = some v → h k = v) →
        res = OracleComp.evalPure h prog) := by
  induction prog using OracleComp.induction generalizing tr with
  | pure a =>
    supp_cases hmem [OracleComp.run_interpret_pure] with ⟨rfl, rfl⟩
    exact ⟨fun _ _ h => h, fun _ h => h, fun _ _ => rfl⟩
  | query_bind q cont ih =>
    rw [← OracleComp.runWith_eq_run_interpret] at hmem
    supp_cases hmem [OracleComp.runWith_freeMBind, OracleComp.runWith_query]
      with ⟨⟨ans, tr₁⟩, hans, hcont⟩
    obtain ⟨hq_lk, hlk₁, hsub₁⟩ := mem_support_memoize_lookup dist q hans
    rw [OracleComp.runWith_eq_run_interpret] at hcont
    obtain ⟨hlk₂, hsub₂, heval⟩ := ih ans hcont
    refine ⟨fun k v h => hlk₂ k v (hlk₁ k v h), fun e he => hsub₂ e (hsub₁ e he), fun h hh => ?_⟩
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.evalPure_bind, OracleComp.evalPure_query,
      hh q ans (hlk₂ q ans hq_lk)]
    exact heval h hh

end RandomOracle

end Cslib
