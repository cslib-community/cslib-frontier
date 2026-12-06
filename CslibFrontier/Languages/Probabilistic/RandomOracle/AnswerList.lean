/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Tactic.PMFSwap

/-!
# Pre-resolving a finite list of lazy random-oracle queries

`RandomOracle.answerList` sequentially resolves every fresh query in a finite list `qs : List Query`
against a lazy `Cache Response`, preserving any already-populated entries. Two lazy
`RandomOracle.answer` queries always commute (`answer_comm`), and lifting that commutation over
`qs` lets a trailing `RandomOracle.answer` query move before `answerList`
(`answerList_bind_answer`) so game hops can pre-populate future trapdoor queries before a protocol
step executes.

## Main definitions

* `Cslib.RandomOracle.answerList`: sequentially populate every query in `qs` against `cache`
  (unfolding at the head `q :: qs` via `Cslib.RandomOracle.answerList_cons`).

## Main results

* `Cslib.RandomOracle.answer_comm`: two `RandomOracle.answer` calls commute on joint outcome and
  cache.
* `Cslib.RandomOracle.answerList_bind_answer`: commute a trailing `RandomOracle.answer` step before
  `answerList`.
-/

public section

namespace Cslib.RandomOracle

open Probability

universe u

variable {Query : Type u} {Response : Query → Type u}

/-- Sequentially answer every fresh query in `qs` from `distribution` against `cache`, leaving
already-cached queries unchanged. -/
@[expose] noncomputable def answerList [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) :
    List Query → Cache Response → PMF (Cache Response)
  | [], cache => PMF.pure cache
  | q :: qs, cache =>
    match cache q with
    | some _ => answerList distribution qs cache
    | none => (distribution q).bind fun v =>
        answerList distribution qs (Function.update cache q (some v))

/-- Unfold `answerList` at the head `q :: qs` via a single `RandomOracle.answer` step. -/
theorem answerList_cons [DecidableEq Query] (distribution : (q : Query) → PMF (Response q))
    (q : Query) (qs : List Query) (cache : Cache Response) :
    answerList distribution (q :: qs) cache =
      (answer distribution q cache).bind fun (_, cache') => answerList distribution qs cache' := by
  cases hq : cache q with
  | some _ => simp [answerList, answer, hq]
  | none => simp only [answerList, answer, hq, PMF.bind_map, Function.comp_def]

/-- Two lazy `RandomOracle.answer` queries on `cache` commute, producing the same joint
distribution over both answers and the updated cache. -/
theorem answer_comm [DecidableEq Query] (distribution : (q : Query) → PMF (Response q))
    (q₁ q₂ : Query) (cache : Cache Response) :
    ((answer distribution q₁ cache).bind fun (v₁, cache₁) =>
        (answer distribution q₂ cache₁).map fun (v₂, cache₂) => ((v₁, v₂), cache₂)) =
      (answer distribution q₂ cache).bind fun (v₂, cache₁) =>
        (answer distribution q₁ cache₁).map fun (v₁, cache₂) => ((v₁, v₂), cache₂) := by
  by_cases h12 : q₁ = q₂
  · subst h12; cases h : cache q₁ <;>
      simp only [answer, h, pmf_norm, Function.update_self]
  · cases h1 : cache q₁ <;> cases h2 : cache q₂
    · simp only [answer, h1, h2, Function.update_of_ne h12, Function.update_of_ne (Ne.symm h12),
        pmf_norm]
      pmf_swap with v₂ v₁
      rw [Function.update_comm h12]
    · simp only [answer, h1, h2, Function.update_of_ne (Ne.symm h12), pmf_norm]
      exact PMF.bind_pure_comp _ _
    · simp only [answer, h1, h2, Function.update_of_ne h12, pmf_norm]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [answer, h1, h2, pmf_norm]

/-- Commuting a trailing `RandomOracle.answer` query before `answerList`. -/
theorem answerList_bind_answer [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    (qs : List Query) (q : Query) (cache : Cache Response) :
    (answerList distribution qs cache).bind (fun cache₁ => answer distribution q cache₁) =
      (answer distribution q cache).bind fun (v, cache₁) =>
        (answerList distribution qs cache₁).map fun cache₂ => (v, cache₂) := by
  induction qs generalizing cache with
  | nil => simp only [answerList, PMF.pure_bind, PMF.pure_map]; exact (PMF.bind_pure _).symm
  | cons q' qs' ih =>
    simp only [answerList_cons, PMF.bind_bind, ih]
    trans ((answer distribution q' cache).bind fun (v', cache₁) =>
        (answer distribution q cache₁).map fun (v, cache₂) => ((v', v), cache₂)).bind
        fun ((_, v), cache₂) => (answerList distribution qs' cache₂).map fun cache₃ => (v, cache₃)
    · simp only [pmf_norm]
    · rw [answer_comm]; simp only [pmf_norm]

end Cslib.RandomOracle

end
