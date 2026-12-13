/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# A simulating handler as one simple oracle

A reduction often answers its adversary's queries with a stateful handler that draws private coins
and calls an outer oracle. Run against that oracle, the handler is a single stateful oracle on the
joint state (`Cslib.ProbOracleComp.runWith_run_interpret`). When a simpler oracle, on a state that
represents both the handler's state and the outer oracle's, answers each query as one call of the
handler does, the whole run is the simple oracle's run with its final state represented.

## Main results

* `Cslib.ProbOracleComp.runWith_run_interpret_map`: a handler run against its outer oracle is a
  simple oracle's run, when they agree on each call.
* `Cslib.ProbOracleComp.runWith_run_interpret_map_fst_of_rep`: when each call preserves a
  deterministic state representation `s = rep e` on its support and matches a target oracle on the
  `(reply, s)` marginal, the full run matches the target oracle on its `(output, s)` marginal and
  preserves `s = rep e` on its support.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp (sumHandler)

/-- A stateful handler that draws private coins and calls an outer oracle, run against that oracle,
is a run of a simple oracle whose state `s` represents the handler's state `rep₂ s` and the outer
oracle's state `repE s`, when each call of the simple oracle maps to one call of the handler. -/
theorem runWith_run_interpret_map {Query Query' S₁ S₂ E₁ α : Type} {spec : Query → Type}
    {spec' : Query' → Type}
    (inner : (q : Query) → StateT S₂ (ProbOracleComp spec') (spec q))
    (oOuter : (q : Query') → StateT E₁ PMF (spec' q))
    (oSimple : (q : Query) → StateT S₁ PMF (spec q))
    (rep₂ : S₁ → S₂) (repE : S₁ → E₁)
    (hstep : ∀ q s₁,
      (oSimple q s₁).map (fun p => (p.1, (rep₂ p.2, repE p.2))) =
        (runWith oOuter ((inner q).run (rep₂ s₁)) (repE s₁)).map
          (fun (((a, s₂), e) : (spec q × S₂) × E₁) => (a, s₂, e)))
    (prog : ProbOracleComp spec α) (s₁ : S₁) :
    runWith oOuter ((OracleComp.interpret
      (sumHandler (fun m => StateT.lift (sample (ProbComp.unifFin m))) inner) prog).run
        (rep₂ s₁)) (repE s₁) =
      (runWith oSimple prog s₁).map (fun (a, s') => ((a, rep₂ s'), repE s')) := by
  rw [runWith_run_interpret,
    ← runWith_map_state oSimple _ (fun s => (rep₂ s, repE s)) hstep prog s₁, PMF.map_comp]
  congr 1

/-- When a stateful handler `inner` run against an outer oracle `oOuter` keeps its own state equal
to `rep e` of `oOuter`'s state on every supported transition and has `(reply, s')` marginal matching
`oTarget`, the full run has `(output, s')` marginal equal to `runWith oTarget prog (rep e₀)` and
preserves `s' = rep e'` throughout its support. -/
theorem runWith_run_interpret_map_fst_of_rep
    {Query Query' S E α : Type} {spec : Query → Type} {spec' : Query' → Type}
    (inner : (q : Query) → StateT S (ProbOracleComp spec') (spec q))
    (oOuter : (q : Query') → StateT E PMF (spec' q))
    (oTarget : (q : Query) → StateT S PMF (spec q))
    (rep : E → S)
    (hstep : ∀ q e,
      let rhs := runWith oOuter (inner q (rep e)) e
      rhs.map Prod.fst = oTarget q (rep e) ∧
        ∀ a s e', ((a, s), e') ∈ rhs.support → s = rep e')
    (prog : ProbOracleComp spec α) (e₀ : E) :
    let run := runWith oOuter ((OracleComp.interpret
      (sumHandler (fun m => StateT.lift (sample (ProbComp.unifFin m))) inner) prog).run
        (rep e₀)) e₀
    run.map Prod.fst = runWith oTarget prog (rep e₀) ∧
      ∀ a s e', ((a, s), e') ∈ run.support → s = rep e' := by
  let joint (q : Query) (state : S × E) : PMF (spec q × (S × E)) :=
    (runWith oOuter ((inner q).run state.1) state.2).map fun ⟨⟨a, s⟩, e'⟩ => (a, s, e')
  have hpres (q : Query) : ∀ st : S × E, st.1 = rep st.2 →
      ∀ a st', (a, st') ∈ (joint q st).support → st'.1 = rep st'.2 := by
    rintro ⟨s, e⟩ hs a ⟨s', e'⟩ hmem
    obtain rfl : s = rep e := hs
    rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨⟨a', s''⟩, e''⟩, hsupp, h⟩
    cases h
    exact (hstep q e).2 a s' e' hsupp
  have hproj (q : Query) : ∀ st : S × E, st.1 = rep st.2 →
      (joint q st).map (fun (a, st') => (a, st'.1)) = oTarget q st.1 := by
    rintro ⟨s, e⟩ hs
    obtain rfl : s = rep e := hs
    rw [PMF.map_comp]
    exact (hstep q e).1
  dsimp only
  rw [runWith_run_interpret]
  refine ⟨?_, fun a s e' hmem => ?_⟩
  · rw [PMF.map_comp]
    exact runWith_map_state_of_invariant joint oTarget Prod.fst (fun st => st.1 = rep st.2)
      hpres hproj prog (rep e₀, e₀) rfl
  · rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨a', s', e''⟩, hsupp, h⟩
    cases h
    exact runWith_invariant joint (fun st => st.1 = rep st.2) hpres prog (rep e₀, e₀) rfl
      a (s, e') hsupp

end Cslib.ProbOracleComp
