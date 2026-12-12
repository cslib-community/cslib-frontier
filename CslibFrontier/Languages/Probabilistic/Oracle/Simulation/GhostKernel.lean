/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators

/-!
# Output-law equivalence via ghost-state projection and kernel simulation

A cryptographic game hop often augments a handler `fnHandler` with ghost bookkeeping
(`ghostHandler`, projecting back via `proj`) and then couples `ghostHandler` to a target handler
`target` through a probabilistic state kernel `kernel` on an invariant `inv`. Combining
`Cslib.ProbOracleComp.runWith_map_state` with
`Cslib.ProbOracleComp.runWith_simulation_of_invariant` yields equality of the output marginals
whenever `kernel` evaluates to `PMF.pure t₀` at the initial ghost state.

## Main results

* `Cslib.ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel`: output-law equivalence between a
  projected function-table handler and a target handler via an invariant-guarded ghost state and
  probabilistic simulation kernel.
-/

public section

namespace Cslib.ProbOracleComp

/-- Output-law equivalence between a projected function-table handler and a target handler via an
invariant-guarded ghost state and probabilistic simulation kernel. -/
theorem runWith_map_fst_eq_of_ghost_kernel {Query FnState GhostState TargetState α : Type}
    {spec : Query → Type}
    (fnHandler : (q : Query) → StateT FnState PMF (spec q))
    (ghostHandler : (q : Query) → StateT GhostState PMF (spec q))
    (target : (q : Query) → StateT TargetState PMF (spec q))
    (proj : GhostState → FnState)
    (kernel : GhostState → PMF TargetState)
    (inv : GhostState → Prop)
    (s₀ : FnState) (g₀ : GhostState) (t₀ : TargetState)
    (hs₀ : proj g₀ = s₀) (hinv0 : inv g₀)
    (hproj : ∀ q g, (ghostHandler q g).map (fun (r, g') => (r, proj g')) = fnHandler q (proj g))
    (hkeep : ∀ q g, inv g → ∀ r g', (r, g') ∈ (ghostHandler q g).support → inv g')
    (hstep : ∀ q g, inv g →
      (kernel g).bind (target q) = (ghostHandler q g).bind fun (r, g') => (kernel g').map (r, ·))
    (hinit : kernel g₀ = PMF.pure t₀)
    (P : ProbOracleComp spec α) :
    (runWith fnHandler P s₀).map Prod.fst = (runWith target P t₀).map Prod.fst := by
  subst hs₀
  have hdrop := runWith_map_fst_of_represent ghostHandler fnHandler proj hproj P g₀
  have hker := runWith_map_fst_simulation_of_invariant ghostHandler target kernel inv hkeep
    (fun q g hg => (hstep q g hg).symm) P g₀ hinv0
  rw [← hdrop, hker, hinit, PMF.pure_bind]

end Cslib.ProbOracleComp
