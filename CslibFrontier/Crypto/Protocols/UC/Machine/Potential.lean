/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.QueryCount.Potential

/-!
# Activations paid for by a potential

A machine whose activations each cost at most what the program's call costs passes the program's
budget on to its imports (`OracleComp.IsCostBounded.run_interpret`). When an activation answering
`q` from `s` and ending in `s'` costs at most `c q + Φ s - Φ s'` for a potential `Φ` on the
machine's state, a program of budget `n` run against the machine from `s` costs at most
`n + Φ s - Φ s_final` (`OracleComp.IsCostBoundedPot`). Private samples of the program stay private
samples and cost nothing on the imports.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.isCostBoundedPot_runFrom`: a program run against a machine
  whose activations are paid for by a potential.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

open OracleComp (IsCostBoundedPot)

variable {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}

/-- **A program run against a machine whose activations are paid for by a potential**: if the
activation answering `q` from `s` costs at most `c q + Φ s - Φ s'`, and private samples cost
nothing on the target, a program of budget `n` run from `s` costs at most `n + Φ s - Φ s_final`. -/
theorem isCostBoundedPot_runFrom (M : Machine I E) {c : ℕ ⊕ ιE → ℕ} {c' : ℕ ⊕ ιI → ℕ}
    (hc' : ∀ k, c' (.inl k) = 0) (Φ : M.State → ℕ)
    (hq : ∀ q s, IsCostBoundedPot c' (fun x : E q × M.State => Φ x.2) ((M.handle q).run s)
      (c (.inr q) + Φ s))
    {Z : ProbOracleComp E α} {n : ℕ} (h : OracleComp.IsCostBounded c Z n) (s : M.State) :
    IsCostBoundedPot c' (fun x : α × M.State => Φ x.2) (M.runFrom Z s) (n + Φ s) := by
  refine IsCostBoundedPot.run_interpret _ Φ (fun q s => ?_) h s
  rcases q with k | q
  · change IsCostBoundedPot c' _ (OracleComp.query (spec := probOracleSpec I) (.inl k) >>=
      fun a => pure (a, s)) _
    refine (IsCostBoundedPot.liftBind (spec := probOracleSpec I) (cost := c')
      (Φ := fun x : probOracleSpec I (Sum.inl k) × M.State => Φ x.2) (Sum.inl k)
      (fun a => pure (a, s)) (Φ s) fun a => .pure (a, s) (Φ s) le_rfl).mono ?_
    rw [hc']
    omega
  · exact hq q s

end Cslib.Crypto.Protocols.UC.Machine
