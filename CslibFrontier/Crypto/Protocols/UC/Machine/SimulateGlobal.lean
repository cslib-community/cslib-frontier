/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction

/-!
# The global-setup lifting as a substitution

`liftNetWithG` of `CslibFrontier.Crypto.Protocols.UC.GlobalSetup` is defined by interpretation. This
file states it as a substitution of calls (`ProbOracleComp.simulate`), the form in which the lemmas
of `CslibFrontier.Crypto.Protocols.UC.Machine.Simulate` apply.

## Main results

* `Cslib.Crypto.Protocols.UC.liftNetWithG_eq_simulate`: `liftNetWithG` sends network calls to the
  protocol's network port and global calls to `GSpec`, as a substitution.
-/

public section

namespace Cslib.Crypto.Protocols.UC

variable {n : ℕ} {In Out NetQ NetR : Type} {ιG : Type} {GSpec : ιG → Type} {β : Type}

/-- `liftNetWithG` is the substitution sending network calls to the protocol's network port and
global calls to `GSpec`. -/
theorem liftNetWithG_eq_simulate (p : ProbOracleComp (netSpec NetQ NetR ⊕ₒ GSpec) β) :
    liftNetWithG (n := n) (In := In) (Out := Out) p =
      ProbOracleComp.simulate (fun
        | .inl q => ProbOracleComp.query (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)
            (Sum.inl (Sum.inr q))
        | .inr g => ProbOracleComp.query (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)
            (Sum.inr g)) p := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine congrArg (fun h => OracleComp.interpret h p) (funext fun q => ?_)
  rcases q with k | q | g
  · exact (ProbOracleComp.sample_unifFin k).symm
  · rfl
  · rfl

end Cslib.Crypto.Protocols.UC
