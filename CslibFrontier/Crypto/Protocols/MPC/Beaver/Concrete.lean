/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Beaver

/-!
# Concrete-Security Bounds for Beaver Multiplication

This module lifts the dishonest-majority (`I ≠ Finset.univ`) semi-honest privacy theorem of
`CslibFrontier.Crypto.Protocols.MPC.Beaver` into a canonical `0`-error
`Game.IndistinguishableWithin` statement for `beaverMulProtocol` in `beaverTripleWorld`.

## Scope and gaps

* **Ideal-oracle hybrid model and uncertified simulator (`#5293`):**
  `beaverMul_indistinguishableWithin` holds in the ideal `beaverTripleWorld` oracle-hybrid model
  with the unrestricted `noncomputable` `ProbComp` simulator `beaverMulSim` lacking a
  polynomial-time efficiency certificate (`#5293`).

## Main results

* `Cslib.Crypto.Protocols.MPC.Beaver.beaverMul_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` security of `beaverMulProtocol` in `beaverTripleWorld` for any
  proper coalition `I ≠ Finset.univ`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Beaver

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped NNReal

/-! ### Positive `0`-error concrete privacy in `beaverTripleWorld` -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` security of `beaverMulProtocol`:** for
modulus family `p : ℕ → ℕ` (`NeZero (p κ)`), any proper coalition `I ≠ Finset.univ`, and any
distinguisher predicate `Within`, the ideal joint execution with uncertified `noncomputable`
simulator `beaverMulSim` and the real joint execution in `beaverTripleWorld` are concretely
`0`-indistinguishable (`#5293`). -/
theorem beaverMul_indistinguishableWithin {Resource : Type*} {p : ℕ → ℕ} [∀ κ, NeZero (p κ)]
    {m : ℕ} (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (xy : ∀ κ, Fin m → ZMod (p κ) × ZMod (p κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I) → PartyView (fun _ => ZMod (p κ) × ZMod (p κ)) (fun _ => Unit)
        (beaverMulSchedule (p κ) m) i) × (Fin m → ZMod (p κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (sharedMulFunctionality m) I (beaverMulSim (p κ) m I) (xy κ)
          >>= D κ))
      (fun D κ =>
        ((beaverMulProtocol (p κ) m).realJoint (beaverTripleWorld (p κ) m) I (xy κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ProbComp.eval_bind, perfectSemiHonestPrivateProper_beaverMul (p κ) m I hI (xy κ)]
    exact (Game.advantage_self _).le

end Cslib.Crypto.Protocols.MPC.Beaver
