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

This module lifts the exact semi-honest privacy theorem of
`CslibFrontier.Crypto.Protocols.MPC.Beaver` into a canonical `0`-error
`Game.IndistinguishableWithin` statement for `beaverMulProtocol` in `beaverTripleWorld`.

## Scope and gaps

* **Share-to-share ideal functionality (`sharedMulFunctionality`):**
  `beaverMul_indistinguishableWithin` holds for every static coalition `I : Finset (Fin m)`
  (including `I = Finset.univ` and `m = 0`) because `sharedMulFunctionality m` is a share-to-share
  functionality taking each party's input shares `(x_i, y_i)` (so at `I = Finset.univ` the
  corrupted inputs already determine the full product inside `I`'s functionality inputs);
  proper-coalition triple-share marginal uniformity (`I ≠ Finset.univ`) is separately captured by
  `eval_restrict_beaverTripleFunctionality`.
* **Ideal-oracle hybrid model and uncertified simulator (`#5293`):**
  `beaverMul_indistinguishableWithin` holds in the ideal `beaverTripleWorld` oracle-hybrid model
  with the unrestricted `noncomputable` `ProbComp` simulator `beaverMulSim` lacking a
  polynomial-time efficiency certificate (`#5293`).

## Main results

* `Cslib.Crypto.Protocols.MPC.Beaver.beaverMul_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` security of `beaverMulProtocol` in `beaverTripleWorld` for any
  static coalition `I : Finset (Fin m)`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Beaver

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped NNReal

/-! ### Positive `0`-error concrete privacy in `beaverTripleWorld` -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` security of `beaverMulProtocol`:** for
modulus family `p : ℕ → ℕ` (`NeZero (p κ)`), any static coalition `I : Finset (Fin m)`, and any
distinguisher predicate `Within`, the ideal joint execution with uncertified `noncomputable`
simulator `beaverMulSim` and the real joint execution in `beaverTripleWorld` are concretely
`0`-indistinguishable (`#5293`). -/
theorem beaverMul_indistinguishableWithin {Resource : Type*} {p : ℕ → ℕ} [∀ κ, NeZero (p κ)]
    {m : ℕ} (I : Finset (Fin m)) (xy : ∀ κ, Fin m → ZMod (p κ) × ZMod (p κ))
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
    rw [ProbComp.eval_bind, perfectSemiHonestPrivate_beaverMul (p κ) m I (xy κ)]
    exact (Game.advantage_self _).le

end Cslib.Crypto.Protocols.MPC.Beaver
