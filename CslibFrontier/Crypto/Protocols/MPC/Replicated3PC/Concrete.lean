/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC

/-!
# Concrete-Security Bounds for 3-Party Replicated Secret Sharing Multiplication (`t = 1`)

This module lifts the exact `1`-privacy of replicated additive sharings
(`eval_partyHold_sampleAdditiveShares`) and the share-to-share simulation of `rss3MulProtocol`
(`perfectSemiHonestPrivateWithSetup_rss3Mul`)
from `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC` into concrete `0`-error
`Game.IndistinguishableWithin` statements over arbitrary commutative finite rings `R` (including
composite integer rings `ZMod (2 ^ k)`).

## Main results

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3Share_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` `1`-privacy of any single party `i : Fin 3`'s replicated share pair
  `(x_i, x_{i+1})` under `ProbComp.sampleAdditiveShares 3 s` against `PMF.uniformOfFintype (R × R)`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3Mul_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` semi-honest simulation of `rss3MulProtocol R` with correlated
  zero-sharing setup `rss3ZeroSetup R` against every coalition `I : Finset (Fin 3)` (in particular
  any `1`-party threshold coalition `{i}`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Replicated3PC

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped NNReal

/-- **Concrete `0`-error `1`-privacy of `RSS3Share`:** for any ring family `R : ℕ → Type`
(e.g. `ZMod (2 ^ k)`), any secret schedule `s`, and any single party `i : Fin 3`, distinguishing
party `i`'s held share pair `(x i, x (i + 1))` from fresh uniform `R × R` has advantage `0`. -/
theorem rss3Share_indistinguishableWithin {Resource : Type*} {R : ℕ → Type}
    [∀ κ, AddCommGroup (R κ)] [∀ κ, Fintype (R κ)]
    (s : ∀ κ, R κ) (i : Fin 3)
    (Within : ℕ → Resource → (∀ κ, R κ × R κ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (s κ))).map
          (fun x => partyHold x i)).bind fun p => ProbComp.eval (D κ p))
      (fun D κ =>
        ProbComp.eval (ProbComp.uniform (R κ × R κ) >>= D κ))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [ProbComp.eval_bind, eval_partyHold_sampleAdditiveShares (s κ) i, ProbComp.eval_uniform]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error `Game.IndistinguishableWithin` simulation of `rss3MulProtocol`:**
for any commutative finite ring family `R : ℕ → Type`, any coalition `I : Finset (Fin 3)` (for
example a `t = 1` singleton `{i}`), and any consistent replicated input sharings `(x, y)`, the ideal
joint execution under `rss3MulFunctionality (R κ)` and `rss3MulSetupSim (R κ) I` is concretely
`0`-indistinguishable from `rss3MulProtocol (R κ)` under `rss3ZeroSetup (R κ)` against every
distinguisher class `Within`. -/
theorem rss3Mul_indistinguishableWithin {Resource : Type*} {R : ℕ → Type}
    [∀ κ, CommRing (R κ)] [∀ κ, Fintype (R κ)]
    (I : Finset (Fin 3)) (x y : ∀ κ, RSS3Share (R κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I) → PartyView (fun _ => RSS3MulPartyInput (R κ)) (fun _ => Unit)
        (rss3MulSchedule (R κ)) i) × (Fin 3 → R κ × R κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (rss3MulFunctionality (R κ)) I (rss3MulSetupSim (R κ) I)
          (fun i => ⟨partyHold (x κ) i, partyHold (y κ) i⟩) >>= D κ))
      (fun D κ =>
        ((ProbComp.eval (rss3ZeroSetup (R κ) (x κ, y κ))).bind
          ((rss3MulProtocol (R κ)).realJoint noOracleWorld I)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [ProbComp.eval_bind, perfectSemiHonestPrivateWithSetup_rss3Mul (R κ) I (x κ) (y κ)]
  exact (Game.advantage_self _).le

end Cslib.Crypto.Protocols.MPC.Replicated3PC
