/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BGW

/-!
# Concrete-Security Bounds for Semi-Honest BGW Arithmetic Gates (`2t < m`)

This module lifts the exact $t$-privacy and degree-reduction theorems of
`CslibFrontier.Crypto.Protocols.MPC.BGW` into concrete `0`-error `Game.IndistinguishableWithin`
statements parameterized by arbitrary coalition size `|I| ≤ params.threshold` and arbitrary
adversary/distinguisher admissibility predicates `Within`.

## Main results

* `Cslib.Crypto.Protocols.MPC.BGW.bgwSum_semiHonestAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwSum_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` security of the 2-round `m`-party `bgwSumProtocol` against every
  static coalition `I` of size at most `params.threshold` (`2 * threshold < m`), for arbitrary
  input tuples `x` and distinguishers `D`.
* `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReduction_indistinguishableWithin`: concrete
  `0`-error `Game.IndistinguishableWithin` privacy of the 1-round `bgwDegreeReductionProtocol`
  marginal views against every coalition `I` of size at most `params.threshold`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BGW

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped NNReal

private theorem advantage_eval_eq_of_eq {α : Type} {p q : PMF α} (hpq : p = q)
    (D : α → ProbComp Bool) :
    Game.advantage (p.bind fun r => ProbComp.eval (D r)) (q.bind fun r => ProbComp.eval (D r)) =
      0 := by
  rw [hpq]
  exact Game.advantage_self _

/-- **Concrete `0` advantage of `bgwSumProtocol`:** for every Shamir parameter bundle
`params : Params F (Fin m)` and every coalition `I` of size `≤ params.threshold`,
`semiHonestAdvantage` between the ideal and real joint distributions is `0` for all inputs `x` and
distinguishers `D`. -/
theorem bgwSum_semiHonestAdvantage_eq_zero {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Params F (Fin m)) {I : Finset (Fin m)} (hI : I.card ≤ params.threshold)
    (x : Fin m → F)
    (D : ((i : I) → PartyView (fun _ => F) (fun _ => Randomness params)
        (bgwSumSchedule m F) i) × (Fin m → F) → ProbComp Bool) :
    semiHonestAdvantage (bgwSumProtocol params) noOracleWorld (bgwSumFunctionality m)
      I (bgwSumSim params I) x D = 0 :=
  (perfectSemiHonestPrivateLe_bgwSum params).semiHonestAdvantage_eq_zero hI x D

/-- **Concrete `0`-error `Game.IndistinguishableWithin` security of `bgwSumProtocol`:** for a
security-parameter-indexed family of Shamir parameters `params : ∀ κ, Params (F κ) (Fin m)`
(`2 * threshold < m`), coalitions `I : ℕ → Finset (Fin m)` with `(I κ).card ≤ (params κ).threshold`,
and arbitrary input schedules `x`, the ideal and real joint view-and-output games are concretely
`0`-indistinguishable against any distinguisher class `Within`. -/
theorem bgwSum_indistinguishableWithin {Resource : Type*} {F : ℕ → Type}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (hI : ∀ κ, (I κ).card ≤ (params κ).threshold) (x : ∀ κ, Fin m → F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ) (fun _ => Randomness (params κ))
        (bgwSumSchedule m (F κ)) i) × (Fin m → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (bgwSumFunctionality m) (I κ) (bgwSumSim (params κ) (I κ)) (x κ)
          >>= D κ))
      (fun D κ =>
        ((bgwSumProtocol (params κ)).realJoint noOracleWorld (I κ) (x κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    have h := bgwSum_semiHonestAdvantage_eq_zero (params κ) (hI κ) (x κ) (D κ)
    exact le_of_eq (by simpa only [semiHonestAdvantage] using h)

/-- **Concrete `0`-error `Game.IndistinguishableWithin` privacy of `bgwDegreeReductionProtocol`:**
against any coalition `I` of size `≤ (params κ).threshold` and any distinguisher class `Within`,
distinguishing the real coalition view marginal of `bgwDegreeReductionProtocol` from the simulator
`bgwDegreeReductionViewSim` has exact concrete advantage `0`. -/
theorem bgwDegreeReduction_indistinguishableWithin {Resource : Type*} {F : ℕ → Type}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (hI : ∀ κ, (I κ).card ≤ (params κ).threshold) (uv : ∀ κ, Fin m → F κ × F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Randomness (params κ))
        (allToAllSchedule m (spec := noOracleSpec) (F κ)) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        (((bgwDegreeReductionProtocol (params κ)).evalWith noOracleWorld (uv κ)).map
          (fun r => (I κ).restrict r.1)).bind fun v => ProbComp.eval (D κ v))
      (fun D κ =>
        ProbComp.eval (bgwDegreeReductionViewSim (params κ) (I κ) ((I κ).restrict (uv κ)) >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ProbComp.eval_bind]
    exact le_of_eq (advantage_eval_eq_of_eq
      (map_restrict_evalWith_bgwDegreeReductionProtocol (params κ) (I κ) (hI κ) (uv κ)) (D κ))

end Cslib.Crypto.Protocols.MPC.BGW
