/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Concrete

/-!
# Concrete Game Clients and Finite Witnesses for Correlated-Source OT

End-to-end finite instantiations and regression checks for
`CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Concrete`: fixed-`n` zero-advantage for
`deal211ROTProto` over `deal211` against coalition `{1}`, mutual-information impossibility at
`k = 2` with a `Within` predicate inspecting `eqViewDistinguisher`, and the explicit
advantage-`1 / 2` attack (`not_deal211LeakTwoROT_indistinguishableWithin_lt`) with a `Within`
predicate inspecting `leakTwoROTDistinguisher`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteOtCorrelatedBound

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-- Concrete `k = 1` zero-advantage check: at fixed index `n = 0` and corrupt Bob `{1}`,
`deal211ROTProto` has `Game.advantage = 0` against `deal211ROTSim` for the slot-0 choice-bit
distinguisher. -/
theorem deal211_oneROT_bob_choiceBit_zero_advantage :
    Game.advantage
      (corrSemiHonestRealGame (fun _ => deal211ROTProto)
        (fun _ _ => dealSource deal211) (fun _ => {1}) (fun _ _ => ())
        (fun _ (_, out) => pure (out 1 0).1) 0)
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 1)
        (fun _ => deal211ROTSim) (fun _ => {1}) (fun _ _ => ())
        (fun _ (_, out) => pure (out 1 0).1) 0) = 0 :=
  advantage_corrSemiHonest_eq_zero_of_perfect
    (fun _ => deal211ROTProto) (fun _ _ => dealSource deal211)
    (fun _ => rotFunctionality 1) (fun _ => deal211ROTSim)
    (fun _ => {1}) (fun _ _ => ()) (fun _ (_, out) => pure (out 1 0).1) 0
    (by decide) perfectSemiHonestPrivate_deal211ROTProto

/-- Mutual-information threshold impossibility: no 0-round (`sc := []`), 0-coin
(`Coins := fun _ => Unit`) `2`-ROT protocol and simulator over `deal211` can satisfy zero concrete
`Game.IndistinguishableWithin` error for all proper coalitions under the non-trivial predicate
`Within _ n _ D := n = 0 ∧ ∃ v₀, D 0 v₀ = pure true`, which inspects `eqViewDistinguisher`. -/
theorem deal211_twoROT_zero_error_impossible
    (proto : Protocol 2 noOracleSpec []
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      (fun _ => Unit) (fun _ => Fin 2 → Bool × Bool))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator []
        (fun _ => Unit)
        (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        (fun _ => Unit) (fun _ => Fin 2 → Bool × Bool) I) :
    ¬ ∀ I, I ≠ Finset.univ →
      Game.IndistinguishableWithin
        (corrSemiHonestRealGame (fun _ => proto)
          (fun _ _ => dealSource deal211) (fun _ => I)
          (fun _ _ => ()))
        (corrSemiHonestIdealGame (fun _ => rotFunctionality 2)
          (fun _ => S) (fun _ => I) (fun _ _ => ()))
        (fun (n : ℕ) (_ : Unit) D => n = 0 ∧ ∃ v₀, D 0 v₀ = pure true) (fun _ _ => 0) :=
  not_corrROT_zeroIndistinguishable_of_deal211_two_le le_rfl proto S
    (fun _ n _ D => n = 0 ∧ ∃ v₀, D 0 v₀ = pure true)
    (fun _ _ v₀ => ⟨(), rfl, v₀, by simp [eqViewDistinguisher]⟩)

/-- Concrete `1 / 2`-advantage attack check on `deal211LeakTwoROTProto`: no simulator `S` achieves
concrete advantage `< 1 / 4` under a non-trivial `Within` predicate inspecting
`leakTwoROTDistinguisher`. -/
theorem deal211_leakTwoROT_breaks_quarter
    (S : ℕ → (I : Finset (Fin 2)) →
      SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
        (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211LeakTwoROTCoins
        (fun _ => Fin 2 → Bool × Bool) I) :
    ¬ Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto)
        (fun _ _ => dealSource deal211)
        (fun _ => {1}) (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
        (fun _ => {1}) (fun _ _ => ()))
      (fun (n : ℕ) (_ : Unit) D =>
        n = 0 ∧ D 0
          (fun ⟨_, hi⟩ => cast
            (congrArg (PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
              Deal211LeakTwoROTCoins deal211LeakTwoROTSc) (Finset.mem_singleton.mp hi).symm)
            ⟨(0 : Fin 4), false, (fun _ => 0, (fun _ => (true, true), ()))⟩,
          Fin.cases (fun _ => (false, false)) (fun _ _ => (false, false))) = pure false)
      (fun _ _ => 1 / 4) :=
  not_deal211LeakTwoROT_indistinguishableWithin_lt S
    (fun n _ D =>
      n = 0 ∧ D 0
        (fun ⟨_, hi⟩ => cast
          (congrArg (PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
            Deal211LeakTwoROTCoins deal211LeakTwoROTSc) (Finset.mem_singleton.mp hi).symm)
          ⟨(0 : Fin 4), false, (fun _ => 0, (fun _ => (true, true), ()))⟩,
        Fin.cases (fun _ => (false, false)) (fun _ _ => (false, false))) = pure false)
    (fun _ _ => 1 / 4) ()
    ⟨rfl, by simp [leakTwoROTDistinguisher, otSelect]⟩
    (by norm_num)

end CslibFrontierTests.Crypto.ConcreteOtCorrelatedBound
