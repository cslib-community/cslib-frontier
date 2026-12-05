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
`CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Concrete`: `k = 1` zero-error
`deal211ROTProto` tightness over `deal211`, mutual-information impossibility at `k = 2`, and
the explicit advantage-`1 / 2` attack (`not_deal211LeakTwoROT_indistinguishableWithin_lt`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteOtCorrelatedBound

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-- Explicit `k = 1` tightness instantiation: `deal211ROTProto` achieves
zero concrete `Game.IndistinguishableWithin` error over `deal211` against
any proper coalition `I n`. -/
theorem deal211_oneROT_zero_error {Resource : Type*}
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (Within : ℕ → Resource → (∀ n, (((i : I n) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211ROTCoins deal211ROTSc i.val) ×
      ((i : Fin 2) → Fin 1 → Bool × Bool)) →
      ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211ROTProto)
        (fun _ _ => dealSource deal211) I (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 1)
        (fun _ => deal211ROTSim) I (fun _ _ => ()))
      Within (fun _ _ => 0) :=
  deal211ROTProto_indistinguishableWithin I hI Within

/-- Mutual-information threshold impossibility: no 0-coin `2`-ROT
protocol and simulator over `deal211` can satisfy zero concrete
`Game.IndistinguishableWithin` error for all proper coalitions. -/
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
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  not_corrROT_zeroIndistinguishable_of_deal211_two_le le_rfl proto S
    (fun _ _ _ _ => True) (fun _ _ _ => ⟨(), trivial⟩)

/-- Concrete `1 / 2`-advantage attack check on
`deal211LeakTwoROTProto`: no simulator `S` achieves concrete advantage
`< 1 / 4` when `Within` accepts `leakTwoROTDistinguisher`. -/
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
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => 1 / 4) :=
  not_deal211LeakTwoROT_indistinguishableWithin_lt S
    (fun _ _ _ => True) (fun _ _ => 1 / 4) () trivial
    (by norm_num)

end CslibFrontierTests.Crypto.ConcreteOtCorrelatedBound
