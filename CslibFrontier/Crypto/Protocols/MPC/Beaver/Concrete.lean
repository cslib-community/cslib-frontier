/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Beaver
public import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring

/-!
# Concrete-Security Bounds for Beaver Triple Multiplication, Squaring, and Sacrifice Checks

This module lifts the exact dishonest-majority (`I ≠ Finset.univ`) semi-honest privacy theorems of
`CslibFrontier.Crypto.Protocols.MPC.Beaver` and `CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring`,
together with the `2 / q` authenticated squaring sacrifice soundness bound and the `≥ 1 / 2`
unauthenticated tampered-opening lower bound, into canonical `Game.IndistinguishableWithin` and
`Game.SuccWithin` statements.

## Main results

* `Cslib.Crypto.Protocols.MPC.Beaver.beaverMul_semiHonestAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverMul_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` privacy of `beaverMulProtocol p m` in `beaverTripleWorld p m`
  for every proper coalition `I ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.MPC.Beaver.beaverSquare_semiHonestAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverSquare_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` privacy of `beaverSquareProtocol p m` in `squareTripleWorld p m`
  for every proper coalition `I ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.MPC.Beaver.squareSacrificePair_succWithin`: concrete `2 / q`
  `Game.SuccWithin` soundness bound for sacrificing an authenticated squaring pair.
* `Cslib.Crypto.Protocols.MPC.Beaver.not_tamperedOpeningBitGame_indistinguishableWithin`:
  concrete `1 / 2` lower bound showing that unauthenticated output-share openings break
  indistinguishability below `1 / 2` against any input-independent guesser.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Beaver

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.BeaverSquaring
open Cslib.Probability
open scoped NNReal

/-- **Concrete `0` advantage of `beaverMulProtocol`:** for every proper coalition
`I ≠ Finset.univ` (`I.card < m`), input tuple `xy`, and distinguisher `D`, `semiHonestAdvantage`
is `0`. -/
theorem beaverMul_semiHonestAdvantage_eq_zero (p m : ℕ) [NeZero p]
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (xy : Fin m → ZMod p × ZMod p)
    (D : ((i : I) → PartyView (fun _ => ZMod p × ZMod p) (fun _ => Unit)
        (beaverMulSchedule p m) i) × (Fin m → ZMod p) → ProbComp Bool) :
    semiHonestAdvantage (beaverMulProtocol p m) (beaverTripleWorld p m)
      (sharedMulFunctionality m) I (beaverMulSim p m I) xy D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (perfectSemiHonestPrivateProper_beaverMul p m I hI xy) D

/-- **Concrete `0`-error `Game.IndistinguishableWithin` security of `beaverMulProtocol`:** for
modulus family `p : ℕ → ℕ` (`NeZero (p κ)`), any proper coalition `I ≠ Finset.univ`, and any
distinguisher predicate `Within`, ideal and real joint distributions are `0`-indistinguishable. -/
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
    have h := beaverMul_semiHonestAdvantage_eq_zero (p κ) m hI (xy κ) (D κ)
    exact le_of_eq (by simpa only [semiHonestAdvantage] using h)

/-- **Concrete `0` advantage of `beaverSquareProtocol`:** for every proper coalition
`I ≠ Finset.univ`, input shares `x`, and distinguisher `D`, `semiHonestAdvantage` is `0`. -/
theorem beaverSquare_semiHonestAdvantage_eq_zero (p m : ℕ) [NeZero p]
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (x : Fin m → ZMod p)
    (D : ((i : I) → PartyView (fun _ => ZMod p) (fun _ => Unit)
        (beaverSquareSchedule p m) i) × (Fin m → ZMod p) → ProbComp Bool) :
    semiHonestAdvantage (beaverSquareProtocol p m) (squareTripleWorld p m)
      (sharedSquareFunctionality m) I (beaverSquareSim p m I) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (perfectSemiHonestPrivateProper_beaverSquare p m I hI x) D

/-- **Concrete `0`-error `Game.IndistinguishableWithin` security of `beaverSquareProtocol`:** for
modulus family `p : ℕ → ℕ` (`NeZero (p κ)`) and any proper coalition `I ≠ Finset.univ`, ideal and
real joint distributions are `0`-indistinguishable against any distinguisher predicate `Within`. -/
theorem beaverSquare_indistinguishableWithin {Resource : Type*} {p : ℕ → ℕ} [∀ κ, NeZero (p κ)]
    {m : ℕ} (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : ∀ κ, Fin m → ZMod (p κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I) → PartyView (fun _ => ZMod (p κ)) (fun _ => Unit)
        (beaverSquareSchedule (p κ) m) i) × (Fin m → ZMod (p κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (sharedSquareFunctionality m) I (beaverSquareSim (p κ) m I) (x κ)
          >>= D κ))
      (fun D κ =>
        ((beaverSquareProtocol (p κ) m).realJoint (squareTripleWorld (p κ) m) I (x κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    have h := beaverSquare_semiHonestAdvantage_eq_zero (p κ) m hI (x κ) (D κ)
    exact le_of_eq (by simpa only [semiHonestAdvantage] using h)

/-- **Concrete `2 / q` `Game.SuccWithin` soundness of authenticated squaring sacrifice:**
whenever `Δ₁ ≠ 0` (`s - r² ≠ 0`), sacrificing an auxiliary pair succeeds with probability at most
`2 / q κ`. -/
theorem squareSacrificePair_succWithin {Adversary Resource : Type*} {q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (Δ₁ Δ₂ : Adversary → ∀ κ, ZMod (q κ)) (hΔ : ∀ A κ, Δ₁ A κ ≠ 0)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ProbComp.eval (squareSacrificePairGame (q κ) (Δ₁ A κ) (Δ₂ A κ)))
      Within (fun κ _ => (2 : ℝ≥0) / q κ) := fun κ _ A _ => by
  have hreal := probability_squareSacrificePairGame_le (hΔ A κ) (Δ₂ A κ)
  rw [← NNReal.coe_le_coe]
  simpa only [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]
    using hreal

/-- **Concrete `1 / 2` unauthenticated tampered-opening separation:** for any modulus `p ≥ 2`
and any input-independent guesser `blindGuess`, `tamperedOpeningRealBitGame p` is NOT concretely
indistinguishable from `tamperedOpeningIdealBitGame p blindGuess` at any error bound `ε < 1 / 2`
(illustrating why MAC authentication is needed against malicious output-share tampering). -/
theorem not_tamperedOpeningBitGame_indistinguishableWithin {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (blindGuess : ProbComp (ZMod p)) {ε : ℝ≥0} (hε : ε < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun (_ : Unit) _ => tamperedOpeningRealBitGame p)
      (fun _ _ => tamperedOpeningIdealBitGame p blindGuess)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro h
  have hle := h 0 () () trivial
  have hge := le_advantage_tamperedOpeningBitGame hp blindGuess
  exact absurd (hge.trans_lt (hle.trans_lt hε)) (lt_irrefl _)

end Cslib.Crypto.Protocols.MPC.Beaver
