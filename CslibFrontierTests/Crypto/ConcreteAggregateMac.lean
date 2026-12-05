/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AggregateMAC.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for concrete AggregateMAC games

Non-trivial finite instantiations (`ZMod 7` RO and Base-MAC transfer, `ZMod 2` exponent-two
cancellation attacks) verifying `aggMacStaticRO_succWithin`, `aggMacCondRO_succWithin`,
`aggMacValidSum_succWithin`, `succWithin_aggMacFreshForge_of_baseMac`,
`not_aggMacROUnconstrained_succWithin_of_admits`, and `not_aggMacCancelMiddle_succWithin_of_admits`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteAggregateMac

open Cslib.Crypto
open Cslib.Crypto.Primitives.AggregateMAC
open Cslib.Probability
open scoped NNReal

theorem aggMacStaticRO7_bound :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    Game.SuccWithin (aggMacStaticROGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      queries)
      (fun n (_ : Unit) A => (∀ v, A.pickFresh n v ∉ queries n) ∧
        (∀ v, Nat.Coprime (entryCount (A.forge n v).entries (A.pickFresh n v))
          (Fintype.card (ZMod 7))))
      (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  dsimp only
  have h := aggMacStaticRO_succWithin (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
    (fun _ => {⟨0, 0⟩})
    (fun n (_ : Unit) A => (∀ v, A.pickFresh n v ∉ ({⟨0, 0⟩} : Finset _)) ∧
      (∀ v, Nat.Coprime (entryCount (A.forge n v).entries (A.pickFresh n v))
        (Fintype.card (ZMod 7))))
    fun _ _ _ h => h
  simpa only [ZMod.card, Nat.cast_ofNat] using h

theorem aggMacCondRO7_bound :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    Game.SuccWithin (aggMacCondROGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      queries (fun _ _ => 0))
      (fun n (_ : Unit) A => A.eStar n ∉ queries n ∧
        Nat.Coprime (entryCount (A.attempt n).entries (A.eStar n)) (Fintype.card (ZMod 7)))
      (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  dsimp only
  have h := aggMacCondRO_succWithin (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
    (fun _ => {⟨0, 0⟩}) (fun _ _ => 0)
    (fun n (_ : Unit) A => A.eStar n ∉ ({⟨0, 0⟩} : Finset _) ∧
      Nat.Coprime (entryCount (A.attempt n).entries (A.eStar n)) (Fintype.card (ZMod 7)))
    fun _ _ _ h => h
  simpa only [ZMod.card, Nat.cast_ofNat] using h

theorem aggMacValidSum7_zero
    {Resource : Type} (Within : ℕ → Resource →
      ValidSumAdversary (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7) → Prop) :
    Game.SuccWithin (aggMacValidSumGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      (fun _ => PMF.pure fun e => ((e.key : ZMod 7) + (e.msg : ZMod 7))))
      Within (fun _ _ => 0) :=
  aggMacValidSum_succWithin _ _ _ _ Within

theorem aggMacFreshForge7_transfer
    (keyDist : ∀ _ : ℕ, PMF (ZMod 7))
    (mac : ∀ _ : ℕ, ZMod 7 → Entry (Fin 2) (Fin 2) → ZMod 7)
    {WithinAgg : ℕ → ℕ → AggMacFreshForger (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7) →
      Prop}
    {WithinBase : ℕ → ℕ → BaseMacForger (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7) →
      Prop}
    {ε : ℕ → ℕ → ℝ≥0}
    (hBase : Game.SuccWithin (baseMacForgeGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      (fun _ => ZMod 7) keyDist mac) WithinBase ε)
    (mapRes : ℕ → ℕ → ℕ)
    (hwithin : ∀ n r A, WithinAgg n r A →
      WithinBase n (mapRes n r)
        (aggToBaseMacForger (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7) A)) :
    Game.SuccWithin (aggMacFreshForgeGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      (fun _ => ZMod 7) keyDist mac) WithinAgg (fun n r => ε n (mapRes n r)) :=
  succWithin_aggMacFreshForge_of_baseMac _ _ _ _ keyDist mac hBase mapRes hwithin

theorem aggMacDupRO_zmod2_breaks :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    ¬ Game.SuccWithin (aggMacROUnconstrainedGame (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) queries)
      (fun (_ : ℕ) (_ : Unit) A => A = aggMacDupROAttacker (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) queries (fun _ => ⟨1, 1⟩))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aggMacROUnconstrained_succWithin_of_admits (fun _ => Fin 2) (fun _ => Fin 2)
    (fun _ => ZMod 2) (fun _ => {⟨0, 0⟩}) (fun _ => ⟨1, 1⟩)
    (fun (_ : ℕ) (_ : Unit) A => A = aggMacDupROAttacker (fun _ => Fin 2)
      (fun _ => Fin 2) (fun _ => ZMod 2) (fun _ => {⟨0, 0⟩}) (fun _ => ⟨1, 1⟩))
    (n := 0) (r := ()) (fun x => by decide +revert) (by decide) rfl (by norm_num)

theorem aggMacCancelMiddle_zmod2_breaks :
    ¬ Game.SuccWithin (aggMacCancelMiddleGame (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => PMF.pure (fun _ => 1, fun _ => ⟨0, 0⟩, fun _ => ⟨1, 1⟩,
          fun _ => ⟨0, 1⟩)))
      (fun (_ : ℕ) (_ : Unit) A => A = aggMacCancelMiddleAttacker (fun _ => Fin 2)
        (fun _ => Fin 2) (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aggMacCancelMiddle_succWithin_of_admits (fun _ => Fin 2) (fun _ => Fin 2)
    (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => PMF.pure (fun _ => 1, fun _ => ⟨0, 0⟩, fun _ => ⟨1, 1⟩, fun _ => ⟨0, 1⟩))
    (fun (_ : ℕ) (_ : Unit) A => A = aggMacCancelMiddleAttacker (fun _ => Fin 2)
      (fun _ => Fin 2) (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1))
    (n := 0) (res := ()) (fun x => by decide +revert) rfl (by norm_num)

end CslibFrontierTests.Crypto.ConcreteAggregateMac
