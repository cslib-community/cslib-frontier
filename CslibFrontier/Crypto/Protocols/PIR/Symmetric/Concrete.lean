/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Toy
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete privacy bounds and batch attacks for symmetric PIR with preprocessing

This module lifts the server query-privacy and client data-privacy predicates on `Scheme`
(`CslibFrontier/Crypto/Protocols/PIR/Symmetric/Preprocessing.lean`) into resource-indexed
`Game.IndistinguishableWithin` statements over `Scheme.privacyGame` and `Scheme.dataPrivacyGame`,
and pairs them with the exact advantage-`1` server distinguishing attack `toyEqualityAttack`
against `toyScheme` (`CslibFrontier/Crypto/Protocols/PIR/Symmetric/Toy.lean`) whenever `2 ≤ n`
and `2 ≤ k`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.ServerPrivacyAdversary`:
  parameter-indexed challenge database `db`, batch query tuple pair `(q₀, q₁)`, and server-view
  distinguisher.
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.DataPrivacyAdversary`: parameter-indexed
  query tuple `q`, database pair `(d₀, d₁)`, and client-view distinguisher.
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.toyEqualityAttack`: concrete server-view
  adversary testing equality of the first two uploaded indices `τu 0 = τu 1`.

## Main results

* `Preprocessing.indistinguishableWithin_privacyGame_of_isPrivateWith`,
  `Preprocessing.indistinguishableWithin_privacyGame_of_isPerfectlyPrivate`,
  `Preprocessing.indistinguishableWithin_privacyGame_of_isPerfectlyPrivateOn`:
  general `Scheme`-level `Game.IndistinguishableWithin` query-privacy transfers.
* `Preprocessing.indistinguishableWithin_dataPrivacyGame_of_isDataPrivateWith`,
  `Preprocessing.indistinguishableWithin_dataPrivacyGame_of_isPerfectlyDataPrivate`:
  general `Scheme`-level `Game.IndistinguishableWithin` data-privacy transfers.
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.privacyAdvantage_toyEqualityAttack_eq_one`:
  exact `Scheme.privacyAdvantage` `1` for `toyEqualityAttack` against `toyScheme (n κ) (k κ)`
  whenever `2 ≤ n κ` and `2 ≤ k κ`.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing

open Cslib Cslib.Probability
open scoped ENNReal NNReal

/-- A parameter-indexed server query-privacy adversary against a `k κ`-batch SPIR family on
`n κ`-bit databases: at each parameter `κ`, it chooses a database `db κ`, two batch query tuples
`q₀ κ, q₁ κ : Fin (k κ) → Fin (n κ)`, and a distinguisher on the server view. -/
structure ServerPrivacyAdversary (n k : ℕ → ℕ) (R Toff Tu Td : ℕ → Type) where
  /-- Target database at parameter `κ`. -/
  db : ∀ κ, Fin (n κ) → Bool
  /-- First batch query tuple at parameter `κ`. -/
  q₀ : ∀ κ, Fin (k κ) → Fin (n κ)
  /-- Second batch query tuple at parameter `κ`. -/
  q₁ : ∀ κ, Fin (k κ) → Fin (n κ)
  /-- Boolean distinguisher on the server's view `(r, τoff, τu, τd)`. -/
  distinguish : ∀ κ, (R κ × Toff κ × Tu κ × Td κ) → Experiment

/-- A parameter-indexed client data-privacy adversary against a `k κ`-batch SPIR family on
`n κ`-bit databases: at each parameter `κ`, it chooses a batch query tuple `q κ`, two databases
`d₀ κ, d₁ κ : Fin (n κ) → Bool`, and a distinguisher on the client view. -/
structure DataPrivacyAdversary (n k : ℕ → ℕ) (St Toff Tu Td : ℕ → Type) where
  /-- Target batch query tuple at parameter `κ`. -/
  q : ∀ κ, Fin (k κ) → Fin (n κ)
  /-- First database at parameter `κ`. -/
  d₀ : ∀ κ, Fin (n κ) → Bool
  /-- Second database at parameter `κ`. -/
  d₁ : ∀ κ, Fin (n κ) → Bool
  /-- Boolean distinguisher on the client's view `(st, τoff, τu, τd)`. -/
  distinguish : ∀ κ, (St κ × Toff κ × Tu κ × Td κ) → Experiment

/-! ### General `Scheme`-level concrete privacy transfers -/

section PrivacyBounds

/-- Relate `Game.advantage` on `Scheme.privacyGame` to `Scheme.privacyAdvantage`. -/
theorem advantage_privacyGame_eq_privacyAdvantage
    {n k : ℕ} {R St Toff Tu Td : Type} (P : Scheme n k R St Toff Tu Td)
    (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) :
    Game.advantage (P.privacyGame D Q₀ adv) (P.privacyGame D Q₁ adv) =
      P.privacyAdvantage D Q₀ Q₁ adv := by
  rw [← Scheme.eval_privacyExperiment_eq_privacyGame,
    ← Scheme.eval_privacyExperiment_eq_privacyGame,
    Scheme.privacyExperiment_eq_serverView_bind,
    Scheme.privacyExperiment_eq_serverView_bind]
  exact (Scheme.privacyAdvantage_eq_distAdvantage P D Q₀ Q₁ adv).symm

/-- Relate `Game.advantage` on `Scheme.dataPrivacyGame` to `Scheme.dataPrivacyAdvantage`. -/
theorem advantage_dataPrivacyGame_eq_dataPrivacyAdvantage
    {n k : ℕ} {R St Toff Tu Td : Type} (P : Scheme n k R St Toff Tu Td)
    (D₀ D₁ : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (St × Toff × Tu × Td) → Experiment) :
    Game.advantage (P.dataPrivacyGame D₀ Q adv) (P.dataPrivacyGame D₁ Q adv) =
      P.dataPrivacyAdvantage D₀ D₁ Q adv := by
  rw [← Scheme.eval_dataPrivacyExperiment_eq_dataPrivacyGame,
    ← Scheme.eval_dataPrivacyExperiment_eq_dataPrivacyGame,
    Scheme.dataPrivacyExperiment_eq_clientView_bind,
    Scheme.dataPrivacyExperiment_eq_clientView_bind]
  exact (Scheme.dataPrivacyAdvantage_eq_distAdvantage P D₀ D₁ Q adv).symm

/-- Every `δ`-private SPIR family satisfies `Game.IndistinguishableWithin` on `Scheme.privacyGame`
with bound `δ` across any resource class `Within`. -/
theorem indistinguishableWithin_privacyGame_of_isPrivateWith
    {n k : ℕ → ℕ} {R St Toff Tu Td : ℕ → Type} {Resource : Type*}
    (P : ∀ κ, Scheme (n κ) (k κ) (R κ) (St κ) (Toff κ) (Tu κ) (Td κ))
    (δ : ℕ → ℝ≥0) (h : ∀ κ, (P κ).IsPrivateWith (δ κ))
    (Within : ℕ → Resource → ServerPrivacyAdversary n k R Toff Tu Td → Prop) :
    Game.IndistinguishableWithin
      (fun adv κ => (P κ).privacyGame (adv.db κ) (adv.q₀ κ) (adv.distinguish κ))
      (fun adv κ => (P κ).privacyGame (adv.db κ) (adv.q₁ κ) (adv.distinguish κ))
      Within (fun κ _ => δ κ) := by
  intro κ _ adv _
  rw [advantage_privacyGame_eq_privacyAdvantage]
  exact h κ (adv.db κ) (adv.q₀ κ) (adv.q₁ κ) (adv.distinguish κ)

/-- Every perfectly private SPIR family satisfies `0`-error `Game.IndistinguishableWithin` on
`Scheme.privacyGame` across any resource class `Within`. -/
theorem indistinguishableWithin_privacyGame_of_isPerfectlyPrivate
    {n k : ℕ → ℕ} {R St Toff Tu Td : ℕ → Type} {Resource : Type*}
    (P : ∀ κ, Scheme (n κ) (k κ) (R κ) (St κ) (Toff κ) (Tu κ) (Td κ))
    (h : ∀ κ, (P κ).IsPerfectlyPrivate)
    (Within : ℕ → Resource → ServerPrivacyAdversary n k R Toff Tu Td → Prop) :
    Game.IndistinguishableWithin
      (fun adv κ => (P κ).privacyGame (adv.db κ) (adv.q₀ κ) (adv.distinguish κ))
      (fun adv κ => (P κ).privacyGame (adv.db κ) (adv.q₁ κ) (adv.distinguish κ))
      Within (fun _ _ => 0) :=
  indistinguishableWithin_privacyGame_of_isPrivateWith P (fun _ => 0)
    (fun κ => (h κ).isPrivateWith_zero) Within

/-- Every SPIR family that is perfectly private on `S κ` satisfies `0`-error
`Game.IndistinguishableWithin` on `Scheme.privacyGame` across any resource class `Within` forcing
both query tuples into `S κ`. -/
theorem indistinguishableWithin_privacyGame_of_isPerfectlyPrivateOn
    {n k : ℕ → ℕ} {R St Toff Tu Td : ℕ → Type} {Resource : Type*}
    (P : ∀ κ, Scheme (n κ) (k κ) (R κ) (St κ) (Toff κ) (Tu κ) (Td κ))
    (S : ∀ κ, Set (Fin (k κ) → Fin (n κ)))
    (h : ∀ κ, (P κ).IsPerfectlyPrivateOn (S κ))
    (Within : ℕ → Resource → ServerPrivacyAdversary n k R Toff Tu Td → Prop)
    (hmem : ∀ κ r adv, Within κ r adv → adv.q₀ κ ∈ S κ ∧ adv.q₁ κ ∈ S κ) :
    Game.IndistinguishableWithin
      (fun adv κ => (P κ).privacyGame (adv.db κ) (adv.q₀ κ) (adv.distinguish κ))
      (fun adv κ => (P κ).privacyGame (adv.db κ) (adv.q₁ κ) (adv.distinguish κ))
      Within (fun _ _ => 0) := by
  intro κ r adv hW
  rw [advantage_privacyGame_eq_privacyAdvantage]
  exact le_of_eq ((h κ).privacyAdvantage_eq_zero (adv.db κ) (hmem κ r adv hW).1
    (hmem κ r adv hW).2 (adv.distinguish κ))

/-- Every `γ`-data-private SPIR family satisfies `Game.IndistinguishableWithin` on
`Scheme.dataPrivacyGame` with bound `γ` across any resource class `Within` ensuring the databases
agree on the queried coordinates. -/
theorem indistinguishableWithin_dataPrivacyGame_of_isDataPrivateWith
    {n k : ℕ → ℕ} {R St Toff Tu Td : ℕ → Type} {Resource : Type*}
    (P : ∀ κ, Scheme (n κ) (k κ) (R κ) (St κ) (Toff κ) (Tu κ) (Td κ))
    (γ : ℕ → ℝ≥0) (h : ∀ κ, (P κ).IsDataPrivateWith (γ κ))
    (Within : ℕ → Resource → DataPrivacyAdversary n k St Toff Tu Td → Prop)
    (hagree : ∀ κ r adv, Within κ r adv → adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ) :
    Game.IndistinguishableWithin
      (fun adv κ => (P κ).dataPrivacyGame (adv.d₀ κ) (adv.q κ) (adv.distinguish κ))
      (fun adv κ => (P κ).dataPrivacyGame (adv.d₁ κ) (adv.q κ) (adv.distinguish κ))
      Within (fun κ _ => γ κ) := by
  intro κ r adv hW
  rw [advantage_dataPrivacyGame_eq_dataPrivacyAdvantage]
  exact h κ (adv.d₀ κ) (adv.d₁ κ) (adv.q κ) (hagree κ r adv hW) (adv.distinguish κ)

/-- Every perfectly data-private SPIR family satisfies `0`-error `Game.IndistinguishableWithin` on
`Scheme.dataPrivacyGame` across any resource class `Within` ensuring database agreement on the
queried coordinates. -/
theorem indistinguishableWithin_dataPrivacyGame_of_isPerfectlyDataPrivate
    {n k : ℕ → ℕ} {R St Toff Tu Td : ℕ → Type} {Resource : Type*}
    (P : ∀ κ, Scheme (n κ) (k κ) (R κ) (St κ) (Toff κ) (Tu κ) (Td κ))
    (h : ∀ κ, (P κ).IsPerfectlyDataPrivate)
    (Within : ℕ → Resource → DataPrivacyAdversary n k St Toff Tu Td → Prop)
    (hagree : ∀ κ r adv, Within κ r adv → adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ) :
    Game.IndistinguishableWithin
      (fun adv κ => (P κ).dataPrivacyGame (adv.d₀ κ) (adv.q κ) (adv.distinguish κ))
      (fun adv κ => (P κ).dataPrivacyGame (adv.d₁ κ) (adv.q κ) (adv.distinguish κ))
      Within (fun _ _ => 0) :=
  indistinguishableWithin_dataPrivacyGame_of_isDataPrivateWith P (fun _ => 0)
    (fun κ => (h κ).isDataPrivateWith_zero) Within hagree

end PrivacyBounds

/-! ### Exact advantage-`1` batch equality attack against `toyScheme` -/

section EqualityAttack

/-- Concrete server equality attack against `toyScheme` whenever `1 ≤ n κ` (enforced by
`[∀ κ, NeZero (n κ)]`): compares repeated tuple `(0, 0, …)` (`q₀`) against distinct-prefix tuple
`(0, 1, …)` (`q₁`) by checking whether the first two uploaded indices `τu 0` and `τu 1` collide
whenever `2 ≤ k κ`. -/
@[expose] def toyEqualityAttack (n k : ℕ → ℕ) [∀ κ, NeZero (n κ)] :
    ServerPrivacyAdversary n k (fun κ => Fin (n κ) → Bool) (fun _ => Unit)
      (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool) where
  db _ _ := false
  q₀ _ _ := 0
  q₁ κ j := if j.val = 0 then 0 else ⟨1 % n κ, Nat.mod_lt _ (NeZero.pos (n κ))⟩
  distinguish κ := fun (_, _, τu, _) =>
    if hk : 2 ≤ k κ then
      pure (decide (τu ⟨0, Nat.lt_of_lt_of_le (by omega) hk⟩ =
        τu ⟨1, Nat.lt_of_lt_of_le (by omega) hk⟩))
    else pure false

private theorem privacyGame_toyEqualityAttack_eq_pure
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] {κ : ℕ} (hk : 2 ≤ k κ)
    (Q : Fin (k κ) → Fin (n κ)) (b : Bool)
    (hb : ∀ π : Equiv.Perm (Fin (n κ)),
      decide (π (Q ⟨0, Nat.lt_of_lt_of_le (by omega) hk⟩) =
        π (Q ⟨1, Nat.lt_of_lt_of_le (by omega) hk⟩)) = b) :
    (toyScheme (n κ) (k κ)).privacyGame
        ((toyEqualityAttack n k).db κ) Q ((toyEqualityAttack n k).distinguish κ) =
      PMF.pure b := by
  rw [← Scheme.eval_privacyExperiment_eq_privacyGame,
    Scheme.privacyExperiment_eq_serverView_bind, ProbComp.eval_bind,
    ← PMF.map_id ((ProbComp.eval ((toyScheme (n κ) (k κ)).serverView _ Q)).bind _),
    Cslib.Probability.PMF.map_eq_pure_iff]
  intro v hv
  simp only [PMF.mem_support_bind_iff] at hv
  rcases hv with ⟨⟨_, _, τu, _⟩, hsupp, hv⟩
  simp only [Scheme.serverView, Scheme.serverViewAt, toyScheme, bind_assoc, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hsupp
  rcases hsupp with ⟨_, _, π, _, htu⟩
  have hτ : τu = ⇑π ∘ Q := congrArg (fun x => x.2.2.1) htu
  rw [hτ] at hv
  simp only [toyEqualityAttack, hk, ↓reduceDIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv
  exact hv.trans (hb π)

/-- Exact `Scheme.privacyAdvantage` `1` for `toyEqualityAttack` against `toyScheme (n κ) (k κ)`
whenever `2 ≤ n κ` and `2 ≤ k κ`. Combine with `Game.IndistinguishableWithin.not_of_lt` to refute
concrete privacy below `1`. -/
theorem privacyAdvantage_toyEqualityAttack_eq_one
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] {κ : ℕ} (hn : 2 ≤ n κ) (hk : 2 ≤ k κ) :
    (toyScheme (n κ) (k κ)).privacyAdvantage
      ((toyEqualityAttack n k).db κ) ((toyEqualityAttack n k).q₀ κ)
      ((toyEqualityAttack n k).q₁ κ) ((toyEqualityAttack n k).distinguish κ) = 1 := by
  have hq₀ : (toyScheme (n κ) (k κ)).privacyGame ((toyEqualityAttack n k).db κ)
      ((toyEqualityAttack n k).q₀ κ) ((toyEqualityAttack n k).distinguish κ) = PMF.pure true :=
    privacyGame_toyEqualityAttack_eq_pure hk ((toyEqualityAttack n k).q₀ κ) true fun _ => by
      simp [toyEqualityAttack]
  have hq₁ : (toyScheme (n κ) (k κ)).privacyGame ((toyEqualityAttack n k).db κ)
      ((toyEqualityAttack n k).q₁ κ) ((toyEqualityAttack n k).distinguish κ) = PMF.pure false := by
    refine privacyGame_toyEqualityAttack_eq_pure hk ((toyEqualityAttack n k).q₁ κ) false
      fun π => ?_
    have h1mod : (⟨1 % n κ, Nat.mod_lt _ (NeZero.pos (n κ))⟩ : Fin (n κ)) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < n κ)] at hval
    simp [toyEqualityAttack, π.injective.eq_iff, h1mod.symm]
  rw [← advantage_privacyGame_eq_privacyAdvantage, hq₀, hq₁, Game.advantage_pure_false]
  simp [Game.succProbability]

end EqualityAttack

end Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing
