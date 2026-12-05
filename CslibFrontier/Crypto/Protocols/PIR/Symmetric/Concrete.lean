/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Toy
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete privacy bounds and batch attacks for symmetric PIR with preprocessing

This module lifts the server query-privacy and client data-privacy results from
`CslibFrontier/Crypto/Protocols/PIR/Symmetric/Preprocessing.lean` and
`CslibFrontier/Crypto/Protocols/PIR/Symmetric/Toy.lean` into resource-indexed
`Game.IndistinguishableWithin` statements over `Scheme.privacyExperiment` and
`Scheme.dataPrivacyExperiment` (connected via `Scheme.eval_privacyExperiment_eq_privacyGame` and
`Scheme.eval_dataPrivacyExperiment_eq_dataPrivacyGame`), and constructs the exact advantage-`1`
server distinguishing attack refuting privacy of `toyScheme` whenever `2 ≤ n` and `2 ≤ k`.

## Main definitions

* `ServerPrivacyAdversary`: parameter-indexed challenge database `db`, batch query tuple pair
  `(q₀, q₁)`, and server-view distinguisher.
* `DataPrivacyAdversary`: parameter-indexed query tuple `q`, database pair `(d₀, d₁)`, and
  client-view distinguisher.
* `toyEqualityAttack`: concrete server-view adversary testing equality of the first two uploaded
  indices `τu 0 = τu 1`.

## Main results

* `toyScheme_privacy_indistinguishableWithin_of_le_one`: exact `0`-error concrete query privacy
  of `toyScheme` whenever `k κ ≤ 1` for all `κ`.
* `toyScheme_injective_privacy_indistinguishableWithin`: exact `0`-error concrete query privacy of
  `toyScheme` across any resource class restricting both batch query tuples to be injective.
* `toyScheme_dataPrivacy_indistinguishableWithin`: exact `0`-error concrete data privacy of
  `toyScheme` across databases agreeing on the batch.
* `parallelToyScheme_privacy_indistinguishableWithin` and
  `parallelToyScheme_dataPrivacy_indistinguishableWithin`: exact `0`-error concrete query and data
  privacy of `parallelToyScheme` for unrestricted `n, k`.
* `privacyExperiment_toyEqualityAttack_q₀`, `privacyExperiment_toyEqualityAttack_q₁`, and
  `not_toyScheme_privacy_indistinguishableWithin`: exact advantage `1` and concrete
  `Game.IndistinguishableWithin` refutation for `toyScheme` whenever `2 ≤ n κ` and `2 ≤ k κ` at
  some parameter `κ` and the resource class admits `toyEqualityAttack`.
-/

@[expose] public section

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

/-! ### Exact `0`-error concrete privacy bounds for `toyScheme` and `parallelToyScheme` -/

section PositiveBounds

private theorem serverPrivacy_indistinguishableWithin_of_eq_zero
    {n k : ℕ → ℕ} {R St Toff Tu Td : ℕ → Type} {Resource : Type*}
    (P : ∀ κ, Scheme (n κ) (k κ) (R κ) (St κ) (Toff κ) (Tu κ) (Td κ))
    (Within : ℕ → Resource → ServerPrivacyAdversary n k R Toff Tu Td → Prop)
    (hzero : ∀ κ r adv, Within κ r adv →
      (P κ).privacyAdvantage (adv.db κ) (adv.q₀ κ) (adv.q₁ κ) (adv.distinguish κ) = 0) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval
        ((P κ).privacyExperiment (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun adv κ => ProbComp.eval
        ((P κ).privacyExperiment (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      Within (fun _ _ => 0) := by
  intro κ r adv hW
  dsimp only
  rw [Scheme.privacyExperiment_eq_serverView_bind, Scheme.privacyExperiment_eq_serverView_bind]
  change distAdvantage ((P κ).serverView (adv.db κ) (adv.q₀ κ))
    ((P κ).serverView (adv.db κ) (adv.q₁ κ)) (adv.distinguish κ) ≤ 0
  rw [← Scheme.privacyAdvantage_eq_distAdvantage]
  exact le_of_eq (hzero κ r adv hW)

private theorem dataPrivacy_indistinguishableWithin_of_perfect
    {n k : ℕ → ℕ} {R St Toff Tu Td : ℕ → Type} {Resource : Type*}
    (P : ∀ κ, Scheme (n κ) (k κ) (R κ) (St κ) (Toff κ) (Tu κ) (Td κ))
    (Within : ℕ → Resource → DataPrivacyAdversary n k St Toff Tu Td → Prop)
    (hperf : ∀ κ, (P κ).IsPerfectlyDataPrivate)
    (hagree : ∀ κ r adv, Within κ r adv → adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval
        ((P κ).dataPrivacyExperiment (adv.d₀ κ) (adv.q κ) (adv.distinguish κ)))
      (fun adv κ => ProbComp.eval
        ((P κ).dataPrivacyExperiment (adv.d₁ κ) (adv.q κ) (adv.distinguish κ)))
      Within (fun _ _ => 0) := by
  intro κ r adv hW
  dsimp only
  rw [Scheme.dataPrivacyExperiment_eq_clientView_bind,
    Scheme.dataPrivacyExperiment_eq_clientView_bind]
  change distAdvantage ((P κ).clientView (adv.d₀ κ) (adv.q κ))
    ((P κ).clientView (adv.d₁ κ) (adv.q κ)) (adv.distinguish κ) ≤ 0
  rw [← Scheme.dataPrivacyAdvantage_eq_distAdvantage]
  exact le_of_eq ((hperf κ).dataPrivacyAdvantage_eq_zero (hagree κ r adv hW) (adv.distinguish κ))

/-- Concrete `0`-error query privacy of `toyScheme` whenever `k κ ≤ 1` for every `κ`, across
arbitrary databases, query tuples, distinguishers, and resource classes `Within`. -/
theorem toyScheme_privacy_indistinguishableWithin_of_le_one
    {n k : ℕ → ℕ} {Resource : Type*} (hk : ∀ κ, k κ ≤ 1)
    (Within : ℕ → Resource →
      ServerPrivacyAdversary n k (fun κ => Fin (n κ) → Bool) (fun _ => Unit)
        (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval
        ((toyScheme (n κ) (k κ)).privacyExperiment (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun adv κ => ProbComp.eval
        ((toyScheme (n κ) (k κ)).privacyExperiment (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      Within (fun _ _ => 0) :=
  serverPrivacy_indistinguishableWithin_of_eq_zero (fun κ => toyScheme (n κ) (k κ)) Within
    fun κ _ adv _ => (toyScheme_isPerfectlyPrivate_of_le_one (hk κ)).privacyAdvantage_eq_zero
      (adv.db κ) (adv.q₀ κ) (adv.q₁ κ) (adv.distinguish κ)

/-- Concrete `0`-error query privacy of `toyScheme` on injective batch query tuples across any
resource class `Within` guaranteeing injectivity of both `adv.q₀ κ` and `adv.q₁ κ`. -/
theorem toyScheme_injective_privacy_indistinguishableWithin
    {n k : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource →
      ServerPrivacyAdversary n k (fun κ => Fin (n κ) → Bool) (fun _ => Unit)
        (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool) → Prop)
    (hInj : ∀ κ r adv, Within κ r adv →
      Function.Injective (adv.q₀ κ) ∧ Function.Injective (adv.q₁ κ)) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval
        ((toyScheme (n κ) (k κ)).privacyExperiment (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun adv κ => ProbComp.eval
        ((toyScheme (n κ) (k κ)).privacyExperiment (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      Within (fun _ _ => 0) :=
  serverPrivacy_indistinguishableWithin_of_eq_zero (fun κ => toyScheme (n κ) (k κ)) Within
    fun κ r adv hW =>
      (toyScheme_isPerfectlyPrivateOn_injective (n κ) (k κ)).privacyAdvantage_eq_zero
        (adv.db κ) (hInj κ r adv hW).1 (hInj κ r adv hW).2 (adv.distinguish κ)

/-- Concrete `0`-error data privacy of `toyScheme` for any resource class `Within` ensuring
`adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ`. -/
theorem toyScheme_dataPrivacy_indistinguishableWithin
    {n k : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource →
      DataPrivacyAdversary n k (fun κ => ToyState (n κ)) (fun _ => Unit)
        (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool) → Prop)
    (hagree : ∀ κ r adv, Within κ r adv → adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval
        ((toyScheme (n κ) (k κ)).dataPrivacyExperiment (adv.d₀ κ) (adv.q κ) (adv.distinguish κ)))
      (fun adv κ => ProbComp.eval
        ((toyScheme (n κ) (k κ)).dataPrivacyExperiment (adv.d₁ κ) (adv.q κ) (adv.distinguish κ)))
      Within (fun _ _ => 0) :=
  dataPrivacy_indistinguishableWithin_of_perfect (fun κ => toyScheme (n κ) (k κ)) Within
    (fun κ => toyScheme_isPerfectlyDataPrivate (n κ) (k κ)) hagree

/-- Concrete `0`-error query privacy of `parallelToyScheme` for unrestricted database and batch
dimensions `n, k`, including `2 ≤ n, 2 ≤ k`. -/
theorem parallelToyScheme_privacy_indistinguishableWithin
    {n k : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource →
      ServerPrivacyAdversary n k (fun κ => Fin (k κ) → Fin (n κ) → Bool) (fun _ => Unit)
        (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval
        ((parallelToyScheme (n κ) (k κ)).privacyExperiment
          (adv.db κ) (adv.q₀ κ) (adv.distinguish κ)))
      (fun adv κ => ProbComp.eval
        ((parallelToyScheme (n κ) (k κ)).privacyExperiment
          (adv.db κ) (adv.q₁ κ) (adv.distinguish κ)))
      Within (fun _ _ => 0) :=
  serverPrivacy_indistinguishableWithin_of_eq_zero (fun κ => parallelToyScheme (n κ) (k κ)) Within
    fun κ _ adv _ => (parallelToyScheme_isPerfectlyPrivate (n κ) (k κ)).privacyAdvantage_eq_zero
      (adv.db κ) (adv.q₀ κ) (adv.q₁ κ) (adv.distinguish κ)

/-- Concrete `0`-error data privacy of `parallelToyScheme` for any resource class `Within` ensuring
`adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ`. -/
theorem parallelToyScheme_dataPrivacy_indistinguishableWithin
    {n k : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource →
      DataPrivacyAdversary n k (fun κ => ParallelToyState (n κ) (k κ)) (fun _ => Unit)
        (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool) → Prop)
    (hagree : ∀ κ r adv, Within κ r adv → adv.d₀ κ ∘ adv.q κ = adv.d₁ κ ∘ adv.q κ) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval
        ((parallelToyScheme (n κ) (k κ)).dataPrivacyExperiment
          (adv.d₀ κ) (adv.q κ) (adv.distinguish κ)))
      (fun adv κ => ProbComp.eval
        ((parallelToyScheme (n κ) (k κ)).dataPrivacyExperiment
          (adv.d₁ κ) (adv.q κ) (adv.distinguish κ)))
      Within (fun _ _ => 0) :=
  dataPrivacy_indistinguishableWithin_of_perfect (fun κ => parallelToyScheme (n κ) (k κ)) Within
    (fun κ => parallelToyScheme_isPerfectlyDataPrivate (n κ) (k κ)) hagree

end PositiveBounds

/-! ### Exact advantage-`1` server equality attack on `toyScheme` for `2 ≤ n, 2 ≤ k` -/

section EqualityAttack

/-- Concrete server equality attack against `toyScheme` whenever `1 ≤ n κ` (enforced by
`[∀ κ, NeZero (n κ)]`): compares repeated tuple `(0, 0, …)` (`q₀`) against distinct-prefix tuple
`(0, 1, …)` (`q₁`) by checking whether the first two uploaded indices `τu 0` and `τu 1` collide
whenever `2 ≤ k κ`. -/
def toyEqualityAttack (n k : ℕ → ℕ) [∀ κ, NeZero (n κ)] :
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

private theorem privacyExperiment_toyEqualityAttack_eq_pure
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] {κ : ℕ} (hk : 2 ≤ k κ)
    (Q : Fin (k κ) → Fin (n κ)) (b : Bool)
    (hb : ∀ π : Equiv.Perm (Fin (n κ)),
      decide (π (Q ⟨0, Nat.lt_of_lt_of_le (by omega) hk⟩) =
        π (Q ⟨1, Nat.lt_of_lt_of_le (by omega) hk⟩)) = b) :
    ProbComp.eval
      ((toyScheme (n κ) (k κ)).privacyExperiment
        ((toyEqualityAttack n k).db κ) Q ((toyEqualityAttack n k).distinguish κ)) =
      PMF.pure b := by
  rw [Scheme.privacyExperiment_eq_serverView_bind, ProbComp.eval_bind,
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

/-- On repeated query `q₀`, `toyEqualityAttack` outputs `true` with exact probability `1`. -/
theorem privacyExperiment_toyEqualityAttack_q₀
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] {κ : ℕ} (hk : 2 ≤ k κ) :
    ProbComp.eval ((toyScheme (n κ) (k κ)).privacyExperiment
      ((toyEqualityAttack n k).db κ) ((toyEqualityAttack n k).q₀ κ)
      ((toyEqualityAttack n k).distinguish κ)) = PMF.pure true :=
  privacyExperiment_toyEqualityAttack_eq_pure hk ((toyEqualityAttack n k).q₀ κ) true fun _ => by
    simp [toyEqualityAttack]

/-- On `q₁` (`0 ≠ 1`), `toyEqualityAttack` outputs `false` with exact probability `1` whenever
`2 ≤ n κ` and `2 ≤ k κ`. -/
theorem privacyExperiment_toyEqualityAttack_q₁
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] {κ : ℕ} (hn : 2 ≤ n κ) (hk : 2 ≤ k κ) :
    ProbComp.eval ((toyScheme (n κ) (k κ)).privacyExperiment
      ((toyEqualityAttack n k).db κ) ((toyEqualityAttack n k).q₁ κ)
      ((toyEqualityAttack n k).distinguish κ)) = PMF.pure false := by
  refine privacyExperiment_toyEqualityAttack_eq_pure hk ((toyEqualityAttack n k).q₁ κ) false
    fun π => ?_
  have h1mod : (⟨1 % n κ, Nat.mod_lt _ (NeZero.pos (n κ))⟩ : Fin (n κ)) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < n κ)] at hval
  simp [toyEqualityAttack, π.injective.eq_iff, h1mod.symm]

/-- Unconditional concrete privacy refutation for `toyScheme`: whenever `2 ≤ n κ` and `2 ≤ k κ`
at some parameter `κ` and the resource class `Within` admits `toyEqualityAttack n k` at `(κ, r)`,
`toyScheme` achieves advantage `1` and fails `Game.IndistinguishableWithin` for any bound
`ε κ r < 1`. -/
theorem not_toyScheme_privacy_indistinguishableWithin
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] {Resource : Type*}
    (Within : ℕ → Resource →
      ServerPrivacyAdversary n k (fun κ => Fin (n κ) → Bool) (fun _ => Unit)
        (fun κ => Fin (k κ) → Fin (n κ)) (fun κ => Fin (k κ) → Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hn : 2 ≤ n κ) (hk : 2 ≤ k κ)
    (hA : Within κ r (toyEqualityAttack n k)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv i => ProbComp.eval
        ((toyScheme (n i) (k i)).privacyExperiment (adv.db i) (adv.q₀ i) (adv.distinguish i)))
      (fun adv i => ProbComp.eval
        ((toyScheme (n i) (k i)).privacyExperiment (adv.db i) (adv.q₁ i) (adv.distinguish i)))
      Within ε := by
  intro h
  have hbound := h κ r (toyEqualityAttack n k) hA
  dsimp only at hbound
  rw [privacyExperiment_toyEqualityAttack_q₀ hk, privacyExperiment_toyEqualityAttack_q₁ hn hk,
    Game.advantage_pure_false] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact absurd (hbound.trans_lt hlt) (lt_irrefl 1)

end EqualityAttack

end Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing
