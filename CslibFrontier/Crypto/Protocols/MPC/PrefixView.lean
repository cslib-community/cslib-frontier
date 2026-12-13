/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Basic

/-!
# Prefix transcripts and prefix views for MPC schedules

Generic prefix truncation and one-round restriction operations on `Schedule.Received` and
`PartyView`, polymorphic in the number of parties `m : ℕ` and the oracle specification
`spec : MultiOracleSpec`.

This is original infrastructure, not a cited result.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.takeReceived`: restrict a received transcript along `sc` to its
  first `k` rounds `sc.take k`.
* `Cslib.Crypto.Protocols.MPC.restrictReceived`: drop round `k` from a received transcript along
  `sc.take (k + 1)`.
* `Cslib.Crypto.Protocols.MPC.prefixView`: restrict a `PartyView` along `sc` to `sc.take k`.
* `Cslib.Crypto.Protocols.MPC.restrictPrefixView`: drop round `k` from a `PartyView` along
  `sc.take (k + 1)`.

## Main results

* `Cslib.Crypto.Protocols.MPC.restrictReceived_takeReceived`: one-round restriction after taking
  `k + 1` rounds equals taking `k` rounds.
* `Cslib.Crypto.Protocols.MPC.restrictPrefixView_prefixView`: the corresponding compatibility law
  on `PartyView`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

/-- Restrict a received transcript along `sc` to its first `k` rounds `sc.take k`. -/
@[expose] def takeReceived {m : ℕ} {spec : MultiOracleSpec} :
    (sc : Schedule m spec) → (k : ℕ) → {i : Fin m} →
    Schedule.Received sc i → Schedule.Received (sc.take k) i
  | _, 0, _, _ => ()
  | [], _ + 1, _, _ => ()
  | _ :: sc, k + 1, _, (rh, rt) => (rh, takeReceived sc k rt)

/-- Drop the `(k + 1)`-st received slot from a prefix transcript along `sc.take (k + 1)`. -/
@[expose] def restrictReceived {m : ℕ} {spec : MultiOracleSpec} :
    (sc : Schedule m spec) → (k : ℕ) → {i : Fin m} →
    Schedule.Received (sc.take (k + 1)) i → Schedule.Received (sc.take k) i
  | _, 0, _, _ => ()
  | [], _ + 1, _, _ => ()
  | _ :: sc, k + 1, _, (rh, rt) => (rh, restrictReceived sc k rt)

/-- Restricting a length-`(k + 1)` transcript prefix by one round yields the length-`k` prefix. -/
@[simp] theorem restrictReceived_takeReceived {m : ℕ} {spec : MultiOracleSpec} :
    ∀ (sc : Schedule m spec) (k : ℕ) {i : Fin m} (rec : Schedule.Received sc i),
      restrictReceived sc k (takeReceived sc (k + 1) rec) = takeReceived sc k rec
  | _, 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | _ :: sc, k + 1, _, (_, rt) =>
    congrArg (_, ·) (restrictReceived_takeReceived sc k rt)

/-- Party `i`'s prefix view after the first `k` rounds of `sc`. -/
@[expose] def prefixView {m : ℕ} {spec : MultiOracleSpec} {In Coins : Fin m → Type}
    {sc : Schedule m spec} {i : Fin m} (k : ℕ)
    (v : PartyView In Coins sc i) : PartyView In Coins (sc.take k) i :=
  ⟨v.input, v.coins, takeReceived sc k v.received⟩

/-- Drop round `k` from a prefix view along `sc.take (k + 1)`. -/
@[expose] def restrictPrefixView {m : ℕ} {spec : MultiOracleSpec} {In Coins : Fin m → Type}
    (sc : Schedule m spec) (k : ℕ) {i : Fin m}
    (v : PartyView In Coins (sc.take (k + 1)) i) : PartyView In Coins (sc.take k) i :=
  ⟨v.input, v.coins, restrictReceived sc k v.received⟩

/-- Restricting `prefixView (k + 1) v` by one round yields `prefixView k v`. -/
@[simp] theorem restrictPrefixView_prefixView {m : ℕ} {spec : MultiOracleSpec}
    {In Coins : Fin m → Type} (sc : Schedule m spec) (k : ℕ) {i : Fin m}
    (v : PartyView In Coins sc i) :
    restrictPrefixView sc k (prefixView (k + 1) v) = prefixView k v := by
  simp [restrictPrefixView, prefixView]

end Cslib.Crypto.Protocols.MPC
