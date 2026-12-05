/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.IKNP.Family
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `(t, m, ε)` `Game.IndistinguishableWithin` security for IKNP OT extension

This module lifts the IKNP oblivious-transfer extension protocol (`iknpProtocol`,
`CslibFrontier.Crypto.Protocols.MPC.IKNP`) and protocol family (`iknpFamily`,
`CslibFrontier.Crypto.Protocols.MPC.IKNP.Family`) into concrete `Game.IndistinguishableWithin`
security theorems against all parties, composes `iknpProtocol` over an arbitrary concrete base-OT
subprotocol (`Protocol.compose`), and recovers `CorrelationRobust.iknpSemiHonestSecure`.

## Main definitions

* `Cslib.Crypto.CorrelationRobust.WithinTime`: concrete halting-step budget predicate for
  `CorrelationRobust.Distinguisher m` indexed by `CorrelationRobust.encInput m` length.

## Main results

* `Cslib.Crypto.Protocols.MPC.iknp_sender_indistinguishableWithin`: `0`-error concrete privacy of
  `iknpProtocol` against a corrupted sender.
* `Cslib.Crypto.Protocols.MPC.iknp_receiver_indistinguishableWithin`: `0`-loss concrete
  correlation-robustness reduction for `iknpProtocol` against a corrupted receiver.
* `Cslib.Crypto.Protocols.MPC.iknpProtocol_compose_indistinguishableWithin`: concrete composition
  replacing the ideal `batchOTSpec` oracle by any concrete base-OT protocol `BaseOT`, adding
  exactly the single challenged round's concrete error.
* `Cslib.Crypto.Protocols.MPC.iknpFamily_sender_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_semiHonestWithin`: concrete
  `Game.IndistinguishableWithin` and `ProtocolFamily.SemiHonestWithin` security of `iknpFamily` for
  arbitrary query-count schedules `m : ℕ → ℕ`.
* `Cslib.Crypto.CorrelationRobust.iknpSemiHonestSecure_of_withinTime`: asymptotic recovery of
  `iknpSemiHonestSecure` from concrete `CorrelationRobust` within `CorrelationRobust.WithinTime`.
-/

public section

namespace Cslib.Crypto.CorrelationRobust

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- At security parameter `k`, a `CorrelationRobust.Distinguisher m` (making `m k` correlation
queries) runs within halting-step schedule `t : ℕ → ℕ` when one uniform halting machine realizes it
and halts within `t (CorrelationRobust.encInput m x).length` steps at level `k`. -/
@[expose] def WithinTime (m : ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ)
    (D : Distinguisher m) : Prop :=
  ∃ T : Input m → ℕ,
    (∀ x, x.level = k → T x ≤ t (encInput m x).length) ∧
    ComputesInTimeOn (encInput m) encBool T fun x => D x.level (x.inputs, x.outputs)

/-- Enlarging the halting-step schedule preserves `CorrelationRobust.WithinTime`. -/
theorem WithinTime.mono {m : ℕ → ℕ} {k : ℕ} {t₁ t₂ : ℕ → ℕ} {D : Distinguisher m}
    (h : WithinTime m k t₁ D) (hle : ∀ l, t₁ l ≤ t₂ l) :
    WithinTime m k t₂ D :=
  let ⟨T, hleT, hcomp⟩ := h
  ⟨T, fun x hx => (hleT x hx).trans (hle _), hcomp⟩

/-- Any uniform strict PPT `CorrelationRobust.Distinguisher m` admits a polynomially bounded
length-indexed halting schedule for `CorrelationRobust.WithinTime`. -/
theorem Distinguisher.IsPPT.withinTime {m : ℕ → ℕ} {D : Distinguisher m} (hD : D.IsPPT) :
    ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧ ∀ k, WithinTime m k t D := by
  obtain ⟨T, hT, hcomp⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := hT.exists_le
  let t : ℕ → ℕ := fun l => c * (l + 1) ^ d
  have ht : PolynomiallyBounded t :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  exact ⟨t, ht, fun _ => ⟨T, fun x _ => hle x, hcomp⟩⟩

end Cslib.Crypto.CorrelationRobust

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Per-instance concrete security and base-OT composition for `iknpProtocol` -/

section Instance

variable {κ m : ℕ} {L : Type} [AddCommGroup L]

/-- **Per-instance `0`-error sender privacy** of `iknpProtocol` in the `batchOTWorld` hybrid against
any distinguisher resource predicate. -/
theorem iknp_sender_indistinguishableWithin {Resource : Type*} (H : Fin m → BitString κ → L)
    (x : (i : Fin 2) → (batchOTSpec m L).Query () i)
    (Within : ℕ → Resource → (((i : ({0} : Finset (Fin 2))) →
      PartyView ((batchOTSpec m L).Query ()) (IKNPCoins κ m) (iknpSchedule κ m L) i) ×
      ((i : Fin 2) → (batchOTSpec m L).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun (D : ((i : ({0} : Finset (Fin 2))) →
          PartyView ((batchOTSpec m L).Query ()) (IKNPCoins κ m) (iknpSchedule κ m L) i) ×
        ((i : Fin 2) → (batchOTSpec m L).Answer () i) → ProbComp Bool) _ =>
        semiHonestIdealGame (batchOTFunctionality m L) {0} (iknpSenderSim κ m L) x D)
      (fun D _ => semiHonestRealGame (iknpProtocol H) (batchOTWorld κ (BitString m)) {0} x D)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => (semiHonestAdvantage_iknp_sender H x D).le

/-- **Per-instance concrete receiver reduction** for `iknpProtocol`: any concrete
`CorrelationRobust.advantage` bound `εCR` along `(WithinCR, mapRes)` transfers cleanly to
`iknpProtocol` against `{1}` with `0` statistical loss. -/
theorem iknp_receiver_indistinguishableWithin {OTRes CRRes : Type*} [Fintype L]
    (H : Fin m → BitString κ → L)
    (x : (i : Fin 2) → (batchOTSpec m L).Query () i)
    (WithinOT : ℕ → OTRes → (((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec m L).Query ()) (IKNPCoins κ m) (iknpSchedule κ m L) i) ×
      ((i : Fin 2) → (batchOTSpec m L).Answer () i) → ProbComp Bool) → Prop)
    (WithinCR : ℕ → CRRes → CorrelationRobust.Adversary m (BitString κ) L → Prop)
    (mapRes : ℕ → OTRes → CRRes) (εCR : ℕ → CRRes → ℝ≥0)
    (hCR : ∀ k rCR A, WithinCR k rCR A → CorrelationRobust.advantage H A ≤ εCR k rCR)
    (hMap : ∀ k r D, WithinOT k r D → WithinCR k (mapRes k r) (iknpReduction H x D)) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame (batchOTFunctionality m L) {1} (iknpReceiverSim H) x D)
      (fun D _ => semiHonestRealGame (iknpProtocol H) (batchOTWorld κ (BitString m)) {1} x D)
      WithinOT (fun k r => εCR k (mapRes k r)) := by
  intro k r D hD
  change semiHonestAdvantage (iknpProtocol H) (batchOTWorld κ (BitString m))
    (batchOTFunctionality m L) {1} (iknpReceiverSim H) x D ≤ εCR k (mapRes k r)
  rw [semiHonestAdvantage_iknp_receiver H x D]
  exact hCR k (mapRes k r) (iknpReduction H x D) (hMap k r D hD)

/-- **Concrete base-OT composition for `iknpProtocol`:** replacing the single `batchOTSpec` oracle
call in `iknpProtocol H` by a concrete base-OT subprotocol `BaseOT` in world `W₂` with simulator
`S₂` adds `1 * εBase` (`= εBase`) from the single challenged base-OT round (`oracleRounds = 1`). -/
theorem iknpProtocol_compose_indistinguishableWithin {OuterRes CompRes : Type*}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (H : Fin m → BitString κ → L)
    (W₂ : MultiOracleWorld spec₂)
    (BaseOT : Protocol 2 spec₂ sc₂ ((batchOTSpec κ (BitString m)).Query ()) Coins₂
      ((batchOTSpec κ (BitString m)).Answer ()))
    (S₁ : (J : Finset (Fin 2)) →
      CoalitionSimulator (iknpSchedule κ m L) ((batchOTSpec m L).Query ()) (IKNPCoins κ m)
        ((batchOTSpec m L).Answer ()) J)
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec κ (BitString m)).Query ()) Coins₂
        ((batchOTSpec κ (BitString m)).Answer ()) J)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → (batchOTSpec m L).Query () i)
    {WithinOuter : ℕ → OuterRes → (((i : I) →
      PartyView ((batchOTSpec m L).Query ()) (IKNPCoins κ m) (iknpSchedule κ m L) i) ×
      ((i : Fin 2) → (batchOTSpec m L).Answer () i) → ProbComp Bool) → Prop}
    {WithinComp : ℕ → CompRes → (((i : I) →
      PartyView ((batchOTSpec m L).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂) (IKNPCoins κ m) (iknpSchedule κ m L))
        (Schedule.compose (fun _ => sc₂) (iknpSchedule κ m L)) i) ×
      ((i : Fin 2) → (batchOTSpec m L).Answer () i) → ProbComp Bool) → Prop}
    {εOuter : ℕ → OuterRes → ℝ≥0} {εBase : ℕ → CompRes → ℝ≥0}
    (mapOuter : ℕ → CompRes → OuterRes)
    (hOuter : Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame (batchOTFunctionality m L) I (S₁ I) x D)
      (fun D _ => semiHonestRealGame (iknpProtocol H) (batchOTWorld κ (BitString m)) I x D)
      WithinOuter εOuter)
    (hMap : ∀ k r D, WithinComp k r D →
      WithinOuter k (mapOuter k r) (composeDistinguisher (iknpProtocol H) (fun _ => S₂) I x D))
    (hBase : ∀ k r D, WithinComp k r D →
      Game.advantage
        ((composeRoundEnv (iknpProtocol H) (batchOTWorld κ (BitString m)) W₂ (fun _ => BaseOT)
          (fun _ => S₂) I x D 0).bind
          (Composition.roundGame fun _ J q =>
            ProbComp.eval (idealJoint (batchOTWorld κ (BitString m) ()) J (S₂ J) q)))
        ((composeRoundEnv (iknpProtocol H) (batchOTWorld κ (BitString m)) W₂ (fun _ => BaseOT)
          (fun _ => S₂) I x D 0).bind
          (Composition.roundGame fun _ J q => BaseOT.realJoint W₂ J q)) ≤ εBase k r) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame (batchOTFunctionality m L) I
        (composeSim (iknpProtocol H) (S₁ I) (fun _ => S₂)) x D)
      (fun D _ => semiHonestRealGame ((iknpProtocol H).compose fun _ => BaseOT) W₂ I x D)
      WithinComp (fun k r => εOuter k (mapOuter k r) + εBase k r) := by
  have horacle : (iknpSchedule κ m L).oracleRounds = 1 := rfl
  have h := compose_indistinguishableWithin_hybrid_const (iknpProtocol H)
    (batchOTWorld κ (BitString m)) W₂ (batchOTFunctionality m L) I S₁ (fun _ => BaseOT)
    (fun _ => S₂) x mapOuter hOuter hMap fun k r j hj D hD => by
      obtain rfl : j = 0 := by
        rw [horacle] at hj
        omega
      exact hBase k r D hD
  simpa only [horacle, Nat.cast_one, one_mul] using h

end Instance

/-! ### Family concrete `Game.IndistinguishableWithin` security for `iknpFamily` -/

/-- **Unconditional `0`-error sender security** for `iknpFamily hash m`: against a corrupted
sender (`{0}`), every environment has advantage `0` under any resource predicate `Within`. -/
theorem iknpFamily_sender_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ)
    (Within : ℕ → Resource → Environment (iknpFamily hash m) {0} → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun _ => PMF.pure ()) {0} (iknpEncoding hash m)
      Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_iknpSenderSim hash m) Within
    fun _ _ x => idealJoint_iknp_sender _ x

/-- **Concrete computational receiver security** for `iknpFamily hash m`: for an extension query
count `m : ℕ → ℕ`, concrete `CorrelationRobust` `Game.IndistinguishableWithin` (`εCR` under
`WithinCR`) transfers with `0` loss via `iknpReceiverToCR` along any resource map `mapRes`. -/
theorem iknpFamily_receiver_indistinguishableWithin {OTRes CRRes : Type*}
    (hash : List Bool → Bool) (m : ℕ → ℕ)
    {WithinOT : ℕ → OTRes → Environment (iknpFamily hash m) {1} → Prop}
    {WithinCR : ℕ → CRRes → CorrelationRobust.Distinguisher m → Prop}
    {εCR : ℕ → CRRes → ℝ≥0} (mapRes : ℕ → OTRes → CRRes)
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) WithinCR εCR)
    (hMap : ∀ k r Z, WithinOT k r Z → WithinCR k (mapRes k r) (iknpReceiverToCR hash m Z)) :
    Game.IndistinguishableWithin
      ((iknpFamily hash m).realGame (fun _ => PMF.pure ()) {1})
      ((iknpFamily hash m).idealGame (fun _ => PMF.pure ()) {1}
        fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)))
      WithinOT (fun k r => εCR k (mapRes k r)) := by
  intro k r Z hZ
  rw [realGame_iknp_receiver_eq, idealGame_iknp_receiver_eq]
  exact hCR k (mapRes k r) (iknpReceiverToCR hash m Z) (hMap k r Z hZ)

/-- Concrete `ProtocolFamily.SemiHonestWithin` form of receiver security for `iknpFamily hash m`
under `ComputableInPolyTime hash encBits encBool`. -/
theorem iknpFamily_receiver_semiHonestWithin {OTRes CRRes : Type*}
    (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : Turing.MultiTapeTM.ComputableInPolyTime hash Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBool)
    {WithinOT : ℕ → OTRes → Environment (iknpFamily hash m) {1} → Prop}
    {WithinCR : ℕ → CRRes → CorrelationRobust.Distinguisher m → Prop}
    {εCR : ℕ → CRRes → ℝ≥0} (mapRes : ℕ → OTRes → CRRes)
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) WithinCR εCR)
    (hMap : ∀ k r Z, WithinOT k r Z → WithinCR k (mapRes k r) (iknpReceiverToCR hash m Z)) :
    (iknpFamily hash m).SemiHonestWithin (fun _ => PMF.pure ()) {1} (iknpEncoding hash m)
      WithinOT (fun k r => εCR k (mapRes k r)) :=
  ⟨fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)),
    isPPT_iknpReceiverSim hash m hh,
    iknpFamily_receiver_indistinguishableWithin hash m mapRes hCR hMap⟩

end Cslib.Crypto.Protocols.MPC

namespace Cslib.Crypto.CorrelationRobust

open Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM
open scoped NNReal

/-- Recover asymptotic `CorrelationRobust.iknpSemiHonestSecure` (both corrupted sender `{0}` and
corrupted receiver `{1}`) from concrete `Game.IndistinguishableWithin` correlation-robustness
bounds within `CorrelationRobust.WithinTime`. -/
theorem iknpSemiHonestSecure_of_withinTime {hash : List Bool → Bool} {m : ℕ → ℕ}
    (hh : ComputableInPolyTime hash encBits encBool)
    {εCR : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hCR : Game.IndistinguishableWithin
      (fun (D : Distinguisher m) k => realGame (atLevel hash k (m k)) (D k))
      (fun D k => idealGame (D k)) (WithinTime m) εCR)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible fun k => εCR k t) :
    (iknpFamily hash m).SemiHonestSecure (fun _ => PMF.pure ()) {0} (iknpEncoding hash m) ∧
      (iknpFamily hash m).SemiHonestSecure (fun _ => PMF.pure ()) {1} (iknpEncoding hash m) := by
  refine ⟨ProtocolFamily.SemiHonestSecure.of_perfect (isPPT_iknpSenderSim hash m)
    fun _ _ x => idealJoint_iknp_sender _ x,
    ⟨_, isPPT_iknpReceiverSim hash m hh, fun Z hZ => ?_⟩⟩
  obtain ⟨t, ht, hw⟩ :=
    Distinguisher.IsPPT.withinTime (isPPT_iknpReceiverToCR hash m hh hZ)
  refine negligible_of_le (hneg t ht) fun k => ?_
  rw [realGame_iknp_receiver_eq, idealGame_iknp_receiver_eq]
  exact hCR k t (iknpReceiverToCR hash m Z) (hw k)

end Cslib.Crypto.CorrelationRobust
