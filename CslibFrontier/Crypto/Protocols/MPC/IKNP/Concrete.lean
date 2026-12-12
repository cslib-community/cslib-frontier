/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.IKNP.Family

/-!
# Concrete security and reduction step helpers for IKNP OT extension

This module packages the IKNP oblivious-transfer extension protocol (`iknpProtocol`,
`CslibFrontier/Crypto/Protocols/MPC/IKNP.lean`) and protocol family (`iknpFamily`,
`CslibFrontier/Crypto/Protocols/MPC/IKNP/Family.lean`) into `n`-indexed concrete
`Game.IndistinguishableWithin` and `ProtocolFamily.SemiHonestWithin` statements:

* `iknpProtocol`: unconditional `0`-error concrete sender privacy in `batchOTWorld`
  (`iknp_sender_indistinguishableWithin`) and a conditional `0`-loss correlation-robustness
  reduction step for a corrupted receiver
  (`iknp_receiver_indistinguishableWithin_of_reduction`).
* `iknpFamily`: unconditional `0`-error concrete sender security
  (`iknpFamily_sender_semiHonestWithin`) and conditional `0`-loss correlation-robustness reduction
  step helpers against a corrupted receiver
  (`iknpFamily_receiver_indistinguishableWithin_of_reduction`,
  `iknpFamily_receiver_semiHonestWithin_of_reduction`).

The receiver reduction lemmas (`…_of_reduction`) are conditional step helpers carrying caller
hypotheses on constructed reductions (`#5293`, `#6045`); any computational instantiation of their
`Within` predicates must bound encoded machine description size (`#5285`).

## Main results

* `Cslib.Crypto.Protocols.MPC.iknp_sender_indistinguishableWithin`: `0`-error concrete privacy of
  `iknpProtocol` against a corrupted sender in `batchOTWorld`.
* `Cslib.Crypto.Protocols.MPC.iknp_receiver_indistinguishableWithin_of_reduction`: conditional
  `0`-loss correlation-robustness reduction step for `iknpProtocol` against a corrupted receiver.
* `Cslib.Crypto.Protocols.MPC.iknpFamily_sender_semiHonestWithin`: `0`-error concrete
  `ProtocolFamily.SemiHonestWithin` sender security of `iknpFamily`.
* `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_indistinguishableWithin_of_reduction`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_semiHonestWithin_of_reduction`: conditional
  receiver reduction step helpers for `iknpFamily` for arbitrary query-count schedules
  `m : ℕ → ℕ`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### `iknpProtocol` concrete security steps in the `batchOTWorld` hybrid -/

section Instance

/-- **Unconditional `0`-error sender privacy** of `iknpProtocol` in the `batchOTWorld` hybrid: for
any `n`-indexed parameters `(κ k, m k, L k)` and hash sequence `H k`, every distinguisher against
`{0}` (regardless of resources) has `0` distinguishing advantage in `composeOuterRealGame` vs.
`composeOuterIdealGame`. -/
theorem iknp_sender_indistinguishableWithin {Resource : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : ({0} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {0})
        (fun k => iknpSenderSim (κ k) (m k) (L k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k))
        (fun k => batchOTWorld (κ k) (BitString (m k))) (fun _ => {0}) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  (semiHonestAdvantage_iknp_sender (H n) (x n) (D n)).le

/-- Conditional reduction step helper for `iknpProtocol` against a corrupted receiver (`{1}`),
**not** a cited standalone security theorem (`#5293`, `#6045`): transfers a caller-supplied
`(WithinCR, εCR)` correlation-robustness bound onto `iknpProtocol` with `0` statistical loss
through `iknpReduction`, assuming `hMap` (`WithinOT` maps into `WithinCR` on the constructed
reduction). Computational instantiations of `WithinOT` / `WithinCR` must enforce encoded
description-size bounds (`#5285`). -/
theorem iknp_receiver_indistinguishableWithin_of_reduction {OTRes CRRes : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)] [∀ k, Fintype (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (WithinOT : ℕ → OTRes →
      ((k : ℕ) →
        ((i : ({1} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop)
    (WithinCR : ℕ → CRRes → (∀ k, CorrelationRobust.Adversary (m k) (BitString (κ k)) (L k)) → Prop)
    (mapRes : ℕ → OTRes → CRRes) (εCR : ℕ → CRRes → ℝ≥0)
    (hCR : Game.IndistinguishableWithin
      (fun A k => CorrelationRobust.realGame (H k) (A k))
      (fun A k => CorrelationRobust.idealGame (A k))
      WithinCR εCR)
    (hMap : ∀ k r D, WithinOT k r D →
      WithinCR k (mapRes k r) fun j => iknpReduction (H j) (x j) (D j)) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {1})
        (fun k => iknpReceiverSim (H k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k))
        (fun k => batchOTWorld (κ k) (BitString (m k))) (fun _ => {1}) x)
      WithinOT (fun k r => εCR k (mapRes k r)) := by
  intro k r D hD
  change semiHonestAdvantage (iknpProtocol (H k)) (batchOTWorld (κ k) (BitString (m k)))
    (batchOTFunctionality (m k) (L k)) {1} (iknpReceiverSim (H k)) (x k) (D k) ≤ εCR k (mapRes k r)
  rw [semiHonestAdvantage_iknp_receiver (H k) (x k) (D k)]
  exact hCR k (mapRes k r) (fun j => iknpReduction (H j) (x j) (D j)) (hMap k r D hD)

end Instance

/-! ### Family concrete `Game.IndistinguishableWithin` and `SemiHonestWithin` for `iknpFamily` -/

/-- **Unconditional `0`-error concrete sender security** for `iknpFamily hash m`: against a
corrupted sender (`{0}`), every environment has advantage `0` under any resource predicate
`Within`. -/
theorem iknpFamily_sender_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ)
    (Within : ℕ → Resource → Environment (iknpFamily hash m) {0} → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {0} (iknpEncoding hash m)
      Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_iknpSenderSim hash m) Within
    fun _ _ x => idealJoint_iknp_sender _ x

/-- Conditional reduction step helper for `iknpFamily hash m` against a corrupted receiver (`{1}`),
**not** a cited standalone security theorem (`#5293`, `#6045`): transfers a caller-supplied
`(WithinCR, εCR)` correlation-robustness bound with `0` statistical loss via `iknpReceiverToCR`
assuming `hMap`. Computational instantiations of `WithinOT` / `WithinCR` must enforce encoded
description-size bounds (`#5285`). -/
theorem iknpFamily_receiver_indistinguishableWithin_of_reduction {OTRes CRRes : Type*}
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
      ((iknpFamily hash m).realGame (fun n _ => batchOTWorld n (BitString (m n)))
        (fun _ => PMF.pure ()) {1})
      ((iknpFamily hash m).idealGame (fun n _ => batchOTFunctionality (m n) Bool)
        (fun _ => PMF.pure ()) {1}
        fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)))
      WithinOT (fun k r => εCR k (mapRes k r)) := by
  intro k r Z hZ
  rw [realGame_iknp_receiver_eq, idealGame_iknp_receiver_eq]
  exact hCR k (mapRes k r) (iknpReceiverToCR hash m Z) (hMap k r Z hZ)

/-- Conditional `ProtocolFamily.SemiHonestWithin` reduction step helper for `iknpFamily hash m`
against a corrupted receiver (`{1}`), **not** a cited standalone security theorem (`#5293`,
`#6045`): pairs `isPPT_iknpReceiverSim` (under `ComputableInPolyTime hash encBits encBool`) with
`iknpFamily_receiver_indistinguishableWithin_of_reduction`. Computational instantiations of
`WithinOT` / `WithinCR` must enforce encoded description-size bounds (`#5285`). -/
theorem iknpFamily_receiver_semiHonestWithin_of_reduction {OTRes CRRes : Type*}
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
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1} (iknpEncoding hash m)
      WithinOT (fun k r => εCR k (mapRes k r)) :=
  ⟨fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)),
    isPPT_iknpReceiverSim hash m hh,
    iknpFamily_receiver_indistinguishableWithin_of_reduction hash m mapRes hCR hMap⟩

end Cslib.Crypto.Protocols.MPC
