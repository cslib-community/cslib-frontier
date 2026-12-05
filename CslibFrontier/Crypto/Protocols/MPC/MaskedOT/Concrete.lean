/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.KDFDDHProb
import CslibFrontier.Crypto.Game.Order

/-!
# Concrete security and conditional round-game bounds for `MaskedOT`

This module lifts the sender, receiver, fair-coin DDH, and key-derivation masked-OT bounds of
`CslibFrontier/Crypto/Protocols/MPC/MaskedOT.lean`,
`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/DDHProb.lean`, and
`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean` to resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin`:

1. **Unconditional sender privacy (`maskedOT_sender_indistinguishableWithin`)**:
   Under `∀ r, unmask r (mask r (otOutputs x 1)) = otOutputs x 1`, a corrupted sender `{0}`
   has exact distinguishing advantage `0` over arbitrary `{Resource, Within}`.
2. **Conditional receiver pad-test transfer
   (`maskedOT_receiver_indistinguishableWithin_of_padTest_le`)**:
   Conditional reduction step helper translating concrete `(PadWithin, εPad)` pad-hiding bounds on
   `maskedOTPadTest` to `maskedOTReceiverIdealGame` vs. `maskedOTReceiverRealGame`.
3. **Conditional fair-coin DDH and KDF round-game transfers
   (`ddhOTProbReceiver_indistinguishableWithin_of_reduction_le`,
   `kdfMaskedOT_padHiding_indistinguishableWithin_of_reduction_le`,
   `kdfMaskedOT_padTransfer_indistinguishableWithin_of_reduction_le`)**:
   Conditional reduction step helpers transferring caller-supplied `(DDHWithin, εDDH)` and
   `(KDFWithin, εKDF)` bounds on `F.roundEnvToDDHDistinguisher` / `F.roundEnvToKDFDistinguisher`
   with exact statistical exponent losses (`14 / 2 ^ n` and `4 / 2 ^ n`), without claiming
   efficiency outside `DDHWithin` / `KDFWithin`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### 1. Unconditional sender privacy and pad-test receiver transfer -/

/-- Real joint distinguishing game of `maskedOT` against a corrupted sender `{0}`. -/
@[expose] noncomputable def maskedOTSenderRealGame (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((maskedOT (mask n) (unmask n) (samplePads n)).realJoint (otWorld (G n)) {0} (x n)).bind
    fun r => ProbComp.eval (D n r)

/-- Ideal joint distinguishing game of `otFunctionality` with `maskedOTSenderSim` (`{0}`). -/
@[expose] noncomputable def maskedOTSenderIdealGame (G M : ℕ → Type)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (otFunctionality (M n)) {0}
    (maskedOTSenderSim (samplePads n)) (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `maskedOT` sender privacy (`Game.IndistinguishableWithin`, `0` error)**:
whenever `unmask n r` recovers `otOutputs (x n) 1` from `mask n r`, corrupted-sender advantage
is `0` over arbitrary `{Resource, Within}`. -/
theorem maskedOT_sender_indistinguishableWithin {Resource : Type*} (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (hmask : ∀ n r, unmask n r (mask n r (otOutputs (x n) 1)) = otOutputs (x n) 1)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (maskedOTSenderIdealGame G M samplePads x)
      (maskedOTSenderRealGame G M mask unmask samplePads x) Within (fun _ _ => 0) := by
  intro n _ D _
  rw [maskedOTSenderIdealGame, maskedOTSenderRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage (maskedOT (mask n) (unmask n) (samplePads n)) (otWorld (G n))
    (otFunctionality (M n)) {0} (maskedOTSenderSim (samplePads n)) (x n) (D n) ≤ 0
  exact (semiHonestAdvantage_maskedOT_sender (mask n) (unmask n) (samplePads n) (x n)
    (hmask n) (D n)).le

/-- Ideal joint distinguishing game of `otFunctionality` with `maskedOTReceiverSim` (`{1}`). -/
@[expose] noncomputable def maskedOTReceiverIdealGame (G M : ℕ → Type)
    (mask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n)) (pad : (n : ℕ) → ProbComp (M n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (otFunctionality (M n)) {1}
    (maskedOTReceiverSim (mask n) (samplePads n) (pad n)) (x n))).bind fun r =>
      ProbComp.eval (D n r)

/-- Real joint distinguishing game of `maskedOT` against a corrupted receiver `{1}`. -/
@[expose] noncomputable def maskedOTReceiverRealGame (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((maskedOT (mask n) (unmask n) (samplePads n)).realJoint (otWorld (G n)) {1} (x n)).bind
    fun r => ProbComp.eval (D n r)

/-- Ideal pad-test game giving `maskedOTPadTest` a fresh sample from `pad n` next to the
receiver's pad. -/
@[expose] noncomputable def maskedOTPadTestIdealGame (G M : ℕ → Type)
    (samplePads : (n : ℕ) → ProbComp (G n × G n)) (pad : (n : ℕ) → ProbComp (M n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (test : (n : ℕ) → G n → M n → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let r ← samplePads n
    let u ← pad n
    let σ : Bool := x n 1
    test n (if σ then r.2 else r.1) u

/-- Real pad-test game giving `maskedOTPadTest` the sender's unchosen input masked by the other
pad. -/
@[expose] noncomputable def maskedOTPadTestRealGame (G M : ℕ → Type)
    (mask : (n : ℕ) → G n → M n → M n) (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (test : (n : ℕ) → G n → M n → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let r ← samplePads n
    let σ : Bool := x n 1
    test n (if σ then r.2 else r.1)
      (if σ then mask n r.1 (x n 0).1 else mask n r.2 (x n 0).2)

/-- Conditional reduction step helper: transfers a concrete `(PadWithin, εPad)` pad-hiding bound
on `maskedOTPadTest` with zero loss to `maskedOTReceiverIdealGame` vs.
`maskedOTReceiverRealGame`. -/
theorem maskedOT_receiver_indistinguishableWithin_of_padTest_le
    {PadResource TargetResource : Type*} (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n)) (pad : (n : ℕ) → ProbComp (M n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (hmask : ∀ n r, unmask n r (mask n r (otOutputs (x n) 1)) = otOutputs (x n) 1)
    (PadWithin : ℕ → PadResource → ((n : ℕ) → G n → M n → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool) → Prop)
    (εPad : ℕ → PadResource → ℝ≥0)
    (hPad : Game.IndistinguishableWithin (maskedOTPadTestIdealGame G M samplePads pad x)
      (maskedOTPadTestRealGame G M mask samplePads x) PadWithin εPad)
    (mapRes : ℕ → TargetResource → PadResource)
    (hwithin : ∀ n r D, TargetWithin n r D →
      PadWithin n (mapRes n r) fun m => maskedOTPadTest (mask m) (x m) (D m)) :
    Game.IndistinguishableWithin (maskedOTReceiverIdealGame G M mask samplePads pad x)
      (maskedOTReceiverRealGame G M mask unmask samplePads x) TargetWithin
      (fun n r => εPad n (mapRes n r)) := by
  intro n r D hD
  have heq := semiHonestAdvantage_maskedOT_receiver_eq (mask n) (unmask n) (samplePads n) (pad n)
    (x n) (hmask n) (D n)
  have hpad := hPad n (mapRes n r) (fun m => maskedOTPadTest (mask m) (x m) (D m))
    (hwithin n r D hD)
  rw [maskedOTReceiverIdealGame, maskedOTReceiverRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage (maskedOT (mask n) (unmask n) (samplePads n)) (otWorld (G n))
    (otFunctionality (M n)) {1} (maskedOTReceiverSim (mask n) (samplePads n) (pad n))
    (x n) (D n) ≤ εPad n (mapRes n r)
  exact (le_of_eq heq).trans hpad

end Cslib.Crypto.Protocols.MPC

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### 2. Fair-coin DDH and KDF round-game reductions -/

/-- Ideal round game of `F.ddhOTProbProtocol` under setup `setup n` and environment `E n d`. -/
@[expose] noncomputable def ddhOTProbReceiverIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))))
    (n : ℕ) : Game :=
  (setup n).bind fun d => (ProbComp.eval (E n d)).bind
    (roundGame fun op J q => ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ n d J) q))

/-- Real round game of `F.ddhOTProbProtocol` under setup `setup n` and environment `E n d`. -/
@[expose] noncomputable def ddhOTProbReceiverRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))))
    (n : ℕ) : Game :=
  (setup n).bind fun d => (ProbComp.eval (E n d)).bind
    (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)

/-- Conditional reduction step helper: transfers a concrete `(DDHWithin, εDDH)` bound on
`F.ddhRealGame setup` vs. `F.ddhRandomGame setup` through `F.roundEnvToDDHDistinguisher E` to
`ddhOTProbReceiverIdealGame` vs. `ddhOTProbReceiverRealGame`, with statistical exponent loss
`14 / 2 ^ n`. -/
theorem ddhOTProbReceiver_indistinguishableWithin_of_reduction_le (F : PrimeOrderGroupFamily)
    {DDHResource TargetResource : Type*} (setup : ℕ → PMF F.Desc)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (DDHWithin : ℕ → DDHResource → F.DDHDistinguisher → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
        (fun _ => ddhOTSchedule (F.Carrier d))
        (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)))) → Prop)
    (εDDH : ℕ → DDHResource → ℝ≥0)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      DDHWithin εDDH)
    (mapRes : ℕ → TargetResource → DDHResource)
    (hwithin : ∀ n r E, TargetWithin n r E → DDHWithin n (mapRes n r)
      (F.roundEnvToDDHDistinguisher E))
    (hsupp : ∀ n r E, TargetWithin n r E →
      ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition = {1}) :
    Game.IndistinguishableWithin (ddhOTProbReceiverIdealGame F setup S₂)
      (ddhOTProbReceiverRealGame F setup) TargetWithin
      (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) := by
  intro n r E hE
  have hred := F.advantage_bind_roundGame_ddhOTProb_le setup n (S₂ n) (hS₂ n) E (hsupp n r E hE)
  have hddh := hDDH n (mapRes n r) (F.roundEnvToDDHDistinguisher E) (hwithin n r E hE)
  exact hred.trans (add_le_add hddh le_rfl)

/-- Ideal pad-hiding round game for `kdfMask` masked OT with fair-coin pads `F.kdfPadsProb`. -/
@[expose] noncomputable def kdfMaskedOTPadHidingIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) : Game :=
  (setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
    (ProbComp.eval (idealJoint (otFunctionality (List Bool)) c.coalition
      (Sm n d c.coalition) c.query)).bind fun r =>
        ProbComp.eval (composeDistinguisher
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
          c.coalition c.query c.guess r))

/-- Real pad-hiding round game for `kdfMask` masked OT with fair-coin pads `F.kdfPadsProb`. -/
@[expose] noncomputable def kdfMaskedOTPadHidingRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) : Game :=
  (setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
    ((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).realJoint
      (otWorld (F.Carrier d)) c.coalition c.query).bind fun r =>
        ProbComp.eval (composeDistinguisher
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
          c.coalition c.query c.guess r))

/-- Conditional reduction step helper: transfers a concrete `(KDFWithin, εKDF)` bound on
`F.kdfIdealGame setup msgLen` vs. `F.kdfRealGame setup H` through
`F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)` with `4 / 2 ^ n`
fair-coin exponent loss. -/
theorem kdfMaskedOT_padHiding_indistinguishableWithin_of_reduction_le
    (F : PrimeOrderGroupFamily) {KDFResource TargetResource : Type*}
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (hH : ∀ n d (r : F.Carrier d), (H (d, F.encode d r)).length = msgLen n)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList (msgLen n)))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (KDFWithin : ℕ → KDFResource → F.KDFDistinguisher → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))))) → Prop)
    (εKDF : ℕ → KDFResource → ℝ≥0)
    (hKDF : Game.IndistinguishableWithin (F.kdfIdealGame setup msgLen) (F.kdfRealGame setup H)
      KDFWithin εKDF)
    (mapRes : ℕ → TargetResource → KDFResource)
    (hwithin : ∀ n r E, TargetWithin n r E → KDFWithin n (mapRes n r)
      (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)))
    (hsupp : ∀ n r E, TargetWithin n r E → ∀ d c,
      Sum.inr c ∈ (ProbComp.eval (E n d)).support →
        c.coalition = ({1} : Finset (Fin 2)) ∧
          (otOutputs (M := List Bool) c.query 1 : List Bool).length = msgLen n) :
    Game.IndistinguishableWithin (kdfMaskedOTPadHidingIdealGame F setup H Sm S₂)
      (kdfMaskedOTPadHidingRealGame F setup H S₂) TargetWithin
      (fun n r => εKDF n (mapRes n r) + 4 / 2 ^ n) := by
  intro n r E hE
  have hred := F.advantage_bind_padHiding_le_kdf setup H msgLen n (Sm n) (hSm n) S₂ (hH n) E
    (hsupp n r E hE)
  have hkdf := hKDF n (mapRes n r)
    (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)) (hwithin n r E hE)
  exact hred.trans (add_le_add hkdf le_rfl)

/-- Ideal pad-transfer round game for `kdfMask` masked OT over `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def kdfMaskedOTPadTransferIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) : Game :=
  (setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
    (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
      (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
      (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
        (roundGame fun op J q => ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J
          (S₂ n d J) q)))

/-- Real pad-transfer round game for `kdfMask` masked OT over `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def kdfMaskedOTPadTransferRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) : Game :=
  (setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
    (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
      (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
      (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
        (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q))

/-- Conditional reduction step helper: transfers a concrete `(DDHWithin, εDDH)` bound on
`F.ddhRealGame setup` vs. `F.ddhRandomGame setup` through
`F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E)` with `14 / 2 ^ n` fair-coin
exponent loss. -/
theorem kdfMaskedOT_padTransfer_indistinguishableWithin_of_reduction_le
    (F : PrimeOrderGroupFamily) {DDHResource TargetResource : Type*}
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (DDHWithin : ℕ → DDHResource → F.DDHDistinguisher → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))))) → Prop)
    (εDDH : ℕ → DDHResource → ℝ≥0)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      DDHWithin εDDH)
    (mapRes : ℕ → TargetResource → DDHResource)
    (hwithin : ∀ n r E, TargetWithin n r E → DDHWithin n (mapRes n r)
      (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E)))
    (hsupp : ∀ n r E, TargetWithin n r E → ∀ d c,
      Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition = {1}) :
    Game.IndistinguishableWithin (kdfMaskedOTPadTransferIdealGame F setup H samplePads S₂)
      (kdfMaskedOTPadTransferRealGame F setup H samplePads S₂) TargetWithin
      (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) := by
  intro n r E hE
  have hred := F.advantage_bind_padTransfer_le_ddh setup H samplePads n S₂ (hS₂ n) E
    (hsupp n r E hE)
  have hddh := hDDH n (mapRes n r)
    (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E)) (hwithin n r E hE)
  exact hred.trans (add_le_add hddh le_rfl)

end Cslib.Crypto.PrimeOrderGroupFamily
