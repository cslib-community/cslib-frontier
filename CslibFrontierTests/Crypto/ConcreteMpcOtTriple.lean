/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.Concrete
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checked concrete security tests for `BatchOT`, `MaskedOT`, and `ProductRelation`

Exercises every positive bound, conditional step helper, and boundary refutation across:

1. `Cslib.Crypto.Protocols.MPC` (`BatchOT/Concrete.lean`):
   - `3`-round `seqBatchOT` `0`-error privacy (`k = 3`, `M = Bool`),
   - statistical `(3 * ε)` substitution transfer and conditional `roundGame` transfer,
   - `leakyBitOT` concrete protocol refutation at advantage `1 > 3 / 4`.
2. `Cslib.Crypto.Protocols.MPC` & `Cslib.Crypto.PrimeOrderGroupFamily` (`MaskedOT/Concrete.lean`):
   - XOR `Bool` `maskedOT` `0`-error sender privacy and `padTest` receiver transfer,
   - constant-pad receiver attack achieving advantage `1 > 1 / 2`,
   - `ZMod 5` (`primeFields`) conditional `ddhOTProbReceiver`, `kdfMaskedOT_padHiding`, and
     `kdfMaskedOT_padTransfer` transfers.
3. `Cslib.Crypto.Protocols.MPC.ProductRelation` (`ProductRelation/Concrete.lean`):
   - `ZMod 17` (`m = 2`) corrupt-dealer soundness (`4 / 14`), `ZMod 5` (`m = 1`) honest-triple
     completeness refutation (`1 > 2 / 3`), `ZMod 17` MAC opening soundness (`1 / 17`),
     `ZMod 17` authenticated-triple soundness (`14 / 9`), and `ZMod 17` `0`-error `P₁`/`P₂`
     simulation privacy.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteMpcOtTriple

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.Protocols.MPC.ProductRelation
  Cslib.Crypto.Protocols.MPC.Composition
  Cslib.Crypto.PrimeOrderGroupFamily
  CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### 1. Batched OT concrete bounds and leaky-OT refutation -/

/-- Unconditional `3`-round `seqBatchOT` privacy on `Bool` for arbitrary coalition and inputs. -/
theorem seqBatchOT_bool3_privacy {Resource : Type*} (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec 3 Bool).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec 3 Bool).Query ()) (fun _ => Unit)
          (seqBatchOTSchedule 3 Bool) i) ×
        ((i : Fin 2) → (batchOTSpec 3 Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTIdealGame (fun _ => 3) Bool I x)
      (seqBatchOTRealGame (fun _ => 3) Bool I x) Within (fun _ _ => 0) :=
  seqBatchOT_indistinguishableWithin (fun _ => 3) Bool I x Within

/-- Statistical `3 * ε` `seqBatchOT.compose` transfer check on `Bool`. -/
theorem seqBatchOT_bool3_compose_statistical {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn Bool) (Coins₂ n) (OTOut Bool))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn Bool) (Coins₂ n) (OTOut Bool) J)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec 3 Bool).Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n q d,
      (semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality Bool) I (S₂ n I) q d : ℝ≥0∞) ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec 3 Bool).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit) (seqBatchOTSchedule 3 Bool))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule 3 Bool)) i) ×
        ((i : Fin 2) → (batchOTSpec 3 Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTComposeIdealGame (fun _ => 3) Bool S₂ I x)
      (seqBatchOTComposeRealGame (fun _ => 3) Bool W₂ Sub I x) Within
      (fun n _ => (3 : ℝ≥0) * ε n) :=
  seqBatchOTCompose_indistinguishableWithin_of_statistical (fun _ => 3) Bool W₂ Sub S₂ I x ε hε
    Within

/-- Conditional round-game transfer check for `3`-round `seqBatchOT.compose` on `Bool`. -/
theorem seqBatchOT_bool3_compose_round_transfer {RoundResource TargetResource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn Bool) (Coins₂ n) (OTOut Bool))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn Bool) (Coins₂ n) (OTOut Bool) J)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec 3 Bool).Query () i)
    (RoundWithin : ℕ → RoundResource →
      ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (spec₁ := otSpec Bool)
        (fun _ => sc₂ n) (fun _ => Coins₂ n))) → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec 3 Bool).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit) (seqBatchOTSchedule 3 Bool))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule 3 Bool)) i) ×
        ((i : Fin 2) → (batchOTSpec 3 Bool).Answer () i) → ProbComp Bool) → Prop)
    (εRound : ℕ → RoundResource → ℝ≥0)
    (hRound : Game.IndistinguishableWithin (seqBatchOTRoundIdealGame Bool S₂)
      (seqBatchOTRoundRealGame Bool W₂ Sub) RoundWithin εRound)
    (mapRes : ℕ → TargetResource → ℕ → RoundResource)
    (hwithin : ∀ n r D, TargetWithin n r D → ∀ j ∈ Finset.range 3,
      RoundWithin n (mapRes n r j) fun m =>
        composeRoundEnv (seqBatchOT 3 Bool) (otWorld Bool) (W₂ m) (fun _ => Sub m)
          (fun _ => S₂ m) I (x m) (D m) j) :
    Game.IndistinguishableWithin (seqBatchOTComposeIdealGame (fun _ => 3) Bool S₂ I x)
      (seqBatchOTComposeRealGame (fun _ => 3) Bool W₂ Sub I x) TargetWithin
      (fun n r => ∑ j ∈ Finset.range 3, εRound n (mapRes n r j)) :=
  seqBatchOTCompose_indistinguishableWithin_of_reduction_le (fun _ => 3) Bool W₂ Sub S₂ I x
    RoundWithin TargetWithin εRound hRound mapRes hwithin

/-! ### 2. Masked OT concrete bounds, constant-pad break, and `ZMod 5` KDF/DDH transfers -/

/-- Unconditional XOR-masked `Bool` OT sender privacy (`0` error). -/
theorem maskedOT_xor_sender_privacy {Resource : Type*}
    (samplePads : (n : ℕ) → ProbComp (Bool × Bool))
    (x : (n : ℕ) → (i : Fin 2) → OTIn Bool i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn Bool) (MaskedOTCoins Bool) (maskedOTSchedule Bool Bool) i) ×
        ((i : Fin 2) → OTOut Bool i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (maskedOTSenderIdealGame (fun _ => Bool) (fun _ => Bool)
        samplePads x)
      (maskedOTSenderRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => Bool.xor) samplePads x)
      Within (fun _ _ => 0) :=
  maskedOT_sender_indistinguishableWithin (fun _ => Bool) (fun _ => Bool)
    (fun _ => Bool.xor) (fun _ => Bool.xor) samplePads x
    (fun n r => by cases r <;> cases otOutputs (x n) 1 <;> rfl) Within

/-- Conditional XOR-masked `Bool` OT receiver transfer from `maskedOTPadTest`. -/
theorem maskedOT_xor_receiver_transfer {PadResource TargetResource : Type*}
    (samplePads : (n : ℕ) → ProbComp (Bool × Bool)) (pad : (n : ℕ) → ProbComp Bool)
    (x : (n : ℕ) → (i : Fin 2) → OTIn Bool i)
    (PadWithin : ℕ → PadResource → ((n : ℕ) → Bool → Bool → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn Bool) (MaskedOTCoins Bool) (maskedOTSchedule Bool Bool) i) ×
        ((i : Fin 2) → OTOut Bool i) → ProbComp Bool) → Prop)
    (εPad : ℕ → PadResource → ℝ≥0)
    (hPad : Game.IndistinguishableWithin
      (maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) samplePads pad x)
      (maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor) samplePads x)
      PadWithin εPad)
    (mapRes : ℕ → TargetResource → PadResource)
    (hwithin : ∀ n r D, TargetWithin n r D →
      PadWithin n (mapRes n r) fun m => maskedOTPadTest Bool.xor (x m) (D m)) :
    Game.IndistinguishableWithin
      (maskedOTReceiverIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        samplePads pad x)
      (maskedOTReceiverRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => Bool.xor) samplePads x)
      TargetWithin (fun n r => εPad n (mapRes n r)) :=
  maskedOT_receiver_indistinguishableWithin_of_padTest_le (fun _ => Bool) (fun _ => Bool)
    (fun _ => Bool.xor) (fun _ => Bool.xor) samplePads pad x
    (fun n r => by cases r <;> cases otOutputs (x n) 1 <;> rfl) PadWithin TargetWithin εPad
    hPad mapRes hwithin

/-- Non-vacuity refutation for `maskedOTPadTest` with deterministic constant pads `(false, false)`:
a distinguisher inspecting the masked unchosen message distinguishes `real` from `pad = pure true`
with advantage `1`, refuting `ε = 1 / 2`. -/
theorem maskedOT_constPad_refutation :
    ¬ Game.IndistinguishableWithin
      (maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 1 / 2) := by
  intro hsec
  let test : (n : ℕ) → Bool → Bool → ProbComp Bool := fun _ _ u => pure (!u)
  have hle := hsec 0 0 test trivial
  have hideal :
      maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)) test 0 =
      PMF.pure false := by
    simp [maskedOTPadTestIdealGame, test]
  have hreal :
      maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false))
        test 0 =
      PMF.pure true := by
    have hbit :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 1 : Bool) = false :=
      rfl
    have hpair :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 0 : Bool × Bool) =
          (false, false) :=
      rfl
    simp [maskedOTPadTestRealGame, test, hbit, hpair]
  rw [hideal, hreal, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte] at hle
  have hleR : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast hle
  norm_num at hleR

/-- Prime parameter `5` in `primeFields`. -/
@[expose] def primeFive : PrimeDesc := ⟨5, by decide⟩

/-- Conditional `ZMod 5` `ddhOTProbProtocol` receiver DDH transfer check. -/
theorem zmod5_ddhOTProb_receiver_transfer {DDHResource TargetResource : Type*}
    (S₂ : (n : ℕ) → (d : PrimeDesc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (primeFields.Carrier d)) (OTIn (primeFields.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (primeFields.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = primeFields.ddhOTReceiverSimProb n d)
    (DDHWithin : ℕ → DDHResource → primeFields.DDHDistinguisher → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → (d : PrimeDesc) → ProbComp (Bool ⊕ RoundChallenge
        (spec₁ := otSpec (primeFields.Carrier d))
        (fun _ => ddhOTSchedule (primeFields.Carrier d))
        (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)))) → Prop)
    (εDDH : ℕ → DDHResource → ℝ≥0)
    (hDDH : Game.IndistinguishableWithin (primeFields.ddhRealGame (fun _ => PMF.pure primeFive))
      (primeFields.ddhRandomGame (fun _ => PMF.pure primeFive)) DDHWithin εDDH)
    (mapRes : ℕ → TargetResource → DDHResource)
    (hwithin : ∀ n r E, TargetWithin n r E → DDHWithin n (mapRes n r)
      (primeFields.roundEnvToDDHDistinguisher E))
    (hsupp : ∀ n r E, TargetWithin n r E →
      ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition = {1}) :
    Game.IndistinguishableWithin
      (ddhOTProbReceiverIdealGame primeFields (fun _ => PMF.pure primeFive) S₂)
      (ddhOTProbReceiverRealGame primeFields (fun _ => PMF.pure primeFive))
      TargetWithin (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) :=
  ddhOTProbReceiver_indistinguishableWithin_of_reduction_le primeFields
    (fun _ => PMF.pure primeFive) S₂ hS₂ DDHWithin TargetWithin εDDH hDDH mapRes hwithin hsupp

/-- Conditional `ZMod 5` KDF-masked OT pad-hiding transfer check (`4 / 2 ^ n` exponent loss). -/
theorem zmod5_kdfMaskedOT_padHiding_transfer {KDFResource TargetResource : Type*}
    (H : PrimeDesc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (hH : ∀ n d (r : primeFields.Carrier d), (H (d, primeFields.encode d r)).length = msgLen n)
    (Sm : (n : ℕ) → (d : PrimeDesc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (primeFields.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (primeFields.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (primeFields.kdfMask H d)
      (primeFields.kdfPadsProb n d) (Cslib.BitString.sampleList (msgLen n)))
    (S₂ : (n : ℕ) → (d : PrimeDesc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (primeFields.Carrier d)) (OTIn (primeFields.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (primeFields.Carrier d)) J)
    (KDFWithin : ℕ → KDFResource → primeFields.KDFDistinguisher → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → (d : PrimeDesc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (primeFields.Carrier d))
          (maskedOTSchedule (primeFields.Carrier d) (List Bool)))
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (primeFields.Carrier d))
          (maskedOTSchedule (primeFields.Carrier d) (List Bool))))) → Prop)
    (εKDF : ℕ → KDFResource → ℝ≥0)
    (hKDF : Game.IndistinguishableWithin
      (primeFields.kdfIdealGame (fun _ => PMF.pure primeFive) msgLen)
      (primeFields.kdfRealGame (fun _ => PMF.pure primeFive) H) KDFWithin εKDF)
    (mapRes : ℕ → TargetResource → KDFResource)
    (hwithin : ∀ n r E, TargetWithin n r E → KDFWithin n (mapRes n r)
      (primeFields.roundEnvToKDFDistinguisher H
        (primeFields.padHidingEnv H primeFields.kdfPadsProb S₂ E)))
    (hsupp : ∀ n r E, TargetWithin n r E → ∀ d c,
      Sum.inr c ∈ (ProbComp.eval (E n d)).support →
        c.coalition = ({1} : Finset (Fin 2)) ∧
          (otOutputs (M := List Bool) c.query 1 : List Bool).length = msgLen n) :
    Game.IndistinguishableWithin
      (kdfMaskedOTPadHidingIdealGame primeFields (fun _ => PMF.pure primeFive) H Sm S₂)
      (kdfMaskedOTPadHidingRealGame primeFields (fun _ => PMF.pure primeFive) H S₂)
      TargetWithin (fun n r => εKDF n (mapRes n r) + 4 / 2 ^ n) :=
  kdfMaskedOT_padHiding_indistinguishableWithin_of_reduction_le primeFields
    (fun _ => PMF.pure primeFive) H msgLen hH Sm hSm S₂ KDFWithin TargetWithin εKDF hKDF mapRes
    hwithin hsupp

/-- Conditional `ZMod 5` KDF-masked OT pad-transfer DDH check (`14 / 2 ^ n` exponent loss). -/
theorem zmod5_kdfMaskedOT_padTransfer_transfer {DDHResource TargetResource : Type*}
    (H : PrimeDesc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : PrimeDesc) →
      ProbComp (primeFields.Carrier d × primeFields.Carrier d))
    (S₂ : (n : ℕ) → (d : PrimeDesc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (primeFields.Carrier d)) (OTIn (primeFields.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (primeFields.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = primeFields.ddhOTReceiverSimProb n d)
    (DDHWithin : ℕ → DDHResource → primeFields.DDHDistinguisher → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → (d : PrimeDesc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (primeFields.Carrier d))
          (maskedOTSchedule (primeFields.Carrier d) (List Bool)))
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (primeFields.Carrier d))
          (maskedOTSchedule (primeFields.Carrier d) (List Bool))))) → Prop)
    (εDDH : ℕ → DDHResource → ℝ≥0)
    (hDDH : Game.IndistinguishableWithin (primeFields.ddhRealGame (fun _ => PMF.pure primeFive))
      (primeFields.ddhRandomGame (fun _ => PMF.pure primeFive)) DDHWithin εDDH)
    (mapRes : ℕ → TargetResource → DDHResource)
    (hwithin : ∀ n r E, TargetWithin n r E → DDHWithin n (mapRes n r)
      (primeFields.roundEnvToDDHDistinguisher
        (primeFields.padTransferEnv H samplePads S₂ E)))
    (hsupp : ∀ n r E, TargetWithin n r E → ∀ d c,
      Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition = {1}) :
    Game.IndistinguishableWithin
      (kdfMaskedOTPadTransferIdealGame primeFields (fun _ => PMF.pure primeFive) H samplePads S₂)
      (kdfMaskedOTPadTransferRealGame primeFields (fun _ => PMF.pure primeFive) H samplePads S₂)
      TargetWithin (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) :=
  kdfMaskedOT_padTransfer_indistinguishableWithin_of_reduction_le primeFields
    (fun _ => PMF.pure primeFive) H samplePads S₂ hS₂ DDHWithin TargetWithin εDDH hDDH mapRes
    hwithin hsupp

/-! ### 3. `ProductRelation` & `AuthenticatedTriple` concrete soundness, privacy, and refutation -/

/-- Witness for `∀ n, Fact (Nat.Prime 17)` in `ZMod 17` test targets. -/
theorem instPrime17 : ∀ _ : ℕ, Fact (Nat.Prime 17) := fun _ => ⟨by decide⟩

/-- Witness for `∀ n, Fact (Nat.Prime 5)` in `ZMod 5` test targets. -/
theorem instPrime5 : ∀ _ : ℕ, Fact (Nat.Prime 5) := fun _ => ⟨by decide⟩

/-- Concrete `ZMod 17` (`m = 2`) corrupt-dealer soundness check (`4 / 14`). -/
theorem zmod17_productRelation_soundness {Resource : Type*}
    (Within : ℕ → Resource →
      ((n : ℕ) → PartyDeal 17 2 × PartyDeal 17 2) → Prop)
    (hnot : ∀ n r d, Within n r d → ¬ ProductRelations (d n).1.triples (d n).2.triples) :
    Game.SuccWithin (@productRelationSoundnessGame (fun _ => 17) (fun _ => 2) instPrime17
        (fun _ => by decide))
      Within (fun _ _ => (4 : ℝ≥0) / 14) := by
  have h := @productRelation_succWithin Resource (fun _ => 17) (fun _ => 2) instPrime17
    (fun _ => by decide) Within hnot
  simpa [show (2 : ℝ≥0) * 2 = 4 from by norm_num] using h

/-- Non-vacuity refutation of `¬ ProductRelations`: on valid triple shares `((1,1,1), (0,0,0))` over
`ZMod 5` (`m = 1`), any honest-dealer output in `deal` support makes `honestPartiesRun` accept with
probability `1`, refuting `ε = 2 / 3 < 1`. -/
theorem zmod5_productRelation_honest_not_sound :
    ¬ Game.SuccWithin
      (@productRelationSoundnessGame (fun _ => 5) (fun _ => 1) instPrime5 (fun _ => by decide))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3) := by
  let t₁ : ℕ → Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ _ => ⟨1, 1, 1⟩
  let t₂ : ℕ → Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ _ => ⟨0, 0, 0⟩
  have hrel : ProductRelations (t₁ 0) (t₂ 0) := by
    intro k
    change ((1 : ZMod 5) + 0) * ((1 : ZMod 5) + 0) = 1 + 0
    decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨dd₀, hdd₀⟩ := (ProbComp.eval (ProductRelation.deal (t₁ 0) (t₂ 0))).support_nonempty
  exact @not_productRelation_succWithin_of_relations ℕ (fun _ => 5) (fun _ => 1) instPrime5
    (fun _ => by decide) t₁ t₂ (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3)
    0 0 hrel (fun _ => dd₀) hdd₀ trivial (by norm_num)

/-- Concrete `ZMod 17` single-element MAC opening soundness check (`1 / 17`). -/
theorem zmod17_macVerifyOpening_soundness {Resource : Type*}
    (trueVal trueMac honestVal : (n : ℕ) → ZMod 17)
    (Within : ℕ → Resource → ((n : ℕ) → ZMod 17 × ZMod 17) → Prop)
    (hne : ∀ n r claimed, Within n r claimed → claimed n ≠ (trueVal n, trueMac n)) :
    Game.SuccWithin (macVerifyOpeningGame (fun _ => 17) trueVal trueMac honestVal) Within
      (fun _ _ => (17 : ℝ≥0)⁻¹) :=
  @macVerifyOpening_succWithin Resource (fun _ => 17) instPrime17 trueVal trueMac honestVal
    Within hne

/-- Concrete `ZMod 17` authenticated-triple corrupt-dealer soundness check (`14 / 9`). -/
theorem zmod17_authTriple_soundness {Resource : Type*}
    (k1₁ k2₁ k1₂ k2₂ : (n : ℕ) → ZMod 17)
    (Within : ℕ → Resource → ((n : ℕ) → PartyDeal 17 7 × PartyDeal 17 7) → Prop)
    (hnot : ∀ n r d, Within n r d →
      ¬ PartyAuthTriple.Valid (k1₁ n + k1₂ n) (k2₁ n + k2₂ n)
        (extractTriple (d n).1.triples) (extractTriple (d n).2.triples)) :
    Game.SuccWithin
      (@authTripleSoundnessGame (fun _ => 17) instPrime17 (fun _ => by decide) k1₁ k2₁ k1₂ k2₂)
      Within (fun _ _ => (14 : ℝ≥0) / 9) := by
  have h := @authTriple_succWithin Resource (fun _ => 17) instPrime17 (fun _ => by decide)
    k1₁ k2₁ k1₂ k2₂ Within hnot
  simpa using h

/-- Concrete `ZMod 17` (`m = 2`) `0`-error corrupt-`P₁` simulation privacy check. -/
theorem zmod17_productRelationP1_privacy {Resource : Type*} (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → CorruptP1Adversary 17 2 (σ n)) → Prop)
    (hrel : ∀ n r A, Within n r A → ∀ t₁ t₂ st,
      (t₁, t₂, st) ∈ (ProbComp.eval (A n).chooseInputs).support → ProductRelations t₁ t₂) :
    Game.IndistinguishableWithin (@productRelationP1RealGame (fun _ => 17) (fun _ => 2)
        instPrime17 σ)
      (@productRelationP1IdealGame (fun _ => 17) (fun _ => 2) instPrime17 σ)
      Within (fun _ _ => 0) :=
  @productRelationP1_indistinguishableWithin Resource (fun _ => 17) (fun _ => 2) instPrime17
    (fun _ => by decide) σ Within hrel

/-- Concrete `ZMod 17` (`m = 2`) `0`-error corrupt-`P₂` simulation privacy check. -/
theorem zmod17_productRelationP2_privacy {Resource : Type*} (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → CorruptP2Adversary 17 2 (σ n)) → Prop)
    (hrel : ∀ n r A, Within n r A → ∀ t₁ t₂ st,
      (t₁, t₂, st) ∈ (ProbComp.eval (A n).chooseInputs).support → ProductRelations t₁ t₂) :
    Game.IndistinguishableWithin
      (@productRelationP2RealGame (fun _ => 17) (fun _ => 2) instPrime17 (fun _ => by decide) σ)
      (@productRelationP2IdealGame (fun _ => 17) (fun _ => 2) instPrime17 (fun _ => by decide) σ)
      Within (fun _ _ => 0) :=
  @productRelationP2_indistinguishableWithin Resource (fun _ => 17) (fun _ => 2) instPrime17
    (fun _ => by decide) σ Within hrel

/-- Concrete `ZMod 17` `0`-error corrupt-`P₁` authenticated-triple privacy check. -/
theorem zmod17_authTripleP1_privacy {Resource : Type*} (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → AuthCorruptP1Adversary 17 (σ n)) → Prop)
    (hvalid : ∀ n r A, Within n r A → ∀ inst st,
      (inst, st) ∈ (ProbComp.eval (A n).chooseInputs).support → inst.Valid) :
    Game.IndistinguishableWithin (@authTripleP1RealGame (fun _ => 17) instPrime17 σ)
      (@authTripleP1IdealGame (fun _ => 17) instPrime17 σ) Within (fun _ _ => 0) :=
  @authTripleP1_indistinguishableWithin Resource (fun _ => 17) instPrime17 (fun _ => by decide) σ
    Within hvalid

/-- Concrete `ZMod 17` `0`-error corrupt-`P₂` authenticated-triple privacy check. -/
theorem zmod17_authTripleP2_privacy {Resource : Type*} (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → AuthCorruptP2Adversary 17 (σ n)) → Prop)
    (hvalid : ∀ n r A, Within n r A → ∀ inst st,
      (inst, st) ∈ (ProbComp.eval (A n).chooseInputs).support → inst.Valid) :
    Game.IndistinguishableWithin
      (@authTripleP2RealGame (fun _ => 17) instPrime17 (fun _ => by decide) σ)
      (@authTripleP2IdealGame (fun _ => 17) instPrime17 (fun _ => by decide) σ)
      Within (fun _ _ => 0) :=
  @authTripleP2_indistinguishableWithin Resource (fun _ => 17) instPrime17 (fun _ => by decide) σ
    Within hvalid

end CslibFrontierTests.Crypto.ConcreteMpcOtTriple
