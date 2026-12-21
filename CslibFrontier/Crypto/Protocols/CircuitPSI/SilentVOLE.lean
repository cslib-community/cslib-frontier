/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CircuitPSI.Realization
public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Realization
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Reverse
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.HashFamily.Uniform
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum.Prime -- shake: keep

/-!
# Silent-VOLE Instantiation for RS-OPPRF and VOLE Circuit-PSI

Instantiates the generic `VOLERealization` correctness and corrupt-sender NPROM security lifts of
two-stage Rindal–Schoppmann VOLE-OPPRF
(`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Realization`) and composed VOLE Circuit-PSI
(`CslibFrontier.Crypto.Protocols.CircuitPSI.Realization`) with both concrete 3-layer Silent-VOLE
constructions (`CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE` and
`CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Reverse`, grounded in [RindalSchoppmann2021],
[GarimellaPinkasRosulekTrieuYanai2021], [BoyleCouteauGilboaIshaiKohlScholl2019], and
[BoyleCGIKS2019]):

* **Forward Silent-VOLE correctness (`[CharP F 2]`):** plugs `silentVoleRealization` into
  `OPPRF.rsOpprf_correct_closeTo_of_vole` and `circuitPSIVole_correct_closeTo_of_vole`, bounding
  output total-variation error by `ot1.failProb + t * ot2.failProb` plus the ideal-VOLE protocol
  error (`rsOpprf_forwardSilentVole_correct_closeTo`,
  `circuitPSIVole_forwardSilentVole_correct_closeTo`).
* **Reverse-Gilboa Silent-VOLE correctness (arbitrary finite `[CommRing F]`):** plugs
  `revSilentVoleRealization` into `OPPRF.rsOpprf_correct_closeTo_of_vole` and
  `circuitPSIVole_correct_closeTo_of_vole` with no `CharP F 2` restriction, bounding output
  total-variation error by `t * ot1.failProb + t * ot2.failProb` plus the ideal-VOLE protocol
  error (`rsOpprf_revSilentVole_correct_closeTo`, `circuitPSIVole_revSilentVole_correct_closeTo`).
* **Reverse-Gilboa Silent-VOLE corrupt-sender NPROM security (arbitrary finite `[CommRing F]`):**
  composes `revSilentVoleRealization` and `revSilentVoleFsReceiverSim` with the RS-OPPRF and
  Circuit-PSI realization lifts, discharging `fsVoleCorruptReceiverAdvantage` via
  `revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo` under caller-supplied `CloseTo`
  (total-variation) bounds `εOT1`, `εOT2`, `εLPN`.

This is an original instantiation composing the library's existing RS-OPPRF, Circuit-PSI, and
3-layer Silent-VOLE modules; no correspondence to a numbered theorem of the cited papers is
claimed.

## Scope and limitations

* **Corrupt-VOLE-sender (RS-OPPRF / Circuit-PSI receiver) privacy at `dPprf ≥ 1` is strictly
  computational:** any `dPprf ≥ 1` GGM PPRF is information-theoretically distinguishable with
  advantage at least `1 / 2`, so a statistical `CloseTo` premise cannot apply in the non-degenerate
  regime. Asymptotic uniform strict-PPT `F_sVOLE` security is proven in
  `CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformReverse` via
  `RevSilentVOLEFamily.negligible_fsVoleCorruptSender_of_sampledOTRecvInd_prg`, and uniform
  `IsOraclePPT` PROM/NPROM composition as well as replacing the ideal `F_EQ` gate
  (`idealEqMuxDist`) are tracked under #5293 and #13167.
* **Statistical `hLPN` non-compressive / high-entropy regime:** the corrupt-VOLE-receiver
  (RS-OPPRF / Circuit-PSI sender) NPROM bounds discharge the all-distinguisher `VOLERealization`
  premise via `revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo` under statistical
  (`CloseTo`) bounds `εOT1`, `εOT2`, `εLPN`. Statistical dual-LPN (`hLPN`) holds in the
  non-compressive / high-entropy regime (e.g., `t ≥ mBase`), whereas compressive Silent-VOLE
  (`t ≪ mBase`) relies on computational dual-LPN
  (`RevSilentVOLEFamily.negligible_fsVoleCorruptRecv_of_sampledOTSenderInd_lpn`) and requires an
  `IsOraclePPT` random-oracle layer (#5293, #13167).
* **Declared-transcript / declared-state Base-OT semantics, ideal `F_EQ`, and inherited model/trace
  omissions:** inherits `BaseOTScheme`'s declared-transcript / declared-state views,
  `VOLE.SilentVOLE.Reverse`'s omission of `uDist`'s internal sampling coins from the sender trace,
  `CircuitPSI.Realization`'s ideal `F_EQ` gate (`idealEqMuxDist`, #13167), and `CircuitPSI.VOLE`'s
  inherited boundaries (`CircuitPSIVoleValid`, explicit seed leakage, uncertified simulators,
  query-bounded unbounded-time distinguishers, double `baseOkvs.failBound` in corrupt-sender NPROM,
  and omitted RO-recomputable RS-OPPRF fields).
* **Algebraic requirements:** Reverse-Gilboa correctness and corrupt-sender NPROM bounds hold
  over arbitrary finite `[CommRing F]` (with `[NeZero dDelta]` for security); Forward Silent-VOLE
  correctness requires `[CharP F 2]`.

## Main results

* `Cslib.Crypto.Protocols.CircuitPSI.rsOpprf_forwardSilentVole_correct_closeTo`,
  `Cslib.Crypto.Protocols.CircuitPSI.rsOpprf_revSilentVole_correct_closeTo`: statistical TV
  output correctness for Forward and Reverse-Gilboa Silent-VOLE RS-OPPRF.
* `Cslib.Crypto.Protocols.CircuitPSI.rsOpprf_revSilentVole_sender_marginal_privacy_nprom_bound`:
  composed statistical corrupt-sender marginal NPROM privacy bound for Reverse-Gilboa Silent-VOLE
  RS-OPPRF over arbitrary finite `[CommRing F]`.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_forwardSilentVole_correct_closeTo`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_revSilentVole_correct_closeTo`: statistical TV
  output correctness for Forward and Reverse-Gilboa Silent-VOLE Circuit-PSI.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIVole_revSilentVole_sender_nprom_bound`: composed
  statistical corrupt-sender joint NPROM security bound for Reverse-Gilboa Silent-VOLE Circuit-PSI
  over arbitrary finite `[CommRing F]`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021].
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.CircuitPSI

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.VOLE
open Cslib.DataStructure.Dictionary.CuckooHashing Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Silent-VOLE Instantiations for Two-Stage RS-OPPRF -/

section RsOpprfInstantiations

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg dDelta dPprf t κ : ℕ}

/-- **Forward Silent-VOLE RS-OPPRF Correctness (`[CharP F 2]`):** statistical TV output closeness
within `ot1.failProb + t * ot2.failProb + rsOpprfCorrectBound`. -/
theorem rsOpprf_forwardSilentVole_correct_closeTo [CharP F 2]
    {Seed1 TrS1 TrR1 TrS2 TrR2 : Type} [Fintype Seed1] [Nonempty Seed1]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : OPPRF.RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    CloseTo
      (OPPRF.rsOpprfRealOutputsOfVole C (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist)
        baseOkvs progOkvs sIn rIn)
      ((ProbComp.eval (OPPRF.rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁))
      ((ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        OPPRF.rsOpprfCorrectBound C baseOkvs progOkvs) :=
  (OPPRF.rsOpprf_correct_closeTo_of_vole (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist)
    baseOkvs progOkvs sIn rIn hsInj hrInj).mono
    (add_le_add (silentVoleRealization_valid_fail_le_ennreal bd G1 ot1 G2 leaf ot2 Hmat uDist)
      le_rfl)

/-- **Reverse-Gilboa Silent-VOLE RS-OPPRF Correctness (arbitrary finite `[CommRing F]`):**
statistical TV output closeness within `t * ot1.failProb + t * ot2.failProb + rsOpprfCorrectBound`.
-/
theorem rsOpprf_revSilentVole_correct_closeTo {TrS1 TrR1 TrS2 TrR2 : Type}
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : OPPRF.RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    CloseTo
      (OPPRF.rsOpprfRealOutputsOfVole C (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
        baseOkvs progOkvs sIn rIn)
      ((ProbComp.eval (OPPRF.rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁))
      (((t : ℝ≥0) * ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        OPPRF.rsOpprfCorrectBound C baseOkvs progOkvs) :=
  (OPPRF.rsOpprf_correct_closeTo_of_vole (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
    baseOkvs progOkvs sIn rIn hsInj hrInj).mono
    (add_le_add (revSilentVoleRealization_valid_fail_le bd ot1 G2 leaf ot2 Hmat uDist) le_rfl)

/-- **Reverse-Gilboa Silent-VOLE RS-OPPRF Corrupt-Sender Marginal NPROM Privacy** over any finite
commutative ring `F` (`[NeZero dDelta]`), under declared-transcript / declared-state Base-OT
semantics and statistical (`CloseTo`) bounds `εOT1`, `εOT2`, `εLPN` (where statistical `hLPN` holds
in the non-compressive / high-entropy regime, e.g., `t ≥ mBase`). -/
theorem rsOpprf_revSilentVole_sender_marginal_privacy_nprom_bound
    {TrS1 TrR1 TrS2 TrR2 : Type} [NeZero dDelta]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    {εOT1 εOT2 εLPN : ℝ≥0}
    (hOT1 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot1.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT1S m)).map fun trS => (trS, fun i => m i (γ i))) εOT1)
    (hOT2 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot2.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT2S m)).map fun trS => (trS, fun i => m i (γ i))) εOT2)
    (hLPN : CloseTo
      ((PMF.uniformOfFintype (Fin t → BitString dPprf)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin mBase → F)) εLPN)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (sIn : OPPRF.RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hrInj : Function.Injective rIn) :
    Game.OracleAdvBound
      (Cslib.memoize fun _ : OPPRF.RsOpprfQuery K F => PMF.uniformOfFintype F)
      (ProbOracleComp.runWith
        (Cslib.memoize fun _ : OPPRF.RsOpprfQuery K F => PMF.uniformOfFintype F)
        ((OPPRF.rsOpprfFullSimSender C nS mBase mProg
          (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat)
          baseSeedComp progSeedComp).sim sIn PUnit.unit PUnit.unit) [])
      (OPPRF.rsOpprfRealSenderViewOfVole C
        (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist) baseOkvs progOkvs sIn rIn)
      (fun _ _ =>
        ((t : ℝ≥0) * εOT1 + (t : ℝ≥0) * εOT2 + εLPN) + (min baseOkvs.failBound 1).toNNReal) :=
  OPPRF.rsOpprf_of_vole_sender_marginal_privacy_nprom_bound
    (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
    (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat)
    (revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo bd ot1 simOT1S G2 leaf ot2 simOT2S
      Hmat uDist hOT1 hOT2 hLPN)
    baseOkvs progOkvs baseSeedComp progSeedComp hbaseSeed hprogSeed sIn rIn hrInj

end RsOpprfInstantiations

/-! ## 2. Silent-VOLE Instantiations for Composed VOLE Circuit-PSI -/

section CircuitPSIInstantiations

variable {ID F CSeed SeedBase SeedProg : Type} [DecidableEq ID] [CommRing F] [Fintype F]
  [DecidableEq F] {p : CuckooParams} {nS C' mBase mProg dDelta dPprf t κ : ℕ}
  (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
  (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
  (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)

-- game-spelling: exempt[ennreal-in-signature] (matches CircuitPSI.Realization keyCollErr)
/-- **Forward Silent-VOLE Circuit-PSI Correctness (`[CharP F 2]`):** statistical TV output share
closeness within `ot1.failProb + t * ot2.failProb + circuitPSIVoleCorrectBound`. -/
theorem circuitPSIVole_forwardSilentVole_correct_closeTo [CharP F 2]
    {Seed1 TrS1 TrR1 TrS2 TrR2 : Type} [Fintype Seed1] [Nonempty Seed1]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn) {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      (circuitPSIVoleRealOutputsOfVole S deriveQueryKey nS C' baseOkvs progOkvs
        (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn)
      ((circuitPSIFunctionality (Fin C' → F) S senderIn recvIn).map fun o => (o.out₀, o.out₁))
      ((ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs) :=
  (circuitPSIVole_correct_closeTo_of_vole S deriveQueryKey baseOkvs progOkvs
    (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn hValid hColl).mono
    (add_le_add (silentVoleRealization_valid_fail_le_ennreal bd G1 ot1 G2 leaf ot2 Hmat uDist)
      le_rfl)

-- game-spelling: exempt[ennreal-in-signature] (matches CircuitPSI.Realization keyCollErr)
/-- **Reverse-Gilboa Silent-VOLE Circuit-PSI Correctness (arbitrary finite `[CommRing F]`):**
statistical TV output share closeness within
`t * ot1.failProb + t * ot2.failProb + circuitPSIVoleCorrectBound`. -/
theorem circuitPSIVole_revSilentVole_correct_closeTo {TrS1 TrR1 TrS2 TrR2 : Type}
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn) {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      (circuitPSIVoleRealOutputsOfVole S deriveQueryKey nS C' baseOkvs progOkvs
        (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn)
      ((circuitPSIFunctionality (Fin C' → F) S senderIn recvIn).map fun o => (o.out₀, o.out₁))
      (((t : ℝ≥0) * ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs) :=
  (circuitPSIVole_correct_closeTo_of_vole S deriveQueryKey baseOkvs progOkvs
    (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn hValid hColl).mono
    (add_le_add (revSilentVoleRealization_valid_fail_le bd ot1 G2 leaf ot2 Hmat uDist) le_rfl)

-- game-spelling: exempt[ennreal-in-signature] (matches CircuitPSI.Realization keyCollErr)
/-- **Reverse-Gilboa Silent-VOLE Circuit-PSI Corrupt-Sender Joint NPROM Security** over any finite
commutative ring `F` (`[NeZero dDelta]`), under declared-transcript / declared-state Base-OT
semantics and statistical (`CloseTo`) bounds `εOT1`, `εOT2`, `εLPN` (where statistical `hLPN` holds
in the non-compressive / high-entropy regime, e.g., `t ≥ mBase`). -/
theorem circuitPSIVole_revSilentVole_sender_nprom_bound {TrS1 TrR1 TrS2 TrR2 : Type}
    [NeZero dDelta]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    {εOT1 εOT2 εLPN : ℝ≥0}
    (hOT1 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot1.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT1S m)).map fun trS => (trS, fun i => m i (γ i))) εOT1)
    (hOT2 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot2.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT2S m)).map fun trS => (trS, fun i => m i (γ i))) εOT2)
    (hLPN : CloseTo
      ((PMF.uniformOfFintype (Fin t → BitString dPprf)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin mBase → F)) εLPN)
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg) (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyNPROMAdvBound
      (circuitPSIVoleRealSenderOfVole S deriveQueryKey nS C' baseOkvs progOkvs
        (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist))
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 0
      (circuitPSIVoleFullSimSender (ID := ID) (F := F) (CSeed := CSeed) p C' mBase mProg
        (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat) baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn _ _ =>
        ((t : ℝ≥0) * εOT1 + (t : ℝ≥0) * εOT2 + εLPN) +
          circuitPSIVoleSenderBound F S (keyCollErr senderIn recvIn) nS C' baseOkvs progOkvs) :=
  circuitPSIVole_of_vole_sender_nprom_bound
    (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
    (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat)
    (revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo bd ot1 simOT1S G2 leaf ot2 simOT2S
      Hmat uDist hOT1 hOT2 hLPN)
    S deriveQueryKey baseOkvs progOkvs cseedComp baseSeedComp progSeedComp hcseed hbaseSeed
    hprogSeed keyCollErr hColl

end CircuitPSIInstantiations

/-! ## 3. Concrete Non-Characteristic-2 Non-Vacuity Witness Over `ZMod 199` (`C' = 1`, `C = 2`) -/

section Witness

private theorem sum_pow_two_testBit : ∀ d n : ℕ, n < 2 ^ d →
    (∑ i : Fin d, if n.testBit i.val then 2 ^ i.val else 0) = n
  | 0, n, hn => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | d + 1, n, hn => by
    rw [Fin.sum_univ_succ]
    have hhi : (∑ i : Fin d, if n.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * (n / 2) := by
      have hdiv : n / 2 < 2 ^ d := by omega
      calc (∑ i : Fin d, if n.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0)
          = ∑ i : Fin d, 2 * (if (n / 2).testBit i.val then 2 ^ i.val else 0) :=
            Finset.sum_congr rfl fun i _ => by
              simp only [Nat.testBit_succ, pow_succ', mul_ite, mul_zero]
        _ = 2 * (n / 2) := by rw [← Finset.mul_sum, sum_pow_two_testBit d (n / 2) hdiv]
    simp only [Fin.val_zero, Fin.val_succ, hhi, Nat.testBit_zero, pow_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private def witnessZMod199Decomp : RingBitDecomp (ZMod 199) 8 where
  pow2 i := ((2 ^ i.val : ℕ) : ZMod 199)
  bits x i := x.val.testBit i.val
  sum_bits x := by
    have hsum := sum_pow_two_testBit 8 x.val (lt_trans x.val_lt (by decide))
    calc toDelta (fun i : Fin 8 => ((2 ^ i.val : ℕ) : ZMod 199)) (fun i => x.val.testBit i.val)
        = ((∑ i : Fin 8, if x.val.testBit i.val then 2 ^ i.val else 0 : ℕ) : ZMod 199) := by
          simp [toDelta, apply_ite]
      _ = x := by rw [hsum, ZMod.natCast_zmod_val]

private def witnessBlockSumH199 : Matrix (Fin 4) (Fin (4 * 2 ^ 1)) (ZMod 199) :=
  fun i idx => if ((blockIndexEquiv 4 1).symm idx).1 = i then 1 else 0

private noncomputable def witnessFailOT2 : BaseOTScheme 1 (BitString 1) Unit Unit where
  exec m γ := do
    let b ← ProbComp.uniform (ZMod 32)
    return ⟨(), fun i => if b = 0 then fun k => !(m i (γ i) k) else m i (γ i), ()⟩
  failProb := 1 / 32
  correct m γ := by
    simp only [closeTo_pure_iff, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.sum_eq_single (0 : ZMod 32)]
    · simp only [PMF.toOuterMeasure_pure_apply, PMF.uniformOfFintype_apply,
        ZMod.card, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h

private noncomputable def witness199Cuckoo :
    CuckooScheme (Fin 3) (Fin 2 × Fin 3 → ZMod 199) ⟨2, 2 + 2⟩ :=
  CuckooScheme.ofCuckooHashPair (isCuckooHashPair_le_two
    (PMF.uniformOfFintype (Fin 2 × Fin 3 → ZMod 199))
    (fun _ x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩)
    (fun _ x => ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) le_rfl Nat.zero_lt_one)

private def witness199Derive : (Fin 2 × Fin 3 → ZMod 199) → Fin 2 → Fin 3 → ZMod 199 :=
  fun f l x => f (l, x)

private noncomputable def witness199BaseOkvs :
    SeededLinearOKVS (ZMod 199) (ZMod 199) Unit (2 + 2) (2 + 2) :=
  letI : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  SeededLinearOKVS.ofVandermonde (ZMod 199) (le_refl (2 + 2))

private noncomputable def witness199ProgOkvs :
    SeededLinearOKVS (ZMod 199) (ZMod 199) Unit (1 * 2) (1 * 2) :=
  letI : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  SeededLinearOKVS.ofVandermonde (ZMod 199) (le_refl (1 * 2))

private noncomputable def witness199KColl (s : List (Fin 3 × (Fin 1 → ZMod 199)))
    (r : List (Fin 3)) : ℝ≥0∞ :=
  ((Nat.choose (2 * (s.length + r.length)) 2 : ℕ) : ℝ≥0∞) * (199 : ℝ≥0∞)⁻¹

private theorem witness199_correctBound :
    circuitPSIVoleCorrectBound (ZMod 199) witness199Cuckoo
      (witness199KColl [(0, fun _ => 5)] [0, 1]) 1 1
      witness199BaseOkvs witness199ProgOkvs = ((295 / 398 : ℝ≥0) : ℝ≥0∞) := by
  have h199 : (199 : ℝ≥0) ≠ 0 := by norm_num
  have h2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, OPPRF.rsOpprfCorrectBound,
    witness199KColl, witness199Cuckoo, witness199BaseOkvs, witness199ProgOkvs,
    CuckooScheme.ofCuckooHashPair_failBound, SeededLinearOKVS.ofVandermonde,
    SeededLinearOKVS.ofFailBound, List.length_cons, List.length_nil, ZMod.card,
    show ¬ (1 + 1 : ℕ) ≤ 1 by decide, ↓reduceIte, zero_add, div_eq_mul_inv, one_mul,
    Nat.reduceAdd, Nat.reduceMul, show Nat.choose 6 2 = 15 by decide,
    show Nat.choose 4 2 = 6 by decide, Nat.cast_ofNat, ← ENNReal.coe_ofNat,
    ← ENNReal.coe_inv h2, ← ENNReal.coe_inv h199, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num :
    (2 : ℝ≥0)⁻¹ + 15 * 199⁻¹ + 8 * 199⁻¹ + 4 * 199⁻¹ + 6 * 199⁻¹ + 15 * 199⁻¹ = 295 / 398)

private theorem witness199_idealOT {d : ℕ} {Msg : Type} (m : Fin d → Bool → Msg)
    (γ : Fin d → Bool) :
    CloseTo
      ((ProbComp.eval ((idealBaseOTScheme d () ()).exec m γ)).map
        fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (pure () : ProbComp Unit)).map fun trS => (trS, fun i => m i (γ i)))
      ((0 : ℝ≥0) : ℝ≥0∞) := by
  simp only [idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map, ENNReal.coe_zero]
  exact CloseTo.refl _

private theorem witness199_hLPN :
    CloseTo
      ((PMF.uniformOfFintype (Fin 4 → BitString 1)).bind fun α =>
        (ProbComp.eval (ProbComp.uniform (Fin 4 → ZMod 199))).map fun uBase =>
          witnessBlockSumH199 *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin 4 → ZMod 199)) ((0 : ℝ≥0) : ℝ≥0∞) := by
  have hMul (α : Fin 4 → BitString 1) (uBase : Fin 4 → ZMod 199) :
      witnessBlockSumH199 *ᵥ regularSparseVec α uBase = uBase := by
    funext i
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (blockIndexEquiv 4 1), Fintype.sum_prod_type]
    simp [witnessBlockSumH199, regularSparseVec, packBlocks]
  simp only [ProbComp.eval_uniform, hMul, PMF.bind_const, ENNReal.coe_zero]
  rw [show (fun uBase : Fin 4 → ZMod 199 => uBase) = id from rfl, PMF.map_id]
  exact CloseTo.refl _

/-- Concrete non-characteristic-2 RS-OPPRF witness over `ZMod 199` (`dDelta = 8`, `dPprf = 1`,
`t = 4`, `mBase = 4`, `C = 2`, `nS = 2`, `nR = 4`): exercises
`rsOpprf_revSilentVole_correct_closeTo` with BOTH ideal (`failProb = 0`, `15 / 199 < 1`) and
genuinely failing (`ot2.failProb = 1 / 32`, `319 / 1592 < 1`) Base-OTs, plus
`rsOpprf_revSilentVole_sender_marginal_privacy_nprom_bound` (`0 < 1`). -/
private example :
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let leaf : BitString 1 → ZMod 199 := fun s => if s 0 then 1 else 0
    let ot1 : BaseOTScheme 8 (ZMod 199) Unit Unit := idealBaseOTScheme 8 () ()
    let ot2 : BaseOTScheme 1 (BitString 1) Unit Unit := idealBaseOTScheme 1 () ()
    let uDist : ProbComp (Fin 4 → ZMod 199) := ProbComp.uniform (Fin 4 → ZMod 199)
    let V := revSilentVoleRealization witnessZMod199Decomp ot1 G2 leaf ot2 witnessBlockSumH199 uDist
    let Vf := revSilentVoleRealization witnessZMod199Decomp ot1 G2 leaf witnessFailOT2
      witnessBlockSumH199 uDist
    let simR := revSilentVoleFsReceiverSim witnessZMod199Decomp (fun _ => pure ()) G2 leaf
      (fun _ => pure ()) witnessBlockSumH199
    let opSIn : OPPRF.RsOpprfSenderInput (ZMod 199) (ZMod 199) 2 2 :=
      ⟨![0, 1], fun _ col => ((col.val + 1 : ℕ) : ZMod 199)⟩
    let opRIn : Fin 4 → ZMod 199 := ![0, 1, 2, 3]
    ((2 : ZMod 199) ≠ 0) ∧
    CloseTo
      (OPPRF.rsOpprfRealOutputsOfVole 2 V witness199BaseOkvs witness199ProgOkvs opSIn opRIn)
      ((ProbComp.eval (OPPRF.rsOpprfFunctionality 2 2 4 opSIn opRIn)).map fun r => (r.out₀, r.out₁))
      ((15 / 199 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo
      (OPPRF.rsOpprfRealOutputsOfVole 2 Vf witness199BaseOkvs witness199ProgOkvs opSIn opRIn)
      ((ProbComp.eval (OPPRF.rsOpprfFunctionality 2 2 4 opSIn opRIn)).map fun r => (r.out₀, r.out₁))
      ((319 / 1592 : ℝ≥0) : ℝ≥0∞) ∧
    ((319 / 1592 : ℝ≥0) < 1) ∧
    Game.OracleAdvBound
      (Cslib.memoize fun _ : OPPRF.RsOpprfQuery (ZMod 199) (ZMod 199) =>
        PMF.uniformOfFintype (ZMod 199))
      (ProbOracleComp.runWith
        (Cslib.memoize fun _ : OPPRF.RsOpprfQuery (ZMod 199) (ZMod 199) =>
          PMF.uniformOfFintype (ZMod 199))
        ((OPPRF.rsOpprfFullSimSender 2 2 4 2 simR (pure ()) (pure ())).sim opSIn () ()) [])
      (OPPRF.rsOpprfRealSenderViewOfVole 2 V witness199BaseOkvs witness199ProgOkvs opSIn opRIn)
      (fun _ _ => 0) := by
  intro G2 leaf ot1 ot2 uDist V Vf simR opSIn opRIn
  have hBaseSD : ProbComp.eval (pure () : ProbComp Unit) = witness199BaseOkvs.seedDist := by
    simp [witness199BaseOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  have hProgSD : ProbComp.eval (pure () : ProbComp Unit) = witness199ProgOkvs.seedDist := by
    simp [witness199ProgOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  have hOpBound : OPPRF.rsOpprfCorrectBound 2 witness199BaseOkvs witness199ProgOkvs =
      ((15 / 199 : ℝ≥0) : ℝ≥0∞) := by
    have h199 : (199 : ℝ≥0) ≠ 0 := by norm_num
    simp only [OPPRF.rsOpprfCorrectBound, witness199BaseOkvs, witness199ProgOkvs,
      SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound, zero_add,
      show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, ZMod.card, Nat.reduceAdd,
      show Nat.choose 6 2 = 15 by decide, Nat.cast_ofNat, ENNReal.coe_div h199, ENNReal.coe_ofNat]
  refine ⟨by decide,
    (rsOpprf_revSilentVole_correct_closeTo witnessZMod199Decomp ot1 G2 leaf ot2 witnessBlockSumH199
      uDist witness199BaseOkvs witness199ProgOkvs opSIn opRIn (by decide) (by decide)).mono
      (le_of_eq (by simp [ot1, ot2, idealBaseOTScheme, hOpBound])),
    (rsOpprf_revSilentVole_correct_closeTo witnessZMod199Decomp ot1 G2 leaf witnessFailOT2
      witnessBlockSumH199 uDist witness199BaseOkvs witness199ProgOkvs opSIn opRIn (by decide)
      (by decide)).mono (le_of_eq (by
        rw [hOpBound, ← ENNReal.coe_add]
        simp only [ot1, idealBaseOTScheme, witnessFailOT2]
        exact_mod_cast (by norm_num : ((4 : ℝ≥0) * 0 + 4 * (1 / 32) : ℝ≥0) + 15 / 199 =
          319 / 1592))),
    by norm_num,
    by simpa only [witness199BaseOkvs, SeededLinearOKVS.ofVandermonde,
        SeededLinearOKVS.ofFailBound, mul_zero, add_zero, min_eq_left zero_le_one,
        ENNReal.toNNReal_zero] using
      rsOpprf_revSilentVole_sender_marginal_privacy_nprom_bound witnessZMod199Decomp ot1
        (fun _ => pure ()) G2 leaf ot2 (fun _ => pure ()) witnessBlockSumH199 uDist
        witness199_idealOT witness199_idealOT witness199_hLPN witness199BaseOkvs witness199ProgOkvs
        (pure ()) (pure ()) hBaseSD hProgSD opSIn opRIn (by decide)⟩

/-- Concrete non-characteristic-2 Circuit-PSI witness over `ZMod 199` (`dDelta = 8`, `dPprf = 1`,
`t = 4`, `mBase = 4`, `C' = 1` / `C = 2`, real 2-hash Cuckoo scheme `p = ⟨2, 4⟩`): exercises
`circuitPSIVole_revSilentVole_correct_closeTo` with BOTH ideal (`failProb = 0`, `295 / 398 < 1`)
and genuinely failing (`ot2.failProb = 1 / 32`, `1379 / 1592 < 1`) Base-OTs, plus
`circuitPSIVole_revSilentVole_sender_nprom_bound` (`0 + circuitPSIVoleSenderBound < 1`). -/
private example :
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let leaf : BitString 1 → ZMod 199 := fun s => if s 0 then 1 else 0
    let ot1 : BaseOTScheme 8 (ZMod 199) Unit Unit := idealBaseOTScheme 8 () ()
    let ot2 : BaseOTScheme 1 (BitString 1) Unit Unit := idealBaseOTScheme 1 () ()
    let uDist : ProbComp (Fin 4 → ZMod 199) := ProbComp.uniform (Fin 4 → ZMod 199)
    let V := revSilentVoleRealization witnessZMod199Decomp ot1 G2 leaf ot2 witnessBlockSumH199 uDist
    let Vf := revSilentVoleRealization witnessZMod199Decomp ot1 G2 leaf witnessFailOT2
      witnessBlockSumH199 uDist
    let simR := revSilentVoleFsReceiverSim witnessZMod199Decomp (fun _ => pure ()) G2 leaf
      (fun _ => pure ()) witnessBlockSumH199
    let cSenderIn : List (Fin 3 × (Fin 1 → ZMod 199)) := [(0, fun _ => 5)]
    let cRecvIn : List (Fin 3) := [0, 1]
    CloseTo
      (circuitPSIVoleRealOutputsOfVole witness199Cuckoo witness199Derive 1 1 witness199BaseOkvs
        witness199ProgOkvs V cSenderIn cRecvIn)
      ((circuitPSIFunctionality (Fin 1 → ZMod 199) witness199Cuckoo cSenderIn cRecvIn).map
        fun o => (o.out₀, o.out₁)) ((295 / 398 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo
      (circuitPSIVoleRealOutputsOfVole witness199Cuckoo witness199Derive 1 1 witness199BaseOkvs
        witness199ProgOkvs Vf cSenderIn cRecvIn)
      ((circuitPSIFunctionality (Fin 1 → ZMod 199) witness199Cuckoo cSenderIn cRecvIn).map
        fun o => (o.out₀, o.out₁)) ((1379 / 1592 : ℝ≥0) : ℝ≥0∞) ∧
    ((1379 / 1592 : ℝ≥0) < 1) ∧
    MPC.TwoPartyNPROMAdvBound
      (circuitPSIVoleRealSenderOfVole witness199Cuckoo witness199Derive 1 1 witness199BaseOkvs
        witness199ProgOkvs V)
      (circuitPSIFunctionalityComp (F := ZMod 199) witness199Cuckoo 1
        (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199))) 0
      (circuitPSIVoleFullSimSender (ID := Fin 3) (F := ZMod 199)
        (CSeed := Fin 2 × Fin 3 → ZMod 199) ⟨2, 2 + 2⟩ 1 (2 + 2) (1 * 2) simR (pure ()) (pure ()))
      (CircuitPSIVoleValid witness199Cuckoo 1)
      (fun s r _ _ =>
        0 + circuitPSIVoleSenderBound (ZMod 199) witness199Cuckoo (witness199KColl s r) 1 1
          witness199BaseOkvs witness199ProgOkvs) ∧
    (0 + circuitPSIVoleSenderBound (ZMod 199) witness199Cuckoo
      (witness199KColl cSenderIn cRecvIn) 1 1 witness199BaseOkvs witness199ProgOkvs < 1) := by
  intro G2 leaf ot1 ot2 uDist V Vf simR cSenderIn cRecvIn
  have hBaseSD : ProbComp.eval (pure () : ProbComp Unit) = witness199BaseOkvs.seedDist := by
    simp [witness199BaseOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  have hProgSD : ProbComp.eval (pure () : ProbComp Unit) = witness199ProgOkvs.seedDist := by
    simp [witness199ProgOkvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  have hCSeed : ProbComp.eval (ProbComp.uniform (Fin 2 × Fin 3 → ZMod 199)) =
      witness199Cuckoo.seedDist := by
    rw [ProbComp.eval_uniform, witness199Cuckoo, CuckooScheme.ofCuckooHashPair_seedDist]
  have hColl : ∀ s r, CircuitPSIVoleValid witness199Cuckoo 1 s r →
      witness199Cuckoo.seedDist.toOuterMeasure
        {θ | ¬ Set.InjOn (Function.uncurry (witness199Derive θ))
          (Set.univ ×ˢ {x | x ∈ s.map Prod.fst ∨ x ∈ r})} ≤ witness199KColl s r := fun s r _ => by
    simpa only [witness199KColl, List.length_map, ZMod.card, Nat.cast_ofNat] using
      toOuterMeasure_not_queryKeyInjOn_le (p := ⟨2, 2 + 2⟩) (by
        rw [witness199Cuckoo, CuckooScheme.ofCuckooHashPair_seedDist,
          show (fun θ => Function.uncurry (witness199Derive θ)) = id by
            funext θ ⟨l, x⟩
            rfl]
        exact (isDeltaUniversalHash_uniformOfFintype (X := Fin 2 × Fin 3)
          (G := ZMod 199)).isUniversalHash) (s.map Prod.fst) r
  have hValidC : CircuitPSIVoleValid witness199Cuckoo 1 cSenderIn cRecvIn :=
    ⟨by decide, rfl, by decide, by
      rw [witness199Cuckoo, CuckooScheme.ofCuckooHashPair_maxItems]
      decide⟩
  have hCorrEq : circuitPSIVoleCorrectBound (ZMod 199) witness199Cuckoo
      (witness199KColl cSenderIn cRecvIn) 1 1 witness199BaseOkvs witness199ProgOkvs =
      ((295 / 398 : ℝ≥0) : ℝ≥0∞) := witness199_correctBound
  have hCorrLt : circuitPSIVoleCorrectBound (ZMod 199) witness199Cuckoo
      (witness199KColl cSenderIn cRecvIn) 1 1 witness199BaseOkvs witness199ProgOkvs < 1 := by
    rw [hCorrEq, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  refine ⟨(circuitPSIVole_revSilentVole_correct_closeTo witness199Cuckoo witness199Derive
      witness199BaseOkvs witness199ProgOkvs witnessZMod199Decomp ot1 G2 leaf ot2
      witnessBlockSumH199 uDist cSenderIn cRecvIn hValidC (hColl cSenderIn cRecvIn hValidC)).mono
      (le_of_eq (by simp [ot1, ot2, idealBaseOTScheme, hCorrEq])),
    (circuitPSIVole_revSilentVole_correct_closeTo witness199Cuckoo witness199Derive
      witness199BaseOkvs witness199ProgOkvs witnessZMod199Decomp ot1 G2 leaf witnessFailOT2
      witnessBlockSumH199 uDist cSenderIn cRecvIn hValidC (hColl cSenderIn cRecvIn hValidC)).mono
      (le_of_eq (by
        rw [hCorrEq, ← ENNReal.coe_add]
        simp only [ot1, idealBaseOTScheme, witnessFailOT2]
        exact_mod_cast (by norm_num : ((4 : ℝ≥0) * 0 + 4 * (1 / 32) : ℝ≥0) + 295 / 398 =
          1379 / 1592))),
    by norm_num,
    by simpa only [mul_zero, add_zero] using
      circuitPSIVole_revSilentVole_sender_nprom_bound witness199Cuckoo witness199Derive
        witness199BaseOkvs witness199ProgOkvs witnessZMod199Decomp ot1 (fun _ => pure ()) G2 leaf
        ot2 (fun _ => pure ()) witnessBlockSumH199 uDist witness199_idealOT witness199_idealOT
        witness199_hLPN _ (pure ()) (pure ()) hCSeed hBaseSD hProgSD witness199KColl hColl,
    by
      rw [zero_add, circuitPSIVoleSenderBound, show witness199BaseOkvs.failBound = 0 from rfl,
        add_zero, min_eq_left hCorrLt.le]
      exact (ENNReal.toNNReal_lt_toNNReal (ne_top_of_lt hCorrLt) ENNReal.one_ne_top).mpr hCorrLt⟩

end Witness

end Cslib.Crypto.Protocols.CircuitPSI
