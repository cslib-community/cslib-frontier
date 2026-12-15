/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Basic
public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Basis
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Crypto.Protocols.OT.BaseOTFromKEM
import CslibFrontier.Crypto.Protocols.OT.BaseOTFromMPC
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Basic -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Interactive Gilboa and Reverse-Gilboa Base-VOLE from Batched Base-OT

Formalizes two complementary semi-honest interactive Base-VOLE protocols producing a length-`t`
`Cslib.Crypto.Protocols.VOLE.VOLECorrelation F t`
(`∀ j, corr.w j = corr.u j * corr.delta + corr.v j`) from
`Cslib.Crypto.Protocols.OT.BaseOTScheme`, matching the party roles of
`CslibFrontier/Crypto/Protocols/VOLE/Basic.lean`: the **VOLE Sender** holds `(u, v)`
(`corr.senderView`) and the **VOLE Receiver** holds `(Δ, w)` (`corr.receiverView`).

1. **Forward Gilboa Base-VOLE (VOLE Sender acts as OT-Sender, `d`-OT reuse; `[Gilboa1999]`,
   extended across `t` coordinates with a generator `G : PRG.Generator Seed (Fin t → F)`
   over a characteristic-2 commutative ring `F`):**
   * The VOLE Sender (OT-Sender) holds `u : Fin t → F`, samples `d` seed pairs
     `k : Fin d → Bool → Seed`, sets `v j = ∑ i, G (k i false) j`, and sends correction words
     `cw i j = G (k i false) j + G (k i true) j + pow2 i * u j`. Because `gilboaCorrectionWords`
     adds rather than subtracts `G (k i true) j`, correctness and simulation of this additive
     form rely on `CharP F 2` (whereas Reverse Gilboa below works over any finite commutative
     ring).
   * The VOLE Receiver (OT-Receiver) uses bit-decomposed `δ : Fin d → Bool`
     (`Δ = toDelta pow2 δ`) as OT choice bits and computes
     `w j = ∑ i, (G (chosen i) j + if δ i then cw i j else 0)`.
   * Correctness fails with probability at most `ot.failProb` (`gilboaBaseVole_correct_prob`, exact
     when `ot.failProb = 0` via `gilboaBaseVole_correct`).
   * **Concrete view-and-output comparison games** (fixed-parameter bounds; no hypothesis
     quantifies over distinguishers, each bound holds for every `D`, and no computational or
     asymptotic hardness assumption is applied here — every reduction is `@[expose]` so downstream
     concrete bounds or future word-level certified wrappers can read it directly). Note that the
     sender and receiver theorems below are **separate view-and-output comparison games**, not a
     two-sided realization of a common independent `voleIdealDist` (which samples uniform `v`):
     - Corrupted VOLE Sender (`gilboaBaseVole_corruptSenderAdv_le`): compares the real execution
       against `gilboaSenderSim`, which chooses the sender's share `v` as a sum of `d` generator
       outputs (`gilboaComputeV G k`), bounded by the uniform average of `ot.corruptSenderAdv` on
       `gilboaToOTSenderDist`.
     - Corrupted VOLE Receiver when `∃ i, δ i = true`
       (`gilboaBaseVole_corruptReceiverAdv_le_of_exists_true`): compares the real execution against
       an independent uniform `w ←$ (Fin t → F)` handed to `gilboaReceiverSim`, bounded by the
       uniform average of `ot.corruptReceiverAdv` on `gilboaToOTRecvDist` plus
       `∑ j : Fin d, G.advantage (gilboaToPRGAdv ... j)`.
     - Corrupted VOLE Receiver for uniform `Δ ←$ F`
       (`gilboaBaseVole_corruptReceiverAdv_uniform_delta_le`): averages the active-bit reduction
       bound over `F \ {0}` plus `|F|⁻¹`.
     - All-false choice-vector lower bound (`gilboaBaseVole_allFalse_lower_bound`): when
       `δ = fun _ => false`, the explicit test `gilboaAllFalseDist` achieves advantage at least
       `1 - |Seed| ^ d / |F| ^ t` against every simulator, separating the all-false choice vector
       from the active-bit reduction for length-increasing generators (`|Seed| ^ d ≪ |F| ^ t`).
       (Because `BitDecomp` does not forbid non-canonical bases with an active-bit representation
       of scalar `0`, this obstruction is stated specifically for `δ = fun _ => false`.)

2. **Reverse-Gilboa Base-VOLE (VOLE Receiver acts as OT-Sender; arbitrary finite commutative ring
   `F`, no PRG and no `CharP F 2` restriction):**
   * Reuses `Cslib.Crypto.Protocols.MPC.otMul2BasisPairs`, `MPC.otMul2Basis_correct`,
     `MPC.otMul2BasisMaskEquiv`, and `MPC.otMul2Basis_share0_maskEquiv` from
     `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication/Basis.lean`, and
     `ProbComp.sampleAdditiveShares` from `CslibFrontier/Languages/Probabilistic/Sharing.lean`.
   * Runs `t` parallel `d`-bit Base-OT instances with the VOLE Receiver as OT-Sender sampling fresh
     uniform masks `r : Fin t → Fin d → F`, setting `w j = ∑ i, r j i`, and feeding
     `MPC.otMul2BasisPairs pow2 delta (r j)` into block `j`; the VOLE Sender acts as OT-Receiver
     holding choice bits `γ : Fin t → Fin d → Bool` (`u j = toDelta pow2 (γ j)`) and sets
     `v j = -(∑ i, otChosen j i)`.
   * Because `BaseOTScheme.exec` is schedule-free, it identifies which party supplies the OT pairs
     rather than which party sends the first network message (for example, instantiating
     Reverse-Gilboa with the Receiver-first 2-message KEM-OT in `BaseOTFromKEM.lean` has the VOLE
     Sender, as OT-Receiver, send the first message).
   * Correctness fails with probability at most `t * ot.failProb`
     (`revGilboaBaseVole_correct_prob`, exact via `revGilboaBaseVole_correct`).
   * Concrete security reductions for both corrupted VOLE Receiver (for **every `Δ : F`
     including `Δ = 0`**, `[NeZero d]`, `revGilboaBaseVole_corruptReceiverAdv_le`) and corrupted
     VOLE Sender (for every `(Δ, γ)`, `revGilboaBaseVole_corruptSenderAdv_le`) summing `t` block
     averages of `ot.corruptSenderAdv` / `ot.corruptReceiverAdv` over `Game.piSlotDistinguisher`.

## Scope and relation to existing modules

* `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication/Basis.lean` and
  `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication.lean`
  formalize scalar Gilboa multiplication over `ZMod q` with binary basis `2^i` and
  `PerfectSemiHonestPrivate` in ideal `batchOTWorld`. This module reuses the arbitrary-basis
  ring-algebra core (`MPC.otMul2BasisPairs`, `MPC.otMul2Basis_correct`,
  `MPC.otMul2BasisMaskEquiv`, `MPC.otMul2Basis_share0_maskEquiv`) for arbitrary field bases
  (including characteristic-2 extension fields where `2^i = 0`), adds multi-coordinate PRG-reused
  Gilboa and Reverse-Gilboa producing `VOLECorrelation F t`, and works over schedule-free
  computational fallible `BaseOTScheme` (which connects to any `MPC.Protocol` for
  `MPC.batchOTFunctionality` via `BaseOTScheme.ofMPCProtocol` in
  `CslibFrontier/Crypto/Protocols/OT/BaseOTFromMPC.lean`).
* Complements the non-interactive PCG expansion in
  `CslibFrontier/Crypto/Protocols/VOLE/PCG/SubfieldVOLE.lean`. Original concrete-security
  formalization grounded in [Gilboa1999] and [BoyleCGIKS2019]; it does not state a numbered result
  of either paper.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.toDelta`, `Cslib.Crypto.Protocols.VOLE.BitDecomp`: additive
  bit-basis reconstruction and decomposition (with `BitDecomp.exists_true_of_ne_zero`).
* `Cslib.Crypto.Protocols.VOLE.GilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.GilboaReceiverView`, `Cslib.Crypto.Protocols.VOLE.GilboaExecOut`,
  `Cslib.Crypto.Protocols.VOLE.gilboaCorrectionWords`,
  `Cslib.Crypto.Protocols.VOLE.gilboaComputeV`, `Cslib.Crypto.Protocols.VOLE.gilboaComputeW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVoleExec`,
  `Cslib.Crypto.Protocols.VOLE.gilboaFindActive`, `Cslib.Crypto.Protocols.VOLE.gilboaSimCW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaSenderSim`, `Cslib.Crypto.Protocols.VOLE.gilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToOTRecvDist`, `Cslib.Crypto.Protocols.VOLE.gilboaHybOut`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToPRGAdv`,
  `Cslib.Crypto.Protocols.VOLE.gilboaAllFalseDist`: forward Gilboa Base-VOLE execution,
  deterministic share/correction-word helpers, simulators, exposed reductions, and all-false
  distinguisher.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaExecOut`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaComputeW`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaComputeV`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVoleExec`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaRecvBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaRecvBlockSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSendBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSendBlockSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaToOTRecvDist`: Reverse-Gilboa execution, deterministic
  share helpers, per-block hybrid programs, simulators, and exposed reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct`: correctness of forward Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptSenderAdv_le`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptReceiverAdv_le_of_exists_true`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptReceiverAdv_uniform_delta_le`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_allFalse_lower_bound`: concrete semi-honest
  view-and-output comparison bounds and all-false choice-vector lower bound for forward Gilboa.
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct`: correctness of Reverse-Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptReceiverAdv_le`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptSenderAdv_le`: concrete semi-honest
  security reductions for Reverse-Gilboa Base-VOLE over arbitrary finite commutative rings.

## References

* [N. Gilboa, *Two Party RSA Key Generation*][Gilboa1999], CRYPTO 1999.
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. Bit-Basis Decomposition -/

section BitDecomposition

/-- Reconstruct a ring element from bits `δ : Fin d → Bool` and basis `pow2 : Fin d → F`. -/
@[expose] def toDelta {F : Type} [AddCommMonoid F] {d : ℕ} (pow2 : Fin d → F)
    (δ : Fin d → Bool) : F :=
  ∑ i : Fin d, if δ i then pow2 i else 0

/-- Bit-basis decomposition of `F` of width `d`. -/
structure BitDecomp (F : Type) [AddCommMonoid F] (d : ℕ) where
  /-- Basis elements `pow2 i`. -/
  pow2 : Fin d → F
  /-- Bit extraction `F → Fin d → Bool`. -/
  bits : F → Fin d → Bool
  /-- Reconstruction identity `toDelta pow2 (bits x) = x`. -/
  sum_bits : ∀ x : F, toDelta pow2 (bits x) = x

/-- Every nonzero element `x : F` has at least one `true` bit under `BitDecomp F d`. -/
theorem BitDecomp.exists_true_of_ne_zero {F : Type} [AddCommMonoid F] {d : ℕ} (bd : BitDecomp F d)
    {x : F} (hx : x ≠ 0) : ∃ i : Fin d, bd.bits x i = true := by
  by_contra h
  push Not at h
  apply hx
  rw [← bd.sum_bits x, toDelta]
  exact Finset.sum_eq_zero fun i _ => by simp [Bool.eq_false_iff.mpr (h i)]

end BitDecomposition

/-! ## 2. Forward Gilboa Base-VOLE (VOLE Sender as OT-Sender, `d`-OT Reuse) -/

section GilboaDefinitions

/-- VOLE Sender (OT-Sender) view in `d`-OT-reused Gilboa Base-VOLE, holding `(u, v)`. -/
@[ext] structure GilboaSenderView (d t : ℕ) (F Seed TrS : Type) where
  /-- Sender input vector `u : Fin t → F`. -/
  u : Fin t → F
  /-- OT-Sender seed pairs `(k i false, k i true)`. -/
  otPairs : Fin d → Bool → Seed
  /-- Base-OT OT-Sender transcript. -/
  trOT : TrS
  /-- Sender VOLE mask share `v : Fin t → F` (the `v` vector of `VOLECorrelation`). -/
  v : Fin t → F
  deriving DecidableEq

/-- VOLE Receiver (OT-Receiver) view in `d`-OT-reused Gilboa Base-VOLE, holding `(Δ, w)`. -/
@[ext] structure GilboaReceiverView (d t : ℕ) (F Seed TrR : Type) where
  /-- Bits `δ : Fin d → Bool` encoding `Δ = toDelta pow2 δ`. -/
  deltaBits : Fin d → Bool
  /-- Chosen OT seeds `k i (δ i)`. -/
  otChosen : Fin d → Seed
  /-- Base-OT OT-Receiver transcript. -/
  trOT : TrR
  /-- Correction words `cw i j = G (k i false) j + G (k i true) j + pow2 i * u j`. -/
  cw : Fin d → Fin t → F
  /-- Receiver VOLE tag share `w : Fin t → F` (the `w` vector of `VOLECorrelation`). -/
  w : Fin t → F
  deriving DecidableEq

/-- Joint execution output of `d`-OT-reused Gilboa Base-VOLE, packaging the resulting
`VOLECorrelation F t` (`senderView = (u, v)`, `receiverView = (Δ, w)`) alongside both views. -/
@[ext] structure GilboaExecOut (d t : ℕ) (F Seed TrS TrR : Type) where
  /-- Produced VOLE correlation (`u`, `v`, `delta = Δ`, `w`). -/
  corr : VOLECorrelation F t
  /-- VOLE Sender view (holding `(u, v)`). -/
  senderView : GilboaSenderView d t F Seed TrS
  /-- VOLE Receiver view (holding `(Δ, w)`). -/
  receiverView : GilboaReceiverView d t F Seed TrR
  deriving DecidableEq

/-- Deterministic Gilboa correction words reused across all `t` coordinates. -/
@[expose] def gilboaCorrectionWords {F Seed : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (k : Fin d → Bool → Seed)
    (u : Fin t → F) : Fin d → Fin t → F :=
  fun i j => G (k i false) j + G (k i true) j + pow2 i * u j

/-- Deterministic Gilboa VOLE-Sender share `v j = ∑ i, G (k i false) j`. -/
@[expose] def gilboaComputeV {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (k : Fin d → Bool → Seed) : Fin t → F :=
  fun j => ∑ i : Fin d, G (k i false) j

/-- Deterministic Gilboa VOLE-Receiver share `w`. -/
@[expose] def gilboaComputeW {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (chosen : Fin d → Seed)
    (cw : Fin d → Fin t → F) : Fin t → F :=
  fun j => ∑ i : Fin d, (G (chosen i) j + if δ i then cw i j else 0)

/-- Full `d`-OT-reused Gilboa Base-VOLE execution given `(pow2, G, ot, δ, u)`. -/
@[expose] noncomputable def gilboaBaseVoleExec {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F) : ProbComp (GilboaExecOut d t F Seed TrS TrR) := do
  let k ← ProbComp.uniform (Fin d → Bool → Seed)
  let otRes ← ot.exec k δ
  let cw := gilboaCorrectionWords pow2 G k u
  let v := gilboaComputeV G k
  let w := gilboaComputeW G δ otRes.chosen cw
  return ⟨⟨u, v, toDelta pow2 δ, w⟩, ⟨u, k, otRes.senderTranscript, v⟩,
    ⟨δ, otRes.chosen, otRes.receiverTranscript, cw, w⟩⟩

/-- Explicit simulator for a corrupted VOLE Sender (OT-Sender): depends only on `u` and `simOT_S`,
choosing the sender's share `v = gilboaComputeV G k`. -/
@[expose] noncomputable def gilboaSenderSim {F Seed TrS : Type} [AddCommMonoid F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (G : PRG.Generator Seed (Fin t → F))
    (simOT_S : (Fin d → Bool → Seed) → ProbComp TrS) (u : Fin t → F) :
    ProbComp (GilboaSenderView d t F Seed TrS) := do
  let k ← ProbComp.uniform (Fin d → Bool → Seed)
  let trS ← simOT_S k
  return ⟨u, k, trS, gilboaComputeV G k⟩

/-- First active index `i : Fin d` with `δ i = true`. -/
@[expose] def gilboaFindActive {d : ℕ} (δ : Fin d → Bool) : Option (Fin d) :=
  (List.finRange d).find? fun i => δ i

/-- Simulated correction words adjusting the first active coordinate `iStar` with `δ iStar = true`
so that over a characteristic-2 ring (`CharP F 2`), `gilboaComputeW` reproduces the target vector
`w` (returning `cwRand` unchanged when `δ` is all-false). -/
@[expose] def gilboaSimCW {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (kAct : Fin d → Seed) (w : Fin t → F)
    (cwRand : Fin d → Fin t → F) : Fin d → Fin t → F :=
  match gilboaFindActive δ with
  | some iStar =>
      fun i j => if i = iStar then w j + (∑ l : Fin d, G (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwRand l j else 0)
      else cwRand i j
  | none => cwRand

/-- Explicit simulator for a corrupted VOLE Receiver (OT-Receiver) taking only `(δ, w)`. -/
@[expose] noncomputable def gilboaReceiverSim {F Seed TrR : Type} [AddCommMonoid F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F))
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (w : Fin t → F) : ProbComp (GilboaReceiverView d t F Seed TrR) := do
  let kAct ← ProbComp.uniform (Fin d → Seed)
  let trR ← simOT_R δ kAct
  let cwRand ← ProbComp.uniform (Fin d → Fin t → F)
  return ⟨δ, kAct, trR, gilboaSimCW G δ kAct w cwRand, w⟩

/-- Explicit OT-Sender distinguisher constructed from a Gilboa corrupted-Sender distinguisher `D`
at fixed seed pairs `k`. -/
@[expose] def gilboaToOTSenderDist {F Seed TrS : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool)
    (k : Fin d → Bool → Seed) : TrS × (Fin d → Seed) → ProbComp Bool := fun p =>
  D (⟨u, k, p.1, gilboaComputeV G k⟩,
    ⟨u, gilboaComputeV G k, toDelta pow2 δ,
      gilboaComputeW G δ p.2 (gilboaCorrectionWords pow2 G k u)⟩)

/-- Explicit OT-Receiver distinguisher built from a Gilboa corrupted-Receiver distinguisher `D`
at fixed seed pairs `k`. -/
@[expose] def gilboaToOTRecvDist {F Seed TrR : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (k : Fin d → Bool → Seed) : (Fin d → Seed) × TrR → ProbComp Bool := fun p =>
  let cw := gilboaCorrectionWords pow2 G k u
  let w := gilboaComputeW G δ p.1 cw
  D (⟨u, gilboaComputeV G k, toDelta pow2 δ, w⟩, ⟨δ, p.1, p.2, cw, w⟩)

/-- Hybrid joint output `(corr, receiverView)` constructed from chosen seeds `kAct`, simulated OT
transcript `trR`, and unchosen-branch vectors `oppVecs`. -/
@[expose] def gilboaHybOut {F Seed TrR : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct : Fin d → Seed) (trR : TrR) (oppVecs : Fin d → Fin t → F) :
    VOLECorrelation F t × GilboaReceiverView d t F Seed TrR :=
  let cw : Fin d → Fin t → F := fun i j => G (kAct i) j + oppVecs i j + pow2 i * u j
  let w := gilboaComputeW G δ kAct cw
  (⟨u, fun j => w j + u j * toDelta pow2 δ, toDelta pow2 δ, w⟩, ⟨δ, kAct, trR, cw, w⟩)

/-- Explicit slot-`j` PRG adversary constructed from a Gilboa corrupted-Receiver distinguisher `D`
using `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def gilboaToPRGAdv {F Seed TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (j : Fin d) : PRG.Adversary (Fin t → F) := fun v =>
  ProbComp.eval do
    let kAct ← ProbComp.uniform (Fin d → Seed)
    let trR ← simOT_R δ kAct
    Game.piSlotDistinguisher
      (fun _ : Fin d => G <$> ProbComp.uniform Seed)
      (fun _ : Fin d => ProbComp.uniform (Fin t → F))
      (fun opp => D (gilboaHybOut pow2 G δ u kAct trR opp)) j v

/-- Deterministic all-false choice-vector distinguisher testing whether
`corr.w = fun j => ∑ i, G (otChosen i) j`. -/
@[expose] def gilboaAllFalseDist {F Seed TrR : Type} [AddCommMonoid F] [DecidableEq F]
    {d t : ℕ} (G : PRG.Generator Seed (Fin t → F)) :
    VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool :=
  fun (corr, rView) => pure (decide (corr.w = fun j => ∑ i : Fin d, G (rView.otChosen i) j))

end GilboaDefinitions

section GilboaProofs

private theorem gilboaComputeW_eq {F Seed : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool)
    (k : Fin d → Bool → Seed) (u : Fin t → F) :
    gilboaComputeW G δ (fun i => k i (δ i)) (gilboaCorrectionWords pow2 G k u) =
      fun j => gilboaComputeV G k j + u j * toDelta pow2 δ := by
  funext j
  simp only [gilboaComputeW, gilboaComputeV, gilboaCorrectionWords, toDelta, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases δ i
  · simp
  · simp only [↓reduceIte]
    have h : G (k i true) j + (G (k i false) j + G (k i true) j + pow2 i * u j) =
        G (k i false) j + u j * pow2 i + (G (k i true) j + G (k i true) j) := by ring
    rw [h, CharTwo.add_self_eq_zero, add_zero]

/-- **Gilboa Base-VOLE Correctness (general `ot.failProb`):** the correlation invariant
`out.corr.Valid` (`∀ j, w j = u j * Δ + v j`) fails with probability at most `ot.failProb`. -/
theorem gilboaBaseVole_correct_prob {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F) :
    (ProbComp.eval (gilboaBaseVoleExec pow2 G ot δ u)).toOuterMeasure {out | ¬out.corr.Valid} ≤
      (ot.failProb : ℝ≥0∞) := by
  simp only [gilboaBaseVoleExec, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun k => ?_
  have hsub :
      (fun otRes : BaseOTResult d Seed TrS TrR =>
        (⟨⟨u, gilboaComputeV G k, toDelta pow2 δ,
            gilboaComputeW G δ otRes.chosen (gilboaCorrectionWords pow2 G k u)⟩,
          ⟨u, k, otRes.senderTranscript, gilboaComputeV G k⟩,
          ⟨δ, otRes.chosen, otRes.receiverTranscript, gilboaCorrectionWords pow2 G k u,
            gilboaComputeW G δ otRes.chosen (gilboaCorrectionWords pow2 G k u)⟩⟩ :
            GilboaExecOut d t F Seed TrS TrR)) ⁻¹' {out | ¬out.corr.Valid} ⊆
      {res | res.chosen ≠ fun i => k i (δ i)} := by
    intro otRes hmem heq
    apply hmem
    intro j
    dsimp only
    rw [heq, gilboaComputeW_eq, add_comm]
  change ((ProbComp.eval (ot.exec k δ)).map _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact (MeasureTheory.measure_mono hsub).trans (ot.toOuterMeasure_chosen_ne_le k δ)

/-- **Gilboa Base-VOLE Support Correctness (`ot.failProb = 0`):** every supported execution
produces a valid `VOLECorrelation F t`. -/
theorem gilboaBaseVole_correct {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (h0 : ot.failProb = 0) (δ : Fin d → Bool) (u : Fin t → F)
    {out : GilboaExecOut d t F Seed TrS TrR}
    (hout : out ∈ (ProbComp.eval (gilboaBaseVoleExec pow2 G ot δ u)).support) :
    out.corr.Valid := by
  have hle := gilboaBaseVole_correct_prob pow2 G ot δ u
  rw [h0, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  by_contra hbad
  exact Set.disjoint_left.mp hle hout hbad

/-- **Semi-Honest Corrupted VOLE-Sender Comparison Bound (Zero Reuse Loss):** compares the real
execution against `gilboaSenderSim`, which chooses the sender's share `v` as a sum of `d`
generator outputs and pairs it with `w j = v j + u j * Δ`, bounded unconditionally by the uniform
average of `ot.corruptSenderAdv` on `gilboaToOTSenderDist`. (This is a sender-view comparison game
with PRG-summed `v`, not a realization of independent uniform-`v` `voleIdealDist`.) -/
theorem gilboaBaseVole_corruptSenderAdv_le {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (simOT_S : (Fin d → Bool → Seed) → ProbComp TrS) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.senderView, out.corr))
      (ProbComp.eval do
        let viewS ← gilboaSenderSim G simOT_S u
        let Δ := toDelta pow2 δ
        D (viewS, ⟨u, viewS.v, Δ, fun j => viewS.v j + u j * Δ⟩)) ≤
      (∑ k : Fin d → Bool → Seed,
        ot.corruptSenderAdv simOT_S k δ (gilboaToOTSenderDist pow2 G δ u D k)) /
        Fintype.card (Fin d → Bool → Seed) := by
  simp only [gilboaBaseVoleExec, gilboaSenderSim, pmf_norm, ProbComp.eval_uniform]
  refine (Game.advantage_bind_uniformOfFintype_le_avg _ _).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [BaseOTScheme.corruptSenderAdv, gilboaToOTSenderDist, ProbComp.eval_bind,
    gilboaComputeW_eq]

private def otPairEquiv {d : ℕ} (δ : Fin d → Bool) (Seed : Type) :
    (Fin d → Bool → Seed) ≃ (Fin d → Seed) × (Fin d → Seed) where
  toFun k := (fun i => k i (δ i), fun i => k i (!δ i))
  invFun p i bit := if bit = δ i then p.1 i else p.2 i
  left_inv k := funext fun i => funext fun bit => by cases h : δ i <;> cases bit <;> simp [h]
  right_inv p := Prod.ext (funext fun _ => by simp) (funext fun i => by cases δ i <;> simp)

private theorem gilboaHybOut_eq_real {F Seed TrR : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct kOpp : Fin d → Seed) (trR : TrR) :
    gilboaHybOut pow2 G δ u kAct trR (fun i => G (kOpp i)) =
      let k := (otPairEquiv δ Seed).symm (kAct, kOpp)
      let cw := gilboaCorrectionWords pow2 G k u
      let w := gilboaComputeW G δ kAct cw
      (⟨u, gilboaComputeV G k, toDelta pow2 δ, w⟩, ⟨δ, kAct, trR, cw, w⟩) := by
  dsimp only [gilboaHybOut]
  set k := (otPairEquiv δ Seed).symm (kAct, kOpp)
  have hact : kAct = fun i => k i (δ i) := funext fun i => by simp [k, otPairEquiv]
  have hcw : (fun i j => G (kAct i) j + G (kOpp i) j + pow2 i * u j) =
      gilboaCorrectionWords pow2 G k u := funext fun i => funext fun j => by
    simp only [k, gilboaCorrectionWords, otPairEquiv, Equiv.coe_fn_symm_mk]
    cases δ i <;> simp; ring
  have hw := gilboaComputeW_eq pow2 G δ k u
  rw [← hact] at hw
  rw [hcw, hw]
  congr 2
  exact funext fun _ => CharTwo.add_cancel_right _ _

private theorem gilboa_ot_hop_le {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (ot : BaseOTScheme d Seed TrS TrR) (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOT_R δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => G <$> ProbComp.uniform Seed
        D (gilboaHybOut pow2 G δ u kAct trR opp)) ≤
      (∑ k : Fin d → Bool → Seed,
        ot.corruptReceiverAdv simOT_R k δ (gilboaToOTRecvDist pow2 G δ u D k)) /
        Fintype.card (Fin d → Bool → Seed) := by
  have hR : ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed); let trR ← simOT_R δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => G <$> ProbComp.uniform Seed
        D (gilboaHybOut pow2 G δ u kAct trR opp)) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (simOT_R δ (fun i => k i (δ i)) >>= fun trR =>
          gilboaToOTRecvDist pow2 G δ u D k (fun i => k i (δ i), trR)) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pi_map,
      ProbComp.eval_pi_uniform, PMF.bind_map, Function.comp_def]
    rw [← PMF.uniformOfFintype_bind_bind_equiv (otPairEquiv δ Seed).symm]
    refine congrArg _ (funext fun kA => ?_)
    pmf_swap with kO
    have hactA : (fun i => (otPairEquiv δ Seed).symm (kA, kO) i (δ i)) = kA :=
      funext fun _ => by simp [otPairEquiv]
    rw [hactA]
    exact congrArg _ (funext fun trR =>
      congrArg (fun x => ProbComp.eval (D x)) (gilboaHybOut_eq_real pow2 G δ u kA kO trR))
  have hL : ProbComp.eval (do
        let out ← gilboaBaseVoleExec pow2 G ot δ u; D (out.corr, out.receiverView)) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (ot.exec k δ >>= fun r =>
          gilboaToOTRecvDist pow2 G δ u D k (r.chosen, r.receiverTranscript)) := by
    simp only [gilboaBaseVoleExec, gilboaToOTRecvDist, pmf_norm, ProbComp.eval_uniform]
  rw [hL, hR]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

private theorem sum_subtype_erase {α : Type*} [AddCommMonoid α] {d : ℕ} (i₀ : Fin d)
    (f : Fin d → α) :
    (∑ l : {i : Fin d // i ≠ i₀}, f l.val) = ∑ l ∈ Finset.univ.erase i₀, f l :=
  (Finset.sum_subtype (Finset.univ.erase i₀)
    (fun l => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ l))) f).symm

private theorem gilboaHybOut_d_eq_sim {F Seed TrR : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct : Fin d → Seed) (trR : TrR) {iStar : Fin d}
    (hFind : gilboaFindActive δ = some iStar) (hStar : δ iStar = true)
    (w r0 : Fin t → F) (cwRest : {i : Fin d // i ≠ iStar} → Fin t → F) :
    let cwR := (Equiv.piSplitAt iStar (fun _ : Fin d => Fin t → F)).symm (r0, cwRest)
    let oppStar : Fin t → F := fun j => pow2 iStar * u j +
      ∑ l : {i : Fin d // i ≠ iStar}, (G (kAct l.val) j + if δ l.val then cwRest l j else 0) + w j
    let oppRest : {i : Fin d // i ≠ iStar} → Fin t → F :=
      fun l j => G (kAct l.val) j + pow2 l.val * u j + cwRest l j
    gilboaHybOut pow2 G δ u kAct trR
        ((Equiv.piSplitAt iStar (fun _ : Fin d => Fin t → F)).symm (oppStar, oppRest)) =
      (⟨u, fun j => w j + u j * toDelta pow2 δ, toDelta pow2 δ, w⟩,
        ⟨δ, kAct, trR, gilboaSimCW G δ kAct w cwR, w⟩) := by
  intro cwR oppStar oppRest
  have hcw : (fun i j => G (kAct i) j +
        ((Equiv.piSplitAt iStar (fun _ : Fin d => Fin t → F)).symm (oppStar, oppRest)) i j +
        pow2 i * u j) = gilboaSimCW G δ kAct w cwR := funext fun i => funext fun j => by
    simp only [gilboaSimCW, hFind, oppStar, oppRest]
    by_cases hi : i = iStar
    · subst hi
      simp only [↓reduceIte, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
      have hSub : (∑ l : {l : Fin d // l ≠ i},
            (G (kAct l.val) j + if δ l.val then cwRest l j else 0)) =
          (∑ l ∈ Finset.univ.erase i, G (kAct l) j) +
            ∑ l ∈ Finset.univ.erase i, (if δ l then cwR l j else 0) := by
        rw [Finset.sum_add_distrib, sum_subtype_erase i (fun l => G (kAct l) j),
          ← sum_subtype_erase i (fun l => if δ l then cwR l j else 0)]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by
          simp only [cwR, Equiv.piSplitAt_symm_apply, l.property, ↓reduceDIte])
      rw [hSub, ← Finset.add_sum_erase Finset.univ (fun l => G (kAct l) j) (Finset.mem_univ i)]
      linear_combination CharTwo.add_self_eq_zero (pow2 i * u j)
    · simp only [cwR, hi, ↓reduceIte, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
      linear_combination CharTwo.add_self_eq_zero (G (kAct i) j) +
        CharTwo.add_self_eq_zero (pow2 i * u j)
  have hw : gilboaComputeW G δ kAct (gilboaSimCW G δ kAct w cwR) = w := funext fun j => by
    dsimp only [gilboaComputeW, gilboaSimCW]
    rw [hFind, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)]
    simp only [↓reduceIte, hStar]
    have hRest : (∑ l ∈ Finset.univ.erase iStar, (G (kAct l) j + if δ l then if l = iStar then
          w j + ∑ l₁, G (kAct l₁) j +
            ∑ l₁ ∈ Finset.univ.erase iStar, (if δ l₁ then cwR l₁ j else 0)
          else cwR l j else 0)) =
        (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
          ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwR l j else 0) :=
      (Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]).trans
        Finset.sum_add_distrib
    rw [hRest, ← Finset.add_sum_erase Finset.univ (fun l => G (kAct l) j) (Finset.mem_univ iStar)]
    linear_combination CharTwo.add_self_eq_zero (G (kAct iStar) j) +
      CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
      CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, if δ l then cwR l j else 0)
  simp only [gilboaHybOut, hcw, hw]

private theorem gilboaHyb_ideal_eq_sim {F Seed TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (hδ : ∃ iStar : Fin d, δ iStar = true)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOT_R δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => ProbComp.uniform (Fin t → F)
        D (gilboaHybOut pow2 G δ u kAct trR opp)) =
      ProbComp.eval (do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← gilboaReceiverSim G simOT_R δ w
        let Δ := toDelta pow2 δ
        D (⟨u, fun j => w j + u j * Δ, Δ, w⟩, viewR)) := by
  have hSome : (gilboaFindActive δ).isSome :=
    List.find?_isSome.mpr (let ⟨i, hi⟩ := hδ; ⟨i, List.mem_finRange i, hi⟩)
  obtain ⟨iStar, hFind⟩ := Option.isSome_iff_exists.mp hSome
  have hStar : δ iStar = true := List.find?_some hFind
  simp only [gilboaReceiverSim, ProbComp.eval_pi_uniform, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with kAct; pmf_swap with trR
  let eSplit := Equiv.piSplitAt iStar (fun _ : Fin d => Fin t → F)
  rw [← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  symm
  rw [PMF.bind_comm, ← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  relabel_uniform (Equiv.addLeft fun (l : {i : Fin d // i ≠ iStar}) j =>
    G (kAct l.val) j + pow2 l.val * u j) with cwRest
  rw [PMF.bind_comm]
  relabel_uniform (Equiv.addLeft fun j => pow2 iStar * u j +
    ∑ l : {i : Fin d // i ≠ iStar}, (G (kAct l.val) j + if δ l.val then cwRest l j else 0)) with w
  have hc (r0 : Fin t → F) := congrArg (fun x => ProbComp.eval (D x))
    (gilboaHybOut_d_eq_sim pow2 G δ u kAct trR hFind hStar w r0 cwRest).symm
  exact (congrArg _ (funext hc)).trans (PMF.bind_const _ _)

/-- **Semi-Honest Corrupted VOLE-Receiver Concrete Reduction (`∃ i, δ i = true`):** compares the
real execution against an independent uniform `w ←$ (Fin t → F)` passed to `gilboaReceiverSim`
with `v j = w j + u j * Δ`, bounded for every distinguisher `D` by the uniform average of
`ot.corruptReceiverAdv` on `gilboaToOTRecvDist` plus the sum of `d` single-slot PRG advantages on
`gilboaToPRGAdv`. -/
theorem gilboaBaseVole_corruptReceiverAdv_le_of_exists_true {F Seed TrS TrR : Type} [CommRing F]
    [CharP F 2] [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (hδ : ∃ iStar : Fin d, δ iStar = true) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← gilboaReceiverSim G simOT_R δ w
        let Δ := toDelta pow2 δ
        D (⟨u, fun j => w j + u j * Δ, Δ, w⟩, viewR)) : ℝ) ≤
      (∑ k : Fin d → Bool → Seed,
        (ot.corruptReceiverAdv simOT_R k δ (gilboaToOTRecvDist pow2 G δ u D k) : ℝ)) /
        Fintype.card (Fin d → Bool → Seed) +
      ∑ j : Fin d, G.advantage (gilboaToPRGAdv pow2 G δ u simOT_R D j) := by
  let realF : Fin d → ProbComp (Fin t → F) := fun _ => G <$> ProbComp.uniform Seed
  let idealF : Fin d → ProbComp (Fin t → F) := fun _ => ProbComp.uniform (Fin t → F)
  let D' : (Fin d → Fin t → F) → ProbComp Bool := fun opp => do
    let kAct ← ProbComp.uniform (Fin d → Seed)
    let trR ← simOT_R δ kAct
    D (gilboaHybOut pow2 G δ u kAct trR opp)
  have hSwap (f : Fin d → ProbComp (Fin t → F)) :
      ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOT_R δ kAct
        let opp ← OracleComp.pi f
        D (gilboaHybOut pow2 G δ u kAct trR opp)) =
      ProbComp.eval (OracleComp.pi f >>= D') := by
    simp only [D', pmf_norm]
    pmf_swap with opp
    pmf_swap with kAct
    rfl
  have h0 := hSwap realF ▸ gilboa_ot_hop_le pow2 G δ u ot simOT_R D
  rw [← gilboaHyb_ideal_eq_sim pow2 G δ u simOT_R hδ D, hSwap idealF]
  game_trans (ProbComp.eval (OracleComp.pi realF >>= D'))
  · exact (NNReal.coe_le_coe.mpr h0).trans_eq (by push_cast; rfl)
  · exact NNReal.coe_le_coe.mpr (Game.advantage_pi_le_sum realF idealF D')
  · simp only [NNReal.coe_sum]
    refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [PRG.Generator.advantage_eq_game]
    congr 2
    · simp only [realF, idealF, D', gilboaToPRGAdv, Game.piSlotDistinguisher,
        PRG.Generator.realExperiment, PRG.Generator.outputDist, pmf_norm, ProbComp.eval_uniform]
      refine congrArg _ (funext fun s => ?_)
      pmf_swap with opp kAct
      rfl
    · simp only [realF, idealF, D', Game.piSlotDistinguisher,
        PRG.Generator.idealExperiment, pmf_norm, ProbComp.eval_uniform]
      refine congrArg _ (funext fun v => ?_)
      simp only [gilboaToPRGAdv, Game.piSlotDistinguisher, pmf_norm, ProbComp.eval_uniform]
      pmf_swap with opp kAct
      rfl

/-- **Uniform-`Δ` Corrupted VOLE-Receiver Concrete Reduction:** sampling `Δ ←$ F` uniformly and
isolating the `Δ = 0` event gives an unconditional bound averaging the active-bit concrete
reduction over `F \ {0}` plus `|F|⁻¹`. -/
theorem gilboaBaseVole_corruptReceiverAdv_uniform_delta_le {F Seed TrS TrR : Type} [CommRing F]
    [CharP F 2] [Fintype Seed] [Nonempty Seed] [Fintype F] [DecidableEq F] {d t : ℕ}
    (bd : BitDecomp F d) (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval do
        let delta ← ProbComp.uniform F
        let out ← gilboaBaseVoleExec bd.pow2 G ot (bd.bits delta) u
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let delta ← ProbComp.uniform F
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← gilboaReceiverSim G simOT_R (bd.bits delta) w
        D (⟨u, fun j => w j + u j * delta, delta, w⟩, viewR)) : ℝ) ≤
      (∑ d0 : F, if d0 = 0 then (0 : ℝ) else
        (∑ k : Fin d → Bool → Seed,
          (ot.corruptReceiverAdv simOT_R k (bd.bits d0)
            (gilboaToOTRecvDist bd.pow2 G (bd.bits d0) u D k) : ℝ)) /
          Fintype.card (Fin d → Bool → Seed) +
        ∑ j : Fin d, G.advantage (gilboaToPRGAdv bd.pow2 G (bd.bits d0) u simOT_R D j)) /
        Fintype.card F + (Fintype.card F : ℝ)⁻¹ := by
  let g1 : F → Game := fun d0 => ProbComp.eval do
    let out ← gilboaBaseVoleExec bd.pow2 G ot (bd.bits d0) u
    D (out.corr, out.receiverView)
  let g2 : F → Game := fun d0 => ProbComp.eval do
    let w ← ProbComp.uniform (Fin t → F)
    let viewR ← gilboaReceiverSim G simOT_R (bd.bits d0) w
    D (⟨u, fun j => w j + u j * d0, d0, w⟩, viewR)
  have hAvg : (Game.advantage ((PMF.uniformOfFintype F).bind g1)
      ((PMF.uniformOfFintype F).bind g2) : ℝ) ≤
      (∑ d0 : F, (Game.advantage (g1 d0) (g2 d0) : ℝ)) / Fintype.card F := by
    exact_mod_cast Game.advantage_bind_uniformOfFintype_le_avg g1 g2
  have hSum : (∑ d0 : F, (Game.advantage (g1 d0) (g2 d0) : ℝ)) ≤
      (∑ d0 : F, if d0 = 0 then (0 : ℝ) else
        (∑ k : Fin d → Bool → Seed,
          (ot.corruptReceiverAdv simOT_R k (bd.bits d0)
            (gilboaToOTRecvDist bd.pow2 G (bd.bits d0) u D k) : ℝ)) /
          Fintype.card (Fin d → Bool → Seed) +
        ∑ j : Fin d, G.advantage (gilboaToPRGAdv bd.pow2 G (bd.bits d0) u simOT_R D j)) + 1 := by
    calc (∑ d0 : F, (Game.advantage (g1 d0) (g2 d0) : ℝ))
        ≤ ∑ d0 : F, ((if d0 = 0 then (0 : ℝ) else
            (∑ k : Fin d → Bool → Seed,
              (ot.corruptReceiverAdv simOT_R k (bd.bits d0)
                (gilboaToOTRecvDist bd.pow2 G (bd.bits d0) u D k) : ℝ)) /
              Fintype.card (Fin d → Bool → Seed) +
            ∑ j : Fin d, G.advantage (gilboaToPRGAdv bd.pow2 G (bd.bits d0) u simOT_R D j)) +
          if d0 = 0 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun d0 _ => ?_
          by_cases hd0 : d0 = 0
          · subst hd0
            simp only [↓reduceIte, zero_add]
            exact_mod_cast Game.advantage_le_one (g1 0) (g2 0)
          · simp only [hd0, ↓reduceIte, add_zero]
            simpa only [bd.sum_bits d0] using
              gilboaBaseVole_corruptReceiverAdv_le_of_exists_true bd.pow2 G ot simOT_R
                (bd.bits d0) (bd.exists_true_of_ne_zero hd0) u D
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hDiv := (hAvg.trans (div_le_div_of_nonneg_right hSum (Nat.cast_nonneg _))).trans_eq
    (by rw [add_div, one_div])
  simpa only [g1, g2, pmf_norm, ProbComp.eval_uniform] using hDiv

private theorem gilboaAllFalseDist_sim_prob_le {F Seed TrR : Type} [CommRing F]
    [Fintype Seed] [Fintype F] [DecidableEq F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (u : Fin t → F)
    (simR : (Fin d → Bool) → (Fin t → F) → ProbComp (GilboaReceiverView d t F Seed TrR)) :
    Game.succProbability (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← simR (fun _ => false) w
        gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) ≤
      (Fintype.card Seed : ℝ≥0) ^ d / (Fintype.card F : ℝ≥0) ^ t := by
  let fZ : (Fin d → Seed) → (Fin t → F) := fun kAct j => ∑ i : Fin d, G (kAct i) j
  let img : Finset (Fin t → F) := Finset.univ.image fZ
  have hNN : (img.card : ℝ≥0) ≤ (Fintype.card Seed : ℝ≥0) ^ d := by
    exact_mod_cast (Finset.card_image_le.trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]))
  have hpt (w : Fin t → F) :
      ((ProbComp.eval (simR (fun _ => false) w)).bind fun rView =>
        PMF.pure (decide (w = fZ rView.otChosen))) true ≤ if w ∈ img then 1 else 0 := by
    by_cases hw : w ∈ img
    · simp only [hw, ↓reduceIte]; exact PMF.coe_le_one _ _
    · simp only [hw, ↓reduceIte, PMF.bind_apply, PMF.pure_apply]
      refine le_of_eq (tsum_eq_zero_iff.mpr fun rView => ?_)
      have hne : w ≠ fZ rView.otChosen := fun h =>
        hw (Finset.mem_image.mpr ⟨rView.otChosen, Finset.mem_univ _, h.symm⟩)
      simp [eq_comm (a := true), hne]
  have hprob : (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← simR (fun _ => false) w
        gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) true ≤
      ((img.card : ℝ≥0) / (Fintype.card F : ℝ≥0) ^ t : ℝ≥0) := by
    simp only [gilboaAllFalseDist, pmf_norm, ProbComp.eval_uniform, PMF.bind_apply]
    calc ∑' w, (PMF.uniformOfFintype (Fin t → F)) w *
            ((ProbComp.eval (simR (fun _ => false) w)).bind fun rView =>
              PMF.pure (decide (w = fZ rView.otChosen))) true
        ≤ ∑' w, (PMF.uniformOfFintype (Fin t → F)) w * (if w ∈ img then (1 : ℝ≥0∞) else 0) :=
          tsum_le_tsum fun w => mul_le_mul_of_nonneg_left (hpt w) zero_le
      _ = ∑ w ∈ img, (Fintype.card (Fin t → F) : ℝ≥0∞)⁻¹ := by
          simp only [tsum_fintype, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter, PMF.uniformOfFintype_apply]
      _ = ((img.card : ℝ≥0) / (Fintype.card F : ℝ≥0) ^ t : ℝ≥0) := by
          have hcard : (Fintype.card F : ℝ≥0) ^ t ≠ 0 :=
            pow_ne_zero t (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
            ENNReal.coe_div hcard, div_eq_mul_inv]
          simp [ENNReal.coe_pow]
  refine le_trans ?_ (div_le_div_of_nonneg_right hNN zero_le)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  exact hprob

/-- **All-False Choice-Vector Lower Bound for Forward Gilboa Base-VOLE:** when `δ = fun _ => false`,
for every simulator `simR`, the explicit distinguisher `gilboaAllFalseDist` achieves advantage at
least `1 - |Seed| ^ d / |F| ^ t`. For length-increasing generators (`|Seed| ^ d ≪ |F| ^ t`), this
separates the all-false choice vector from `gilboaBaseVole_corruptReceiverAdv_le_of_exists_true`. -/
theorem gilboaBaseVole_allFalse_lower_bound {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] [DecidableEq F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (u : Fin t → F)
    (simR : (Fin d → Bool) → (Fin t → F) → ProbComp (GilboaReceiverView d t F Seed TrR)) :
    1 - ((Fintype.card Seed : ℝ≥0) ^ d / (Fintype.card F : ℝ≥0) ^ t) ≤
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow2 G ot (fun _ => false) u
          gilboaAllFalseDist G (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin t → F)
          let viewR ← simR (fun _ => false) w
          gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) := by
  have hReal : ProbComp.eval (do
        let out ← gilboaBaseVoleExec pow2 G ot (fun _ => false) u
        gilboaAllFalseDist G (out.corr, out.receiverView)) = PMF.pure true := by
    rw [ProbComp.eval_bind]
    have hconst : ∀ out ∈ (ProbComp.eval (gilboaBaseVoleExec pow2 G ot (fun _ => false) u)).support,
        ProbComp.eval (gilboaAllFalseDist G (out.corr, out.receiverView)) = PMF.pure true := by
      intro out hout
      supp_cases hout [gilboaBaseVoleExec] with ⟨k, otRes, _, rfl⟩
      simp only [gilboaAllFalseDist, ProbComp.eval_pure]
      congr 1
      rw [decide_eq_true_iff]
      funext j
      simp [gilboaComputeW]
    rw [PMF.bind_congr_on_support _ _ _ hconst, PMF.bind_const]
  have hSim := gilboaAllFalseDist_sim_prob_le G u simR
  rw [hReal, Game.advantage, NNReal.nnDist_eq]
  have h1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [h1]
  exact (tsub_le_tsub_left hSim 1).trans (le_max_left _ _)

end GilboaProofs

/-! ## 3. Reverse-Gilboa Base-VOLE (VOLE Receiver as OT-Sender, Arbitrary Finite `CommRing F`) -/

section ReverseGilboaDefinitions

/-- VOLE Receiver (OT-Sender) view in Reverse-Gilboa Base-VOLE, holding `(Δ, w)`. -/
@[ext] structure RevGilboaReceiverView (d t : ℕ) (F TrS : Type) where
  /-- Receiver's global scalar MAC key `Δ`. -/
  delta : F
  /-- Uniform per-bit masks `r j i` satisfying `w j = ∑ i, r j i`. -/
  masks : Fin t → Fin d → F
  /-- Base-OT OT-Sender transcripts across all `t` blocks. -/
  trOT : Fin t → TrS
  /-- Receiver VOLE tag share `w : Fin t → F` (the `w` vector of `VOLECorrelation`). -/
  w : Fin t → F
  deriving DecidableEq

/-- VOLE Sender (OT-Receiver) view in Reverse-Gilboa Base-VOLE, holding `(u, v)`. -/
@[ext] structure RevGilboaSenderView (d t : ℕ) (F TrR : Type) where
  /-- Sender's bit-decomposed input vectors `γ : Fin t → Fin d → Bool` (`u j = toDelta pow2 (γ j)`).
  -/
  uBits : Fin t → Fin d → Bool
  /-- Chosen OT messages delivered to VOLE Sender (`Fin t → Fin d → F`). -/
  otChosen : Fin t → Fin d → F
  /-- Base-OT OT-Receiver transcripts across all `t` blocks. -/
  trOT : Fin t → TrR
  /-- Sender VOLE mask share `v : Fin t → F` (`v j = -(∑ i, otChosen j i)`). -/
  v : Fin t → F
  deriving DecidableEq

/-- Joint execution output of Reverse-Gilboa Base-VOLE, packaging the resulting
`VOLECorrelation F t` (`senderView = (u, v)`, `receiverView = (Δ, w)`) alongside both views. -/
@[ext] structure RevGilboaExecOut (d t : ℕ) (F TrS TrR : Type) where
  /-- Produced VOLE correlation (`u`, `v`, `delta = Δ`, `w`). -/
  corr : VOLECorrelation F t
  /-- VOLE Sender view (holding `(u, v)`). -/
  senderView : RevGilboaSenderView d t F TrR
  /-- VOLE Receiver view (holding `(Δ, w)`). -/
  receiverView : RevGilboaReceiverView d t F TrS
  deriving DecidableEq

/-- Deterministic VOLE-Receiver share `w j = ∑ i, r j i`. -/
@[expose] def revGilboaComputeW {F : Type} [AddCommMonoid F] {d t : ℕ}
    (r : Fin t → Fin d → F) : Fin t → F :=
  fun j => ∑ i : Fin d, r j i

/-- Deterministic VOLE-Sender share `v j = -(∑ i, chosen j i)`. -/
@[expose] def revGilboaComputeV {F : Type} [AddCommGroup F] {d t : ℕ}
    (chosen : Fin t → Fin d → F) : Fin t → F :=
  fun j => -(∑ i : Fin d, chosen j i)

/-- Full Reverse-Gilboa Base-VOLE execution over any finite commutative ring `F`, with the VOLE
Receiver acting as OT-Sender and feeding `MPC.otMul2BasisPairs pow2 delta (r j)` into each of the
`t` Base-OT blocks. -/
@[expose] noncomputable def revGilboaBaseVoleExec {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γ : Fin t → Fin d → Bool) : ProbComp (RevGilboaExecOut d t F TrS TrR) := do
  let r ← ProbComp.uniform (Fin t → Fin d → F)
  let otRes ← OracleComp.pi fun j => ot.exec (otMul2BasisPairs pow2 delta (r j)) (γ j)
  let w := revGilboaComputeW r
  let chosen : Fin t → Fin d → F := fun j => (otRes j).chosen
  let v := revGilboaComputeV chosen
  let u : Fin t → F := fun j => toDelta pow2 (γ j)
  return ⟨⟨u, v, delta, w⟩, ⟨γ, chosen, fun j => (otRes j).receiverTranscript, v⟩,
    ⟨delta, r, fun j => (otRes j).senderTranscript, w⟩⟩

/-- Explicit corrupted VOLE-Receiver (OT-Sender) simulator taking only `(delta, w)` — works for
every `delta` including `delta = 0`, using `ProbComp.sampleAdditiveShares` and zero PRGs. -/
@[expose] noncomputable def revGilboaReceiverSim {F TrS : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (simOT_S : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (w : Fin t → F) :
    ProbComp (RevGilboaReceiverView d t F TrS) := do
  let r ← OracleComp.pi fun j => ProbComp.sampleAdditiveShares d (w j)
  let trOT ← OracleComp.pi fun j => simOT_S (otMul2BasisPairs pow2 delta (r j))
  return ⟨delta, r, trOT, w⟩

/-- Explicit corrupted VOLE-Sender (OT-Receiver) simulator taking only `γ` and `simOT_R`
(independent of `Δ`). -/
@[expose] noncomputable def revGilboaSenderSim {F TrR : Type} [AddCommGroup F]
    [Fintype F] {d t : ℕ}
    (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (γ : Fin t → Fin d → Bool) :
    ProbComp (RevGilboaSenderView d t F TrR) := do
  let chosen ← ProbComp.uniform (Fin t → Fin d → F)
  let trOT ← OracleComp.pi fun j => simOT_R (γ j) (chosen j)
  return ⟨γ, chosen, trOT, revGilboaComputeV chosen⟩

/-- Real single-block program for the Reverse-Gilboa corrupted-Receiver hybrid. -/
@[expose] noncomputable def revGilboaRecvBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp ((Fin d → F) × TrS × F) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return (rk, res.senderTranscript, -(∑ i : Fin d, res.chosen i))

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Receiver hybrid, drawing
additive mask shares via `ProbComp.sampleAdditiveShares`. -/
@[expose] noncomputable def revGilboaRecvBlockSim {F TrS : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOT_S : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γk : Fin d → Bool) :
    ProbComp ((Fin d → F) × TrS × F) := do
  let wk ← ProbComp.uniform F
  let rk ← ProbComp.sampleAdditiveShares d wk
  let trS ← simOT_S (otMul2BasisPairs pow2 delta rk)
  return (rk, trS, wk - toDelta pow2 γk * delta)

/-- Real single-block program for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[expose] noncomputable def revGilboaSendBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp ((Fin d → F) × TrR × F) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return (res.chosen, res.receiverTranscript, ∑ i : Fin d, rk i)

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[expose] noncomputable def revGilboaSendBlockSim {F TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F) (γk : Fin d → Bool) :
    ProbComp ((Fin d → F) × TrR × F) := do
  let chosenk ← ProbComp.uniform (Fin d → F)
  let trR ← simOT_R γk chosenk
  return (chosenk, trR, toDelta pow2 γk * delta + -(∑ i : Fin d, chosenk i))

/-- Explicit block-`j` OT-Sender distinguisher constructed from a Reverse-Gilboa corrupted-Receiver
distinguisher `D` at mask vector `rj`, via `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def revGilboaToOTSenderDist {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (ot : BaseOTScheme d F TrS TrR) (simOT_S : (Fin d → Bool → F) → ProbComp TrS)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool)
    (j : Fin t) (rj : Fin d → F) : TrS × (Fin d → F) → ProbComp Bool := fun p =>
  Game.piSlotDistinguisher
    (fun k => revGilboaRecvBlockReal pow2 ot delta (γ k))
    (fun k => revGilboaRecvBlockSim pow2 simOT_S delta (γ k))
    (fun blocks =>
      let r : Fin t → Fin d → F := fun k => match blocks k with | (rk, _, _) => rk
      let w := revGilboaComputeW r
      D (⟨fun k => toDelta pow2 (γ k), fun k => match blocks k with | (_, _, vk) => vk, delta, w⟩,
        ⟨delta, r, fun k => match blocks k with | (_, trS, _) => trS, w⟩))
    j (rj, p.1, -(∑ i : Fin d, p.2 i))

/-- Explicit block-`j` OT-Receiver distinguisher constructed from a Reverse-Gilboa corrupted-Sender
distinguisher `D` at mask vector `rj`, via `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def revGilboaToOTRecvDist {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (ot : BaseOTScheme d F TrS TrR) (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool)
    (j : Fin t) (rj : Fin d → F) : (Fin d → F) × TrR → ProbComp Bool := fun p =>
  Game.piSlotDistinguisher
    (fun k => revGilboaSendBlockReal pow2 ot delta (γ k))
    (fun k => revGilboaSendBlockSim pow2 simOT_R delta (γ k))
    (fun blocks =>
      let chosen : Fin t → Fin d → F := fun k => match blocks k with | (ck, _, _) => ck
      D (⟨γ, chosen, fun k => match blocks k with | (_, trR, _) => trR, revGilboaComputeV chosen⟩,
        ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta,
          fun k => match blocks k with | (_, _, wk) => wk⟩))
    j (p.1, p.2, ∑ i : Fin d, rj i)

end ReverseGilboaDefinitions

section ReverseGilboaProofs

/-- **Reverse-Gilboa Correctness (general `ot.failProb`):** over any finite commutative ring `F`,
`out.corr.Valid` fails with probability at most `t * ot.failProb`, via `MPC.otMul2Basis_correct`. -/
theorem revGilboaBaseVole_correct_prob {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR) (delta : F)
    (γ : Fin t → Fin d → Bool) :
    (ProbComp.eval (revGilboaBaseVoleExec pow2 ot delta γ)).toOuterMeasure {out | ¬out.corr.Valid} ≤
      ((t : ℝ≥0) * ot.failProb : ℝ≥0) := by
  simp only [revGilboaBaseVoleExec, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun r => ?_
  have hPi : CloseTo
      ((ProbComp.eval (OracleComp.pi fun j =>
          ot.exec (otMul2BasisPairs pow2 delta (r j)) (γ j))).map fun otRes j => (otRes j).chosen)
      (PMF.pure fun j i => otMul2BasisPairs pow2 delta (r j) i (γ j i))
      (((t : ℝ≥0) * ot.failProb : ℝ≥0) : ℝ≥0∞) := by
    rw [← ProbComp.eval_pi_map, ProbComp.eval_pi_eq_piFin]
    have hPure : (PMF.pure fun j i => otMul2BasisPairs pow2 delta (r j) i (γ j i)) =
        PMF.piFin fun j => PMF.pure fun i => otMul2BasisPairs pow2 delta (r j) i (γ j i) := by
      simpa only [ProbComp.eval_pure, ProbComp.eval_pi_pure] using
        ProbComp.eval_pi_eq_piFin (fun j => (pure (fun i =>
          otMul2BasisPairs pow2 delta (r j) i (γ j i)) : ProbComp (Fin d → F)))
    rw [hPure, ENNReal.coe_mul, ENNReal.coe_natCast]
    exact CloseTo.piFin fun j => by
      simpa only [ProbComp.eval_map] using ot.correct (otMul2BasisPairs pow2 delta (r j)) (γ j)
  have hBad := closeTo_pure_iff.mp hPi
  rw [PMF.toOuterMeasure_map_apply] at hBad
  have hsub :
      (fun otRes : Fin t → BaseOTResult d F TrS TrR =>
        (⟨⟨fun j => toDelta pow2 (γ j), revGilboaComputeV fun j => (otRes j).chosen, delta,
            revGilboaComputeW r⟩,
          ⟨γ, fun j => (otRes j).chosen, fun j => (otRes j).receiverTranscript,
            revGilboaComputeV fun j => (otRes j).chosen⟩,
          ⟨delta, r, fun j => (otRes j).senderTranscript, revGilboaComputeW r⟩⟩ :
            RevGilboaExecOut d t F TrS TrR)) ⁻¹' {out | ¬out.corr.Valid} ⊆
      (fun otRes : Fin t → BaseOTResult d F TrS TrR => fun j => (otRes j).chosen) ⁻¹'
        {fun j i => otMul2BasisPairs pow2 delta (r j) i (γ j i)}ᶜ := by
    intro otRes hmem heq
    apply hmem
    intro j
    dsimp only [revGilboaComputeW, revGilboaComputeV]
    have hj : (otRes j).chosen = fun i => otMul2BasisPairs pow2 delta (r j) i (γ j i) :=
      congrFun (Set.mem_singleton_iff.mp heq) j
    rw [hj]
    have hc := otMul2Basis_correct pow2 delta (γ j) (r j)
    rw [← toDelta, mul_comm] at hc
    linear_combination hc
  change ((ProbComp.eval _).map _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact (MeasureTheory.measure_mono hsub).trans hBad

/-- **Reverse-Gilboa Support Correctness (`ot.failProb = 0`):** every supported execution produces
a valid `VOLECorrelation F t`. -/
theorem revGilboaBaseVole_correct {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR) (h0 : ot.failProb = 0)
    (delta : F) (γ : Fin t → Fin d → Bool) {out : RevGilboaExecOut d t F TrS TrR}
    (hout : out ∈ (ProbComp.eval (revGilboaBaseVoleExec pow2 ot delta γ)).support) :
    out.corr.Valid := by
  have hle := revGilboaBaseVole_correct_prob pow2 ot delta γ
  rw [h0, mul_zero, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff]
    at hle
  by_contra hbad
  exact Set.disjoint_left.mp hle hout hbad

/-- **Semi-Honest Corrupted VOLE-Receiver Concrete Reduction for Reverse-Gilboa Base-VOLE:**
realizes the ideal experiment where `w ←$ (Fin t → F)` is sampled uniformly and passed to
`revGilboaReceiverSim` with `v j = w j - u j * Δ`, holding for **every `Δ : F` including `Δ = 0`**
over any finite commutative ring `F` (`[NeZero d]`), bounded for every distinguisher `D` by the sum
over `j : Fin t` of uniform averages of `ot.corruptSenderAdv` on `revGilboaToOTSenderDist`. -/
theorem revGilboaBaseVole_corruptReceiverAdv_le {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOT_S : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← revGilboaReceiverSim pow2 simOT_S delta w
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (⟨u, fun j => w j - u j * delta, delta, w⟩, viewR)) ≤
      ∑ j : Fin t,
        (∑ rj : Fin d → F,
          ot.corruptSenderAdv simOT_S (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTSenderDist pow2 ot simOT_S delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaRecvBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaRecvBlockSim pow2 simOT_S delta (γ j)
  let K : (Fin t → (Fin d → F) × TrS × F) → ProbComp Bool := fun p =>
    let r : Fin t → Fin d → F := fun j => (p j).1
    let w := revGilboaComputeW r
    D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).2.2, delta, w⟩,
      ⟨delta, r, fun j => (p j).2.1, w⟩)
  have hL : ProbComp.eval (do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ; D (out.corr, out.receiverView)) =
      ProbComp.eval (OracleComp.pi fReal >>= K) := by
    simp only [revGilboaBaseVoleExec, fReal, revGilboaRecvBlockReal, K, pmf_norm,
      ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
    rfl
  have hR : ProbComp.eval (do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← revGilboaReceiverSim pow2 simOT_S delta w
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (⟨u, fun j => w j - u j * delta, delta, w⟩, viewR)) =
      ProbComp.eval (OracleComp.pi fSim >>= K) := by
    simp only [revGilboaReceiverSim, fSim, revGilboaRecvBlockSim, K, pmf_norm,
      ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
    refine congrArg _ (funext fun w => PMF.bind_congr_on_support _ _ _ fun r hr => ?_)
    have hw : revGilboaComputeW r = w := funext fun j =>
      ProbComp.sum_sampleAdditiveShares (w j) ((ProbComp.mem_support_pi_iff _ r).mp hr j)
    rw [hw]
  rw [hL, hR]
  refine (Game.advantage_pi_le_sum fReal fSim K).trans (Finset.sum_le_sum fun j _ => ?_)
  have hSimEq : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (simOT_S (otMul2BasisPairs pow2 delta rj) >>= fun trS =>
          revGilboaToOTSenderDist pow2 ot simOT_S delta γ D j rj
            (trS, fun i => otMul2BasisPairs pow2 delta rj i (γ j i))) := by
    let F_cont : (Fin d → F) × F → PMF Bool := fun p =>
      (ProbComp.eval (simOT_S (otMul2BasisPairs pow2 delta p.1))).bind fun trS =>
        ProbComp.eval (Game.piSlotDistinguisher fReal fSim K j
          (p.1, trS, p.2 - toDelta pow2 (γ j) * delta))
    have hL' : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
        ((ProbComp.eval (ProbComp.uniform F)).bind fun wk =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares d wk)).map fun rk => (rk, wk)).bind
            F_cont := by
      simp [fSim, revGilboaRecvBlockSim, F_cont, pmf_norm]
    rw [hL', ← ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares d (G := F)]
    simp only [ProbComp.eval_uniform, pmf_norm, F_cont, revGilboaToOTSenderDist]
    refine congrArg _ (funext fun rj => ?_)
    have hc := otMul2Basis_correct pow2 delta (γ j) rj
    rw [← toDelta, mul_comm] at hc
    rw [show ∑ i : Fin d, rj i - toDelta pow2 (γ j) * delta =
      -(∑ i : Fin d, otMul2BasisPairs pow2 delta rj i (γ j i)) by linear_combination hc]
  have hRealEq : ProbComp.eval (fReal j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (ot.exec (otMul2BasisPairs pow2 delta rj) (γ j) >>= fun res =>
          revGilboaToOTSenderDist pow2 ot simOT_S delta γ D j rj
            (res.senderTranscript, res.chosen)) := by
    simp only [fReal, revGilboaRecvBlockReal, revGilboaToOTSenderDist, pmf_norm,
      ProbComp.eval_uniform]; rfl
  rw [hRealEq, hSimEq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- **Semi-Honest Corrupted VOLE-Sender Concrete Reduction for Reverse-Gilboa Base-VOLE:**
realizes the ideal experiment where `revGilboaSenderSim` draws uniform OT answers (independent of
`Δ`) and sets `w j = u j * Δ + viewS.v j`, holding for every `(Δ, γ)` over any finite commutative
ring `F`, bounded for every distinguisher `D` by the sum over `j : Fin t` of uniform averages of
`ot.corruptReceiverAdv` on `revGilboaToOTRecvDist`. -/
theorem revGilboaBaseVole_corruptSenderAdv_le {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.senderView, out.corr))
      (ProbComp.eval do
        let viewS ← revGilboaSenderSim simOT_R γ
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (viewS, ⟨u, viewS.v, delta, fun j => u j * delta + viewS.v j⟩)) ≤
      ∑ j : Fin t,
        (∑ rj : Fin d → F,
          ot.corruptReceiverAdv simOT_R (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTRecvDist pow2 ot simOT_R delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaSendBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaSendBlockSim pow2 simOT_R delta (γ j)
  let K : (Fin t → (Fin d → F) × TrR × F) → ProbComp Bool := fun p =>
    let chosen : Fin t → Fin d → F := fun j => (p j).1
    D (⟨γ, chosen, fun j => (p j).2.1, revGilboaComputeV chosen⟩,
      ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta, fun j => (p j).2.2⟩)
  have hL : ProbComp.eval (do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ; D (out.senderView, out.corr)) =
      ProbComp.eval (OracleComp.pi fReal >>= K) := by
    simp only [revGilboaBaseVoleExec, fReal, revGilboaSendBlockReal, K, pmf_norm,
      ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
    rfl
  have hR : ProbComp.eval (do
        let viewS ← revGilboaSenderSim simOT_R γ
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (viewS, ⟨u, viewS.v, delta, fun j => u j * delta + viewS.v j⟩)) =
      ProbComp.eval (OracleComp.pi fSim >>= K) := by
    simp only [revGilboaSenderSim, fSim, revGilboaSendBlockSim, K, revGilboaComputeV, pmf_norm,
      ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
  rw [hL, hR]
  refine (Game.advantage_pi_le_sum fReal fSim K).trans (Finset.sum_le_sum fun j _ => ?_)
  have hSimEq : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (simOT_R (γ j) (fun i => otMul2BasisPairs pow2 delta rj i (γ j i)) >>=
          fun trR => revGilboaToOTRecvDist pow2 ot simOT_R delta γ D j rj
            (fun i => otMul2BasisPairs pow2 delta rj i (γ j i), trR)) := by
    simp only [fSim, revGilboaSendBlockSim, revGilboaToOTRecvDist, pmf_norm, ProbComp.eval_uniform]
    symm
    relabel_uniform (otMul2BasisMaskEquiv pow2 delta (γ j)) with rj
    have hsum : toDelta pow2 (γ j) * delta +
        -(∑ i : Fin d, otMul2BasisMaskEquiv pow2 delta (γ j) rj i) = ∑ i : Fin d, rj i := by
      have hm := otMul2Basis_share0_maskEquiv pow2 delta (γ j) rj
      rw [← toDelta, mul_comm] at hm
      linear_combination -hm
    rw [hsum]; rfl
  have hRealEq : ProbComp.eval (fReal j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (ot.exec (otMul2BasisPairs pow2 delta rj) (γ j) >>= fun res =>
          revGilboaToOTRecvDist pow2 ot simOT_R delta γ D j rj
            (res.chosen, res.receiverTranscript)) := by
    simp only [fReal, revGilboaSendBlockReal, revGilboaToOTRecvDist, pmf_norm,
      ProbComp.eval_uniform]; rfl
  rw [hRealEq, hSimEq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

end ReverseGilboaProofs

/-! ## 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete Forward-Gilboa witness exercising `BitDecomp` (over `ZMod 2`), a genuinely failing
`BaseOTScheme` (`0 < badProb ≤ 1 / 4` via `gilboaBaseVole_correct_prob`), `gilboaBaseVole_correct`,
`gilboaBaseVole_corruptSenderAdv_le`, `gilboaBaseVole_corruptReceiverAdv_le_of_exists_true` with
two active bits (`d = 2`, `δ = fun _ => true`), `gilboaBaseVole_corruptReceiverAdv_uniform_delta_le`
and `gilboaBaseVole_allFalse_lower_bound`. -/
private example :
    let bd2 : BitDecomp (ZMod 2) 1 :=
      { pow2 := fun _ => 1
        bits := fun x _ => match x with | ⟨0, _⟩ => false | ⟨1, _⟩ => true
        sum_bits := fun ⟨v, hv⟩ => by
          match v, hv with
          | 0, _ => simp [toDelta]; rfl
          | 1, _ => simp [toDelta]; rfl }
    let GId : PRG.Generator (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⟨id⟩
    let GExp : PRG.Generator (ZMod 2) (Fin 2 → ZMod 2) := ⟨fun s _ => s⟩
    let otId := idealBaseOTScheme 1 (Fin 2 → ZMod 2)
    let otId2 := idealBaseOTScheme 2 (Fin 2 → ZMod 2)
    let ot2 := idealBaseOTScheme 1 (ZMod 2)
    let otFail1 : BaseOTScheme 1 (ZMod 2) Unit Unit :=
      { exec := fun m γ => do
          let b ← ProbComp.uniform (ZMod 4)
          return ⟨(), fun i => if b = 0 then m i (γ i) + 1 else m i (γ i), ()⟩
        failProb := 1 / 4
        correct := fun m γ => by
          rw [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
            PMF.map_bind, PMF.toOuterMeasure_bind_apply]
          simp only [ProbComp.eval_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply,
            Set.mem_compl_iff, Set.mem_singleton_iff]
          have hne : (fun i => m i (γ i) + 1) ≠ (fun i => m i (γ i)) := fun h => by
            have := congrFun h 0
            exact absurd (add_left_cancel (this.trans (add_zero _).symm)) (by decide)
          have hcond : ∀ b : ZMod 4,
              ((fun i : Fin 1 => if b = 0 then m i (γ i) + 1 else m i (γ i)) ≠
                fun i => m i (γ i)) ↔ b = 0 := fun b => by
            by_cases hb : b = 0
            · subst hb; simpa using hne
            · simp [hb]
          simp only [hcond]
          rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
          · simp [PMF.uniformOfFintype_apply, ZMod.card]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h }
    let pow2d : Fin 2 → ZMod 2 := fun _ => 1
    let badProb := (ProbComp.eval
      (gilboaBaseVoleExec bd2.pow2 GExp otFail1 (fun _ => true) 1)).toOuterMeasure
      {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ out ∈ (ProbComp.eval (gilboaBaseVoleExec bd2.pow2 GExp ot2 (fun _ => true) 1)).support,
        out.corr.Valid) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec bd2.pow2 GId otId (fun _ => true) 1
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim GId (fun _ => pure ()) 1
          D (viewS, ⟨1, viewS.v, toDelta bd2.pow2 (fun _ => true),
            fun j => viewS.v j + (1 : Fin 2 → ZMod 2) j * toDelta bd2.pow2 (fun _ => true)⟩)) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow2d GId otId2 (fun _ => true) 1
          D (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 2)
          let viewR ← gilboaReceiverSim GId (fun _ _ => pure ()) (fun _ => true) w
          D (⟨1, fun j => w j + (1 : Fin 2 → ZMod 2) j * toDelta pow2d (fun _ => true),
            toDelta pow2d (fun _ => true), w⟩, viewR)) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let delta ← ProbComp.uniform (ZMod 2)
          let out ← gilboaBaseVoleExec bd2.pow2 GId otId (bd2.bits delta) 1
          D (out.corr, out.receiverView))
        (ProbComp.eval do
          let delta ← ProbComp.uniform (ZMod 2)
          let w ← ProbComp.uniform (Fin 2 → ZMod 2)
          let viewR ← gilboaReceiverSim GId (fun _ _ => pure ()) (bd2.bits delta) w
          D (⟨1, fun j => w j + (1 : Fin 2 → ZMod 2) j * delta, delta, w⟩, viewR)) ≤ 1 / 2) ∧
    (∀ simR : (Fin 1 → Bool) → (Fin 2 → ZMod 2) →
        ProbComp (GilboaReceiverView 1 2 (ZMod 2) (ZMod 2) Unit), (1 / 2 : ℝ≥0) ≤ Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec bd2.pow2 GExp ot2 (fun _ => false) 1
          gilboaAllFalseDist GExp (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 2)
          let viewR ← simR (fun _ => false) w
          gilboaAllFalseDist GExp (⟨1, w, 0, w⟩, viewR))) := by
  intro bd2 GId GExp otId otId2 ot2 otFail1 pow2d badProb
  have hGId : ∀ A, GId.advantage A = 0 := fun A => by
    rw [PRG.Generator.advantage_eq_game]
    simp [GId, PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
      PRG.Generator.outputDist, pmf_norm]
  have hotIdR : ∀ k γj D', otId.corruptReceiverAdv (fun _ _ => pure ()) k γj D' = 0 :=
    fun _ _ _ => by simp [otId, idealBaseOTScheme, BaseOTScheme.corruptReceiverAdv]
  have hotId2R : ∀ k γj D', otId2.corruptReceiverAdv (fun _ _ => pure ()) k γj D' = 0 :=
    fun _ _ _ => by simp [otId2, idealBaseOTScheme, BaseOTScheme.corruptReceiverAdv]
  refine ⟨⟨?_, gilboaBaseVole_correct_prob bd2.pow2 GExp otFail1 (fun _ => true) 1⟩,
    fun out hout => gilboaBaseVole_correct bd2.pow2 GExp ot2 rfl _ 1 hout,
    fun D => ?_, fun D => ?_, fun D => ?_, fun simR => ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    refine ⟨⟨⟨1, 0, toDelta bd2.pow2 (fun _ => true), 0⟩,
        ⟨1, 0, (), 0⟩, ⟨fun _ => true, fun _ => 1, (), 1, 0⟩⟩, ?_, ?_⟩
    · simp only [gilboaBaseVoleExec, otFail1, bd2, GExp, pmf_norm, ProbComp.eval_uniform,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
      refine ⟨fun _ _ => 0, trivial, 0, trivial, ?_⟩
      ext <;> decide +revert
    · intro hv; have h0 := hv 0; revert h0; decide
  · have h := gilboaBaseVole_corruptSenderAdv_le bd2.pow2 GId otId (fun _ => pure ())
      (fun _ => true) 1 D
    exact le_antisymm (by simpa [otId, idealBaseOTScheme, BaseOTScheme.corruptSenderAdv] using h)
      zero_le
  · have h := gilboaBaseVole_corruptReceiverAdv_le_of_exists_true pow2d GId otId2
      (fun _ _ => pure ()) (fun _ => true) ⟨0, rfl⟩ 1 D
    simp only [hotId2R, hGId, NNReal.coe_zero, Finset.sum_const_zero, zero_div, add_zero] at h
    exact le_antisymm (by exact_mod_cast h) zero_le
  · have h := gilboaBaseVole_corruptReceiverAdv_uniform_delta_le bd2 GId otId
      (fun _ _ => pure ()) 1 D
    simp only [hotIdR, hGId, NNReal.coe_zero, Finset.sum_const_zero, zero_div, add_zero, ite_self,
      zero_add, ZMod.card, Nat.cast_ofNat] at h
    rw [← NNReal.coe_le_coe]
    simpa [one_div] using h
  · have h := gilboaBaseVole_allFalse_lower_bound bd2.pow2 GExp ot2 1 simR
    have hcard : (1 : ℝ≥0) - ((Fintype.card (ZMod 2) : ℝ≥0) ^ 1 /
        (Fintype.card (ZMod 2) : ℝ≥0) ^ 2) = 1 / 2 := by
      rw [ZMod.card]; apply NNReal.coe_injective; rw [NNReal.coe_sub (by norm_num)]
      push_cast; norm_num
    exact hcard ▸ h

/-- Concrete Reverse-Gilboa witness over `ZMod 5` exercising a genuinely failing `BaseOTScheme`
(`0 < badProb ≤ 1 / 2` via `revGilboaBaseVole_correct_prob`), `revGilboaBaseVole_correct` and
`revGilboaBaseVole_corruptReceiverAdv_le` (at `Δ = 0`) composed with
`ObliviousKEM.toTwoMsgBaseOTScheme`, and `revGilboaBaseVole_corruptSenderAdv_le` (at `Δ = 3`)
composed with `BaseOTScheme.ofMPCProtocol (MPC.seqBatchOT 2 (ZMod 5))` via
`corruptReceiverAdv_ofMPCProtocol`. -/
private example :
    let kemS : ObliviousKEM Unit Unit Unit (ZMod 5) (ZMod 5) :=
      { keyGen := pure ((), ())
        encaps := fun _ => do let k ← ProbComp.uniform (ZMod 5); return (k, k)
        decaps := fun _ ct => some ct
        obliviousPk := fun _ => ()
        failProb := 0
        decapsCorrect := KEM.decapsCorrect_zero_of_correct
          { keyGen := pure ((), ())
            encaps := fun _ => do let k ← ProbComp.uniform (ZMod 5); return (k, k)
            decaps := fun _ ct => some ct } fun _ _ ck hck => by
          supp_cases hck with ⟨k, _, rfl⟩; rfl }
    let ot5 := (kemS.toTwoMsgBaseOTScheme 2).toBaseOTScheme
    let otSeq5 := BaseOTScheme.ofMPCProtocol (d := 2) (Msg := ZMod 5)
      (MPC.seqBatchOT 2 (ZMod 5)) (MPC.otWorld (ZMod 5)) 0
      (mpcBatchOTCorrect_seqBatchOT 2 (ZMod 5))
    let simSeqR : (Fin 2 → Bool) → (Fin 2 → ZMod 5) →
        ProbComp (MPC.PartyView ((MPC.batchOTSpec 2 (ZMod 5)).Query ()) (fun _ => Unit)
          (MPC.seqBatchOTSchedule 2 (ZMod 5)) 1) :=
      fun γ chosen => pure ⟨γ, (), MPC.seqOTReceived 2 1 (MPC.batchOTRoundAnswers 1 chosen)⟩
    let otFail2 : BaseOTScheme 2 (ZMod 5) Unit Unit :=
      { exec := fun m γ => do
          let b ← ProbComp.uniform (ZMod 4)
          return ⟨(), fun i => if b = 0 ∧ i.val = 0 then m i (γ i) + 1 else m i (γ i), ()⟩
        failProb := 1 / 4
        correct := fun m γ => by
          rw [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
            PMF.map_bind, PMF.toOuterMeasure_bind_apply]
          simp only [ProbComp.eval_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply,
            Set.mem_compl_iff, Set.mem_singleton_iff]
          have hne : (fun i : Fin 2 => if i.val = 0 then m i (γ i) + 1 else m i (γ i)) ≠
              (fun i => m i (γ i)) := fun h => by
            have := congrFun h 0
            simp only [Fin.val_zero, ↓reduceIte] at this
            exact absurd (add_left_cancel (this.trans (add_zero _).symm)) (by decide)
          have hcond : ∀ b : ZMod 4,
              ((fun i : Fin 2 => if b = 0 ∧ i.val = 0 then m i (γ i) + 1 else m i (γ i)) ≠
                fun i => m i (γ i)) ↔ b = 0 := fun b => by
            by_cases hb : b = 0
            · subst hb; simpa using hne
            · simp [hb]
          simp only [hcond]
          rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
          · simp [PMF.uniformOfFintype_apply, ZMod.card]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h }
    let pow5 : Fin 2 → ZMod 5 := fun i => if i.val = 0 then 1 else 2
    let γ5 : Fin 2 → Fin 2 → Bool := fun j i => decide (j.val = i.val)
    let badProb := (ProbComp.eval (revGilboaBaseVoleExec pow5 otFail2 3 γ5)).toOuterMeasure
      {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ out ∈ (ProbComp.eval (revGilboaBaseVoleExec pow5 ot5 0 γ5)).support, out.corr.Valid) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec pow5 ot5 0 γ5
          D (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 5)
          let viewR ← revGilboaReceiverSim pow5 (fun _ => kemS.simOTSender 2) 0 w
          let u : Fin 2 → ZMod 5 := fun j => toDelta pow5 (γ5 j)
          D (⟨u, fun j => w j - u j * 0, 0, w⟩, viewR)) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec pow5 otSeq5 3 γ5
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← revGilboaSenderSim simSeqR γ5
          let u : Fin 2 → ZMod 5 := fun j => toDelta pow5 (γ5 j)
          D (viewS, ⟨u, viewS.v, 3, fun j => u j * 3 + viewS.v j⟩)) = 0) := by
  intro kemS ot5 otSeq5 simSeqR otFail2 pow5 γ5 badProb
  have hotS : ∀ k γj D', ot5.corruptSenderAdv (fun _ => kemS.simOTSender 2) k γj D' = 0 :=
    fun k γj D' => by
      have h := kemS.corruptSenderAdv_toTwoMsgBaseOTScheme_le (d := 2) k γj D'
      have h0 : ∀ j : Fin 2, kemS.obliviousPkAdv (kemS.senderHybridDist k γj D' j) = 0 :=
        fun _ => by simp [ObliviousKEM.obliviousPkAdv, kemS, pmf_norm, PMF.uniformOfFintype_unit]
      simp only [h0, Finset.sum_const_zero, add_zero] at h
      exact le_antisymm (by simpa [ot5, kemS] using h) zero_le
  refine ⟨⟨?_, (revGilboaBaseVole_correct_prob pow5 otFail2 3 γ5).trans_eq (by
      congr 1; simp only [otFail2]; norm_num)⟩,
    fun out hout => revGilboaBaseVole_correct pow5 ot5
      (by simp [ot5, TwoMsgBaseOTScheme.toBaseOTScheme, kemS]) 0 γ5 hout,
    fun D => ?_, fun D => ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    let chosen0 : Fin 2 → Fin 2 → ZMod 5 := fun j i =>
      if i.val = 0 then otMul2BasisPairs pow5 3 0 i (γ5 j i) + 1
      else otMul2BasisPairs pow5 3 0 i (γ5 j i)
    refine ⟨⟨⟨fun j => toDelta pow5 (γ5 j), revGilboaComputeV chosen0, 3, 0⟩,
        ⟨γ5, chosen0, fun _ => (), revGilboaComputeV chosen0⟩, ⟨3, 0, fun _ => (), 0⟩⟩, ?_, ?_⟩
    · simp only [revGilboaBaseVoleExec, pmf_norm, ProbComp.eval_uniform,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
      refine ⟨0, trivial, fun j => ⟨(), chosen0 j, ()⟩, ?_, ?_⟩
      · rw [ProbComp.mem_support_pi_iff]
        intro j
        simp only [otFail2, pmf_norm, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
        exact ⟨0, trivial, by simp [chosen0]⟩
      · ext <;> simp [revGilboaComputeW]
    · intro hv; have h0 := hv 0; revert h0; decide
  · have h := revGilboaBaseVole_corruptReceiverAdv_le pow5 ot5 (fun _ => kemS.simOTSender 2) 0 γ5 D
    simp only [hotS, Finset.sum_const_zero, zero_div] at h
    exact le_antisymm h zero_le
  · have h := revGilboaBaseVole_corruptSenderAdv_le pow5 otSeq5 simSeqR 3 γ5 D
    have h0 : ∀ j : Fin 2, ∀ r : Fin 2 → ZMod 5,
        otSeq5.corruptReceiverAdv simSeqR (otMul2BasisPairs pow5 3 r) (γ5 j)
          (revGilboaToOTRecvDist pow5 otSeq5 simSeqR 3 γ5 D j r) = 0 := fun j r => by
      rw [BaseOTScheme.corruptReceiverAdv_ofMPCProtocol]
      have hsim : (fun xI outI => MPC.singletonView <$>
            simSeqR (xI ⟨1, Finset.mem_singleton_self 1⟩)
              (outI ⟨1, Finset.mem_singleton_self 1⟩)) =
          MPC.seqBatchOTSim 2 (ZMod 5) {1} := by
        funext xI outI
        simp only [simSeqR, MPC.seqBatchOTSim, map_pure]
        congr 1; funext ⟨i, hi⟩
        rw [Finset.mem_singleton] at hi; subst hi; rfl
      rw [hsim]
      exact (MPC.perfectSemiHonestPrivate_seqBatchOT 2 (ZMod 5)).semiHonestAdvantage_eq_zero _ _ _
    simp only [h0, Finset.sum_const_zero, zero_div] at h
    exact le_antisymm h zero_le

end Witnesses

end Cslib.Crypto.Protocols.VOLE
