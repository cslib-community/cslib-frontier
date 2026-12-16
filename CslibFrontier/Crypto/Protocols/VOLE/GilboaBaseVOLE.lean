/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Basis
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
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
(`corr.senderView`) and the **VOLE Receiver** holds `(Δ, w)` (`corr.receiverView`), together with
direct `IsPPTOn` efficiency certificates for every computational reduction.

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
   * **Separate view-and-output comparison games** (fixed-parameter bounds with PPT-certified
     reductions; note that Forward Gilboa's sender and receiver theorems are separate comparison
     games rather than a two-sided realization of independent uniform-`v` `voleIdealDist`):
     - Corrupted VOLE Sender (`gilboaBaseVole_corruptSenderAdvantage_le`): compares the real
       execution against `gilboaSenderSim`, which chooses the sender's share `v` as a sum of `d`
       generator outputs (`gilboaComputeV G k`), bounded by the uniform average of
       `ot.corruptSenderAdvantage` on `gilboaToOTSenderDist`.
     - Corrupted VOLE Receiver when `∃ i, δ i = true`
       (`gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`): compares the real execution
       against an independent uniform `w ←$ (Fin t → F)` handed to `gilboaReceiverSim`, bounded by
       the uniform average of `ot.corruptReceiverAdvantage` on `gilboaToOTRecvDist` plus
       `∑ j : Fin d, G.advantage (gilboaToPRGAdv ... j)`.
     - Corrupted VOLE Receiver for uniform `Δ ←$ F`
       (`gilboaBaseVole_corruptReceiverAdvantage_uniform_delta_le`): sums the active-bit concrete
       reduction bound over `F \ {0}` and divides by `|F|`, plus `|F|⁻¹`.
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
   * Separate corrupted-party comparison games against ideal uniform-share VOLE correlations
     (`VOLE.voleSample` with `[NeZero d]`): both corrupted VOLE Receiver (for **every `Δ : F`
     including `Δ = 0`**, `revGilboaBaseVole_corruptReceiverAdvantage_le`, taking uniform `w`) and
     corrupted VOLE Sender (for every `(Δ, γ)`, `revGilboaBaseVole_corruptSenderAdvantage_le`,
     taking uniform `v`) are bounded by the sum of `t` block averages of
     `ot.corruptSenderAdvantage` / `ot.corruptReceiverAdvantage` over `Game.piSlotDistinguisher`.

## Scope and relation to existing modules

* **Downstream consumers and tracking:** Provides the interactive Base-VOLE layer for follow-up
  punctured-PRF / Silent-VOLE and subfield-VOLE protocols tracked under #13167. Every reduction in
  this file carries a direct `IsPPTOn` efficiency certificate; uniform asymptotic family wrappers
  over growing security parameters are tracked under #5293 and #13167.
* `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication/Basis.lean` and
  `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication.lean`
  formalize scalar Gilboa multiplication over `ZMod q` with binary basis `2^i` and
  `PerfectSemiHonestPrivate` in ideal `batchOTWorld`. This module reuses the arbitrary-basis
  ring-algebra core for arbitrary field bases (including characteristic-2 extension fields where
  `2^i = 0`), adds multi-coordinate PRG-reused Gilboa and Reverse-Gilboa producing
  `VOLECorrelation F t`, and works over schedule-free computational fallible `BaseOTScheme`.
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
  `Cslib.Crypto.Protocols.VOLE.gilboaSimCW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaSenderSim`, `Cslib.Crypto.Protocols.VOLE.gilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToOTRecvDist`, `Cslib.Crypto.Protocols.VOLE.gilboaHybOut`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToPRGDist`, `Cslib.Crypto.Protocols.VOLE.gilboaToPRGAdv`,
  `Cslib.Crypto.Protocols.VOLE.gilboaAllFalseDist`: forward Gilboa Base-VOLE execution,
  deterministic share/correction-word helpers, simulators, exposed reductions, and all-false
  distinguisher.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaExecOut`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaRecvBlock`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaSendBlock`,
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
  share helpers, named per-block hybrid records/programs, simulators, and exposed reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct`: correctness of forward Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptSenderAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptReceiverAdvantage_uniform_delta_le`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_allFalse_lower_bound`: concrete semi-honest
  view-and-output comparison bounds and all-false choice-vector lower bound for forward Gilboa.
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct`: correctness of Reverse-Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptReceiverAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptSenderAdvantage_le`: concrete semi-honest
  comparison bounds for Reverse-Gilboa Base-VOLE over arbitrary finite commutative rings.
* `Cslib.Crypto.Protocols.VOLE.isPPTOn_gilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.isPPTOn_gilboaToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.isPPTOn_gilboaToPRGDist`,
  `Cslib.Crypto.Protocols.VOLE.isPPTOn_revGilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.isPPTOn_revGilboaToOTRecvDist`: direct strict-PPT efficiency
  certificates for all five computational reductions.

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
@[expose] def toDelta {F : Type*} [AddCommMonoid F] {d : ℕ} (pow2 : Fin d → F)
    (δ : Fin d → Bool) : F :=
  ∑ i : Fin d, if δ i then pow2 i else 0

/-- Bit-basis decomposition of `F` of width `d`. -/
structure BitDecomp (F : Type*) [AddCommMonoid F] (d : ℕ) where
  /-- Basis elements `pow2 i`. -/
  pow2 : Fin d → F
  /-- Bit extraction `F → Fin d → Bool`. -/
  bits : F → Fin d → Bool
  /-- Reconstruction identity `toDelta pow2 (bits x) = x`. -/
  sum_bits : ∀ x : F, toDelta pow2 (bits x) = x

/-- Every nonzero element `x : F` has at least one `true` bit under `BitDecomp F d`. -/
theorem BitDecomp.exists_true_of_ne_zero {F : Type*} [AddCommMonoid F] {d : ℕ} (bd : BitDecomp F d)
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

/-- Simulated correction words adjusting the first active coordinate `iStar` with `δ iStar = true`
so that over a characteristic-2 ring (`CharP F 2`), `gilboaComputeW` reproduces the target vector
`w` (returning `cwRand` unchanged when `δ` is all-false). -/
@[expose] def gilboaSimCW {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (kAct : Fin d → Seed) (w : Fin t → F)
    (cwRand : Fin d → Fin t → F) : Fin d → Fin t → F :=
  match (List.finRange d).find? δ with
  | some iStar =>
      fun i j => if i = iStar then w j + (∑ l : Fin d, G (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwRand l j else 0)
      else cwRand i j
  | none => cwRand

/-- When `δ` has an active bit, `gilboaComputeW` recovers the target share `w` from
`gilboaSimCW G δ kAct w cwRand` over any characteristic-2 commutative ring. -/
theorem gilboaComputeW_gilboaSimCW {F Seed : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (kAct : Fin d → Seed)
    (w : Fin t → F) (cwRand : Fin d → Fin t → F) (hδ : ∃ iStar : Fin d, δ iStar = true) :
    gilboaComputeW G δ kAct (gilboaSimCW G δ kAct w cwRand) = w := by
  have hSome : ((List.finRange d).find? δ).isSome :=
    List.find?_isSome.mpr (let ⟨i, hi⟩ := hδ; ⟨i, List.mem_finRange i, hi⟩)
  obtain ⟨iStar, hFind⟩ := Option.isSome_iff_exists.mp hSome
  have hStar : δ iStar = true := List.find?_some hFind
  funext j
  dsimp only [gilboaComputeW, gilboaSimCW]
  rw [hFind, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)]
  simp only [↓reduceIte, hStar]
  have hRest : (∑ l ∈ Finset.univ.erase iStar, (G (kAct l) j + if δ l then if l = iStar then
        w j + ∑ l₁, G (kAct l₁) j +
          ∑ l₁ ∈ Finset.univ.erase iStar, (if δ l₁ then cwRand l₁ j else 0)
        else cwRand l j else 0)) =
      (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwRand l j else 0) :=
    (Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]).trans
      Finset.sum_add_distrib
  rw [hRest, ← Finset.add_sum_erase Finset.univ (fun l => G (kAct l) j) (Finset.mem_univ iStar)]
  linear_combination CharTwo.add_self_eq_zero (G (kAct iStar) j) +
    CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
    CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, if δ l then cwRand l j else 0)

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
at seed pairs `k`. -/
@[expose] def gilboaToOTSenderDist {F Seed TrS : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool)
    (k : Fin d → Bool → Seed) : TrS × (Fin d → Seed) → ProbComp Bool := fun p =>
  D (⟨u, k, p.1, gilboaComputeV G k⟩,
    ⟨u, gilboaComputeV G k, toDelta pow2 δ,
      gilboaComputeW G δ p.2 (gilboaCorrectionWords pow2 G k u)⟩)

/-- Explicit OT-Receiver distinguisher built from a Gilboa corrupted-Receiver distinguisher `D`
at seed pairs `k`. -/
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

/-- Explicit `ProbComp`-level slot-`j` PRG distinguisher constructed from a Gilboa
corrupted-Receiver distinguisher `D` using `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def gilboaToPRGDist {F Seed TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (j : Fin d) (v : Fin t → F) : ProbComp Bool := do
  let kAct ← ProbComp.uniform (Fin d → Seed)
  let trR ← simOT_R δ kAct
  Game.piSlotDistinguisher
    (fun _ : Fin d => G <$> ProbComp.uniform Seed)
    (fun _ : Fin d => ProbComp.uniform (Fin t → F))
    (fun opp => D (gilboaHybOut pow2 G δ u kAct trR opp)) j v

/-- Slot-`j` `PRG.Adversary` obtained by evaluating `gilboaToPRGDist`. -/
noncomputable abbrev gilboaToPRGAdv {F Seed TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (j : Fin d) : PRG.Adversary (Fin t → F) := fun v =>
  ProbComp.eval (gilboaToPRGDist pow2 G δ u simOT_R D j v)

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
      fun j => u j * toDelta pow2 δ + gilboaComputeV G k j := by
  funext j
  simp only [gilboaComputeW, gilboaComputeV, gilboaCorrectionWords, toDelta, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases δ i
  · simp [add_comm]
  · simp only [↓reduceIte]
    have h : G (k i true) j + (G (k i false) j + G (k i true) j + pow2 i * u j) =
        u j * pow2 i + G (k i false) j + (G (k i true) j + G (k i true) j) := by ring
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
    rw [heq, gilboaComputeW_eq]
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
generator outputs and pairs it with `voleSample u viewS.v Δ`, bounded unconditionally by the
uniform average of `ot.corruptSenderAdvantage` on `gilboaToOTSenderDist`. (This is a sender-view
comparison game with PRG-summed `v`, not a realization of independent uniform-`v`
`voleIdealDist`.) -/
theorem gilboaBaseVole_corruptSenderAdvantage_le {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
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
        D (viewS, voleSample u viewS.v (toDelta pow2 δ))) ≤
      (∑ k : Fin d → Bool → Seed,
        ot.corruptSenderAdvantage simOT_S k δ (gilboaToOTSenderDist pow2 G δ u D k)) /
        Fintype.card (Fin d → Bool → Seed) := by
  simp only [gilboaBaseVoleExec, gilboaSenderSim, pmf_norm, ProbComp.eval_uniform]
  refine (Game.advantage_bind_uniformOfFintype_le_avg _ _).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [BaseOTScheme.corruptSenderAdvantage, gilboaToOTSenderDist, voleSample,
    ProbComp.eval_bind, gilboaComputeW_eq]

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
  have hact : (fun i => k i (δ i)) = kAct := congrArg Prod.fst ((otPairEquiv δ Seed).right_inv _)
  have hcw : (fun i j => G (kAct i) j + G (kOpp i) j + pow2 i * u j) =
      gilboaCorrectionWords pow2 G k u := funext fun i => funext fun j => by
    simp only [k, gilboaCorrectionWords, otPairEquiv, Equiv.coe_fn_symm_mk]
    cases δ i <;> simp; ring
  have hw := gilboaComputeW_eq pow2 G δ k u
  rw [hact] at hw
  rw [hcw, hw]
  congr 2
  exact funext fun j => by linear_combination CharTwo.add_self_eq_zero (u j * toDelta pow2 δ)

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
        ot.corruptReceiverAdvantage simOT_R k δ (gilboaToOTRecvDist pow2 G δ u D k)) /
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
      congrArg Prod.fst ((otPairEquiv δ Seed).right_inv (kA, kO))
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
  obtain ⟨iStar, hFind⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (let ⟨i, hi⟩ := hδ; ⟨i, List.mem_finRange i, hi⟩))
  simp only [gilboaReceiverSim, ProbComp.eval_pi_uniform, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with kAct; pmf_swap with trR
  have hrel (f : (Fin d → Fin t → F) → PMF Bool) :
      (PMF.uniformOfFintype (Fin d → Fin t → F)).bind f =
        (PMF.uniformOfFintype (Fin d → Fin t → F)).bind fun cw =>
          f ((fun i j => G (kAct i) j + pow2 i * u j) + cw) := by
    relabel_uniform ((fun i j => G (kAct i) j + pow2 i * u j) + ·) with cw
  rw [hrel]
  have hcwSimp (cw : Fin d → Fin t → F) : (fun i j => G (kAct i) j +
      ((fun i j => G (kAct i) j + pow2 i * u j) + cw) i j + pow2 i * u j) = cw :=
    funext fun i => funext fun j => by
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (G (kAct i) j) +
        CharTwo.add_self_eq_zero (pow2 i * u j)
  simp only [gilboaHybOut, hcwSimp]
  let eSplit := Equiv.piSplitAt iStar (fun _ : Fin d => Fin t → F)
  rw [← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  symm
  rw [PMF.bind_comm, ← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  symm
  refine congrArg _ (funext fun cwRest => ?_)
  let shift : Fin t → F := fun j => (∑ l : Fin d, G (kAct l) j) +
    ∑ l ∈ Finset.univ.erase iStar, (if δ l then eSplit.symm (0, cwRest) l j else 0)
  conv_rhs => rw [PMF.bind_comm]
  relabel_uniform ← (shift + ·) with w
  have heq (r0 : Fin t → F) :
      gilboaSimCW G δ kAct w (eSplit.symm (r0, cwRest)) = eSplit.symm (shift + w, cwRest) := by
    funext i j
    simp only [gilboaSimCW, hFind, eSplit]
    by_cases hi : i = iStar
    · subst hi
      have hRest : ∀ l ∈ Finset.univ.erase i,
          (if δ l then (Equiv.piSplitAt i (fun _ : Fin d => Fin t → F)).symm (r0, cwRest) l j
            else 0) = if δ l then eSplit.symm (0, cwRest) l j else 0 := fun l hl => by
        simp only [eSplit, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hl).1, ↓reduceDIte]
      simp only [↓reduceIte, shift]
      rw [Equiv.piSplitAt_symm_apply, Finset.sum_congr rfl hRest]
      simp only [↓reduceDIte, Pi.add_apply]; ring
    · simp only [hi, ↓reduceIte, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
  have hw' : gilboaComputeW G δ kAct (eSplit.symm (shift + w, cwRest)) = w := by
    rw [← heq 0, gilboaComputeW_gilboaSimCW G δ kAct _ _ hδ]
  simp only [heq, hw', PMF.bind_const]

/-- **Semi-Honest Corrupted VOLE-Receiver Concrete Reduction (`∃ i, δ i = true`):** compares the
real execution against an independent uniform `w ←$ (Fin t → F)` passed to `gilboaReceiverSim`
with `v j = w j + u j * Δ`, bounded for every distinguisher `D` by the uniform average of
`ot.corruptReceiverAdvantage` on `gilboaToOTRecvDist` plus the sum of `d` single-slot PRG
advantages on `gilboaToPRGAdv`. -/
theorem gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true {F Seed TrS TrR : Type}
    [CommRing F] [CharP F 2] [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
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
        (ot.corruptReceiverAdvantage simOT_R k δ (gilboaToOTRecvDist pow2 G δ u D k) : ℝ)) /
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
    simp only [D', pmf_norm]; pmf_swap with opp; pmf_swap with kAct; rfl
  have hPrg (j : Fin d) (v : Fin t → F) :
      ProbComp.eval (Game.piSlotDistinguisher realF idealF D' j v) =
        gilboaToPRGAdv pow2 G δ u simOT_R D j v := by
    simp only [realF, idealF, D', gilboaToPRGAdv, gilboaToPRGDist, Game.piSlotDistinguisher,
      pmf_norm]
    pmf_swap with opp kAct; rfl
  have h0 := hSwap realF ▸ gilboa_ot_hop_le pow2 G δ u ot simOT_R D
  rw [← gilboaHyb_ideal_eq_sim pow2 G δ u simOT_R hδ D, hSwap idealF]
  game_trans (ProbComp.eval (OracleComp.pi realF >>= D'))
  · exact (NNReal.coe_le_coe.mpr h0).trans_eq (by push_cast; rfl)
  · exact NNReal.coe_le_coe.mpr (Game.advantage_pi_le_sum realF idealF D')
  · simp only [NNReal.coe_sum]
    refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [PRG.Generator.advantage_eq_game]
    simp only [PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
      PRG.Generator.outputDist,
      realF, idealF, pmf_norm, ProbComp.eval_uniform, hPrg]

/-- **Uniform-`Δ` Corrupted VOLE-Receiver Concrete Reduction:** sampling `Δ ←$ F` uniformly and
isolating the `Δ = 0` event gives an unconditional bound summing the active-bit concrete reduction
over `F \ {0}` and dividing by `|F|`, plus `|F|⁻¹`. -/
theorem gilboaBaseVole_corruptReceiverAdvantage_uniform_delta_le {F Seed TrS TrR : Type}
    [CommRing F] [CharP F 2] [Fintype Seed] [Nonempty Seed] [Fintype F] [DecidableEq F] {d t : ℕ}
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
          (ot.corruptReceiverAdvantage simOT_R k (bd.bits d0)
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
          (ot.corruptReceiverAdvantage simOT_R k (bd.bits d0)
            (gilboaToOTRecvDist bd.pow2 G (bd.bits d0) u D k) : ℝ)) /
          Fintype.card (Fin d → Bool → Seed) +
        ∑ j : Fin d, G.advantage (gilboaToPRGAdv bd.pow2 G (bd.bits d0) u simOT_R D j)) + 1 := by
    calc (∑ d0 : F, (Game.advantage (g1 d0) (g2 d0) : ℝ))
        ≤ ∑ d0 : F, ((if d0 = 0 then (0 : ℝ) else
            (∑ k : Fin d → Bool → Seed,
              (ot.corruptReceiverAdvantage simOT_R k (bd.bits d0)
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
              gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true bd.pow2 G ot simOT_R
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
  let g : (Fin t → F) → Game := fun w =>
    ProbComp.eval (simR (fun _ => false) w >>= fun viewR =>
      gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR))
  have hagree : ∀ w, w ∉ img → g w = PMF.pure false := fun w hw => by
    simp only [g, gilboaAllFalseDist, ProbComp.eval_bind, ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun rView _ => ?_).trans (PMF.bind_const _ _)
    have hne : w ≠ fZ rView.otChosen := fun h =>
      hw (Finset.mem_image.mpr ⟨rView.otChosen, Finset.mem_univ _, h.symm⟩)
    simp [fZ, hne]
  have hbound := Game.advantage_bind_uniformOfFintype_of_notMem_le img g (fun _ => PMF.pure false)
    hagree
  rw [PMF.bind_const, Game.advantage_pure_false] at hbound
  have hNN : (img.card : ℝ≥0) ≤ (Fintype.card Seed : ℝ≥0) ^ d := by
    exact_mod_cast (Finset.card_image_le.trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]))
  have hcard : (Fintype.card (Fin t → F) : ℝ≥0) = (Fintype.card F : ℝ≥0) ^ t := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hcard] at hbound
  have hEq : (ProbComp.eval do
      let w ← ProbComp.uniform (Fin t → F)
      let viewR ← simR (fun _ => false) w
      gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) = (PMF.uniformOfFintype (Fin t → F)).bind g := by
    simp only [g, pmf_norm, ProbComp.eval_uniform]
  rw [hEq]
  exact hbound.trans (div_le_div_of_nonneg_right hNN zero_le)

/-- **All-False Choice-Vector Lower Bound for Forward Gilboa Base-VOLE:** when `δ = fun _ => false`,
for every simulator `simR`, the explicit distinguisher `gilboaAllFalseDist` achieves advantage at
least `1 - |Seed| ^ d / |F| ^ t`. For length-increasing generators (`|Seed| ^ d ≪ |F| ^ t`), this
separates the all-false choice vector from
`gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`. -/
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
      congr 1; rw [decide_eq_true_iff]; funext j; simp [gilboaComputeW]
    rw [PMF.bind_congr_on_support _ _ _ hconst, PMF.bind_const]
  rw [hReal]
  exact Game.tsub_le_advantage_of_le (by simp [Game.succProbability])
    (gilboaAllFalseDist_sim_prob_le G u simR)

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

/-- Per-block record for the Reverse-Gilboa corrupted-Receiver hybrid. -/
@[ext] structure RevGilboaRecvBlock (d : ℕ) (F TrS : Type) where
  /-- Per-bit OT-Sender mask vector `r k : Fin d → F`. -/
  masks : Fin d → F
  /-- Per-block OT-Sender transcript. -/
  trOT : TrS
  /-- Per-block sender VOLE mask share `v k`. -/
  shareV : F
  deriving DecidableEq

/-- Per-block record for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[ext] structure RevGilboaSendBlock (d : ℕ) (F TrR : Type) where
  /-- Per-bit OT-Receiver chosen vector `chosen k : Fin d → F`. -/
  chosen : Fin d → F
  /-- Per-block OT-Receiver transcript. -/
  trOT : TrR
  /-- Per-block receiver VOLE tag share `w k`. -/
  shareW : F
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

/-- Explicit corrupted VOLE-Receiver (OT-Sender) simulator taking `(delta, w)` — works for every
`delta` including `delta = 0`, using `ProbComp.sampleAdditiveShares` and zero PRGs. -/
@[expose] noncomputable def revGilboaReceiverSim {F TrS : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (simOT_S : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (w : Fin t → F) :
    ProbComp (RevGilboaReceiverView d t F TrS) := do
  let r ← OracleComp.pi fun j => ProbComp.sampleAdditiveShares d (w j)
  let trOT ← OracleComp.pi fun j => simOT_S (otMul2BasisPairs pow2 delta (r j))
  return ⟨delta, r, trOT, w⟩

/-- Explicit corrupted VOLE-Sender (OT-Receiver) simulator taking `(γ, v)` (independent of `Δ`),
sampling additive shares of `-v j` via `ProbComp.sampleAdditiveShares` so `revGilboaComputeV`
reproduces the externally supplied ideal share `v`. -/
@[expose] noncomputable def revGilboaSenderSim {F TrR : Type} [AddCommGroup F]
    [Fintype F] {d t : ℕ}
    (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (γ : Fin t → Fin d → Bool)
    (v : Fin t → F) : ProbComp (RevGilboaSenderView d t F TrR) := do
  let chosen ← OracleComp.pi fun j => ProbComp.sampleAdditiveShares d (-v j)
  let trOT ← OracleComp.pi fun j => simOT_R (γ j) (chosen j)
  return ⟨γ, chosen, trOT, v⟩

/-- Real single-block program for the Reverse-Gilboa corrupted-Receiver hybrid. -/
@[expose] noncomputable def revGilboaRecvBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp (RevGilboaRecvBlock d F TrS) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return ⟨rk, res.senderTranscript, -(∑ i : Fin d, res.chosen i)⟩

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Receiver hybrid, drawing
additive mask shares via `ProbComp.sampleAdditiveShares`. -/
@[expose] noncomputable def revGilboaRecvBlockSim {F TrS : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOT_S : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γk : Fin d → Bool) :
    ProbComp (RevGilboaRecvBlock d F TrS) := do
  let wk ← ProbComp.uniform F
  let rk ← ProbComp.sampleAdditiveShares d wk
  let trS ← simOT_S (otMul2BasisPairs pow2 delta rk)
  return ⟨rk, trS, wk - toDelta pow2 γk * delta⟩

/-- Real single-block program for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[expose] noncomputable def revGilboaSendBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp (RevGilboaSendBlock d F TrR) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return ⟨res.chosen, res.receiverTranscript, ∑ i : Fin d, rk i⟩

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Sender hybrid, sampling
additive shares of `-vk` via `ProbComp.sampleAdditiveShares`. -/
@[expose] noncomputable def revGilboaSendBlockSim {F TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F) (γk : Fin d → Bool) :
    ProbComp (RevGilboaSendBlock d F TrR) := do
  let vk ← ProbComp.uniform F
  let chosenk ← ProbComp.sampleAdditiveShares d (-vk)
  let trR ← simOT_R γk chosenk
  return ⟨chosenk, trR, toDelta pow2 γk * delta + vk⟩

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
      let r : Fin t → Fin d → F := fun k => (blocks k).masks
      let w := revGilboaComputeW r
      D (⟨fun k => toDelta pow2 (γ k), fun k => (blocks k).shareV, delta, w⟩,
        ⟨delta, r, fun k => (blocks k).trOT, w⟩))
    j ⟨rj, p.1, -(∑ i : Fin d, p.2 i)⟩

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
      let chosen : Fin t → Fin d → F := fun k => (blocks k).chosen
      D (⟨γ, chosen, fun k => (blocks k).trOT, revGilboaComputeV chosen⟩,
        ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta,
          fun k => (blocks k).shareW⟩))
    j ⟨p.1, p.2, ∑ i : Fin d, rj i⟩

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
compares the real execution against the ideal experiment where `w ←$ (Fin t → F)` is sampled
uniformly and passed to `revGilboaReceiverSim` with `v j = w j - u j * Δ`, holding for **every
`Δ : F` including `Δ = 0`** over any finite commutative ring `F` (`[NeZero d]`), bounded for every
distinguisher `D` by the sum over `j : Fin t` of uniform averages of `ot.corruptSenderAdvantage` on
`revGilboaToOTSenderDist`. -/
theorem revGilboaBaseVole_corruptReceiverAdvantage_le {F TrS TrR : Type} [CommRing F] [Fintype F]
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
          ot.corruptSenderAdvantage simOT_S (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTSenderDist pow2 ot simOT_S delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaRecvBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaRecvBlockSim pow2 simOT_S delta (γ j)
  let K : (Fin t → RevGilboaRecvBlock d F TrS) → ProbComp Bool := fun p =>
    let r : Fin t → Fin d → F := fun j => (p j).masks
    let w := revGilboaComputeW r
    D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).shareV, delta, w⟩,
      ⟨delta, r, fun j => (p j).trOT, w⟩)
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
          ⟨p.1, trS, p.2 - toDelta pow2 (γ j) * delta⟩)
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
      ProbComp.eval_uniform]
    rfl
  rw [hRealEq, hSimEq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- **Semi-Honest Corrupted VOLE-Sender Concrete Reduction for Reverse-Gilboa Base-VOLE:**
compares the real execution against the ideal experiment where `v ←$ (Fin t → F)` is sampled
uniformly and passed to `revGilboaSenderSim` alongside `voleSample u v delta`, holding for every
`(Δ, γ)` over any finite commutative ring `F` (`[NeZero d]`), bounded for every distinguisher `D`
by the sum over `j : Fin t` of uniform averages of `ot.corruptReceiverAdvantage` on
`revGilboaToOTRecvDist`. -/
theorem revGilboaBaseVole_corruptSenderAdvantage_le {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.senderView, out.corr))
      (ProbComp.eval do
        let v ← ProbComp.uniform (Fin t → F)
        let viewS ← revGilboaSenderSim simOT_R γ v
        D (viewS, voleSample (fun j => toDelta pow2 (γ j)) v delta)) ≤
      ∑ j : Fin t,
        (∑ rj : Fin d → F,
          ot.corruptReceiverAdvantage simOT_R (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTRecvDist pow2 ot simOT_R delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaSendBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaSendBlockSim pow2 simOT_R delta (γ j)
  let K : (Fin t → RevGilboaSendBlock d F TrR) → ProbComp Bool := fun p =>
    let chosen : Fin t → Fin d → F := fun j => (p j).chosen
    D (⟨γ, chosen, fun j => (p j).trOT, revGilboaComputeV chosen⟩,
      ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta, fun j => (p j).shareW⟩)
  have hL : ProbComp.eval (do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ; D (out.senderView, out.corr)) =
      ProbComp.eval (OracleComp.pi fReal >>= K) := by
    simp only [revGilboaBaseVoleExec, fReal, revGilboaSendBlockReal, K, pmf_norm,
      ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform,
      ProbComp.eval_pi_pure]
    rfl
  have hR : ProbComp.eval (do
        let v ← ProbComp.uniform (Fin t → F)
        let viewS ← revGilboaSenderSim simOT_R γ v
        D (viewS, voleSample (fun j => toDelta pow2 (γ j)) v delta)) =
      ProbComp.eval (OracleComp.pi fSim >>= K) := by
    simp only [revGilboaSenderSim, fSim, revGilboaSendBlockSim, K, voleSample, pmf_norm,
      ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
    refine congrArg _ (funext fun v => PMF.bind_congr_on_support _ _ _ fun chosen hc => ?_)
    have hv : revGilboaComputeV chosen = v := funext fun j => by
      simpa only [revGilboaComputeV, neg_neg] using
        congrArg Neg.neg (ProbComp.sum_sampleAdditiveShares (-v j)
          ((ProbComp.mem_support_pi_iff _ chosen).mp hc j))
    rw [hv]
  rw [hL, hR]
  refine (Game.advantage_pi_le_sum fReal fSim K).trans (Finset.sum_le_sum fun j _ => ?_)
  have hSimEq : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (simOT_R (γ j) (fun i => otMul2BasisPairs pow2 delta rj i (γ j i)) >>=
          fun trR => revGilboaToOTRecvDist pow2 ot simOT_R delta γ D j rj
            (fun i => otMul2BasisPairs pow2 delta rj i (γ j i), trR)) := by
    let F_cont : (Fin d → F) × F → PMF Bool := fun p =>
      (ProbComp.eval (simOT_R (γ j) p.1)).bind fun trR =>
        ProbComp.eval (Game.piSlotDistinguisher fReal fSim K j
          ⟨p.1, trR, toDelta pow2 (γ j) * delta - p.2⟩)
    have hL' : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
        ((ProbComp.eval (ProbComp.uniform F)).bind fun s =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares d s)).map fun ck => (ck, s)).bind
            F_cont := by
      simp only [fSim, revGilboaSendBlockSim, F_cont, pmf_norm, ProbComp.eval_uniform]
      relabel_uniform (Equiv.neg F) with vk
      simp only [Equiv.neg_apply, neg_neg, sub_eq_add_neg]
    rw [hL', ← ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares d (G := F)]
    simp only [ProbComp.eval_uniform, pmf_norm, F_cont, revGilboaToOTRecvDist]
    symm
    relabel_uniform (otMul2BasisMaskEquiv pow2 delta (γ j)) with rj
    have hsum : toDelta pow2 (γ j) * delta -
        ∑ i : Fin d, otMul2BasisMaskEquiv pow2 delta (γ j) rj i = ∑ i : Fin d, rj i := by
      have hm := otMul2Basis_share0_maskEquiv pow2 delta (γ j) rj
      rw [← toDelta, mul_comm] at hm; linear_combination -hm
    rw [hsum]; rfl
  have hRealEq : ProbComp.eval (fReal j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (ot.exec (otMul2BasisPairs pow2 delta rj) (γ j) >>= fun res =>
          revGilboaToOTRecvDist pow2 ot simOT_R delta γ D j rj
            (res.chosen, res.receiverTranscript)) := by
    simp only [fReal, fSim, K, revGilboaSendBlockReal, revGilboaToOTRecvDist, pmf_norm,
      ProbComp.eval_uniform]
  rw [hRealEq, hSimEq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

end ReverseGilboaProofs

/-! ## 4. Strict-PPT Efficiency Certificates for All Five Reductions -/

section EfficiencyCertificates

open Turing.MultiTapeTM

noncomputable section Encodings

variable {F Seed TrS TrR : Type}

/-- Framed encoding of `VOLECorrelation F t`. -/
enc_structure encVOLECorrelation (t : ℕ) (eF : F ↪ List Bool) : VOLECorrelation F t where
  u : (encFinFn t eF), v : (encFinFn t eF), delta : eF, w : (encFinFn t eF)

/-- Framed encoding of `GilboaSenderView d t F Seed TrS`. -/
enc_structure encGilboaSenderView (d : ℕ) (t : ℕ) (eF : F ↪ List Bool) (eSeed : Seed ↪ List Bool)
    (eTrS : TrS ↪ List Bool) : GilboaSenderView d t F Seed TrS where
  u : (encFinFn t eF), otPairs : (encFinFn d (encPi (Index := Bool) eSeed)), trOT : eTrS,
  v : (encFinFn t eF)

/-- Framed encoding of `GilboaReceiverView d t F Seed TrR`. -/
enc_structure encGilboaReceiverView (d : ℕ) (t : ℕ) (eF : F ↪ List Bool) (eSeed : Seed ↪ List Bool)
    (eTrR : TrR ↪ List Bool) : GilboaReceiverView d t F Seed TrR where
  deltaBits : (encFinFn d encBool), otChosen : (encFinFn d eSeed), trOT : eTrR,
  cw : (encFinFn d (encFinFn t eF)), w : (encFinFn t eF)

/-- Framed encoding of `RevGilboaReceiverView d t F TrS`. -/
enc_structure encRevGilboaReceiverView (d : ℕ) (t : ℕ) (eF : F ↪ List Bool)
    (eTrS : TrS ↪ List Bool) : RevGilboaReceiverView d t F TrS where
  delta : eF, masks : (encFinFn t (encFinFn d eF)), trOT : (encFinFn t eTrS), w : (encFinFn t eF)

/-- Framed encoding of `RevGilboaSenderView d t F TrR`. -/
enc_structure encRevGilboaSenderView (d : ℕ) (t : ℕ) (eF : F ↪ List Bool) (eTrR : TrR ↪ List Bool) :
    RevGilboaSenderView d t F TrR where
  uBits : (encFinFn t (encFinFn d encBool)), otChosen : (encFinFn t (encFinFn d eF)),
  trOT : (encFinFn t eTrR), v : (encFinFn t eF)

private enc_structure encRevGilboaRecvBlock (d : ℕ) (eF : F ↪ List Bool) (eTrS : TrS ↪ List Bool) :
    RevGilboaRecvBlock d F TrS where
  masks : (encFinFn d eF), trOT : eTrS, shareV : eF

private enc_structure encRevGilboaSendBlock (d : ℕ) (eF : F ↪ List Bool) (eTrR : TrR ↪ List Bool) :
    RevGilboaSendBlock d F TrR where
  chosen : (encFinFn d eF), trOT : eTrR, shareW : eF

end Encodings

private theorem computableInPolyTime_finSum {α F : Type} [AddCommMonoid F]
    {eIn : α ↪ List Bool} {eF : F ↪ List Bool}
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF) :
    ∀ {n : ℕ} {f : α → Fin n → F},
      (∀ i, ComputableInPolyTime (fun a => f a i) eIn eF) →
      ComputableInPolyTime (fun a => ∑ i : Fin n, f a i) eIn eF
  | 0, _, _ => by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
        ComputableInPolyTime.const (encIn := eIn) (encOut := eF) (0 : F)
  | _ + 1, f, hf => by
      have htl := computableInPolyTime_finSum hadd (fun i => hf i.succ)
      simpa only [Fin.sum_univ_succ, Function.comp_def] using
        hadd.comp (ComputableInPolyTime.pair (hf 0) htl)

private theorem isPPTOn_uniformFinFn {β : Type} [Fintype β] [Nonempty β]
    {eB : β ↪ List Bool} (n : ℕ)
    (huni : IsPPTOn encUnit eB (fun _ : Unit => ProbComp.uniform β)) :
    IsPPTOn encUnit (encFinFn n eB) (fun _ : Unit => ProbComp.uniform (Fin n → β)) :=
  (IsPPTOn.pi (fun _ : Fin n => huni)).congr fun _ => by
    simp only [ProbComp.eval_pi_uniform, ProbComp.eval_uniform]

private theorem polyAdd {α F : Type} [Add F] {eIn : α ↪ List Bool} {eF : F ↪ List Bool}
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    {f g : α → F} (hf : ComputableInPolyTime f eIn eF) (hg : ComputableInPolyTime g eIn eF) :
    ComputableInPolyTime (fun x => f x + g x) eIn eF :=
  hadd.comp (hf.pair hg)

private theorem polySub {α F : Type} [Sub F] {eIn : α ↪ List Bool} {eF : F ↪ List Bool}
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF)
    {f g : α → F} (hf : ComputableInPolyTime f eIn eF) (hg : ComputableInPolyTime g eIn eF) :
    ComputableInPolyTime (fun x => f x - g x) eIn eF :=
  hsub.comp (hf.pair hg)

private theorem isPPTOn_sampleAdditiveShares {F : Type} [AddCommGroup F] [Fintype F]
    {eF : F ↪ List Bool} (m : ℕ)
    (huni : IsPPTOn encUnit eF (fun _ : Unit => ProbComp.uniform F))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF) :
    IsPPTOn eF (encFinFn m eF) (ProbComp.sampleAdditiveShares m) := by
  have h1 := (isPPTOn_uniformFinFn (m - 1) huni).preprocess
    (ComputableInPolyTime.const (encIn := eF) ())
  have hsum : ComputableInPolyTime (fun p : F × (Fin (m - 1) → F) => ∑ j : Fin (m - 1), p.2 j)
      (encProd eF (encFinFn (m - 1) eF)) eF :=
    computableInPolyTime_finSum hadd fun j =>
      (ComputableInPolyTime.finFn_apply eF j).comp (by realize_ppt)
  have hcomp : ComputableInPolyTime
      (fun p : F × (Fin (m - 1) → F) => ProbComp.completeShares m p.1 p.2)
      (encProd eF (encFinFn (m - 1) eF)) (encFinFn m eF) :=
    ComputableInPolyTime.finFn fun i => by
      dsimp only [ProbComp.completeShares]
      split_ifs with hi
      · exact (ComputableInPolyTime.finFn_apply eF ⟨i.val, hi⟩).comp (by realize_ppt)
      · exact polySub hsub (by realize_ppt) hsum
  exact (h1.map_pair hcomp).congr fun _ => by
    simp only [ProbComp.sampleAdditiveShares, pmf_norm, PMF.map]

private theorem computableInPolyTime_gilboaComputeV {α F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    {eIn : α ↪ List Bool} {eF : F ↪ List Bool} {eSeed : Seed ↪ List Bool}
    (G : PRG.Generator Seed (Fin t → F))
    (hG : ComputableInPolyTime G eSeed (encFinFn t eF))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    {k : α → Fin d → Bool → Seed}
    (hk : ComputableInPolyTime k eIn (encFinFn d (encPi eSeed))) :
    ComputableInPolyTime (fun a => gilboaComputeV G (k a)) eIn (encFinFn t eF) :=
  ComputableInPolyTime.finFn fun j => computableInPolyTime_finSum hadd fun i => by
    have hk' := (ComputableInPolyTime.pi_apply eSeed false).comp
      ((ComputableInPolyTime.finFn_apply (encPi eSeed) i).comp hk)
    exact (ComputableInPolyTime.finFn_apply eF j).comp (by realize_ppt)

private theorem computableInPolyTime_gilboaComputeW {α F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    {eIn : α ↪ List Bool} {eF : F ↪ List Bool} {eSeed : Seed ↪ List Bool}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool)
    (hG : ComputableInPolyTime G eSeed (encFinFn t eF))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    {chosen : α → Fin d → Seed} {cw : α → Fin d → Fin t → F}
    (hch : ComputableInPolyTime chosen eIn (encFinFn d eSeed))
    (hcw : ComputableInPolyTime cw eIn (encFinFn d (encFinFn t eF))) :
    ComputableInPolyTime (fun a => gilboaComputeW G δ (chosen a) (cw a)) eIn (encFinFn t eF) :=
  ComputableInPolyTime.finFn fun j => computableInPolyTime_finSum hadd fun i => by
    have hgi := (ComputableInPolyTime.finFn_apply eF j).comp
      (hG.comp ((ComputableInPolyTime.finFn_apply eSeed i).comp hch))
    cases hδi : δ i
    · simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
        polyAdd hadd hgi (by realize_ppt)
    · simpa only [↓reduceIte, Function.comp_def] using polyAdd hadd hgi
        ((ComputableInPolyTime.finFn_apply eF j).comp
          ((ComputableInPolyTime.finFn_apply (encFinFn t eF) i).comp hcw))

private theorem computableInPolyTime_gilboaCorrectionWords {α F Seed : Type} [CommRing F] {d t : ℕ}
    {eIn : α ↪ List Bool} {eF : F ↪ List Bool} {eSeed : Seed ↪ List Bool}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (u : Fin t → F)
    (hG : ComputableInPolyTime G eSeed (encFinFn t eF))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    {k : α → Fin d → Bool → Seed}
    (hk : ComputableInPolyTime k eIn (encFinFn d (encPi eSeed))) :
    ComputableInPolyTime (fun a => gilboaCorrectionWords pow2 G (k a) u) eIn
      (encFinFn d (encFinFn t eF)) :=
  ComputableInPolyTime.finFn fun i => ComputableInPolyTime.finFn fun j => by
    have h0 := (ComputableInPolyTime.finFn_apply eF j).comp (hG.comp
      ((ComputableInPolyTime.pi_apply eSeed false).comp
        ((ComputableInPolyTime.finFn_apply (encPi eSeed) i).comp hk)))
    have h1 := (ComputableInPolyTime.finFn_apply eF j).comp (hG.comp
      ((ComputableInPolyTime.pi_apply eSeed true).comp
        ((ComputableInPolyTime.finFn_apply (encPi eSeed) i).comp hk)))
    exact polyAdd hadd (polyAdd hadd h0 h1) (by realize_ppt)

/-- **Strict-PPT efficiency certificate for `gilboaToOTSenderDist`:** uniform in `(k, p)` whenever
`G`, addition in `F`, and `D` are polynomial-time / strict-PPT. -/
theorem isPPTOn_gilboaToOTSenderDist {F Seed TrS : Type} [CommRing F] {d t : ℕ}
    {eF : F ↪ List Bool} {eSeed : Seed ↪ List Bool} {eTrS : TrS ↪ List Bool}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool)
    (hG : ComputableInPolyTime G eSeed (encFinFn t eF))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (hD : IsPPTOn (encProd (encGilboaSenderView d t eF eSeed eTrS) (encVOLECorrelation t eF))
      encBool D) :
    IsPPTOn (encProd (encFinFn d (encPi eSeed)) (encProd eTrS (encFinFn d eSeed))) encBool
      (fun p => gilboaToOTSenderDist pow2 G δ u D p.1 p.2) := by
  let eIn := encProd (encFinFn d (encPi (Index := Bool) eSeed)) (encProd eTrS (encFinFn d eSeed))
  have hk : ComputableInPolyTime (fun p : (Fin d → Bool → Seed) × (TrS × (Fin d → Seed)) => p.1)
      eIn (encFinFn d (encPi eSeed)) := by realize_ppt
  have hv := computableInPolyTime_gilboaComputeV G hG hadd hk
  have hcw := computableInPolyTime_gilboaCorrectionWords pow2 G u hG hadd hk
  have hch : ComputableInPolyTime (fun p : (Fin d → Bool → Seed) × (TrS × (Fin d → Seed)) => p.2.2)
      eIn (encFinFn d eSeed) := by realize_ppt
  have hw := computableInPolyTime_gilboaComputeW G δ hG hadd hch hcw
  have harg : ComputableInPolyTime
      (fun p : (Fin d → Bool → Seed) × (TrS × (Fin d → Seed)) =>
        ((⟨u, p.1, p.2.1, gilboaComputeV G p.1⟩ : GilboaSenderView d t F Seed TrS),
         (⟨u, gilboaComputeV G p.1, toDelta pow2 δ,
            gilboaComputeW G δ p.2.2 (gilboaCorrectionWords pow2 G p.1 u)⟩ :
              VOLECorrelation F t)))
      eIn (encProd (encGilboaSenderView d t eF eSeed eTrS) (encVOLECorrelation t eF)) :=
    ComputableInPolyTime.pair
      (encGilboaSenderView_mk_polyTime d t eF eSeed eTrS (by realize_ppt) hk (by realize_ppt) hv)
      (encVOLECorrelation_mk_polyTime t eF (by realize_ppt) hv (by realize_ppt) hw)
  exact hD.preprocess harg

/-- **Strict-PPT efficiency certificate for `gilboaToOTRecvDist`:** uniform in `(k, p)` whenever
`G`, addition in `F`, and `D` are polynomial-time / strict-PPT. -/
theorem isPPTOn_gilboaToOTRecvDist {F Seed TrR : Type} [CommRing F] {d t : ℕ}
    {eF : F ↪ List Bool} {eSeed : Seed ↪ List Bool} {eTrR : TrR ↪ List Bool}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (hG : ComputableInPolyTime G eSeed (encFinFn t eF))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (hD : IsPPTOn (encProd (encVOLECorrelation t eF) (encGilboaReceiverView d t eF eSeed eTrR))
      encBool D) :
    IsPPTOn (encProd (encFinFn d (encPi eSeed)) (encProd (encFinFn d eSeed) eTrR)) encBool
      (fun p => gilboaToOTRecvDist pow2 G δ u D p.1 p.2) := by
  let eIn := encProd (encFinFn d (encPi (Index := Bool) eSeed)) (encProd (encFinFn d eSeed) eTrR)
  have hk : ComputableInPolyTime (fun p : (Fin d → Bool → Seed) × ((Fin d → Seed) × TrR) => p.1)
      eIn (encFinFn d (encPi eSeed)) := by realize_ppt
  have hv := computableInPolyTime_gilboaComputeV G hG hadd hk
  have hcw := computableInPolyTime_gilboaCorrectionWords pow2 G u hG hadd hk
  have hch : ComputableInPolyTime (fun p : (Fin d → Bool → Seed) × ((Fin d → Seed) × TrR) => p.2.1)
      eIn (encFinFn d eSeed) := by realize_ppt
  have hw := computableInPolyTime_gilboaComputeW G δ hG hadd hch hcw
  have harg : ComputableInPolyTime
      (fun p : (Fin d → Bool → Seed) × ((Fin d → Seed) × TrR) =>
        let cw := gilboaCorrectionWords pow2 G p.1 u
        let w := gilboaComputeW G δ p.2.1 cw
        ((⟨u, gilboaComputeV G p.1, toDelta pow2 δ, w⟩ : VOLECorrelation F t),
         (⟨δ, p.2.1, p.2.2, cw, w⟩ : GilboaReceiverView d t F Seed TrR)))
      eIn (encProd (encVOLECorrelation t eF) (encGilboaReceiverView d t eF eSeed eTrR)) :=
    ComputableInPolyTime.pair
      (encVOLECorrelation_mk_polyTime t eF (by realize_ppt) hv (by realize_ppt) hw)
      (encGilboaReceiverView_mk_polyTime d t eF eSeed eTrR
        (by realize_ppt) hch (by realize_ppt) hcw hw)
  exact hD.preprocess harg

/-- **Strict-PPT efficiency certificate for `gilboaToPRGDist` (and hence `gilboaToPRGAdv`):**
uniform in the challenge vector `v : Fin t → F` whenever `G`, uniform `Seed`/`F` sampling,
`simOT_R`, addition in `F`, and `D` are polynomial-time / strict-PPT. -/
theorem isPPTOn_gilboaToPRGDist {F Seed TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    {eF : F ↪ List Bool} {eSeed : Seed ↪ List Bool} {eTrR : TrR ↪ List Bool}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOT_R : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) (j : Fin d)
    (hG : ComputableInPolyTime G eSeed (encFinFn t eF))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (huniSeed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (huniF : IsPPTOn encUnit eF (fun _ : Unit => ProbComp.uniform F))
    (hsimR : IsPPTOn (encFinFn d eSeed) eTrR (simOT_R δ))
    (hD : IsPPTOn (encProd (encVOLECorrelation t eF) (encGilboaReceiverView d t eF eSeed eTrR))
      encBool D) :
    IsPPTOn (encFinFn t eF) encBool (gilboaToPRGDist pow2 G δ u simOT_R D j) := by
  let eV := encFinFn t eF
  let e1 := encProd eV (encFinFn d eSeed)
  let e2 := encProd e1 eTrR
  let e3 := encProd e2 (encFinFn d eV)
  have h1 := (isPPTOn_uniformFinFn d huniSeed).preprocess
    (ComputableInPolyTime.const (encIn := eV) ())
  have h2 : IsPPTOn e1 eTrR (fun p => simOT_R δ p.2) := hsimR.preprocess (by realize_ppt)
  have hreal : IsPPTOn e2 eV (fun _ => G <$> ProbComp.uniform Seed) :=
    (huniSeed.map hG).preprocess (ComputableInPolyTime.const (encIn := e2) ())
  have hideal : IsPPTOn e2 eV (fun _ => ProbComp.uniform (Fin t → F)) :=
    (isPPTOn_uniformFinFn t huniF).preprocess (ComputableInPolyTime.const (encIn := e2) ())
  have hkAct : ComputableInPolyTime
      (fun p : (((Fin t → F) × (Fin d → Seed)) × TrR) × (Fin d → Fin t → F) => p.1.1.2)
      e3 (encFinFn d eSeed) := by realize_ppt
  have hcw : ComputableInPolyTime
      (fun p : (((Fin t → F) × (Fin d → Seed)) × TrR) × (Fin d → Fin t → F) =>
        fun i k => G (p.1.1.2 i) k + p.2 i k + pow2 i * u k) e3 (encFinFn d eV) :=
    ComputableInPolyTime.finFn fun i => ComputableInPolyTime.finFn fun k => by
      have hg := (ComputableInPolyTime.finFn_apply eF k).comp
        (hG.comp ((ComputableInPolyTime.finFn_apply eSeed i).comp hkAct))
      have ho : ComputableInPolyTime
          (fun p : (((Fin t → F) × (Fin d → Seed)) × TrR) × (Fin d → Fin t → F) => p.2 i k)
          e3 eF :=
        (ComputableInPolyTime.finFn_apply eF k).comp
          ((ComputableInPolyTime.finFn_apply eV i).comp (by realize_ppt))
      exact polyAdd hadd (polyAdd hadd hg ho) (by realize_ppt)
  have hw := computableInPolyTime_gilboaComputeW G δ hG hadd hkAct hcw
  have hvv : ComputableInPolyTime
      (fun p : (((Fin t → F) × (Fin d → Seed)) × TrR) × (Fin d → Fin t → F) =>
        fun k => (gilboaHybOut pow2 G δ u p.1.1.2 p.1.2 p.2).1.v k) e3 eV :=
    ComputableInPolyTime.finFn fun k =>
      polyAdd hadd ((ComputableInPolyTime.finFn_apply eF k).comp hw) (by realize_ppt)
  have hhyb : ComputableInPolyTime
      (fun p : (((Fin t → F) × (Fin d → Seed)) × TrR) × (Fin d → Fin t → F) =>
        gilboaHybOut pow2 G δ u p.1.1.2 p.1.2 p.2)
      e3 (encProd (encVOLECorrelation t eF) (encGilboaReceiverView d t eF eSeed eTrR)) :=
    ComputableInPolyTime.pair
      (encVOLECorrelation_mk_polyTime t eF (by realize_ppt) hvv (by realize_ppt) hw)
      (encGilboaReceiverView_mk_polyTime d t eF eSeed eTrR
        (by realize_ppt) hkAct (by realize_ppt) hcw hw)
  have hx : ComputableInPolyTime
      (fun p : ((Fin t → F) × (Fin d → Seed)) × TrR => p.1.1) e2 eV := by realize_ppt
  have h3 := Game.isPPTOn_piSlotDistinguisher (fun _ => hreal) (fun _ => hideal)
    (hD.preprocess hhyb) hx j
  exact h1.bind_pair (h2.bind_pair h3)

private theorem computableInPolyTime_otMul2BasisPairs {α F : Type} [CommRing F] {d : ℕ}
    {eIn : α ↪ List Bool} {eF : F ↪ List Bool} (pow2 : Fin d → F) (delta : F)
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF)
    {r : α → Fin d → F} (hr : ComputableInPolyTime r eIn (encFinFn d eF)) :
    ComputableInPolyTime (fun a => otMul2BasisPairs pow2 delta (r a)) eIn
      (encFinFn d (encPi eF)) :=
  ComputableInPolyTime.finFn fun i => ComputableInPolyTime.pi fun _ =>
    polySub hsub (by realize_ppt) ((ComputableInPolyTime.finFn_apply eF i).comp hr)

private theorem isPPTOn_revGilboaRealStep {α F TrS TrR β : Type} [CommRing F] [Fintype F]
    {d : ℕ} {eIn : α ↪ List Bool} {eF : F ↪ List Bool} {eTrS : TrS ↪ List Bool}
    {eTrR : TrR ↪ List Bool} {eOut : β ↪ List Bool}
    (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR) (delta : F) (γk : Fin d → Bool)
    (huniF : IsPPTOn encUnit eF (fun _ : Unit => ProbComp.uniform F))
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF)
    (hot : IsPPTOn (encFinFn d (encPi eF)) (encProd eTrS (encProd (encFinFn d eF) eTrR))
      (fun m => (fun r => (r.senderTranscript, r.chosen, r.receiverTranscript)) <$>
        ot.exec m γk))
    {ret : (α × (Fin d → F)) × (TrS × (Fin d → F) × TrR) → β}
    (hret : ComputableInPolyTime ret
      (encProd (encProd eIn (encFinFn d eF)) (encProd eTrS (encProd (encFinFn d eF) eTrR)))
      eOut) :
    IsPPTOn eIn eOut (fun a => do
      let r ← ProbComp.uniform (Fin d → F)
      let res ← ot.exec (otMul2BasisPairs pow2 delta r) γk
      pure (ret ((a, r), (res.senderTranscript, res.chosen, res.receiverTranscript)))) := by
  have h1 := (isPPTOn_uniformFinFn d huniF).preprocess
    (ComputableInPolyTime.const (encIn := eIn) ())
  have h2 := hot.preprocess (computableInPolyTime_otMul2BasisPairs pow2 delta hsub
    (ComputableInPolyTime.snd eIn (encFinFn d eF)))
  exact (h1.bind_pair (h2.map_pair hret)).congr fun _ => by simp only [pmf_norm]

/-- **Strict-PPT efficiency certificate for `revGilboaToOTSenderDist`:** uniform in `(rj, p)`
whenever `ot.exec`, `simOT_S`, uniform `F` sampling, ring `+`/`-`/negation, and `D` are
polynomial-time / strict-PPT. -/
theorem isPPTOn_revGilboaToOTSenderDist {F TrS TrR : Type} [CommRing F] [Fintype F] {d t : ℕ}
    {eF : F ↪ List Bool} {eTrS : TrS ↪ List Bool} {eTrR : TrR ↪ List Bool}
    (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOT_S : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) (j : Fin t)
    (huniF : IsPPTOn encUnit eF (fun _ : Unit => ProbComp.uniform F))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF)
    (hneg : ComputableInPolyTime (fun x : F => -x) eF eF)
    (hot : ∀ k : Fin t, IsPPTOn (encFinFn d (encPi eF))
      (encProd eTrS (encProd (encFinFn d eF) eTrR))
      (fun m => (fun r => (r.senderTranscript, r.chosen, r.receiverTranscript)) <$>
        ot.exec m (γ k)))
    (hsimS : IsPPTOn (encFinFn d (encPi eF)) eTrS simOT_S)
    (hD : IsPPTOn (encProd (encVOLECorrelation t eF) (encRevGilboaReceiverView d t eF eTrS))
      encBool D) :
    IsPPTOn (encProd (encFinFn d eF) (encProd eTrS (encFinFn d eF))) encBool
      (fun p => revGilboaToOTSenderDist pow2 ot simOT_S delta γ D j p.1 p.2) := by
  let eIn := encProd (encFinFn d eF) (encProd eTrS (encFinFn d eF))
  let eBlk := encRevGilboaRecvBlock d eF eTrS
  have hreal (k : Fin t) :
      IsPPTOn eIn eBlk (fun _ => revGilboaRecvBlockReal pow2 ot delta (γ k)) := by
    let eR2 := encProd (encProd eIn (encFinFn d eF)) (encProd eTrS (encProd (encFinFn d eF) eTrR))
    have hnegS : ComputableInPolyTime
        (fun p : (((Fin d → F) × (TrS × (Fin d → F))) × (Fin d → F)) ×
          (TrS × (Fin d → F) × TrR) => -(∑ i : Fin d, p.2.2.1 i)) eR2 eF :=
      hneg.comp (computableInPolyTime_finSum hadd fun i =>
        (ComputableInPolyTime.finFn_apply eF i).comp (by realize_ppt))
    have hret : ComputableInPolyTime
        (fun p : (((Fin d → F) × (TrS × (Fin d → F))) × (Fin d → F)) ×
          (TrS × (Fin d → F) × TrR) =>
          (⟨p.1.2, p.2.1, -(∑ i : Fin d, p.2.2.1 i)⟩ : RevGilboaRecvBlock d F TrS)) eR2 eBlk :=
      encRevGilboaRecvBlock_mk_polyTime d eF eTrS (by realize_ppt) (by realize_ppt) hnegS
    exact isPPTOn_revGilboaRealStep pow2 ot delta (γ k) huniF hsub (hot k) hret
  have hsim (k : Fin t) :
      IsPPTOn eIn eBlk (fun _ => revGilboaRecvBlockSim pow2 simOT_S delta (γ k)) := by
    have h1 := huniF.preprocess (ComputableInPolyTime.const (encIn := eIn) ())
    have h2 := (isPPTOn_sampleAdditiveShares d huniF hadd hsub).preprocess
      (ComputableInPolyTime.snd eIn eF)
    have h3 := hsimS.preprocess (computableInPolyTime_otMul2BasisPairs pow2 delta hsub
      (ComputableInPolyTime.snd (encProd eIn eF) (encFinFn d eF)))
    have hret : ComputableInPolyTime
        (fun p : ((((Fin d → F) × (TrS × (Fin d → F))) × F) × (Fin d → F)) × TrS =>
          (⟨p.1.2, p.2, p.1.1.2 - toDelta pow2 (γ k) * delta⟩ : RevGilboaRecvBlock d F TrS))
        (encProd (encProd (encProd eIn eF) (encFinFn d eF)) eTrS) eBlk :=
      encRevGilboaRecvBlock_mk_polyTime d eF eTrS (by realize_ppt) (by realize_ppt)
        (polySub hsub (by realize_ppt) (by realize_ppt))
    exact h1.bind_pair (h2.bind_pair (h3.map_pair hret))
  have hK : ComputableInPolyTime
      (fun p : ((Fin d → F) × (TrS × (Fin d → F))) × (Fin t → RevGilboaRecvBlock d F TrS) =>
        let r : Fin t → Fin d → F := fun k => (p.2 k).masks
        let w := revGilboaComputeW r
        ((⟨fun k => toDelta pow2 (γ k), fun k => (p.2 k).shareV, delta, w⟩ : VOLECorrelation F t),
         (⟨delta, r, fun k => (p.2 k).trOT, w⟩ : RevGilboaReceiverView d t F TrS)))
      (encProd eIn (encFinFn t eBlk))
      (encProd (encVOLECorrelation t eF) (encRevGilboaReceiverView d t eF eTrS)) := by
    have hblks : ComputableInPolyTime
        (fun p : ((Fin d → F) × (TrS × (Fin d → F))) × (Fin t → RevGilboaRecvBlock d F TrS) =>
          p.2) (encProd eIn (encFinFn t eBlk)) (encFinFn t eBlk) := by realize_ppt
    have hr := ComputableInPolyTime.finFn fun k => encRevGilboaRecvBlock_masks_polyTime d eF eTrS
      ((ComputableInPolyTime.finFn_apply eBlk k).comp hblks)
    have hw := ComputableInPolyTime.finFn fun k => computableInPolyTime_finSum hadd fun i =>
      (ComputableInPolyTime.finFn_apply eF i).comp
        ((ComputableInPolyTime.finFn_apply (encFinFn d eF) k).comp hr)
    have hv := ComputableInPolyTime.finFn fun k => encRevGilboaRecvBlock_shareV_polyTime d eF eTrS
      ((ComputableInPolyTime.finFn_apply eBlk k).comp hblks)
    have htr := ComputableInPolyTime.finFn fun k => encRevGilboaRecvBlock_trOT_polyTime d eF eTrS
      ((ComputableInPolyTime.finFn_apply eBlk k).comp hblks)
    exact ComputableInPolyTime.pair
      (encVOLECorrelation_mk_polyTime t eF (by realize_ppt) hv (by realize_ppt) hw)
      (encRevGilboaReceiverView_mk_polyTime d t eF eTrS (by realize_ppt) hr htr hw)
  have hx : ComputableInPolyTime
      (fun p : (Fin d → F) × (TrS × (Fin d → F)) =>
        (⟨p.1, p.2.1, -(∑ i : Fin d, p.2.2 i)⟩ : RevGilboaRecvBlock d F TrS)) eIn eBlk :=
    encRevGilboaRecvBlock_mk_polyTime d eF eTrS (by realize_ppt) (by realize_ppt)
      (hneg.comp (computableInPolyTime_finSum hadd fun i =>
        (ComputableInPolyTime.finFn_apply eF i).comp (by realize_ppt)))
  exact Game.isPPTOn_piSlotDistinguisher hreal hsim (hD.preprocess hK) hx j

/-- **Strict-PPT efficiency certificate for `revGilboaToOTRecvDist`:** uniform in `(rj, p)`
whenever `ot.exec`, `simOT_R`, uniform `F` sampling, ring `+`/`-`/negation, and `D` are
polynomial-time / strict-PPT. -/
theorem isPPTOn_revGilboaToOTRecvDist {F TrS TrR : Type} [CommRing F] [Fintype F] {d t : ℕ}
    {eF : F ↪ List Bool} {eTrS : TrS ↪ List Bool} {eTrR : TrR ↪ List Bool}
    (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOT_R : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) (j : Fin t)
    (huniF : IsPPTOn encUnit eF (fun _ : Unit => ProbComp.uniform F))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF)
    (hneg : ComputableInPolyTime (fun x : F => -x) eF eF)
    (hot : ∀ k : Fin t, IsPPTOn (encFinFn d (encPi eF))
      (encProd eTrS (encProd (encFinFn d eF) eTrR))
      (fun m => (fun r => (r.senderTranscript, r.chosen, r.receiverTranscript)) <$>
        ot.exec m (γ k)))
    (hsimR : ∀ k : Fin t, IsPPTOn (encFinFn d eF) eTrR (simOT_R (γ k)))
    (hD : IsPPTOn (encProd (encRevGilboaSenderView d t eF eTrR) (encVOLECorrelation t eF))
      encBool D) :
    IsPPTOn (encProd (encFinFn d eF) (encProd (encFinFn d eF) eTrR)) encBool
      (fun p => revGilboaToOTRecvDist pow2 ot simOT_R delta γ D j p.1 p.2) := by
  let eIn := encProd (encFinFn d eF) (encProd (encFinFn d eF) eTrR)
  let eBlk := encRevGilboaSendBlock d eF eTrR
  have hreal (k : Fin t) :
      IsPPTOn eIn eBlk (fun _ => revGilboaSendBlockReal pow2 ot delta (γ k)) := by
    let eR2 := encProd (encProd eIn (encFinFn d eF)) (encProd eTrS (encProd (encFinFn d eF) eTrR))
    have hsumR : ComputableInPolyTime
        (fun p : (((Fin d → F) × ((Fin d → F) × TrR)) × (Fin d → F)) ×
          (TrS × (Fin d → F) × TrR) => ∑ i : Fin d, p.1.2 i) eR2 eF :=
      computableInPolyTime_finSum hadd fun i =>
        (ComputableInPolyTime.finFn_apply eF i).comp (by realize_ppt)
    have hret : ComputableInPolyTime
        (fun p : (((Fin d → F) × ((Fin d → F) × TrR)) × (Fin d → F)) ×
          (TrS × (Fin d → F) × TrR) =>
          (⟨p.2.2.1, p.2.2.2, ∑ i : Fin d, p.1.2 i⟩ : RevGilboaSendBlock d F TrR)) eR2 eBlk :=
      encRevGilboaSendBlock_mk_polyTime d eF eTrR (by realize_ppt) (by realize_ppt) hsumR
    exact isPPTOn_revGilboaRealStep pow2 ot delta (γ k) huniF hsub (hot k) hret
  have hsim (k : Fin t) :
      IsPPTOn eIn eBlk (fun _ => revGilboaSendBlockSim pow2 simOT_R delta (γ k)) := by
    have h1 := huniF.preprocess (ComputableInPolyTime.const (encIn := eIn) ())
    have h2 := (isPPTOn_sampleAdditiveShares d huniF hadd hsub).preprocess
      (hneg.comp (ComputableInPolyTime.snd eIn eF))
    have h3 := (hsimR k).preprocess (ComputableInPolyTime.snd (encProd eIn eF) (encFinFn d eF))
    have hret : ComputableInPolyTime
        (fun p : ((((Fin d → F) × ((Fin d → F) × TrR)) × F) × (Fin d → F)) × TrR =>
          (⟨p.1.2, p.2, toDelta pow2 (γ k) * delta + p.1.1.2⟩ : RevGilboaSendBlock d F TrR))
        (encProd (encProd (encProd eIn eF) (encFinFn d eF)) eTrR) eBlk :=
      encRevGilboaSendBlock_mk_polyTime d eF eTrR (by realize_ppt) (by realize_ppt)
        (polyAdd hadd (by realize_ppt) (by realize_ppt))
    exact h1.bind_pair (h2.bind_pair (h3.map_pair hret))
  have hK : ComputableInPolyTime
      (fun p : ((Fin d → F) × ((Fin d → F) × TrR)) × (Fin t → RevGilboaSendBlock d F TrR) =>
        let chosen : Fin t → Fin d → F := fun k => (p.2 k).chosen
        ((⟨γ, chosen, fun k => (p.2 k).trOT, revGilboaComputeV chosen⟩ :
            RevGilboaSenderView d t F TrR),
         (⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta,
            fun k => (p.2 k).shareW⟩ : VOLECorrelation F t)))
      (encProd eIn (encFinFn t eBlk))
      (encProd (encRevGilboaSenderView d t eF eTrR) (encVOLECorrelation t eF)) := by
    have hblks : ComputableInPolyTime
        (fun p : ((Fin d → F) × ((Fin d → F) × TrR)) × (Fin t → RevGilboaSendBlock d F TrR) =>
          p.2) (encProd eIn (encFinFn t eBlk)) (encFinFn t eBlk) := by realize_ppt
    have hch := ComputableInPolyTime.finFn fun k => encRevGilboaSendBlock_chosen_polyTime d eF eTrR
      ((ComputableInPolyTime.finFn_apply eBlk k).comp hblks)
    have hv := ComputableInPolyTime.finFn fun k => hneg.comp (computableInPolyTime_finSum hadd
      fun i => (ComputableInPolyTime.finFn_apply eF i).comp
        ((ComputableInPolyTime.finFn_apply (encFinFn d eF) k).comp hch))
    have hw := ComputableInPolyTime.finFn fun k => encRevGilboaSendBlock_shareW_polyTime d eF eTrR
      ((ComputableInPolyTime.finFn_apply eBlk k).comp hblks)
    have htr := ComputableInPolyTime.finFn fun k => encRevGilboaSendBlock_trOT_polyTime d eF eTrR
      ((ComputableInPolyTime.finFn_apply eBlk k).comp hblks)
    exact ComputableInPolyTime.pair
      (encRevGilboaSenderView_mk_polyTime d t eF eTrR (by realize_ppt) hch htr hv)
      (encVOLECorrelation_mk_polyTime t eF (by realize_ppt) hv (by realize_ppt) hw)
  have hx : ComputableInPolyTime
      (fun p : (Fin d → F) × ((Fin d → F) × TrR) =>
        (⟨p.2.1, p.2.2, ∑ i : Fin d, p.1 i⟩ : RevGilboaSendBlock d F TrR)) eIn eBlk :=
    encRevGilboaSendBlock_mk_polyTime d eF eTrR (by realize_ppt) (by realize_ppt)
      (computableInPolyTime_finSum hadd fun i =>
        (ComputableInPolyTime.finFn_apply eF i).comp (by realize_ppt))
  exact Game.isPPTOn_piSlotDistinguisher hreal hsim (hD.preprocess hK) hx j

end EfficiencyCertificates

/-! ## 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def witnessIdealOT (d : ℕ) (Msg : Type) : BaseOTScheme d Msg Unit Unit where
  exec m γ := pure ⟨(), fun i => m i (γ i), ()⟩
  failProb := 0
  correct _ _ := by
    simp only [ProbComp.eval_pure, PMF.pure_map, ENNReal.coe_zero]
    exact CloseTo.refl _

private noncomputable def witnessFailOT {d : ℕ} {R : Type} [AddMonoidWithOne R] :
    BaseOTScheme d R Unit Unit where
  exec m γ := do
    let b ← ProbComp.uniform (ZMod 4)
    return ⟨(), fun i => if b = 0 ∧ i.val = 0 then m i (γ i) + 1 else m i (γ i), ()⟩
  failProb := 1 / 4
  correct m γ := by
    rw [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    simp only [ProbComp.eval_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete Forward-Gilboa witness over `ZMod 2` exercising `BitDecomp`, a genuinely failing
`BaseOTScheme` (`0 < badProb ≤ 1 / 4`), exact correctness, sender/receiver comparison bounds
(including `d = 2` with two active bits and `Δ = 1 ≠ 0`), uniform-`Δ` bound `≤ 1 / 2`, and the
all-false lower bound `≥ 1 / 2`. -/
private example :
    let bd2 : BitDecomp (ZMod 2) 1 :=
      { pow2 := fun _ => 1
        bits := fun x _ => match x with | ⟨0, _⟩ => false | ⟨1, _⟩ => true
        sum_bits := fun x => by
          fin_cases x <;> simp only [toDelta, Fin.sum_univ_one] <;> rfl }
    let GId : PRG.Generator (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⟨id⟩
    let GExp : PRG.Generator (ZMod 2) (Fin 2 → ZMod 2) := ⟨fun s _ => s⟩
    let otId := witnessIdealOT 1 (Fin 2 → ZMod 2)
    let otId2 := witnessIdealOT 2 (Fin 2 → ZMod 2)
    let ot2 := witnessIdealOT 1 (ZMod 2)
    let otFail1 : BaseOTScheme 1 (ZMod 2) Unit Unit := witnessFailOT
    let pow2d : Fin 2 → ZMod 2 := ![1, 0]
    let badProb := (ProbComp.eval
      (gilboaBaseVoleExec bd2.pow2 GExp otFail1 (fun _ => true) 1)).toOuterMeasure
      {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
    toDelta pow2d (fun _ => true) = 1 ∧
    (∀ out ∈ (ProbComp.eval (gilboaBaseVoleExec bd2.pow2 GExp ot2 (fun _ => true) 1)).support,
        out.corr.Valid) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec bd2.pow2 GId otId (fun _ => true) 1
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim GId (fun _ => pure ()) 1
          D (viewS, voleSample 1 viewS.v (toDelta bd2.pow2 (fun _ => true)))) = 0) ∧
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
  have hotIdR : ∀ k γj D', otId.corruptReceiverAdvantage (fun _ _ => pure ()) k γj D' = 0 :=
    fun _ _ _ => by simp [otId, witnessIdealOT, BaseOTScheme.corruptReceiverAdvantage]
  have hotId2R : ∀ k γj D', otId2.corruptReceiverAdvantage (fun _ _ => pure ()) k γj D' = 0 :=
    fun _ _ _ => by simp [otId2, witnessIdealOT, BaseOTScheme.corruptReceiverAdvantage]
  refine ⟨⟨?_, gilboaBaseVole_correct_prob bd2.pow2 GExp otFail1 (fun _ => true) 1⟩, by decide,
    fun out hout => gilboaBaseVole_correct bd2.pow2 GExp ot2 rfl _ 1 hout,
    fun D => ?_, fun D => ?_, fun D => ?_, fun simR => ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    refine ⟨⟨⟨1, 0, toDelta bd2.pow2 (fun _ => true), 0⟩,
        ⟨1, 0, (), 0⟩, ⟨fun _ => true, fun _ => 1, (), 1, 0⟩⟩, ?_, ?_⟩
    · simp only [gilboaBaseVoleExec, otFail1, witnessFailOT, bd2, GExp, pmf_norm,
        ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        PMF.mem_support_uniformOfFintype]
      refine ⟨fun _ _ => 0, trivial, 0, trivial, ?_⟩
      ext <;> decide +revert
    · intro hv; have h0 := hv 0; revert h0; decide
  · have h := gilboaBaseVole_corruptSenderAdvantage_le bd2.pow2 GId otId (fun _ => pure ())
      (fun _ => true) 1 D
    exact le_antisymm
      (by simpa [otId, witnessIdealOT, BaseOTScheme.corruptSenderAdvantage] using h) zero_le
  · have h := gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true pow2d GId otId2
      (fun _ _ => pure ()) (fun _ => true) ⟨0, rfl⟩ 1 D
    simp only [hotId2R, hGId, NNReal.coe_zero, Finset.sum_const_zero, zero_div, add_zero] at h
    exact le_antisymm (by exact_mod_cast h) zero_le
  · have h := gilboaBaseVole_corruptReceiverAdvantage_uniform_delta_le bd2 GId otId
      (fun _ _ => pure ()) 1 D
    simp only [hotIdR, hGId, NNReal.coe_zero, Finset.sum_const_zero, zero_div, add_zero, ite_self,
      zero_add, ZMod.card, Nat.cast_ofNat] at h
    rw [← NNReal.coe_le_coe]; simpa [one_div] using h
  · have h := gilboaBaseVole_allFalse_lower_bound bd2.pow2 GExp ot2 1 simR
    have hcard : (1 : ℝ≥0) - ((Fintype.card (ZMod 2) : ℝ≥0) ^ 1 /
        (Fintype.card (ZMod 2) : ℝ≥0) ^ 2) = 1 / 2 := by
      rw [ZMod.card]; apply NNReal.coe_injective; rw [NNReal.coe_sub (by norm_num)]
      push_cast; norm_num
    exact hcard ▸ h

/-- Concrete Reverse-Gilboa witness over `ZMod 5` exercising a genuinely failing `BaseOTScheme`
(`0 < badProb ≤ 1 / 2` via `revGilboaBaseVole_correct_prob`), exact support correctness,
`revGilboaBaseVole_corruptReceiverAdvantage_le` at `Δ = 0`, and
`revGilboaBaseVole_corruptSenderAdvantage_le` at `Δ = 3` against `VOLE.voleSample`. -/
private example :
    let ot5 := witnessIdealOT 2 (ZMod 5)
    let otFail2 : BaseOTScheme 2 (ZMod 5) Unit Unit := witnessFailOT
    let pow5 : Fin 2 → ZMod 5 := ![1, 2]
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
          let viewR ← revGilboaReceiverSim pow5 (fun _ => pure ()) 0 w
          let u : Fin 2 → ZMod 5 := fun j => toDelta pow5 (γ5 j)
          D (⟨u, fun j => w j - u j * 0, 0, w⟩, viewR)) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec pow5 ot5 3 γ5
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let v ← ProbComp.uniform (Fin 2 → ZMod 5)
          let viewS ← revGilboaSenderSim (fun _ _ => pure ()) γ5 v
          D (viewS, voleSample (fun j => toDelta pow5 (γ5 j)) v 3)) = 0) := by
  intro ot5 otFail2 pow5 γ5 badProb
  refine ⟨⟨?_, (revGilboaBaseVole_correct_prob pow5 otFail2 3 γ5).trans_eq (by
      congr 1; simp only [otFail2, witnessFailOT]; norm_num)⟩,
    fun out hout => revGilboaBaseVole_correct pow5 ot5 rfl 0 γ5 hout,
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
        simp only [otFail2, witnessFailOT, pmf_norm, ProbComp.eval_uniform,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
        exact ⟨0, trivial, by simp [chosen0]⟩
      · ext <;> simp [revGilboaComputeW]
    · intro hv; have h0 := hv 0; revert h0; decide
  · have h := revGilboaBaseVole_corruptReceiverAdvantage_le pow5 ot5 (fun _ => pure ()) 0 γ5 D
    exact le_antisymm
      (by simpa [ot5, witnessIdealOT, BaseOTScheme.corruptSenderAdvantage] using h) zero_le
  · have h := revGilboaBaseVole_corruptSenderAdvantage_le pow5 ot5 (fun _ _ => pure ()) 3 γ5 D
    exact le_antisymm
      (by simpa [ot5, witnessIdealOT, BaseOTScheme.corruptReceiverAdvantage] using h) zero_le

end Witnesses

end Cslib.Crypto.Protocols.VOLE
