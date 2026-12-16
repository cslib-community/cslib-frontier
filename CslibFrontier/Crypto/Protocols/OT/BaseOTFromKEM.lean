/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Basic -- shake: keep

/-!
# Batched 2-Message Base-OT from an Oblivious-Key-Sampling KEM

Constructs a plain-model (no CRS) 2-message Receiver-first `d`-instance 1-out-of-2 Base-OT
(`TwoMsgBaseOTScheme`, defined in `CslibFrontier/Crypto/Protocols/OT/BaseOT.lean`) from a key
encapsulation mechanism with an oblivious public-key sampling interface (`ObliviousKEM`, extending
`Cslib.Crypto.KEM`), together with direct `IsPPTOn` efficiency certificates for both hybrid
reductions. This is an original concrete-security formalization grounded in the KEM syntax of
[HofheinzHoevelmannsKiltz2017] (Section 2.2) and inspired by the oblivious-key 2-message OT
paradigm of [PeikertVaikuntanathanWaters2008] (unlike the CRS dual-mode framework of
[PeikertVaikuntanathanWaters2008], `ObliviousKEM` has no common reference string); it does not
state a numbered result of either paper.

In slot `i : Fin d`, the OT receiver holding choice bit `γ i` generates a real key pair
`(pk, sk) ← kem.keyGen` for branch `γ i` and an oblivious public key `kem.obliviousPk s`
(`s ←$ Seed`) for branch `!γ i`, retaining `(γ, sk, s)` as its declared receiver state `stR`
(the KEM's internal `keyGen` coins are not exposed by `Cslib.Crypto.KEM`, unlike coin-bearing
`MPC.PartyView`). The OT sender encapsulates independently under both public keys and masks its
message pair `m i` additively in an `AddCommGroup Msg`. The receiver decapsulates only its chosen
branch.

* **Correctness (`ObliviousKEM.toTwoMsgBaseOTScheme`):**
  the `d` slots fail jointly with statistical distance at most `d * kem.failProb` (exposed via
  the `@[simp]` projection `toTwoMsgBaseOTScheme_failProb`), via `CloseTo.piFin`. When
  `kem.failProb = 0`, the underlying `Cslib.Crypto.KEM` satisfies `KEM.Correct`
  (`ObliviousKEM.correct_of_failProb_eq_zero`).
* **Corrupted OT-Sender reduction (`ObliviousKEM.corruptSenderAdvantage_toTwoMsgBaseOTScheme_le`):**
  concrete reduction bounding `BaseOTScheme.corruptSenderAdvantage` (against incoming flight `msg1`,
  omitting the sender's locally generated `sendFlight2` coins and reply `msg2`) by
  `d * kem.failProb + ∑ j, kem.obliviousPkAdvantage (kem.senderHybridDist m γ D j)`, paired with
  the strict-PPT certificate `ObliviousKEM.isPPTOn_senderHybridDist`.
* **Corrupted OT-Receiver reduction
  (`ObliviousKEM.corruptReceiverAdvantage_toTwoMsgBaseOTScheme_le`):**
  concrete reduction bounding `BaseOTScheme.corruptReceiverAdvantage` (against a receiver retaining
  the declared state `KemOTReceiverState`, omitting internal `kem.keyGen` coins) by
  `d * kem.failProb + ∑ j, kem.obliviousEncapsAdvantage (kem.recvHybridDist m γ D j)`, paired with
  the strict-PPT certificate `ObliviousKEM.isPPTOn_recvHybridDist`.

## Scope and relation to neighboring modules

* **Downstream consumers and tracking:** Provides a concrete 2-message Base-OT instantiation for
  interactive Base-VOLE and Silent-VOLE / subfield-VOLE protocols tracked under #13167.
  Fixed-parameter concrete reductions are certified here via `IsPPTOn`; uniform asymptotic family
  wrappers over growing security parameters are tracked under #5293 and #13167.
* **Relation to neighboring OT modules:** Complements
  `CslibFrontier/Crypto/Protocols/MPC/BatchOT.lean`,
  `CslibFrontier/Crypto/Protocols/MPC/BatchOT/Sequential.lean`, and concrete DDH-based OT schemes
  in `CslibFrontier/Crypto/Computational/{BellareMicaliOT,ChouOrlandiOT}/` and
  `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.OT.ObliviousKEM`,
  `Cslib.Crypto.Protocols.OT.ObliviousEncapsChallenge`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.obliviousPkAdvantage`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.obliviousEncapsAdvantage`: plain-model KEM interface
  extending `Cslib.Crypto.KEM` with deterministic `obliviousPk : Seed → PK` sampling, its exact-KEM
  bridge `correct_of_failProb_eq_zero`, and its two concrete distinguishing games (the encapsulation
  game gives the distinguisher the sampling seed `s`).
* `Cslib.Crypto.Protocols.OT.KemOTReceiverState`,
  `Cslib.Crypto.Protocols.OT.KemOTRecvSlot`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.toTwoMsgBaseOTScheme` (with `@[simp]` failure-bound
  projection `toTwoMsgBaseOTScheme_failProb`),
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.senderSlotReal`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.senderSlotSim`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.recvSlotReal`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.recvSlotSim`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.packRecvView`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.simOTSender`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.simOTReceiver`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.senderHybridDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.recvHybridDist`: declared receiver state, 2-message
  Base-OT construction, per-slot real/simulated distributions, explicit simulators, and per-slot
  hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.OT.ObliviousKEM.corruptSenderAdvantage_toTwoMsgBaseOTScheme_le`:
  concrete reduction bounding corrupted OT-Sender advantage by
  `d * kem.failProb + ∑ j, obliviousPkAdvantage`.
* `Cslib.Crypto.Protocols.OT.ObliviousKEM.corruptReceiverAdvantage_toTwoMsgBaseOTScheme_le`:
  concrete reduction bounding corrupted OT-Receiver advantage by
  `d * kem.failProb + ∑ j, obliviousEncapsAdvantage`.
* `Cslib.Crypto.Protocols.OT.ObliviousKEM.isPPTOn_senderHybridDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.isPPTOn_recvHybridDist`: direct strict-PPT efficiency
  certificates for both hybrid reductions.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], Section 2.2 (KEM syntax).
* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008], CRYPTO 2008 (background paradigm; plain-model here
  without a CRS, and no numbered theorem correspondence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. Oblivious Public-Key KEM and 2-Message Base-OT Construction -/

section ObliviousKEMSection

/-- A plain-model `Cslib.Crypto.KEM` equipped with an oblivious public-key sampling interface
`obliviousPk : Seed → PK` and decapsulation failure bound `failProb`. -/
structure ObliviousKEM (PK SK Seed CT Msg : Type) extends KEM PK SK CT Msg where
  /-- Deterministic public-key sampling map from a seed `s : Seed`. -/
  obliviousPk : Seed → PK
  /-- Decapsulation failure probability upper bound (`0` for exact KEMs). -/
  failProb : ℝ≥0 := 0
  /-- Decapsulation failure probability over `keyGen` and `encaps` is at most `failProb`. -/
  decapsCorrect :
    (ProbComp.eval do
      let (pk, sk) ← keyGen
      let (ct, key) ← encaps pk
      return (decaps sk ct, some key)).toOuterMeasure {p | p.1 ≠ p.2} ≤ (failProb : ℝ≥0∞)

/-- When an `ObliviousKEM` has `failProb = 0`, its underlying `KEM` satisfies `KEM.Correct`. -/
theorem ObliviousKEM.correct_of_failProb_eq_zero {PK SK Seed CT Msg : Type}
    (kem : ObliviousKEM PK SK Seed CT Msg) (h0 : kem.failProb = 0) : kem.toKEM.Correct := by
  have hzero := kem.decapsCorrect
  rw [h0, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at hzero
  intro keys hkeys ck hck
  by_contra hne
  have hmem : (kem.decaps keys.2 ck.1, some ck.2) ∈ (ProbComp.eval do
      let (pk, sk) ← kem.keyGen
      let (ct, key) ← kem.encaps pk
      return (kem.decaps sk ct, some key)).support := by
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨keys, hkeys, ck, hck, rfl⟩
  exact Set.disjoint_left.mp hzero hmem hne

/-- Challenge tuple for `ObliviousKEM.obliviousEncapsAdvantage`: the oblivious-key sampling seed,
encapsulated ciphertext, and real or uniform candidate key. -/
@[ext] structure ObliviousEncapsChallenge (Seed CT Msg : Type) where
  /-- Seed used to sample `kem.obliviousPk seed`. -/
  seed : Seed
  /-- Ciphertext encapsulated under `kem.obliviousPk seed`. -/
  ct : CT
  /-- Real encapsulated key or fresh uniform element of `Msg`. -/
  key : Msg
  deriving DecidableEq

/-- Distinguishing advantage between a real KEM public key `(keyGen).1` and an oblivious public
key `obliviousPk s` (`s ←$ Seed`), driving OT-Receiver privacy. -/
@[expose] noncomputable def ObliviousKEM.obliviousPkAdvantage {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] (kem : ObliviousKEM PK SK Seed CT Msg)
    (D : PK → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do let (pk, _) ← kem.keyGen; D pk)
    (ProbComp.eval do let s ← ProbComp.uniform Seed; D (kem.obliviousPk s))

/-- Distinguishing advantage of `⟨s, ct, key⟩` from `⟨s, ct, u⟩` for `s ←$ Seed`,
`(ct, key) ← encaps (obliviousPk s)`, and `u ←$ Msg` — certifying encapsulated-key
pseudorandomness on an oblivious public key even given the sampling seed `s` retained in the
semi-honest OT-Receiver's declared state. -/
@[expose] noncomputable def ObliviousKEM.obliviousEncapsAdvantage {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [Fintype Msg] [Nonempty Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg)
    (D : ObliviousEncapsChallenge Seed CT Msg → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let s ← ProbComp.uniform Seed
      let (ct, key) ← kem.encaps (kem.obliviousPk s)
      D ⟨s, ct, key⟩)
    (ProbComp.eval do
      let s ← ProbComp.uniform Seed
      let (ct, _) ← kem.encaps (kem.obliviousPk s)
      let u ← ProbComp.uniform Msg
      D ⟨s, ct, u⟩)

private theorem slot_correct_closeTo {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg) (b : Bool) (msg : Msg) :
    CloseTo
      (ProbComp.eval do
        let kp ← kem.keyGen
        let sFake ← ProbComp.uniform Seed
        let pkPair : Bool → PK := fun b' => if b' = b then kp.1 else kem.obliviousPk sFake
        let e0 ← kem.encaps (pkPair false)
        let e1 ← kem.encaps (pkPair true)
        let chosen := if b then (e1.1, msg + e1.2) else (e0.1, msg + e0.2)
        return chosen.2 - (kem.decaps kp.2 chosen.1).getD 0)
      (PMF.pure msg) (kem.failProb : ℝ≥0∞) := by
  rw [closeTo_pure_iff]
  have hMap :
      (ProbComp.eval do
        let kp ← kem.keyGen
        let sFake ← ProbComp.uniform Seed
        let pkPair : Bool → PK := fun b' => if b' = b then kp.1 else kem.obliviousPk sFake
        let e0 ← kem.encaps (pkPair false)
        let e1 ← kem.encaps (pkPair true)
        let chosen := if b then (e1.1, msg + e1.2) else (e0.1, msg + e0.2)
        return chosen.2 - (kem.decaps kp.2 chosen.1).getD 0) =
      (ProbComp.eval do
        let (pk, sk) ← kem.keyGen
        let (ct, key) ← kem.encaps pk
        return (kem.decaps sk ct, some key)).map fun p => msg + p.2.getD 0 - p.1.getD 0 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const, Option.getD_some]
    · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, Option.getD_some]
      refine congrArg (ProbComp.eval kem.keyGen).bind (funext fun kp => ?_)
      simp only [PMF.bind_const]
  rw [hMap, PMF.toOuterMeasure_map_apply]
  have hSub :
      (fun p : Option Msg × Option Msg => msg + p.2.getD 0 - p.1.getD 0) ⁻¹' {msg}ᶜ ⊆
      {p | p.1 ≠ p.2} := by
    intro p hp heq
    exact hp (by simp [heq])
  exact ((ProbComp.eval _).toOuterMeasure.mono hSub).trans kem.decapsCorrect

/-- Declared OT-Receiver state for the `d`-slot oblivious-KEM Base-OT: choice bits `γ`, real secret
keys for branch `γ i`, and oblivious sampling seeds for branch `!γ i`. Internal `kem.keyGen` coins
are omitted. -/
@[ext] structure KemOTReceiverState (d : ℕ) (SK Seed : Type) where
  /-- Receiver's choice bits `γ`. -/
  choices : Fin d → Bool
  /-- Real KEM secret keys for the chosen branch `γ i`. -/
  sks : Fin d → SK
  /-- Oblivious sampling seeds for the unchosen branch `!γ i`. -/
  fakeSeeds : Fin d → Seed
  deriving DecidableEq

/-- Per-slot OT-Receiver transcript data used in the `d`-slot parallel hybrid for
`ObliviousKEM.toTwoMsgBaseOTScheme`. -/
@[ext] structure KemOTRecvSlot (PK SK Seed CT Msg : Type) where
  /-- Real KEM secret key on the chosen branch. -/
  sk : SK
  /-- Oblivious sampling seed on the unchosen branch. -/
  fakeSeed : Seed
  /-- Per-slot first-flight public-key pair. -/
  msg1Slot : Bool → PK
  /-- Per-slot second-flight ciphertext and masked-message pair. -/
  msg2Slot : Bool → CT × Msg

private theorem eval_pi_twoStep {d : ℕ} {α β γ : Type}
    (p1 : Fin d → ProbComp α) (p2 : (i : Fin d) → α → ProbComp β)
    (fin : (i : Fin d) → α → β → γ) :
    (ProbComp.eval do
      let s ← OracleComp.pi p1
      let e ← OracleComp.pi fun i => p2 i (s i)
      return fun i => fin i (s i) (e i)) =
    ProbComp.eval (OracleComp.pi fun i => do
      let s ← p1 i; let e ← p2 i s; return fin i s e) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_bind p1]
  refine congrArg _ (funext fun a => ?_)
  simpa only [PMF.map, Function.comp_def, bind_pure_comp, pmf_norm] using
    (ProbComp.eval_pi_map (fun i => p2 i (a i)) (fun i b => fin i (a i) b)).symm

private theorem piFin_twoStep_closeTo {d : ℕ} {α β γ : Type}
    (p1 : Fin d → ProbComp α) (p2 : (i : Fin d) → α → ProbComp β)
    (fin : (i : Fin d) → α → β → γ) (target : Fin d → γ) (ε : ℝ≥0)
    (hslot : ∀ i : Fin d, CloseTo
      (ProbComp.eval do let s ← p1 i; let e ← p2 i s; return fin i s e)
      (PMF.pure (target i)) ε) :
    CloseTo
      (ProbComp.eval do
        let s ← OracleComp.pi p1
        let e ← OracleComp.pi fun i => p2 i (s i)
        return fun i => fin i (s i) (e i))
      (PMF.pure target) (((d : ℝ≥0) * ε : ℝ≥0) : ℝ≥0∞) := by
  have hPure : PMF.pure target = PMF.piFin fun i => PMF.pure (target i) := by
    simpa only [ProbComp.eval_pure, ProbComp.eval_pi_pure] using
      ProbComp.eval_pi_eq_piFin (fun i : Fin d => (pure (target i) : ProbComp γ))
  rw [eval_pi_twoStep, ProbComp.eval_pi_eq_piFin, hPure, ENNReal.coe_mul, ENNReal.coe_natCast]
  exact CloseTo.piFin hslot

/-- Instantiate a `d`-slot 2-message Receiver-first Base-OT from an `ObliviousKEM`, sampling an
independent real keypair `(pk, sk)` and oblivious seed `sFake` per slot, retaining declared state
`KemOTReceiverState`, and failing jointly with probability at most `d * kem.failProb`. -/
@[expose] noncomputable def ObliviousKEM.toTwoMsgBaseOTScheme {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg) (d : ℕ) :
    TwoMsgBaseOTScheme d Msg
      (Fin d → Bool → PK)
      (KemOTReceiverState d SK Seed)
      (Fin d → Bool → CT × Msg) where
  recvFlight1 γ := do
    let slots ← OracleComp.pi fun _ : Fin d => do
      let (pk, sk) ← kem.keyGen
      let sFake ← ProbComp.uniform Seed
      return (pk, sk, sFake)
    let msg1 : Fin d → Bool → PK := fun i b =>
      match slots i with
      | (pk, _, sFake) => if b = γ i then pk else kem.obliviousPk sFake
    let stR : KemOTReceiverState d SK Seed :=
      ⟨γ, fun i => match slots i with | (_, sk, _) => sk,
        fun i => match slots i with | (_, _, sFake) => sFake⟩
    return (msg1, stR)
  sendFlight2 m pk := do
    let slots ← OracleComp.pi fun i : Fin d => do
      let (ct0, k0) ← kem.encaps (pk i false)
      let (ct1, k1) ← kem.encaps (pk i true)
      return ((ct0, k0), (ct1, k1))
    return fun i b =>
      match slots i with
      | ((ct0, k0), (ct1, k1)) =>
        if b then (ct1, m i true + k1) else (ct0, m i false + k0)
  recvFinalize stR msg2 i :=
    let (ct, pad) := msg2 i (stR.choices i)
    pad - (kem.decaps (stR.sks i) ct).getD 0
  failProb := (d : ℝ≥0) * kem.failProb
  correct m γ := by
    let p1 : Fin d → ProbComp (PK × SK × Seed) := fun _ => do
      let (pk, sk) ← kem.keyGen; let sFake ← ProbComp.uniform Seed; return (pk, sk, sFake)
    let p2 : (i : Fin d) → PK × SK × Seed → ProbComp ((CT × Msg) × (CT × Msg)) := fun i s => do
      let pkPair : Bool → PK := fun b => if b = γ i then s.1 else kem.obliviousPk s.2.2
      let e0 ← kem.encaps (pkPair false); let e1 ← kem.encaps (pkPair true); return (e0, e1)
    let fin : (i : Fin d) → PK × SK × Seed → (CT × Msg) × (CT × Msg) → Msg := fun i s e =>
      let chosen := if γ i then (e.2.1, m i true + e.2.2) else (e.1.1, m i false + e.1.2)
      chosen.2 - (kem.decaps s.2.1 chosen.1).getD 0
    have hpi := piFin_twoStep_closeTo p1 p2 fin (fun i => m i (γ i)) kem.failProb fun i => by
      cases hγ : γ i <;>
        simpa only [p1, p2, fin, hγ, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] using
          slot_correct_closeTo kem (γ i) (m i (γ i))
    simpa only [p1, p2, fin, pmf_norm] using hpi

/-- Explicit failure probability of `ObliviousKEM.toTwoMsgBaseOTScheme`. -/
@[simp] theorem ObliviousKEM.toTwoMsgBaseOTScheme_failProb {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg) (d : ℕ) :
    (kem.toTwoMsgBaseOTScheme d).failProb = (d : ℝ≥0) * kem.failProb := rfl

/-- Single-slot real OT-Sender view (one real public key at branch `γ`, one oblivious public key
at branch `!γ`). -/
@[expose] noncomputable def ObliviousKEM.senderSlotReal {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] (kem : ObliviousKEM PK SK Seed CT Msg) (γ : Bool) :
    ProbComp (Bool → PK) := do
  let (pk, _) ← kem.keyGen
  let sFake ← ProbComp.uniform Seed
  return fun b => if b = γ then pk else kem.obliviousPk sFake

/-- Single-slot simulated OT-Sender view (two independent oblivious public keys). -/
@[expose] noncomputable def ObliviousKEM.senderSlotSim {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] (kem : ObliviousKEM PK SK Seed CT Msg) :
    ProbComp (Bool → PK) := do
  let s0 ← ProbComp.uniform Seed
  let s1 ← ProbComp.uniform Seed
  return fun b => if b then kem.obliviousPk s1 else kem.obliviousPk s0

/-- Single-slot real OT-Receiver transcript record with both branches encapsulated under the real
and oblivious public keys. -/
@[expose] noncomputable def ObliviousKEM.recvSlotReal {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] (kem : ObliviousKEM PK SK Seed CT Msg)
    (m : Bool → Msg) (γ : Bool) :
    ProbComp (KemOTRecvSlot PK SK Seed CT Msg) := do
  let (pk, sk) ← kem.keyGen
  let (realCT, realKey) ← kem.encaps pk
  let sFake ← ProbComp.uniform Seed
  let (fakeCT, fakeKey) ← kem.encaps (kem.obliviousPk sFake)
  return ⟨sk, sFake,
    fun b => if b = γ then pk else kem.obliviousPk sFake,
    fun b => if b = γ then (realCT, m γ + realKey) else (fakeCT, m (!γ) + fakeKey)⟩

/-- Single-slot simulated OT-Receiver transcript record replacing the unchosen branch's mask with a
fresh uniform element `u ←$ Msg`. -/
@[expose] noncomputable def ObliviousKEM.recvSlotSim {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg) (γ : Bool) (chosen : Msg) :
    ProbComp (KemOTRecvSlot PK SK Seed CT Msg) := do
  let (pk, sk) ← kem.keyGen
  let (realCT, realKey) ← kem.encaps pk
  let sFake ← ProbComp.uniform Seed
  let (fakeCT, _) ← kem.encaps (kem.obliviousPk sFake)
  let u ← ProbComp.uniform Msg
  return ⟨sk, sFake,
    fun b => if b = γ then pk else kem.obliviousPk sFake,
    fun b => if b = γ then (realCT, chosen + realKey) else (fakeCT, u)⟩

/-- Repack per-slot receiver records into a `TwoMsgBaseOTReceiverTranscript`. -/
@[expose] def ObliviousKEM.packRecvView {PK SK Seed CT Msg : Type} {d : ℕ} (γ : Fin d → Bool)
    (slots : Fin d → KemOTRecvSlot PK SK Seed CT Msg) :
    TwoMsgBaseOTReceiverTranscript (Fin d → Bool → PK) (KemOTReceiverState d SK Seed)
      (Fin d → Bool → CT × Msg) :=
  ⟨⟨γ, fun i => (slots i).sk, fun i => (slots i).fakeSeed⟩,
    fun i => (slots i).msg1Slot, fun i => (slots i).msg2Slot⟩

/-- Explicit corrupted OT-Sender simulator: samples two independent oblivious public keys in every
slot (`2 * d` fresh uniform seeds), independent of `γ` and `m`. -/
@[expose] noncomputable def ObliviousKEM.simOTSender {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] (kem : ObliviousKEM PK SK Seed CT Msg) (d : ℕ) :
    ProbComp (Fin d → Bool → PK) :=
  OracleComp.pi fun _ : Fin d => kem.senderSlotSim

/-- Explicit corrupted OT-Receiver simulator: given `(γ, chosen)`, runs `recvSlotSim` independently
in each slot and packs the resulting receiver transcript. -/
@[expose] noncomputable def ObliviousKEM.simOTReceiver {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg) (d : ℕ)
    (γ : Fin d → Bool) (chosen : Fin d → Msg) :
    ProbComp (TwoMsgBaseOTReceiverTranscript (Fin d → Bool → PK) (KemOTReceiverState d SK Seed)
      (Fin d → Bool → CT × Msg)) := do
  let slots ← OracleComp.pi fun i : Fin d => kem.recvSlotSim (γ i) (chosen i)
  return ObliviousKEM.packRecvView γ slots

/-- Explicit per-slot hybrid distinguisher against `kem.obliviousPkAdvantage` for slot `j : Fin d`:
slots `< j` use `senderSlotSim`, slots `> j` use `senderSlotReal`, and slot `j` embeds the
challenge public key `pk` at branch `γ j`. -/
@[expose] noncomputable def ObliviousKEM.senderHybridDist {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] {d : ℕ} (kem : ObliviousKEM PK SK Seed CT Msg)
    (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Bool → PK) × (Fin d → Msg) → ProbComp Bool) (j : Fin d)
    (pk : PK) : ProbComp Bool := do
  let sFake ← ProbComp.uniform Seed
  Game.piSlotDistinguisher (fun i => kem.senderSlotReal (γ i)) (fun _ => kem.senderSlotSim)
    (fun msg1 => D (msg1, fun i => m i (γ i))) j
    (fun b => if b = γ j then pk else kem.obliviousPk sFake)

/-- Explicit per-slot hybrid distinguisher against `kem.obliviousEncapsAdvantage` for slot
`j : Fin d`: slots `< j` use `recvSlotSim`, slots `> j` use `recvSlotReal`, and slot `j` embeds
`chal` on branch `!γ j`. -/
@[expose] noncomputable def ObliviousKEM.recvHybridDist {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg] {d : ℕ}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Msg) × TwoMsgBaseOTReceiverTranscript (Fin d → Bool → PK)
      (KemOTReceiverState d SK Seed) (Fin d → Bool → CT × Msg) → ProbComp Bool)
    (j : Fin d) (chal : ObliviousEncapsChallenge Seed CT Msg) : ProbComp Bool := do
  let (pkJ, skJ) ← kem.keyGen
  let (realCTJ, realKeyJ) ← kem.encaps pkJ
  let slotJ : KemOTRecvSlot PK SK Seed CT Msg :=
    ⟨skJ, chal.seed,
      fun b => if b = γ j then pkJ else kem.obliviousPk chal.seed,
      fun b => if b = γ j then (realCTJ, m j (γ j) + realKeyJ)
        else (chal.ct, m j (!γ j) + chal.key)⟩
  Game.piSlotDistinguisher
    (fun i => kem.recvSlotReal (m i) (γ i))
    (fun i => kem.recvSlotSim (γ i) (m i (γ i)))
    (fun slots => D (fun i => m i (γ i), ObliviousKEM.packRecvView γ slots))
    j slotJ

end ObliviousKEMSection

/-! ## 2. Concrete Semi-Honest Base-OT Reduction Proofs -/

section SecurityProofs

private theorem advantage_replace_chosen_le {d : ℕ} {Msg TrS TrR α : Type}
    (ot : BaseOTScheme d Msg TrS TrR) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (proj : (Fin d → Msg) → BaseOTResult d Msg TrS TrR → α) (D : α → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (ot.exec m γ >>= fun res => D (proj res.chosen res)))
      (ProbComp.eval (ot.exec m γ >>= fun res => D (proj (fun i => m i (γ i)) res))) ≤
      ot.failProb := by
  have hct : CloseTo
      ((ProbComp.eval (ot.exec m γ)).bind fun res => ProbComp.eval (D (proj res.chosen res)))
      ((ProbComp.eval (ot.exec m γ)).bind fun res =>
        ProbComp.eval (D (proj (fun i => m i (γ i)) res)))
      (ot.failProb : ℝ≥0∞) :=
    (Interactive.CloseTo.bind_of_eq_on (ProbComp.eval (ot.exec m γ)) _ _
      {res | res.chosen ≠ fun i => m i (γ i)} fun res _ hgood => by
        simp only [Set.mem_ofPred_eq, not_not] at hgood
        rw [hgood]).mono (ot.toOuterMeasure_chosen_ne_le m γ)
  exact Game.closeTo_iff_advantage_le.mp (by simpa only [ProbComp.eval_bind] using hct)

/-- **Corrupted OT-Sender Concrete Reduction for `ObliviousKEM.toTwoMsgBaseOTScheme`:**
bounds `corruptSenderAdvantage` against `simOTSender` (for the sender view `msg1`, omitting
`sendFlight2` internal coins and reply `msg2`) for every distinguisher `D` by `d * kem.failProb`
plus the sum over slots `j : Fin d` of `kem.obliviousPkAdvantage` on `kem.senderHybridDist`. -/
theorem ObliviousKEM.corruptSenderAdvantage_toTwoMsgBaseOTScheme_le {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] {d : ℕ}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Bool → PK) × (Fin d → Msg) → ProbComp Bool) :
    (kem.toTwoMsgBaseOTScheme d).toBaseOTScheme.corruptSenderAdvantage
        (fun _ => kem.simOTSender d) m γ D ≤
      (d : ℝ≥0) * kem.failProb +
        ∑ j : Fin d, kem.obliviousPkAdvantage (kem.senderHybridDist m γ D j) := by
  let ot := (kem.toTwoMsgBaseOTScheme d).toBaseOTScheme
  let realS : Fin d → ProbComp (Bool → PK) := fun i => kem.senderSlotReal (γ i)
  let idealS : Fin d → ProbComp (Bool → PK) := fun _ => kem.senderSlotSim
  let D' : (Fin d → Bool → PK) → Experiment := fun msg1 => D (msg1, fun i => m i (γ i))
  have hHop0 := advantage_replace_chosen_le ot m γ (fun c res => (res.senderTranscript, c)) D
  have hH0 : ProbComp.eval (ot.exec m γ >>= fun res =>
      D (res.senderTranscript, fun i => m i (γ i))) =
      ProbComp.eval (OracleComp.pi realS >>= D') := by
    simp only [ot, TwoMsgBaseOTScheme.toBaseOTScheme, ObliviousKEM.toTwoMsgBaseOTScheme,
      D', pmf_norm, PMF.bind_const]
    have hm := ProbComp.eval_pi_map
      (fun _ : Fin d => do
        let (pk, sk) ← kem.keyGen
        let sFake ← ProbComp.uniform Seed
        return (pk, sk, sFake))
      (fun i s b => if b = γ i then s.1 else kem.obliviousPk s.2.2)
    have hcongr : ProbComp.eval (OracleComp.pi fun i : Fin d =>
        (fun s : PK × SK × Seed => fun b => if b = γ i then s.1 else kem.obliviousPk s.2.2) <$>
          (do
            let (pk, sk) ← kem.keyGen
            let sFake ← ProbComp.uniform Seed
            return (pk, sk, sFake))) = ProbComp.eval (OracleComp.pi realS) :=
      ProbComp.eval_pi_congr fun _ => by simp only [realS, ObliviousKEM.senderSlotReal, pmf_norm]
    rw [hcongr] at hm
    rw [hm, PMF.bind_map]
    rfl
  have hHyb : Game.advantage (ProbComp.eval (OracleComp.pi realS >>= D'))
      (ProbComp.eval (OracleComp.pi idealS >>= D')) ≤
      ∑ j : Fin d, kem.obliviousPkAdvantage (kem.senderHybridDist m γ D j) := by
    refine (Game.advantage_pi_le_sum realS idealS D').trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hL : ProbComp.eval (realS j >>= Game.piSlotDistinguisher realS idealS D' j) =
        ProbComp.eval (do let (pk, _) ← kem.keyGen; kem.senderHybridDist m γ D j pk) := by
      simp only [realS, idealS, D', ObliviousKEM.senderSlotReal, ObliviousKEM.senderHybridDist,
        pmf_norm]
    have hR : ProbComp.eval (idealS j >>= Game.piSlotDistinguisher realS idealS D' j) =
        ProbComp.eval (do
          let s ← ProbComp.uniform Seed
          kem.senderHybridDist m γ D j (kem.obliviousPk s)) := by
      have hslot : ProbComp.eval (idealS j) = ProbComp.eval (do
          let s ← ProbComp.uniform Seed
          let sFake ← ProbComp.uniform Seed
          return fun b => if b = γ j then kem.obliviousPk s else kem.obliviousPk sFake) := by
        cases hγ : γ j <;> simp only [idealS, ObliviousKEM.senderSlotSim, pmf_norm]
        · refine congrArg _ (funext fun s0 => congrArg _ (funext fun s1 => congrArg PMF.pure ?_))
          funext b
          cases b <;> rfl
        · rw [PMF.bind_comm]
      rw [ProbComp.eval_bind, hslot]
      simp only [ObliviousKEM.senderHybridDist, realS, idealS, D', pmf_norm]
    rw [hL, hR]
    rfl
  unfold BaseOTScheme.corruptSenderAdvantage
  exact (Game.advantage_triangle _ (ProbComp.eval (OracleComp.pi realS >>= D')) _).trans
    (add_le_add (hH0 ▸ hHop0) hHyb)

private theorem recv_real_view_eq {PK SK Seed CT Msg : Type} [Fintype Seed] [Nonempty Seed]
    [AddCommGroup Msg] {d : ℕ} (kem : ObliviousKEM PK SK Seed CT Msg)
    (m : Fin d → Bool → Msg) (γ : Fin d → Bool) :
    (ProbComp.eval do
      let (msg1, stR) ← (kem.toTwoMsgBaseOTScheme d).recvFlight1 γ
      let msg2 ← (kem.toTwoMsgBaseOTScheme d).sendFlight2 m msg1
      return (⟨stR, msg1, msg2⟩ : TwoMsgBaseOTReceiverTranscript (Fin d → Bool → PK)
        (KemOTReceiverState d SK Seed) (Fin d → Bool → CT × Msg))) =
    (ProbComp.eval (OracleComp.pi fun i : Fin d => kem.recvSlotReal (m i) (γ i))).map
      (ObliviousKEM.packRecvView γ) := by
  let p1 : Fin d → ProbComp (PK × SK × Seed) := fun _ => do
    let (pk, sk) ← kem.keyGen; let sFake ← ProbComp.uniform Seed; return (pk, sk, sFake)
  let q2 : (i : Fin d) → PK × SK × Seed → ProbComp ((CT × Msg) × (CT × Msg)) := fun i s => do
    let pkPair : Bool → PK := fun b => if b = γ i then s.1 else kem.obliviousPk s.2.2
    let e0 ← kem.encaps (pkPair false); let e1 ← kem.encaps (pkPair true); return (e0, e1)
  let mkSlot : (i : Fin d) → PK × SK × Seed → (CT × Msg) × (CT × Msg) →
      KemOTRecvSlot PK SK Seed CT Msg := fun i s e =>
    ⟨s.2.1, s.2.2, fun b => if b = γ i then s.1 else kem.obliviousPk s.2.2,
      fun b => if b then (e.2.1, m i true + e.2.2) else (e.1.1, m i false + e.1.2)⟩
  have hslot (i : Fin d) :
      ProbComp.eval (do let s ← p1 i; let e ← q2 i s; return mkSlot i s e) =
      ProbComp.eval (kem.recvSlotReal (m i) (γ i)) := by
    cases hγ : γ i <;> simp only [p1, q2, mkSlot, ObliviousKEM.recvSlotReal, hγ, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, pmf_norm,
      ProbComp.eval_uniform]
    · refine congrArg _ (funext fun kp => ?_)
      pmf_swap with eR sFake
      refine congrArg _ (funext fun eF => congrArg PMF.pure ?_)
      ext <;> first | rfl | (cases ‹Bool› <;> rfl)
    · refine congrArg _ (funext fun kp => ?_)
      simp_rw [PMF.bind_comm (ProbComp.eval (kem.encaps (kem.obliviousPk _)))]
      pmf_swap with e1 sFake
      refine congrArg _ (funext fun e0 => congrArg PMF.pure ?_)
      ext <;> rfl
  rw [← ProbComp.eval_pi_congr hslot, ← eval_pi_twoStep]
  simp only [ObliviousKEM.toTwoMsgBaseOTScheme, ObliviousKEM.packRecvView, p1, q2, mkSlot,
    pmf_norm]

/-- **Corrupted OT-Receiver Concrete Reduction for `ObliviousKEM.toTwoMsgBaseOTScheme`:**
bounds `corruptReceiverAdvantage` against `simOTReceiver` (for the declared receiver state
`KemOTReceiverState`, omitting internal `kem.keyGen` coins) for every distinguisher `D` by
`d * kem.failProb` plus the sum over slots `j : Fin d` of `kem.obliviousEncapsAdvantage` on
`kem.recvHybridDist`. -/
theorem ObliviousKEM.corruptReceiverAdvantage_toTwoMsgBaseOTScheme_le {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg] {d : ℕ}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Msg) × TwoMsgBaseOTReceiverTranscript (Fin d → Bool → PK)
      (KemOTReceiverState d SK Seed) (Fin d → Bool → CT × Msg) → ProbComp Bool) :
    (kem.toTwoMsgBaseOTScheme d).toBaseOTScheme.corruptReceiverAdvantage
        (kem.simOTReceiver d) m γ D ≤
      (d : ℝ≥0) * kem.failProb +
        ∑ j : Fin d, kem.obliviousEncapsAdvantage (kem.recvHybridDist m γ D j) := by
  let ot := (kem.toTwoMsgBaseOTScheme d).toBaseOTScheme
  let realS : Fin d → ProbComp (KemOTRecvSlot PK SK Seed CT Msg) :=
    fun i => kem.recvSlotReal (m i) (γ i)
  let idealS : Fin d → ProbComp (KemOTRecvSlot PK SK Seed CT Msg) :=
    fun i => kem.recvSlotSim (γ i) (m i (γ i))
  let D' : (Fin d → KemOTRecvSlot PK SK Seed CT Msg) → Experiment :=
    fun slots => D (fun i => m i (γ i), ObliviousKEM.packRecvView γ slots)
  have hHop0 := advantage_replace_chosen_le ot m γ (fun c res => (c, res.receiverTranscript)) D
  have hH0 : ProbComp.eval (ot.exec m γ >>= fun res =>
      D (fun i => m i (γ i), res.receiverTranscript)) =
      ProbComp.eval (OracleComp.pi realS >>= D') := by
    have h := congrArg (·.bind fun v => ProbComp.eval (D (fun i => m i (γ i), v)))
      (recv_real_view_eq kem m γ)
    simpa only [ot, TwoMsgBaseOTScheme.toBaseOTScheme, realS, D', pmf_norm] using h
  have hHd : ProbComp.eval (OracleComp.pi idealS >>= D') =
      ProbComp.eval (kem.simOTReceiver d γ (fun i => m i (γ i)) >>=
        fun trR => D (fun i => m i (γ i), trR)) := by
    simp only [idealS, D', ObliviousKEM.simOTReceiver, pmf_norm]
  have hHyb : Game.advantage (ProbComp.eval (OracleComp.pi realS >>= D'))
      (ProbComp.eval (OracleComp.pi idealS >>= D')) ≤
      ∑ j : Fin d, kem.obliviousEncapsAdvantage (kem.recvHybridDist m γ D j) := by
    refine (Game.advantage_pi_le_sum realS idealS D').trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hL : ProbComp.eval (realS j >>= Game.piSlotDistinguisher realS idealS D' j) =
        ProbComp.eval (do
          let s ← ProbComp.uniform Seed
          let (ct, key) ← kem.encaps (kem.obliviousPk s)
          kem.recvHybridDist m γ D j ⟨s, ct, key⟩) := by
      simp only [realS, idealS, D', ObliviousKEM.recvSlotReal, ObliviousKEM.recvHybridDist,
        pmf_norm]
      pmf_swap with kp s
      pmf_swap with eR eF
      rfl
    have hR : ProbComp.eval (idealS j >>= Game.piSlotDistinguisher realS idealS D' j) =
        ProbComp.eval (do
          let s ← ProbComp.uniform Seed
          let (ct, _) ← kem.encaps (kem.obliviousPk s)
          let u ← ProbComp.uniform Msg
          kem.recvHybridDist m γ D j ⟨s, ct, u⟩) := by
      have hshift (f : Msg → PMF Bool) :
          (PMF.uniformOfFintype Msg).bind f =
            (PMF.uniformOfFintype Msg).bind fun u => f (m j (!γ j) + u) := by
        relabel_uniform (Equiv.addLeft (m j (!γ j))) with u
      simp only [realS, idealS, D', ObliviousKEM.recvSlotSim, ObliviousKEM.recvHybridDist,
        pmf_norm, ProbComp.eval_uniform]
      conv_lhs => enter [2, kp, 2, eR, 2, s, 2, eF]; rw [hshift]
      pmf_swap with kp s
      pmf_swap with eR eF
      rfl
    rw [hL, hR]
    rfl
  unfold BaseOTScheme.corruptReceiverAdvantage
  rw [← hHd]
  exact (Game.advantage_triangle _ (ProbComp.eval (OracleComp.pi realS >>= D')) _).trans
    (add_le_add (hH0 ▸ hHop0) hHyb)

end SecurityProofs

/-! ## 3. Strict-PPT Efficiency Certificates for Both Hybrid Reductions -/

section EfficiencyCertificates

open Turing.MultiTapeTM

noncomputable section Encodings

variable {PK SK Seed CT Msg Msg1 StR Msg2 : Type}

/-- Framed encoding of `ObliviousEncapsChallenge Seed CT Msg`. -/
enc_structure encObliviousEncapsChallenge (eSeed : Seed ↪ List Bool) (eCT : CT ↪ List Bool)
    (eMsg : Msg ↪ List Bool) : ObliviousEncapsChallenge Seed CT Msg where
  seed : eSeed, ct : eCT, key : eMsg

/-- Framed encoding of `KemOTReceiverState d SK Seed`. -/
enc_structure encKemOTReceiverState (d : ℕ) (eSK : SK ↪ List Bool) (eSeed : Seed ↪ List Bool) :
    KemOTReceiverState d SK Seed where
  choices : (encFinFn d encBool), sks : (encFinFn d eSK), fakeSeeds : (encFinFn d eSeed)

/-- Framed encoding of `TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2`. -/
enc_structure encTwoMsgBaseOTReceiverTranscript (eMsg1 : Msg1 ↪ List Bool) (eStR : StR ↪ List Bool)
    (eMsg2 : Msg2 ↪ List Bool) : TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2 where
  state : eStR, msg1 : eMsg1, msg2 : eMsg2

private enc_structure encKemOTRecvSlot (ePK : PK ↪ List Bool) (eSK : SK ↪ List Bool)
    (eSeed : Seed ↪ List Bool) (eCT : CT ↪ List Bool) (eMsg : Msg ↪ List Bool) :
    KemOTRecvSlot PK SK Seed CT Msg where
  sk : eSK, fakeSeed : eSeed, msg1Slot : (encPi (Index := Bool) ePK),
  msg2Slot : (encPi (Index := Bool) (encProd eCT eMsg))

end Encodings

private theorem polyAdd {α M : Type} [Add M] {eIn : α ↪ List Bool} {eM : M ↪ List Bool}
    (hadd : ComputableInPolyTime (fun p : M × M => p.1 + p.2) (encProd eM eM) eM)
    {f g : α → M} (hf : ComputableInPolyTime f eIn eM) (hg : ComputableInPolyTime g eIn eM) :
    ComputableInPolyTime (fun x => f x + g x) eIn eM :=
  hadd.comp (hf.pair hg)

private theorem isPPTOn_senderSlotReal {PK SK Seed CT Msg α : Type}
    [Fintype Seed] [Nonempty Seed] {eIn : α ↪ List Bool} {ePK : PK ↪ List Bool}
    {eSK : SK ↪ List Bool} {eSeed : Seed ↪ List Bool}
    (kem : ObliviousKEM PK SK Seed CT Msg) (γ : Bool)
    (hkeyGen : IsPPTOn encUnit (encProd ePK eSK) (fun _ : Unit => kem.keyGen))
    (hseed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (hobliv : ComputableInPolyTime kem.obliviousPk eSeed ePK) :
    IsPPTOn eIn (encPi ePK) (fun _ : α => kem.senderSlotReal γ) := by
  have h1 := hkeyGen.preprocess (ComputableInPolyTime.const (encIn := eIn) ())
  have h2 := hseed.preprocess
    (ComputableInPolyTime.const (encIn := encProd eIn (encProd ePK eSK)) ())
  have hret : ComputableInPolyTime
      (fun p : (α × (PK × SK)) × Seed => fun b : Bool =>
        if b = γ then p.1.2.1 else kem.obliviousPk p.2)
      (encProd (encProd eIn (encProd ePK eSK)) eSeed) (encPi ePK) :=
    ComputableInPolyTime.pi fun b => by
      by_cases hb : b = γ <;> simp only [hb, ↓reduceIte] <;> realize_ppt
  exact h1.bind_pair (h2.map_pair hret)

private theorem isPPTOn_senderSlotSim {PK SK Seed CT Msg α : Type}
    [Fintype Seed] [Nonempty Seed] {eIn : α ↪ List Bool} {ePK : PK ↪ List Bool}
    {eSeed : Seed ↪ List Bool} (kem : ObliviousKEM PK SK Seed CT Msg)
    (hseed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (hobliv : ComputableInPolyTime kem.obliviousPk eSeed ePK) :
    IsPPTOn eIn (encPi ePK) (fun _ : α => kem.senderSlotSim) := by
  have h1 := hseed.preprocess (ComputableInPolyTime.const (encIn := eIn) ())
  have h2 := hseed.preprocess (ComputableInPolyTime.const (encIn := encProd eIn eSeed) ())
  have hret : ComputableInPolyTime
      (fun p : (α × Seed) × Seed => fun b : Bool =>
        if b then kem.obliviousPk p.2 else kem.obliviousPk p.1.2)
      (encProd (encProd eIn eSeed) eSeed) (encPi ePK) :=
    ComputableInPolyTime.pi fun b => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> realize_ppt
  exact h1.bind_pair (h2.map_pair hret)

/-- **Strict-PPT efficiency certificate for `ObliviousKEM.senderHybridDist`:** when `kem.keyGen`,
uniform seed sampling, `kem.obliviousPk`, and `D` are strict-PPT / polynomial-time under the given
encodings, `kem.senderHybridDist m γ D j` is uniform strict-PPT on its challenge public key `pk`. -/
theorem ObliviousKEM.isPPTOn_senderHybridDist {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] {d : ℕ}
    {ePK : PK ↪ List Bool} {eSK : SK ↪ List Bool} {eSeed : Seed ↪ List Bool}
    {eMsg : Msg ↪ List Bool}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Bool → PK) × (Fin d → Msg) → ProbComp Bool) (j : Fin d)
    (hkeyGen : IsPPTOn encUnit (encProd ePK eSK) (fun _ : Unit => kem.keyGen))
    (hseed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (hobliv : ComputableInPolyTime kem.obliviousPk eSeed ePK)
    (hD : IsPPTOn (encProd (encFinFn d (encPi ePK)) (encFinFn d eMsg)) encBool D) :
    IsPPTOn ePK encBool (kem.senderHybridDist m γ D j) := by
  have h1 := hseed.preprocess (ComputableInPolyTime.const (encIn := ePK) ())
  have hD' : IsPPTOn (encProd (encProd ePK eSeed) (encFinFn d (encPi ePK))) encBool
      (fun p => D (p.2, fun i => m i (γ i))) :=
    hD.preprocess (by realize_ppt)
  have hx : ComputableInPolyTime
      (fun p : PK × Seed => fun b : Bool => if b = γ j then p.1 else kem.obliviousPk p.2)
      (encProd ePK eSeed) (encPi ePK) :=
    ComputableInPolyTime.pi fun b => by
      by_cases hb : b = γ j <;> simp only [hb, ↓reduceIte] <;> realize_ppt
  have h2 := Game.isPPTOn_piSlotDistinguisher
    (fun i => isPPTOn_senderSlotReal kem (γ i) hkeyGen hseed hobliv)
    (fun _ => isPPTOn_senderSlotSim kem hseed hobliv) hD' hx j
  exact h1.bind_pair h2

private theorem isPPTOn_recvSlotPrefix {PK SK Seed CT Msg α β : Type}
    [Fintype Seed] [Nonempty Seed]
    {eIn : α ↪ List Bool} {ePK : PK ↪ List Bool} {eSK : SK ↪ List Bool}
    {eSeed : Seed ↪ List Bool} {eCT : CT ↪ List Bool} {eMsg : Msg ↪ List Bool}
    {eOut : β ↪ List Bool} (kem : ObliviousKEM PK SK Seed CT Msg)
    (hkeyGen : IsPPTOn encUnit (encProd ePK eSK) (fun _ : Unit => kem.keyGen))
    (hencaps : IsPPTOn ePK (encProd eCT eMsg) kem.encaps)
    (hseed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (hobliv : ComputableInPolyTime kem.obliviousPk eSeed ePK)
    {cont : (((α × (PK × SK)) × (CT × Msg)) × Seed) × (CT × Msg) → ProbComp β}
    (hcont : IsPPTOn
      (encProd (encProd (encProd (encProd eIn (encProd ePK eSK)) (encProd eCT eMsg)) eSeed)
        (encProd eCT eMsg)) eOut cont) :
    IsPPTOn eIn eOut (fun a => do
      let kp ← kem.keyGen
      let eR ← kem.encaps kp.1
      let sF ← ProbComp.uniform Seed
      let eF ← kem.encaps (kem.obliviousPk sF)
      cont ((((a, kp), eR), sF), eF)) := by
  let e1 := encProd eIn (encProd ePK eSK)
  let e2 := encProd e1 (encProd eCT eMsg)
  let e3 := encProd e2 eSeed
  have h1 := hkeyGen.preprocess (ComputableInPolyTime.const (encIn := eIn) ())
  have h2 : IsPPTOn e1 (encProd eCT eMsg) (fun p => kem.encaps p.2.1) :=
    hencaps.preprocess (by realize_ppt)
  have h3 := hseed.preprocess (ComputableInPolyTime.const (encIn := e2) ())
  have h4 : IsPPTOn e3 (encProd eCT eMsg) (fun p => kem.encaps (kem.obliviousPk p.2)) :=
    hencaps.preprocess (by realize_ppt)
  exact h1.bind_pair (h2.bind_pair (h3.bind_pair (h4.bind_pair hcont)))

private theorem isPPTOn_recvSlotReal {PK SK Seed CT Msg α : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg]
    {eIn : α ↪ List Bool} {ePK : PK ↪ List Bool} {eSK : SK ↪ List Bool}
    {eSeed : Seed ↪ List Bool} {eCT : CT ↪ List Bool} {eMsg : Msg ↪ List Bool}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Bool → Msg) (γ : Bool)
    (hkeyGen : IsPPTOn encUnit (encProd ePK eSK) (fun _ : Unit => kem.keyGen))
    (hencaps : IsPPTOn ePK (encProd eCT eMsg) kem.encaps)
    (hseed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (hobliv : ComputableInPolyTime kem.obliviousPk eSeed ePK)
    (hadd : ComputableInPolyTime (fun p : Msg × Msg => p.1 + p.2) (encProd eMsg eMsg) eMsg) :
    IsPPTOn eIn (encKemOTRecvSlot ePK eSK eSeed eCT eMsg) (fun _ : α => kem.recvSlotReal m γ) := by
  let e4 := encProd (encProd (encProd (encProd eIn (encProd ePK eSK)) (encProd eCT eMsg)) eSeed)
    (encProd eCT eMsg)
  have hm1 : ComputableInPolyTime
      (fun p : (((α × (PK × SK)) × (CT × Msg)) × Seed) × (CT × Msg) =>
        fun b : Bool => if b = γ then p.1.1.1.2.1 else kem.obliviousPk p.1.2)
      e4 (encPi ePK) :=
    ComputableInPolyTime.pi fun b => by
      by_cases hb : b = γ <;> simp only [hb, ↓reduceIte] <;> realize_ppt
  have hm2 : ComputableInPolyTime
      (fun p : (((α × (PK × SK)) × (CT × Msg)) × Seed) × (CT × Msg) =>
        fun b : Bool => if b = γ then (p.1.1.2.1, m γ + p.1.1.2.2)
          else (p.2.1, m (!γ) + p.2.2))
      e4 (encPi (encProd eCT eMsg)) :=
    ComputableInPolyTime.pi fun b => by
      by_cases hb : b = γ <;> simp only [hb, ↓reduceIte] <;>
        exact ComputableInPolyTime.pair (by realize_ppt)
          (polyAdd hadd (by realize_ppt) (by realize_ppt))
  have hret : ComputableInPolyTime
      (fun p : (((α × (PK × SK)) × (CT × Msg)) × Seed) × (CT × Msg) =>
        (⟨p.1.1.1.2.2, p.1.2,
          fun b => if b = γ then p.1.1.1.2.1 else kem.obliviousPk p.1.2,
          fun b => if b = γ then (p.1.1.2.1, m γ + p.1.1.2.2)
            else (p.2.1, m (!γ) + p.2.2)⟩ : KemOTRecvSlot PK SK Seed CT Msg))
      e4 (encKemOTRecvSlot ePK eSK eSeed eCT eMsg) :=
    encKemOTRecvSlot_mk_polyTime ePK eSK eSeed eCT eMsg (by realize_ppt) (by realize_ppt) hm1 hm2
  exact isPPTOn_recvSlotPrefix kem hkeyGen hencaps hseed hobliv hret.isPPTOn

private theorem isPPTOn_recvSlotSim {PK SK Seed CT Msg α : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg]
    {eIn : α ↪ List Bool} {ePK : PK ↪ List Bool} {eSK : SK ↪ List Bool}
    {eSeed : Seed ↪ List Bool} {eCT : CT ↪ List Bool} {eMsg : Msg ↪ List Bool}
    (kem : ObliviousKEM PK SK Seed CT Msg) (γ : Bool) (chosen : Msg)
    (hkeyGen : IsPPTOn encUnit (encProd ePK eSK) (fun _ : Unit => kem.keyGen))
    (hencaps : IsPPTOn ePK (encProd eCT eMsg) kem.encaps)
    (hseed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (hmsg : IsPPTOn encUnit eMsg (fun _ : Unit => ProbComp.uniform Msg))
    (hobliv : ComputableInPolyTime kem.obliviousPk eSeed ePK)
    (hadd : ComputableInPolyTime (fun p : Msg × Msg => p.1 + p.2) (encProd eMsg eMsg) eMsg) :
    IsPPTOn eIn (encKemOTRecvSlot ePK eSK eSeed eCT eMsg)
      (fun _ : α => kem.recvSlotSim γ chosen) := by
  let e4 := encProd (encProd (encProd (encProd eIn (encProd ePK eSK)) (encProd eCT eMsg)) eSeed)
    (encProd eCT eMsg)
  let e5 := encProd e4 eMsg
  have h5 := hmsg.preprocess (ComputableInPolyTime.const (encIn := e4) ())
  have hm1 : ComputableInPolyTime
      (fun p : ((((α × (PK × SK)) × (CT × Msg)) × Seed) × (CT × Msg)) × Msg =>
        fun b : Bool => if b = γ then p.1.1.1.1.2.1 else kem.obliviousPk p.1.1.2)
      e5 (encPi ePK) :=
    ComputableInPolyTime.pi fun b => by
      by_cases hb : b = γ <;> simp only [hb, ↓reduceIte] <;> realize_ppt
  have hm2 : ComputableInPolyTime
      (fun p : ((((α × (PK × SK)) × (CT × Msg)) × Seed) × (CT × Msg)) × Msg =>
        fun b : Bool => if b = γ then (p.1.1.1.2.1, chosen + p.1.1.1.2.2) else (p.1.2.1, p.2))
      e5 (encPi (encProd eCT eMsg)) :=
    ComputableInPolyTime.pi fun b => by
      by_cases hb : b = γ
      · simp only [hb, ↓reduceIte]
        exact ComputableInPolyTime.pair (by realize_ppt)
          (polyAdd hadd (by realize_ppt) (by realize_ppt))
      · simp only [hb, ↓reduceIte]; realize_ppt
  have hret : ComputableInPolyTime
      (fun p : ((((α × (PK × SK)) × (CT × Msg)) × Seed) × (CT × Msg)) × Msg =>
        (⟨p.1.1.1.1.2.2, p.1.1.2,
          fun b => if b = γ then p.1.1.1.1.2.1 else kem.obliviousPk p.1.1.2,
          fun b => if b = γ then (p.1.1.1.2.1, chosen + p.1.1.1.2.2)
            else (p.1.2.1, p.2)⟩ : KemOTRecvSlot PK SK Seed CT Msg))
      e5 (encKemOTRecvSlot ePK eSK eSeed eCT eMsg) :=
    encKemOTRecvSlot_mk_polyTime ePK eSK eSeed eCT eMsg (by realize_ppt) (by realize_ppt) hm1 hm2
  exact isPPTOn_recvSlotPrefix kem hkeyGen hencaps hseed hobliv (h5.map_pair hret)

/-- **Strict-PPT efficiency certificate for `ObliviousKEM.recvHybridDist`:** whenever `kem.keyGen`,
`kem.encaps`, uniform `Seed`/`Msg` sampling, `kem.obliviousPk`, group addition on `Msg`, and `D`
are strict-PPT / polynomial-time under the given encodings, `kem.recvHybridDist m γ D j` is uniform
strict-PPT on its challenge `ObliviousEncapsChallenge Seed CT Msg`. -/
theorem ObliviousKEM.isPPTOn_recvHybridDist {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg] {d : ℕ}
    {ePK : PK ↪ List Bool} {eSK : SK ↪ List Bool} {eSeed : Seed ↪ List Bool}
    {eCT : CT ↪ List Bool} {eMsg : Msg ↪ List Bool}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Msg) × TwoMsgBaseOTReceiverTranscript (Fin d → Bool → PK)
      (KemOTReceiverState d SK Seed) (Fin d → Bool → CT × Msg) → ProbComp Bool)
    (j : Fin d)
    (hkeyGen : IsPPTOn encUnit (encProd ePK eSK) (fun _ : Unit => kem.keyGen))
    (hencaps : IsPPTOn ePK (encProd eCT eMsg) kem.encaps)
    (hseed : IsPPTOn encUnit eSeed (fun _ : Unit => ProbComp.uniform Seed))
    (hmsg : IsPPTOn encUnit eMsg (fun _ : Unit => ProbComp.uniform Msg))
    (hobliv : ComputableInPolyTime kem.obliviousPk eSeed ePK)
    (hadd : ComputableInPolyTime (fun p : Msg × Msg => p.1 + p.2) (encProd eMsg eMsg) eMsg)
    (hD : IsPPTOn (encProd (encFinFn d eMsg) (encTwoMsgBaseOTReceiverTranscript
      (encFinFn d (encPi ePK)) (encKemOTReceiverState d eSK eSeed)
      (encFinFn d (encPi (encProd eCT eMsg))))) encBool D) :
    IsPPTOn (encObliviousEncapsChallenge eSeed eCT eMsg) encBool (kem.recvHybridDist m γ D j) := by
  let eC := encObliviousEncapsChallenge eSeed eCT eMsg
  let e1 := encProd eC (encProd ePK eSK)
  let e2 := encProd e1 (encProd eCT eMsg)
  let eSlot := encKemOTRecvSlot ePK eSK eSeed eCT eMsg
  have h1 := hkeyGen.preprocess (ComputableInPolyTime.const (encIn := eC) ())
  have h2 : IsPPTOn e1 (encProd eCT eMsg) (fun p => kem.encaps p.2.1) :=
    hencaps.preprocess (by realize_ppt)
  have hpack : ComputableInPolyTime (ObliviousKEM.packRecvView (PK := PK) (SK := SK) (Seed := Seed)
      (CT := CT) (Msg := Msg) γ)
      (encFinFn d eSlot)
      (encTwoMsgBaseOTReceiverTranscript (encFinFn d (encPi ePK))
        (encKemOTReceiverState d eSK eSeed) (encFinFn d (encPi (encProd eCT eMsg)))) :=
    encTwoMsgBaseOTReceiverTranscript_mk_polyTime _ _ _
      (encKemOTReceiverState_mk_polyTime d eSK eSeed (by realize_ppt)
        (ComputableInPolyTime.finFn fun i =>
          encKemOTRecvSlot_sk_polyTime ePK eSK eSeed eCT eMsg
            (ComputableInPolyTime.finFn_apply eSlot i))
        (ComputableInPolyTime.finFn fun i =>
          encKemOTRecvSlot_fakeSeed_polyTime ePK eSK eSeed eCT eMsg
            (ComputableInPolyTime.finFn_apply eSlot i)))
      (ComputableInPolyTime.finFn fun i =>
        encKemOTRecvSlot_msg1Slot_polyTime ePK eSK eSeed eCT eMsg
          (ComputableInPolyTime.finFn_apply eSlot i))
      (ComputableInPolyTime.finFn fun i =>
        encKemOTRecvSlot_msg2Slot_polyTime ePK eSK eSeed eCT eMsg
          (ComputableInPolyTime.finFn_apply eSlot i))
  have hD' : IsPPTOn (encProd e2 (encFinFn d eSlot)) encBool
      (fun p => D (fun i => m i (γ i), ObliviousKEM.packRecvView γ p.2)) :=
    hD.preprocess (by realize_ppt)
  have hx : ComputableInPolyTime
      (fun p : (ObliviousEncapsChallenge Seed CT Msg × (PK × SK)) × (CT × Msg) =>
        (⟨p.1.2.2, p.1.1.seed,
          fun b => if b = γ j then p.1.2.1 else kem.obliviousPk p.1.1.seed,
          fun b => if b = γ j then (p.2.1, m j (γ j) + p.2.2)
            else (p.1.1.ct, m j (!γ j) + p.1.1.key)⟩ : KemOTRecvSlot PK SK Seed CT Msg))
      e2 eSlot :=
    encKemOTRecvSlot_mk_polyTime ePK eSK eSeed eCT eMsg (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.pi fun b => by
        by_cases hb : b = γ j <;> simp only [hb, ↓reduceIte] <;> realize_ppt)
      (ComputableInPolyTime.pi fun b => by
        by_cases hb : b = γ j <;> simp only [hb, ↓reduceIte] <;>
          exact ComputableInPolyTime.pair (by realize_ppt)
            (polyAdd hadd (by realize_ppt) (by realize_ppt)))
  have h3 := Game.isPPTOn_piSlotDistinguisher
    (fun i => isPPTOn_recvSlotReal kem (m i) (γ i) hkeyGen hencaps hseed hobliv hadd)
    (fun i => isPPTOn_recvSlotSim kem (γ i) (m i (γ i)) hkeyGen hencaps hseed hmsg hobliv hadd)
    hD' hx j
  exact h1.bind_pair (h2.bind_pair h3)

end EfficiencyCertificates

/-! ## 4. Concrete Non-Vacuity Witnesses -/

section Witness

private theorem decapsCorrect_eq_zero_of_correct {PK SK CT K : Type} (E : KEM PK SK CT K)
    (hcorr : E.Correct) :
    (ProbComp.eval do
      let (pk, sk) ← E.keyGen
      let (ct, key) ← E.encaps pk
      return (E.decaps sk ct, some key)).toOuterMeasure {p | p.1 ≠ p.2} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro p hp hne
  supp_cases hp with ⟨keys, hkeys, ck, hck, rfl⟩
  exact hne (hcorr keys hkeys ck hck)

/-- Concrete witness exercising `ObliviousKEM`, `toTwoMsgBaseOTScheme_failProb` at `d = 2`, a
genuinely failing `failProb = 1 / 4` KEM with positive downstream OT failure probability and upper
bound `≤ 1 / 2`, `corruptSenderAdvantage_toTwoMsgBaseOTScheme_le`, and
`corruptReceiverAdvantage_toTwoMsgBaseOTScheme_le`. -/
private example :
    let baseS : KEM Unit Unit (ZMod 2) (ZMod 2) :=
      { keyGen := pure ((), ())
        encaps := fun _ => do let k ← ProbComp.uniform (ZMod 2); return (k, k)
        decaps := fun _ ct => some ct }
    let kemS : ObliviousKEM Unit Unit Unit (ZMod 2) (ZMod 2) :=
      { baseS with
        obliviousPk := fun _ => ()
        failProb := 0
        decapsCorrect := le_of_eq (decapsCorrect_eq_zero_of_correct baseS fun _ _ ck hck => by
          supp_cases hck [baseS] with ⟨k, _, rfl⟩; rfl) }
    let baseR : KEM Bool Unit (Option (ZMod 2)) (ZMod 2) :=
      { keyGen := pure (true, ())
        encaps := fun pk => do
          let k ← ProbComp.uniform (ZMod 2)
          return (if pk then some k else none, k)
        decaps := fun _ ct => ct }
    let kemR : ObliviousKEM Bool Unit Unit (Option (ZMod 2)) (ZMod 2) :=
      { baseR with
        obliviousPk := fun _ => false
        failProb := 0
        decapsCorrect := le_of_eq (decapsCorrect_eq_zero_of_correct baseR fun keys hkeys ck hck =>
          by
            supp_cases hkeys [baseR] with rfl
            supp_cases hck [baseR] with ⟨k, _, rfl⟩
            rfl) }
    let kemFail : ObliviousKEM Unit Unit Unit (ZMod 4) (ZMod 2) :=
      { keyGen := pure ((), ())
        encaps := fun _ => do let c ← ProbComp.uniform (ZMod 4); return (c, 0)
        decaps := fun _ c => if c = 0 then some 1 else some 0
        obliviousPk := fun _ => ()
        failProb := 1 / 4
        decapsCorrect := by
          simp only [pmf_norm, ProbComp.eval_uniform, PMF.toOuterMeasure_bind_apply,
            PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
          rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
          · simp [PMF.uniformOfFintype_apply, ZMod.card]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h }
    kemS.toKEM.Correct ∧
      (kemS.toTwoMsgBaseOTScheme 2).failProb = 0 ∧
      (kemFail.toTwoMsgBaseOTScheme 2).failProb = 1 / 2 ∧
      (0 < (ProbComp.eval ((kemFail.toTwoMsgBaseOTScheme 2).toBaseOTScheme.exec
          (fun _ _ => 0) (fun _ => false))).toOuterMeasure {res | res.chosen ≠ fun _ => 0} ∧
        (ProbComp.eval ((kemFail.toTwoMsgBaseOTScheme 2).toBaseOTScheme.exec
          (fun _ _ => 0) (fun _ => false))).toOuterMeasure {res | res.chosen ≠ fun _ => 0} ≤
          ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ m γ D, (kemFail.toTwoMsgBaseOTScheme 2).toBaseOTScheme.corruptSenderAdvantage
        (fun _ => kemFail.simOTSender 2) m γ D ≤ 1 / 2) ∧
      (∀ m γ D, (kemS.toTwoMsgBaseOTScheme 2).toBaseOTScheme.corruptSenderAdvantage
        (fun _ => kemS.simOTSender 2) m γ D = 0) ∧
      (∀ m γ D, (kemR.toTwoMsgBaseOTScheme 2).toBaseOTScheme.corruptReceiverAdvantage
        (kemR.simOTReceiver 2) m γ D = 0) := by
  intro baseS kemS baseR kemR kemFail
  refine ⟨kemS.correct_of_failProb_eq_zero rfl, by simp [kemS],
    by rw [ObliviousKEM.toTwoMsgBaseOTScheme_failProb]; norm_num [kemFail], ⟨?_, ?_⟩,
    fun m γ D => ?_, fun m γ D => ?_, fun m γ D => ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    rw [PMF.toOuterMeasure_apply_eq_zero_iff] at h0
    have hmem :
        ⟨fun _ _ => (), fun _ => (1 : ZMod 2),
          ⟨⟨fun _ => false, fun _ => (), fun _ => ()⟩, fun _ _ => (),
            fun _ _ => ((0 : ZMod 4), (0 : ZMod 2))⟩⟩ ∈
        (ProbComp.eval ((kemFail.toTwoMsgBaseOTScheme 2).toBaseOTScheme.exec
          (fun _ _ => 0) (fun _ => false))).support := by
      simp only [TwoMsgBaseOTScheme.toBaseOTScheme, ObliviousKEM.toTwoMsgBaseOTScheme, kemFail,
        pmf_norm, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
      refine ⟨fun _ => (), trivial, fun _ => 0, trivial, fun _ => 0, trivial, ?_⟩
      ext <;> simp
    have hne : (fun _ : Fin 2 => (1 : ZMod 2)) ≠ fun _ => 0 :=
      fun heq => one_ne_zero (congrFun heq 0)
    exact Set.disjoint_left.mp h0 hmem hne
  · exact ((kemFail.toTwoMsgBaseOTScheme 2).toBaseOTScheme.toOuterMeasure_chosen_ne_le
      (fun _ _ => 0) (fun _ => false)).trans_eq (by
        simp only [TwoMsgBaseOTScheme.toBaseOTScheme, ObliviousKEM.toTwoMsgBaseOTScheme_failProb,
          kemFail]; norm_num)
  · have h := kemFail.corruptSenderAdvantage_toTwoMsgBaseOTScheme_le (d := 2) m γ D
    have h0 : ∀ j : Fin 2, kemFail.obliviousPkAdvantage (kemFail.senderHybridDist m γ D j) = 0 :=
      fun _ => by
        simp [ObliviousKEM.obliviousPkAdvantage, kemFail, pmf_norm, PMF.uniformOfFintype_unit]
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    exact h.trans_eq (by norm_num [kemFail])
  · have h := kemS.corruptSenderAdvantage_toTwoMsgBaseOTScheme_le (d := 2) m γ D
    have h0 : ∀ j : Fin 2, kemS.obliviousPkAdvantage (kemS.senderHybridDist m γ D j) = 0 :=
      fun _ => by
        simp [ObliviousKEM.obliviousPkAdvantage, kemS, baseS, pmf_norm, PMF.uniformOfFintype_unit]
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    exact le_antisymm (by simpa [kemS] using h) zero_le
  · have h := kemR.corruptReceiverAdvantage_toTwoMsgBaseOTScheme_le (d := 2) m γ D
    have h0 : ∀ j : Fin 2, kemR.obliviousEncapsAdvantage (kemR.recvHybridDist m γ D j) = 0 :=
      fun _ => by
        simp [ObliviousKEM.obliviousEncapsAdvantage, kemR, baseR, pmf_norm, PMF.bind_const]
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    exact le_antisymm (by simpa [kemR] using h) zero_le

end Witness

end Cslib.Crypto.Protocols.OT
