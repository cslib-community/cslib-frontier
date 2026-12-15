/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Basic -- shake: keep

/-!
# Batched 2-Message Base-OT from an Oblivious-Key-Sampling KEM

Constructs a 2-message Receiver-first `d`-instance 1-out-of-2 Base-OT (`TwoMsgBaseOTScheme`,
defined in `CslibFrontier/Crypto/Protocols/OT/BaseOT.lean`) from a key encapsulation mechanism with
an oblivious public-key sampling interface (`ObliviousKEM`, extending `Cslib.Crypto.KEM`). This is
an original concrete-security formalization grounded in the KEM syntax of
[HofheinzHoevelmannsKiltz2017] (Section 2.2) and the oblivious-key 2-message OT paradigm of
[PeikertVaikuntanathanWaters2008]; it does not state a numbered result of either paper.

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
* **Corrupted OT-Sender reduction (`ObliviousKEM.corruptSenderAdv_toTwoMsgBaseOTScheme_le`):**
  concrete reduction bounding `BaseOTScheme.corruptSenderAdv` (against incoming flight `msg1`,
  omitting the sender's locally generated flight-2 coins/reply `msg2`) by
  `d * kem.failProb + ∑ j, kem.obliviousPkAdv (kem.senderHybridDist m γ D j)`.
* **Corrupted OT-Receiver reduction (`ObliviousKEM.corruptReceiverAdv_toTwoMsgBaseOTScheme_le`):**
  concrete reduction bounding `BaseOTScheme.corruptReceiverAdv` (against a receiver retaining all
  declared state `(γ, sk, s)` in `KemOTReceiverState`) by
  `d * kem.failProb + ∑ j, kem.obliviousEncapsAdv (kem.recvHybridDist m γ D j)`.

## Scope and relation to neighboring modules

* **Relation to `BaseOT` and `BaseOTFromMPC`:** The schedule-independent `BaseOTScheme` and
  `TwoMsgBaseOTScheme` interfaces live in `CslibFrontier/Crypto/Protocols/OT/BaseOT.lean`, and the
  `MPC.Protocol` bridge into `BaseOTScheme` lives in
  `CslibFrontier/Crypto/Protocols/OT/BaseOTFromMPC.lean`, keeping this KEM construction independent
  of `MPC.Composition`.
* **Relation to neighboring OT modules:** Complements
  `CslibFrontier/Crypto/Protocols/MPC/BatchOT.lean`,
  `CslibFrontier/Crypto/Protocols/MPC/BatchOT/Sequential.lean`, and concrete DDH-based OT schemes
  in `CslibFrontier/Crypto/Computational/{BellareMicaliOT,ChouOrlandiOT}/` and
  `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean`.
* **Exposed surface:** All protocol definitions, simulators, slot helpers, and per-slot reductions
  are `@[expose]` so importing modules can inspect their definitions directly. The bounds here are
  fixed-parameter concrete advantage reductions for unrestricted distinguishers `D`; no
  computational or asymptotic hardness assumption is applied here.

## Main definitions

* `Cslib.Crypto.Protocols.OT.ObliviousKEM`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.obliviousPkAdv`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEM.obliviousEncapsAdv`: KEM interface extending
  `Cslib.Crypto.KEM` with deterministic `obliviousPk : Seed → PK` sampling and its two concrete
  distinguishing games (the encapsulation game gives the distinguisher the sampling seed `s`).
* `Cslib.Crypto.Protocols.OT.KemOTReceiverState`,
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

* `Cslib.Crypto.Protocols.OT.ObliviousKEM.correct_of_failProb_eq_zero`: exact-KEM bridge showing
  `failProb = 0` implies `KEM.Correct`.
* `Cslib.Crypto.Protocols.OT.ObliviousKEM.corruptSenderAdv_toTwoMsgBaseOTScheme_le`: concrete
  reduction bounding corrupted OT-Sender advantage by `d * kem.failProb + ∑ j, obliviousPkAdv`.
* `Cslib.Crypto.Protocols.OT.ObliviousKEM.corruptReceiverAdv_toTwoMsgBaseOTScheme_le`: concrete
  reduction bounding corrupted OT-Receiver advantage by
  `d * kem.failProb + ∑ j, obliviousEncapsAdv`.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], Section 2.2 (KEM syntax).
* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008], CRYPTO 2008 (background paradigm; no numbered
  theorem correspondence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. Oblivious Public-Key KEM and 2-Message Base-OT Construction -/

section ObliviousKEMSection

/-- A `Cslib.Crypto.KEM` equipped with an oblivious public-key sampling interface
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

/-- Distinguishing advantage between a real KEM public key `(keyGen).1` and an oblivious public
key `obliviousPk s` (`s ←$ Seed`), driving OT-Receiver privacy. -/
@[expose] noncomputable def ObliviousKEM.obliviousPkAdv {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] (kem : ObliviousKEM PK SK Seed CT Msg)
    (D : PK → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do let (pk, _) ← kem.keyGen; D pk)
    (ProbComp.eval do let s ← ProbComp.uniform Seed; D (kem.obliviousPk s))

/-- Distinguishing advantage of `(s, ct, key)` from `(s, ct, u)` for `s ←$ Seed`,
`(ct, key) ← encaps (obliviousPk s)`, and `u ←$ Msg` — certifying encapsulated-key
pseudorandomness on an oblivious public key even given the sampling seed `s` retained in the
semi-honest OT-Receiver's state. -/
@[expose] noncomputable def ObliviousKEM.obliviousEncapsAdv {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [Fintype Msg] [Nonempty Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg) (D : Seed × CT × Msg → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let s ← ProbComp.uniform Seed
      let (ct, key) ← kem.encaps (kem.obliviousPk s)
      D (s, ct, key))
    (ProbComp.eval do
      let s ← ProbComp.uniform Seed
      let (ct, _) ← kem.encaps (kem.obliviousPk s)
      let u ← ProbComp.uniform Msg
      D (s, ct, u))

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
keys for branch `γ i`, and oblivious sampling seeds for branch `!γ i`. -/
@[ext] structure KemOTReceiverState (d : ℕ) (SK Seed : Type) where
  /-- Receiver's choice bits `γ`. -/
  choices : Fin d → Bool
  /-- Real KEM secret keys for the chosen branch `γ i`. -/
  sks : Fin d → SK
  /-- Oblivious sampling seeds for the unchosen branch `!γ i`. -/
  fakeSeeds : Fin d → Seed
  deriving DecidableEq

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
  have hL :
      (ProbComp.eval do
        let s ← OracleComp.pi p1
        let e ← OracleComp.pi fun i => p2 i (s i)
        return fun i => fin i (s i) (e i)) =
      PMF.piFin fun i => ProbComp.eval do
        let s ← p1 i; let e ← p2 i s; return fin i s e := by
    rw [← ProbComp.eval_pi_eq_piFin]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_bind p1]
    refine congrArg _ (funext fun a => ?_)
    simpa only [PMF.map, Function.comp_def, bind_pure_comp, pmf_norm] using
      (ProbComp.eval_pi_map (fun i => p2 i (a i)) (fun i b => fin i (a i) b)).symm
  have hPure : PMF.pure target = PMF.piFin fun i => PMF.pure (target i) := by
    simpa only [ProbComp.eval_pure, ProbComp.eval_pi_pure] using
      ProbComp.eval_pi_eq_piFin (fun i : Fin d => (pure (target i) : ProbComp γ))
  rw [hL, hPure, ENNReal.coe_mul, ENNReal.coe_natCast]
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

/-- Single-slot real OT-Receiver transcript triple `((sk, sFake), msg1Slot, msg2Slot)` with both
branches encapsulated under the real and oblivious public keys. -/
@[expose] noncomputable def ObliviousKEM.recvSlotReal {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] (kem : ObliviousKEM PK SK Seed CT Msg)
    (m : Bool → Msg) (γ : Bool) :
    ProbComp ((SK × Seed) × (Bool → PK) × (Bool → CT × Msg)) := do
  let (pk, sk) ← kem.keyGen
  let (realCT, realKey) ← kem.encaps pk
  let sFake ← ProbComp.uniform Seed
  let (fakeCT, fakeKey) ← kem.encaps (kem.obliviousPk sFake)
  return ((sk, sFake),
    fun b => if b = γ then pk else kem.obliviousPk sFake,
    fun b => if b = γ then (realCT, m γ + realKey) else (fakeCT, m (!γ) + fakeKey))

/-- Single-slot simulated OT-Receiver transcript triple replacing the unchosen branch's mask with a
fresh uniform element `u ←$ Msg`. -/
@[expose] noncomputable def ObliviousKEM.recvSlotSim {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg]
    (kem : ObliviousKEM PK SK Seed CT Msg) (γ : Bool) (chosen : Msg) :
    ProbComp ((SK × Seed) × (Bool → PK) × (Bool → CT × Msg)) := do
  let (pk, sk) ← kem.keyGen
  let (realCT, realKey) ← kem.encaps pk
  let sFake ← ProbComp.uniform Seed
  let (fakeCT, _) ← kem.encaps (kem.obliviousPk sFake)
  let u ← ProbComp.uniform Msg
  return ((sk, sFake),
    fun b => if b = γ then pk else kem.obliviousPk sFake,
    fun b => if b = γ then (realCT, chosen + realKey) else (fakeCT, u))

/-- Repack per-slot receiver triples into `(KemOTReceiverState, msg1, msg2)`. -/
@[expose] def ObliviousKEM.packRecvView {PK SK Seed CT Msg : Type} {d : ℕ} (γ : Fin d → Bool)
    (slots : Fin d → (SK × Seed) × (Bool → PK) × (Bool → CT × Msg)) :
    KemOTReceiverState d SK Seed × (Fin d → Bool → PK) × (Fin d → Bool → CT × Msg) :=
  (⟨γ, fun i => match slots i with | ((sk, _), _, _) => sk,
      fun i => match slots i with | ((_, sFake), _, _) => sFake⟩,
    fun i => match slots i with | (_, msg1Slot, _) => msg1Slot,
    fun i => match slots i with | (_, _, msg2Slot) => msg2Slot)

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
    ProbComp (KemOTReceiverState d SK Seed × (Fin d → Bool → PK) × (Fin d → Bool → CT × Msg)) := do
  let slots ← OracleComp.pi fun i : Fin d => kem.recvSlotSim (γ i) (chosen i)
  return ObliviousKEM.packRecvView γ slots

/-- Explicit per-slot hybrid distinguisher against `kem.obliviousPkAdv` for slot `j : Fin d`:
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

/-- Explicit per-slot hybrid distinguisher against `kem.obliviousEncapsAdv` for slot `j : Fin d`:
slots `< j` use `recvSlotSim`, slots `> j` use `recvSlotReal`, and slot `j` embeds
`(s, ct, m j (!γ j) + key)` on branch `!γ j`. -/
@[expose] noncomputable def ObliviousKEM.recvHybridDist {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg] {d : ℕ}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Msg) × (KemOTReceiverState d SK Seed ×
      (Fin d → Bool → PK) × (Fin d → Bool → CT × Msg)) → ProbComp Bool)
    (j : Fin d) (chal : Seed × CT × Msg) : ProbComp Bool := do
  let (pkJ, skJ) ← kem.keyGen
  let (realCTJ, realKeyJ) ← kem.encaps pkJ
  let (chalSeed, chalCT, chalKey) := chal
  let slotJ : (SK × Seed) × (Bool → PK) × (Bool → CT × Msg) :=
    ((skJ, chalSeed),
      fun b => if b = γ j then pkJ else kem.obliviousPk chalSeed,
      fun b => if b = γ j then (realCTJ, m j (γ j) + realKeyJ) else (chalCT, m j (!γ j) + chalKey))
  Game.piSlotDistinguisher
    (fun i => kem.recvSlotReal (m i) (γ i))
    (fun i => kem.recvSlotSim (γ i) (m i (γ i)))
    (fun slots => D (fun i => m i (γ i), ObliviousKEM.packRecvView γ slots))
    j slotJ

end ObliviousKEMSection

/-! ## 3. Concrete Semi-Honest Base-OT Reduction Proofs -/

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
bounds `corruptSenderAdv` against `simOTSender` for every distinguisher `D` by `d * kem.failProb`
plus the sum over slots `j : Fin d` of `kem.obliviousPkAdv` on `kem.senderHybridDist`. -/
theorem ObliviousKEM.corruptSenderAdv_toTwoMsgBaseOTScheme_le {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] {d : ℕ}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Bool → PK) × (Fin d → Msg) → ProbComp Bool) :
    (kem.toTwoMsgBaseOTScheme d).toBaseOTScheme.corruptSenderAdv
        (fun _ => kem.simOTSender d) m γ D ≤
      (d : ℝ≥0) * kem.failProb +
        ∑ j : Fin d, kem.obliviousPkAdv (kem.senderHybridDist m γ D j) := by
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
      ∑ j : Fin d, kem.obliviousPkAdv (kem.senderHybridDist m γ D j) := by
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
  unfold BaseOTScheme.corruptSenderAdv
  exact (Game.advantage_triangle _ (ProbComp.eval (OracleComp.pi realS >>= D')) _).trans
    (add_le_add (hH0 ▸ hHop0) hHyb)

private theorem recv_real_view_eq {PK SK Seed CT Msg : Type} [Fintype Seed] [Nonempty Seed]
    [AddCommGroup Msg] {d : ℕ} (kem : ObliviousKEM PK SK Seed CT Msg)
    (m : Fin d → Bool → Msg) (γ : Fin d → Bool) :
    (ProbComp.eval do
      let (msg1, stR) ← (kem.toTwoMsgBaseOTScheme d).recvFlight1 γ
      let msg2 ← (kem.toTwoMsgBaseOTScheme d).sendFlight2 m msg1
      return (stR, msg1, msg2)) =
    (ProbComp.eval (OracleComp.pi fun i : Fin d => kem.recvSlotReal (m i) (γ i))).map
      (ObliviousKEM.packRecvView γ) := by
  let p1 : Fin d → ProbComp (PK × SK × Seed) := fun _ => do
    let (pk, sk) ← kem.keyGen; let sFake ← ProbComp.uniform Seed; return (pk, sk, sFake)
  let q2 : (i : Fin d) → PK × SK × Seed → ProbComp ((CT × Msg) × (CT × Msg)) := fun i s => do
    let pkPair : Bool → PK := fun b => if b = γ i then s.1 else kem.obliviousPk s.2.2
    let e0 ← kem.encaps (pkPair false); let e1 ← kem.encaps (pkPair true); return (e0, e1)
  let mkSlot : (i : Fin d) → PK × SK × Seed → (CT × Msg) × (CT × Msg) →
      (SK × Seed) × (Bool → PK) × (Bool → CT × Msg) := fun i s e =>
    ((s.2.1, s.2.2), fun b => if b = γ i then s.1 else kem.obliviousPk s.2.2,
      fun b => if b then (e.2.1, m i true + e.2.2) else (e.1.1, m i false + e.1.2))
  have hslot (i : Fin d) :
      ProbComp.eval (do let s ← p1 i; let e ← q2 i s; return mkSlot i s e) =
      ProbComp.eval (kem.recvSlotReal (m i) (γ i)) := by
    cases hγ : γ i <;> simp only [p1, q2, mkSlot, ObliviousKEM.recvSlotReal, hγ, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, pmf_norm,
      ProbComp.eval_uniform]
    · refine congrArg _ (funext fun kp => ?_)
      pmf_swap with eR sFake
      refine congrArg _ (funext fun eF => congrArg PMF.pure ?_)
      exact Prod.ext rfl (Prod.ext rfl (funext fun b => by cases b <;> rfl))
    · refine congrArg _ (funext fun kp => ?_)
      simp_rw [PMF.bind_comm (ProbComp.eval (kem.encaps (kem.obliviousPk _)))]
      pmf_swap with e1 sFake
      refine congrArg _ (funext fun e0 => congrArg PMF.pure ?_)
      exact Prod.ext rfl (Prod.ext rfl (funext fun b => by cases b <;> rfl))
  have hpi : (ProbComp.eval (OracleComp.pi p1)).bind (fun a =>
      (ProbComp.eval (OracleComp.pi fun i => q2 i (a i))).map fun b i => mkSlot i (a i) (b i)) =
      ProbComp.eval (OracleComp.pi fun i => kem.recvSlotReal (m i) (γ i)) := by
    rw [← ProbComp.eval_pi_congr hslot, ProbComp.eval_pi_bind p1]
    refine congrArg _ (funext fun a => ?_)
    simpa only [bind_pure_comp] using
      (ProbComp.eval_pi_map (fun i => q2 i (a i)) (fun i b => mkSlot i (a i) b)).symm
  rw [← hpi]
  simp only [ObliviousKEM.toTwoMsgBaseOTScheme, ObliviousKEM.packRecvView, p1, q2, mkSlot,
    pmf_norm, Prod.mk.eta]
  rfl

/-- **Corrupted OT-Receiver Concrete Reduction for `ObliviousKEM.toTwoMsgBaseOTScheme`:**
bounds `corruptReceiverAdv` against `simOTReceiver` (with declared receiver state
`KemOTReceiverState`) for every distinguisher `D` by `d * kem.failProb` plus the sum over slots
`j : Fin d` of `kem.obliviousEncapsAdv` on `kem.recvHybridDist`. -/
theorem ObliviousKEM.corruptReceiverAdv_toTwoMsgBaseOTScheme_le {PK SK Seed CT Msg : Type}
    [Fintype Seed] [Nonempty Seed] [AddCommGroup Msg] [Fintype Msg] {d : ℕ}
    (kem : ObliviousKEM PK SK Seed CT Msg) (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Msg) × (KemOTReceiverState d SK Seed ×
      (Fin d → Bool → PK) × (Fin d → Bool → CT × Msg)) → ProbComp Bool) :
    (kem.toTwoMsgBaseOTScheme d).toBaseOTScheme.corruptReceiverAdv (kem.simOTReceiver d) m γ D ≤
      (d : ℝ≥0) * kem.failProb +
        ∑ j : Fin d, kem.obliviousEncapsAdv (kem.recvHybridDist m γ D j) := by
  let ot := (kem.toTwoMsgBaseOTScheme d).toBaseOTScheme
  let realS : Fin d → ProbComp ((SK × Seed) × (Bool → PK) × (Bool → CT × Msg)) :=
    fun i => kem.recvSlotReal (m i) (γ i)
  let idealS : Fin d → ProbComp ((SK × Seed) × (Bool → PK) × (Bool → CT × Msg)) :=
    fun i => kem.recvSlotSim (γ i) (m i (γ i))
  let D' : (Fin d → (SK × Seed) × (Bool → PK) × (Bool → CT × Msg)) → Experiment :=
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
      ∑ j : Fin d, kem.obliviousEncapsAdv (kem.recvHybridDist m γ D j) := by
    refine (Game.advantage_pi_le_sum realS idealS D').trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hL : ProbComp.eval (realS j >>= Game.piSlotDistinguisher realS idealS D' j) =
        ProbComp.eval (do
          let s ← ProbComp.uniform Seed
          let (ct, key) ← kem.encaps (kem.obliviousPk s)
          kem.recvHybridDist m γ D j (s, ct, key)) := by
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
          kem.recvHybridDist m γ D j (s, ct, u)) := by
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
  unfold BaseOTScheme.corruptReceiverAdv
  rw [← hHd]
  exact (Game.advantage_triangle _ (ProbComp.eval (OracleComp.pi realS >>= D')) _).trans
    (add_le_add (hH0 ▸ hHop0) hHyb)

end SecurityProofs

/-! ## 2. Concrete Non-Vacuity Witnesses -/

section Witness

/-- Concrete witness exercising `ObliviousKEM` (`KEM.Correct` bridge via
`KEM.decapsCorrect_zero_of_correct`, `toTwoMsgBaseOTScheme_failProb` at `d = 2`, a genuinely
failing `failProb = 1 / 4` KEM with positive downstream OT failure probability and upper bound
`≤ 1 / 2`, `corruptSenderAdv_toTwoMsgBaseOTScheme_le`, and
`corruptReceiverAdv_toTwoMsgBaseOTScheme_le`). -/
private example :
    let kemS : ObliviousKEM Unit Unit Unit (ZMod 2) (ZMod 2) :=
      { keyGen := pure ((), ())
        encaps := fun _ => do let k ← ProbComp.uniform (ZMod 2); return (k, k)
        decaps := fun _ ct => some ct
        obliviousPk := fun _ => ()
        failProb := 0
        decapsCorrect := KEM.decapsCorrect_zero_of_correct
          { keyGen := pure ((), ())
            encaps := fun _ => do let k ← ProbComp.uniform (ZMod 2); return (k, k)
            decaps := fun _ ct => some ct } fun _ _ ck hck => by
          supp_cases hck with ⟨k, _, rfl⟩; rfl }
    let kemR : ObliviousKEM Bool Unit Unit (Option (ZMod 2)) (ZMod 2) :=
      { keyGen := pure (true, ())
        encaps := fun pk => do
          let k ← ProbComp.uniform (ZMod 2)
          return (if pk then some k else none, k)
        decaps := fun _ ct => ct
        obliviousPk := fun _ => false
        failProb := 0
        decapsCorrect := KEM.decapsCorrect_zero_of_correct
          { keyGen := pure (true, ())
            encaps := fun pk => do
              let k ← ProbComp.uniform (ZMod 2)
              return (if pk then some k else none, k)
            decaps := fun _ ct => ct } fun keys hkeys ck hck => by
          supp_cases hkeys with rfl
          supp_cases hck with ⟨k, _, rfl⟩
          rfl }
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
      (∀ m γ D, (kemFail.toTwoMsgBaseOTScheme 2).toBaseOTScheme.corruptSenderAdv
        (fun _ => kemFail.simOTSender 2) m γ D ≤ 1 / 2) ∧
      (∀ m γ D, (kemS.toTwoMsgBaseOTScheme 2).toBaseOTScheme.corruptSenderAdv
        (fun _ => kemS.simOTSender 2) m γ D = 0) ∧
      (∀ m γ D, (kemR.toTwoMsgBaseOTScheme 2).toBaseOTScheme.corruptReceiverAdv
        (kemR.simOTReceiver 2) m γ D = 0) := by
  intro kemS kemR kemFail
  refine ⟨kemS.correct_of_failProb_eq_zero rfl, by simp [kemS],
    by rw [ObliviousKEM.toTwoMsgBaseOTScheme_failProb]; norm_num [kemFail], ⟨?_, ?_⟩,
    fun m γ D => ?_, fun m γ D => ?_, fun m γ D => ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    rw [PMF.toOuterMeasure_apply_eq_zero_iff] at h0
    have hmem :
        ⟨fun _ _ => (), fun _ => (1 : ZMod 2),
          (⟨fun _ => false, fun _ => (), fun _ => ()⟩, fun _ _ => (),
            fun _ _ => ((0 : ZMod 4), (0 : ZMod 2)))⟩ ∈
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
  · have h := kemFail.corruptSenderAdv_toTwoMsgBaseOTScheme_le (d := 2) m γ D
    have h0 : ∀ j : Fin 2, kemFail.obliviousPkAdv (kemFail.senderHybridDist m γ D j) = 0 :=
      fun _ => by simp [ObliviousKEM.obliviousPkAdv, kemFail, pmf_norm, PMF.uniformOfFintype_unit]
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    exact h.trans_eq (by norm_num [kemFail])
  · have h := kemS.corruptSenderAdv_toTwoMsgBaseOTScheme_le (d := 2) m γ D
    have h0 : ∀ j : Fin 2, kemS.obliviousPkAdv (kemS.senderHybridDist m γ D j) = 0 := fun _ => by
      simp [ObliviousKEM.obliviousPkAdv, kemS, pmf_norm, PMF.uniformOfFintype_unit]
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    exact le_antisymm (by simpa [kemS] using h) zero_le
  · have h := kemR.corruptReceiverAdv_toTwoMsgBaseOTScheme_le (d := 2) m γ D
    have h0 : ∀ j : Fin 2, kemR.obliviousEncapsAdv (kemR.recvHybridDist m γ D j) = 0 := fun _ => by
      simp [ObliviousKEM.obliviousEncapsAdv, kemR, pmf_norm, PMF.bind_const]
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    exact le_antisymm (by simpa [kemR] using h) zero_le

end Witness

end Cslib.Crypto.Protocols.OT
