/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridProg
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Lifting `MPC.Protocol` Batched-OT Realizations to `BaseOTScheme`

Bridges any two-party `MPC.Protocol` realizing `MPC.batchOTFunctionality d Msg` in a memoryless
`MPC.MultiOracleWorld` (for example `MPC.seqBatchOT`, whose exactness is recorded by
`mpcBatchOTCorrect_seqBatchOT`, or `MPC.seqBatchOT` composed with a concrete single-OT protocol
such as `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean`) into
`Cslib.Crypto.Protocols.OT.BaseOTScheme` via `MPC.Protocol.realJointProg`.

Kept separate from `CslibFrontier/Crypto/Protocols/OT/BaseOT.lean` and
`CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM.lean` so downstream VOLE and KEM-OT modules do not
inherit the `MPC.Composition` stack in their public import cones.

## Main definitions

* `Cslib.Crypto.Protocols.OT.MPCBatchOTCorrect`,
  `Cslib.Crypto.Protocols.OT.BaseOTScheme.ofMPCProtocol`: correctness predicate and one-way lift
  from any two-party `MPC.Protocol` realizing `MPC.batchOTFunctionality` in an
  `MPC.MultiOracleWorld` into a `BaseOTScheme` via `MPC.Protocol.realJointProg`.

## Main results

* `Cslib.Crypto.Protocols.OT.BaseOTScheme.corruptSenderAdv_ofMPCProtocol`,
  `Cslib.Crypto.Protocols.OT.BaseOTScheme.corruptReceiverAdv_ofMPCProtocol`: exact equality
  between `BaseOTScheme.corrupt{Sender,Receiver}Adv` on `ofMPCProtocol` and
  `MPC.semiHonestAdvantage` for `MPC.batchOTFunctionality` at coalitions `{0}` and `{1}`.
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

/-- Batched-OT correctness condition for a two-party `MPC.Protocol` realizing
`MPC.batchOTFunctionality d Msg` in a memoryless world `W` within total-variation distance
`failProb`. -/
@[expose] def MPCBatchOTCorrect {d : ℕ} {Msg : Type} {spec : MPC.MultiOracleSpec}
    {sc : MPC.Schedule 2 spec} {Coins : Fin 2 → Type}
    (proto : MPC.Protocol 2 spec sc
      ((MPC.batchOTSpec d Msg).Query ()) Coins ((MPC.batchOTSpec d Msg).Answer ()))
    (W : MPC.MultiOracleWorld spec) (failProb : ℝ≥0) : Prop :=
  ∀ (m : Fin d → Bool → Msg) (γ : Fin d → Bool),
    CloseTo ((proto.evalWith W (Fin.cases (motive := (MPC.batchOTSpec d Msg).Query ()) m
        fun _ => γ)).map fun p => (p.2 1 : Fin d → Msg))
      (PMF.pure fun i => m i (γ i)) (failProb : ℝ≥0∞)

/-- Lift any two-party `MPC.Protocol` realizing `MPC.batchOTFunctionality d Msg` in a memoryless
world `W` (with correctness failure at most `failProb`) into a `BaseOTScheme`, running `proto` via
`MPC.Protocol.realJointProg`. -/
@[expose] noncomputable def BaseOTScheme.ofMPCProtocol {d : ℕ} {Msg : Type}
    {spec : MPC.MultiOracleSpec} {sc : MPC.Schedule 2 spec} {Coins : Fin 2 → Type}
    (proto : MPC.Protocol 2 spec sc
      ((MPC.batchOTSpec d Msg).Query ()) Coins ((MPC.batchOTSpec d Msg).Answer ()))
    (W : MPC.MultiOracleWorld spec) (failProb : ℝ≥0)
    (hcorr : MPCBatchOTCorrect proto W failProb) :
    BaseOTScheme d Msg
      (MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) Coins sc 0)
      (MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) Coins sc 1) where
  exec m γ := do
    let x : (i : Fin 2) → (MPC.batchOTSpec d Msg).Query () i :=
      Fin.cases (motive := (MPC.batchOTSpec d Msg).Query ()) m fun _ => γ
    let (views, outs) ← proto.realJointProg W Finset.univ x
    return ⟨views ⟨0, Finset.mem_univ 0⟩, outs 1, views ⟨1, Finset.mem_univ 1⟩⟩
  failProb := failProb
  correct m γ := by
    have hMap :
        (ProbComp.eval do
          let x : (i : Fin 2) → (MPC.batchOTSpec d Msg).Query () i :=
            Fin.cases (motive := (MPC.batchOTSpec d Msg).Query ()) m fun _ => γ
          let (views, outs) ← proto.realJointProg W Finset.univ x
          return (⟨views ⟨0, Finset.mem_univ 0⟩, outs 1, views ⟨1, Finset.mem_univ 1⟩⟩ :
            BaseOTResult d Msg _ _)).map BaseOTResult.chosen =
        (proto.evalWith W (Fin.cases (motive := (MPC.batchOTSpec d Msg).Query ()) m
          fun _ => γ)).map fun p => (p.2 1 : Fin d → Msg) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, MPC.Protocol.eval_realJointProg,
        MPC.Protocol.realJoint, PMF.map, pmf_norm, Prod.map, id_eq, Function.comp_def]
      rfl
    rw [hMap]
    exact hcorr m γ

/-- `BaseOTScheme.corruptSenderAdv` on `ofMPCProtocol` equals `MPC.semiHonestAdvantage` for
`MPC.batchOTFunctionality d Msg` against coalition `{0}` (OT-Sender). -/
theorem BaseOTScheme.corruptSenderAdv_ofMPCProtocol {d : ℕ} {Msg : Type}
    {spec : MPC.MultiOracleSpec} {sc : MPC.Schedule 2 spec} {Coins : Fin 2 → Type}
    (proto : MPC.Protocol 2 spec sc
      ((MPC.batchOTSpec d Msg).Query ()) Coins ((MPC.batchOTSpec d Msg).Answer ()))
    (W : MPC.MultiOracleWorld spec) (failProb : ℝ≥0)
    (hcorr : MPCBatchOTCorrect proto W failProb)
    (simS : (Fin d → Bool → Msg) →
      ProbComp (MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) Coins sc 0))
    (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) Coins sc 0 × (Fin d → Msg) →
      ProbComp Bool) :
    (BaseOTScheme.ofMPCProtocol (d := d) (Msg := Msg) proto W failProb hcorr).corruptSenderAdv
      simS m γ D =
      MPC.semiHonestAdvantage proto W (MPC.batchOTFunctionality d Msg) {0}
        (fun xI _ => MPC.singletonView <$> simS (xI ⟨0, Finset.mem_singleton_self 0⟩))
        (Fin.cases (motive := (MPC.batchOTSpec d Msg).Query ()) m fun _ => γ)
        (fun p => D (p.1 ⟨0, Finset.mem_singleton_self 0⟩, p.2 1)) := by
  rw [BaseOTScheme.corruptSenderAdv, MPC.semiHonestAdvantage, Game.advantage_comm]
  congr 1
  · simp only [MPC.eval_idealJoint, MPC.batchOTFunctionality, MPC.Functionality.ofDeterministic,
      MPC.batchOTAnswer, MPC.singletonView, Finset.restrict, pmf_norm, PMF.map, Function.comp_def]
    rfl
  · simp only [BaseOTScheme.ofMPCProtocol, MPC.Protocol.eval_realJointProg, MPC.Protocol.realJoint,
      PMF.map, pmf_norm, Prod.map, id_eq, Function.comp_def, Finset.restrict]

/-- `BaseOTScheme.corruptReceiverAdv` on `ofMPCProtocol` equals `MPC.semiHonestAdvantage` for
`MPC.batchOTFunctionality d Msg` against coalition `{1}` (OT-Receiver). -/
theorem BaseOTScheme.corruptReceiverAdv_ofMPCProtocol {d : ℕ} {Msg : Type}
    {spec : MPC.MultiOracleSpec} {sc : MPC.Schedule 2 spec} {Coins : Fin 2 → Type}
    (proto : MPC.Protocol 2 spec sc
      ((MPC.batchOTSpec d Msg).Query ()) Coins ((MPC.batchOTSpec d Msg).Answer ()))
    (W : MPC.MultiOracleWorld spec) (failProb : ℝ≥0)
    (hcorr : MPCBatchOTCorrect proto W failProb)
    (simR : (Fin d → Bool) → (Fin d → Msg) →
      ProbComp (MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) Coins sc 1))
    (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Msg) × MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) Coins sc 1 →
      ProbComp Bool) :
    (BaseOTScheme.ofMPCProtocol (d := d) (Msg := Msg) proto W failProb hcorr).corruptReceiverAdv
      simR m γ D =
      MPC.semiHonestAdvantage proto W (MPC.batchOTFunctionality d Msg) {1}
        (fun xI outI => MPC.singletonView <$>
          simR (xI ⟨1, Finset.mem_singleton_self 1⟩) (outI ⟨1, Finset.mem_singleton_self 1⟩))
        (Fin.cases (motive := (MPC.batchOTSpec d Msg).Query ()) m fun _ => γ)
        (fun p => D (p.2 1, p.1 ⟨1, Finset.mem_singleton_self 1⟩)) := by
  rw [BaseOTScheme.corruptReceiverAdv, MPC.semiHonestAdvantage, Game.advantage_comm]
  congr 1
  · simp only [MPC.eval_idealJoint, MPC.batchOTFunctionality, MPC.Functionality.ofDeterministic,
      MPC.batchOTAnswer, MPC.singletonView, Finset.restrict, pmf_norm, PMF.map, Function.comp_def]
    rfl
  · simp only [BaseOTScheme.ofMPCProtocol, MPC.Protocol.eval_realJointProg, MPC.Protocol.realJoint,
      PMF.map, pmf_norm, Prod.map, id_eq, Function.comp_def, Finset.restrict]

/-- The library's sequential batched-OT protocol `MPC.seqBatchOT d Msg` in the ideal single-OT
world `MPC.otWorld Msg` satisfies `MPCBatchOTCorrect` with `failProb = 0`. -/
theorem mpcBatchOTCorrect_seqBatchOT (d : ℕ) (Msg : Type) :
    MPCBatchOTCorrect (MPC.seqBatchOT d Msg) (MPC.otWorld Msg) 0 := fun m γ => by
  have hmap :
      ((MPC.seqBatchOT d Msg).evalWith (MPC.otWorld Msg)
        (Fin.cases (motive := (MPC.batchOTSpec d Msg).Query ()) m fun _ => γ)).map
          (fun p => (p.2 1 : Fin d → Msg)) = PMF.pure (fun i => m i (γ i)) :=
    (congrArg (PMF.map fun p => (p.2 1 : Fin d → Msg))
      (MPC.evalWith_seqBatchOT d Msg _)).trans (PMF.pure_map _ _)
  simpa only [ENNReal.coe_zero] using hmap.symm ▸ CloseTo.refl (PMF.pure fun i => m i (γ i))

/-- Instantiates `BaseOTScheme.ofMPCProtocol` on the library's `MPC.seqBatchOT` protocol in the
single-transfer world `MPC.otWorld`, exercising both `corruptSenderAdv_ofMPCProtocol` and
`corruptReceiverAdv_ofMPCProtocol` via `mpcBatchOTCorrect_seqBatchOT` and
`MPC.perfectSemiHonestPrivate_seqBatchOT`. -/
private example (d : ℕ) (Msg : Type) :
    let ot := BaseOTScheme.ofMPCProtocol (d := d) (Msg := Msg)
      (MPC.seqBatchOT d Msg) (MPC.otWorld Msg) 0 (mpcBatchOTCorrect_seqBatchOT d Msg)
    let simS : (Fin d → Bool → Msg) →
        ProbComp (MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) (fun _ => Unit)
          (MPC.seqBatchOTSchedule d Msg) 0) :=
      fun m => pure ⟨m, (), MPC.seqOTReceived d 0 (MPC.batchOTRoundAnswers 0 ())⟩
    let simR : (Fin d → Bool) → (Fin d → Msg) →
        ProbComp (MPC.PartyView ((MPC.batchOTSpec d Msg).Query ()) (fun _ => Unit)
          (MPC.seqBatchOTSchedule d Msg) 1) :=
      fun γ chosen => pure ⟨γ, (), MPC.seqOTReceived d 1 (MPC.batchOTRoundAnswers 1 chosen)⟩
    ot.failProb = 0 ∧
      (∀ m γ D, ot.corruptSenderAdv simS m γ D = 0) ∧
      (∀ m γ D, ot.corruptReceiverAdv simR m γ D = 0) := by
  intro ot simS simR
  refine ⟨rfl, fun m γ D => ?_, fun m γ D => ?_⟩
  · rw [BaseOTScheme.corruptSenderAdv_ofMPCProtocol]
    have hsim : (fun xI _ => MPC.singletonView <$> simS (xI ⟨0, Finset.mem_singleton_self 0⟩)) =
        MPC.seqBatchOTSim d Msg {0} := by
      funext xI yI
      simp only [simS, MPC.seqBatchOTSim, map_pure]
      congr 1; funext ⟨i, hi⟩
      rw [Finset.mem_singleton] at hi; subst hi; rfl
    rw [hsim]
    exact (MPC.perfectSemiHonestPrivate_seqBatchOT d Msg).semiHonestAdvantage_eq_zero _ _ _
  · rw [BaseOTScheme.corruptReceiverAdv_ofMPCProtocol]
    have hsim : (fun xI outI => MPC.singletonView <$>
          simR (xI ⟨1, Finset.mem_singleton_self 1⟩) (outI ⟨1, Finset.mem_singleton_self 1⟩)) =
        MPC.seqBatchOTSim d Msg {1} := by
      funext xI outI
      simp only [simR, MPC.seqBatchOTSim, map_pure]
      congr 1; funext ⟨i, hi⟩
      rw [Finset.mem_singleton] at hi; subst hi; rfl
    rw [hsim]
    exact (MPC.perfectSemiHonestPrivate_seqBatchOT d Msg).semiHonestAdvantage_eq_zero _ _ _

end Cslib.Crypto.Protocols.OT
