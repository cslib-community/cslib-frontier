/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition
import CslibFrontier.Probability.PMF.Bind

/-!
# Conditional Concrete Composition Transfers for Plain-Model Yao

This module packages the hybrid-to-plain-model composition bounds of
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainComposition.lean` into conditional concrete
`Game.IndistinguishableWithin` transfer steps and concrete-to-asymptotic recovery.

## Scope and admission assumptions

Every theorem in this module is a **conditional resource-admission transfer step**, not a
standalone plain-model security endpoint (`#6045` stays open for an explicit plain-model resource
class and proved admission of the constructed reductions):

* The transfer protocol `OT` is parameterized over an arbitrary `spec₂ : MultiOracleSpec` (with
  `noOracleSpec` recovering the plain-model instance), and every bound assumes a caller-supplied
  OT security hypothesis `hot` quantified at the matching security parameter `n` (`0 < n`).
* Every theorem assumes caller-supplied admission premises (`hwithinOT` for the constructed
  transfer distinguishers `oneSidedTransferDistinguisher` / `transferDistinguisher`, and
  `hwithinG` for `evaluatorDistinguisherToPrvSim`); no cost or efficiency certificate is
  constructed here.
* `composedProtocol_evaluator_indistinguishable_of_transfer` assumes caller-supplied polynomial
  schedule existence (`hsched`, applied eventually for `n ≥ 1` via `Filter.atTop`) together with
  negligibility of the mapped concrete error schedules (`hnegG`, `hnegOT`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.yaoComposedOneSidedIdealGame`,
  `Cslib.Crypto.Protocols.MPC.Yao.yaoComposedOneSidedRealGame`: concrete ideal/real joint games for
  `composedOneSidedProtocol`.
* `Cslib.Crypto.Protocols.MPC.Yao.yaoComposedIdealGame`,
  `Cslib.Crypto.Protocols.MPC.Yao.yaoComposedRealGame`: concrete ideal/real joint games for
  `composedProtocol`.
* `Cslib.Crypto.Protocols.MPC.Yao.batchOTIdealGame`,
  `Cslib.Crypto.Protocols.MPC.Yao.batchOTRealGame`: concrete ideal/real games for `batchOTSpec`.
* `Cslib.Crypto.Protocols.MPC.Yao.prvSimGame`: concrete `prv.sim` distinguishing game for `G`.

## Main results

* `composedOneSidedProtocol_garbler_indistinguishableWithin_of_transfer`,
  `composedProtocol_garbler_indistinguishableWithin_of_transfer`: conditional corrupted-garbler
  (`{0}`) concrete transfer steps assuming `hot` and `hwithinOT`.
* `Cslib.Crypto.Protocols.MPC.Yao.composedProtocol_evaluator_indistinguishableWithin_of_transfer`:
  conditional corrupted-evaluator (`{1}`) concrete `ε_G + ε_OT` transfer step assuming `hgarble`,
  `hot`, `hwithinG`, and `hwithinOT`.
* `Cslib.Crypto.Protocols.MPC.Yao.composedProtocol_evaluator_indistinguishable_of_transfer`:
  conditional concrete-to-asymptotic `Game.Indistinguishable` recovery for `{1}` assuming
  eventual schedule membership (`hsched`) and negligible mapped error bounds (`hnegG`, `hnegOT`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability
open scoped ENNReal NNReal

section Composition

variable {Fn Λ : Type} {G : Scheme Fn}
variable {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}

/-- Concrete ideal joint view-and-output game for `composedOneSidedProtocol`. -/
@[expose] noncomputable def yaoComposedOneSidedIdealGame (G : Scheme Fn) (c : Params G)
    (I : Finset (Fin 2))
    (sim : ∀ (_n : ℕ), CoalitionSimulator (Schedule.compose (fun _ => sc₂) (oneSidedSchedule c))
      (Input c) (Schedule.ComposedCoins (fun _ => Coins₂) Coins (oneSidedSchedule c))
      (fun _ => List Bool) I)
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (oneSidedSchedule c))
      (Schedule.compose (fun _ => sc₂) (oneSidedSchedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval ((idealJoint (oneSidedFunctionality G c) I (sim n) x).bind (D n))

/-- Concrete real joint view-and-output game for `composedOneSidedProtocol`. -/
@[expose] noncomputable def yaoComposedOneSidedRealGame (G : Scheme Fn) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (oneSidedSchedule c))
      (Schedule.compose (fun _ => sc₂) (oneSidedSchedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((composedOneSidedProtocol G n c (OT n)).realJoint (W₂ n) I x).bind
    fun res => ProbComp.eval (D n res)

/-- Concrete ideal joint view-and-output game for `composedProtocol`. -/
@[expose] noncomputable def yaoComposedIdealGame (G : Scheme Fn) (c : Params G)
    (I : Finset (Fin 2))
    (sim : ∀ (_n : ℕ), CoalitionSimulator (Schedule.compose (fun _ => sc₂) (schedule c))
      (Input c) (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
      (fun _ => List Bool) I)
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
      (Schedule.compose (fun _ => sc₂) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval ((idealJoint (functionality G c) I (sim n) x).bind (D n))

/-- Concrete real joint view-and-output game for `composedProtocol`. -/
@[expose] noncomputable def yaoComposedRealGame (G : Scheme Fn) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
      (Schedule.compose (fun _ => sc₂) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((composedProtocol G n c (OT n)).realJoint (W₂ n) I x).bind
    fun res => ProbComp.eval (D n res)

/-- Concrete ideal game wrapper for the batched `OT` subprotocol on query tuple `q`. -/
@[expose] noncomputable def batchOTIdealGame (k : ℕ) (L : Type) {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (J : Finset (Fin 2))
    (S₂ : ∀ (_n : ℕ), CoalitionSimulator sc₂ ((batchOTSpec k L).Query ()) Coins₂
      ((batchOTSpec k L).Answer ()) J)
    (q : (i : Fin 2) → (batchOTSpec k L).Query () i)
    (D : ∀ (_n : ℕ), ((i : J) → PartyView ((batchOTSpec k L).Query ()) Coins₂ sc₂ i) ×
      ((i : Fin 2) → (batchOTSpec k L).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval ((idealJoint (batchOTFunctionality k L) J (S₂ n) q).bind (D n))

/-- Concrete real game wrapper for the batched `OT` subprotocol on query tuple `q`. -/
@[expose] noncomputable def batchOTRealGame (k : ℕ) (L : Type) {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂ ((batchOTSpec k L).Query ()) Coins₂
      ((batchOTSpec k L).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂) (J : Finset (Fin 2))
    (q : (i : Fin 2) → (batchOTSpec k L).Query () i)
    (D : ∀ (_n : ℕ), ((i : J) → PartyView ((batchOTSpec k L).Query ()) Coins₂ sc₂ i) ×
      ((i : Fin 2) → (batchOTSpec k L).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((OT n).realJoint (W₂ n) J q).bind fun res => ProbComp.eval (D n res)

private theorem transfer_tsum_le {α : Type} (μ : PMF α) (k : ℕ)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂ ((batchOTSpec k (List Bool)).Query ()) Coins₂
      ((batchOTSpec k (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂) (J : Finset (Fin 2))
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (K : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec k (List Bool)).Query ()) Coins₂
        ((batchOTSpec k (List Bool)).Answer ()) K)
    (q : α → (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i)
    (D : α → ((i : Composition.subCoalition (Function.Embedding.refl (Fin 2)) J) →
        PartyView ((batchOTSpec k (List Bool)).Query ()) Coins₂ sc₂ i) ×
      ((i : Fin 2) → (batchOTSpec k (List Bool)).Answer () i) → ProbComp Bool)
    (n : ℕ) {ε : ℝ≥0}
    (hstep : ∀ a, Game.advantage
      (batchOTIdealGame k (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) J)
        (fun m => S₂ m () _) (q a) (fun _ => D a) n)
      (batchOTRealGame k (List Bool) OT W₂
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) J)
        (q a) (fun _ => D a) n) ≤ ε) :
    ∑' a, μ a * (semiHonestAdvantage (OT n) (W₂ n) (batchOTFunctionality k (List Bool))
      (Composition.subCoalition (Function.Embedding.refl (Fin 2)) J)
      (S₂ n () (Composition.subCoalition (Function.Embedding.refl (Fin 2)) J))
      (q a) (D a) : ℝ≥0∞) ≤ ε :=
  Probability.PMF.tsum_mul_le_of_forall_le μ fun a => ENNReal.coe_le_coe.mpr (hstep a)

private theorem garbler_advantage_le_of_transfer {α : Type} (gIdeal gReal : Game)
    (μ : PMF α) (k : ℕ)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂ ((batchOTSpec k (List Bool)).Query ()) Coins₂
      ((batchOTSpec k (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂)
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (K : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec k (List Bool)).Query ()) Coins₂
        ((batchOTSpec k (List Bool)).Answer ()) K)
    (q : α → (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i)
    (D : α → ((i : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) →
        PartyView ((batchOTSpec k (List Bool)).Query ()) Coins₂ sc₂ i) ×
      ((i : Fin 2) → (batchOTSpec k (List Bool)).Answer () i) → ProbComp Bool)
    (n : ℕ) {ε : ℝ≥0}
    (hle : (Game.advantage gIdeal gReal : ℝ≥0∞) ≤
      ∑' a, μ a * (semiHonestAdvantage (OT n) (W₂ n) (batchOTFunctionality k (List Bool))
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (S₂ n () (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}))
        (q a) (D a) : ℝ≥0∞))
    (hstep : ∀ a, Game.advantage
      (batchOTIdealGame k (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun m => S₂ m () _) (q a) (fun _ => D a) n)
      (batchOTRealGame k (List Bool) OT W₂
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (q a) (fun _ => D a) n) ≤ ε) :
    Game.advantage gIdeal gReal ≤ ε :=
  ENNReal.coe_le_coe.mp (hle.trans (transfer_tsum_le μ k OT W₂ {0} S₂ q D n hstep))

/-- **Conditional corrupted-garbler (`{0}`) concrete transfer step for `composedOneSidedProtocol`**:
transfers `OT`'s concrete `(WithinOT, ε_OT)` bound at matching parameter `n` (`0 < n`) assuming
caller-supplied `WithinOT` admission (`hwithinOT`) for the constructed
`oneSidedTransferDistinguisher` (`#6045`). -/
theorem composedOneSidedProtocol_garbler_indistinguishableWithin_of_transfer
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂)
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinOT : ℕ → ResourceOT →
      (∀ (_n : ℕ), ((s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) →
          PartyView ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂ sc₂ s) ×
        ((s : Fin 2) → (batchOTSpec c.evaluatorLen (List Bool)).Answer () s) → ProbComp Bool) →
      Prop)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hot : ∀ n resOT r_coins D_OT, 0 < n → WithinOT n resOT D_OT →
      Game.advantage
        (batchOTIdealGame c.evaluatorLen (List Bool)
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (fun k => S₂ k () _) (transferQueries n c x r_coins) D_OT n)
        (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (transferQueries n c x r_coins) D_OT n) ≤ ε_OT n resOT)
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        oneSidedTransferDistinguisher n c (S₂ n) {0} x r_coins (D n))) :
    Game.IndistinguishableWithin
      (yaoComposedOneSidedIdealGame G c {0}
        (fun n => composeSim (oneSidedProtocol G n c) (oneSidedGarblerSim G n c) (S₂ n)) x)
      (yaoComposedOneSidedRealGame G c OT W₂ {0} x)
      (fun n res D => 0 < n ∧ Within n res D) (fun n res => ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  exact garbler_advantage_le_of_transfer _ _ _ c.evaluatorLen OT W₂ S₂
    (transferQueries n c x) (fun r_coins => oneSidedTransferDistinguisher n c (S₂ n) {0} x r_coins
      (D n)) n
    (semiHonestAdvantage_composedOneSidedProtocol_garbler_le_transfer
      hproj hcorrect hn c (OT n) (W₂ n) (S₂ n) x (D n))
    (fun r_coins => hot n (mapResOT n res) r_coins _ hn (hwithinOT n res r_coins D hn hD))

/-- **Conditional corrupted-garbler (`{0}`) concrete transfer step for `composedProtocol`**:
transfers `OT`'s concrete `(WithinOT, ε_OT)` bound at matching parameter `n` (`0 < n`) with `0`
hybrid garbler loss assuming caller-supplied `WithinOT` admission (`hwithinOT`) for the
constructed `transferDistinguisher` (`#6045`). -/
theorem composedProtocol_garbler_indistinguishableWithin_of_transfer
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂)
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hot : ∀ n resOT r_coins D_OT, 0 < n → WithinOT n resOT D_OT →
      Game.advantage
        (batchOTIdealGame c.evaluatorLen (List Bool)
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (fun k => S₂ k () _) (transferQueries n c x r_coins) D_OT n)
        (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (transferQueries n c x r_coins) D_OT n) ≤ ε_OT n resOT)
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        transferDistinguisher n c (S₂ n) {0} x r_coins (D n))) :
    Game.IndistinguishableWithin
      (yaoComposedIdealGame G c {0}
        (fun n => composeSim (protocol G n c) (garblerSim G n c) (S₂ n)) x)
      (yaoComposedRealGame G c OT W₂ {0} x)
      (fun n res D => 0 < n ∧ Within n res D) (fun n res => ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  exact garbler_advantage_le_of_transfer _ _ _ c.evaluatorLen OT W₂ S₂
    (transferQueries n c x) (fun r_coins => transferDistinguisher n c (S₂ n) {0} x r_coins (D n))
    n
    (semiHonestAdvantage_composedProtocol_garbler_le_transfer
      hproj hcorrect hn c (OT n) (W₂ n) (S₂ n) x (D n))
    (fun r_coins => hot n (mapResOT n res) r_coins _ hn (hwithinOT n res r_coins D hn hD))

/-- Concrete `prv.sim` distinguishing game (`b = false` simulated, `b = true` real) for a garbling
scheme `G`, side information `Φ`, and simulator `S`. -/
@[expose] noncomputable def prvSimGame (G : Scheme Fn) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (b : Bool) (B : PrvSimAdversary Fn Unit) (n : ℕ) : Game :=
  ProbComp.eval (prvSimExperiment G Φ n (S n) B b)

/-- **Conditional corrupted-evaluator (`{1}`) concrete `ε_G + ε_OT` transfer step**: assumes
`prv.sim` concrete security `hgarble` for `G`, OT security `hot` at matching parameter `n`, and
caller-supplied admission premises `hwithinG` and `hwithinOT` for the constructed
`evaluatorDistinguisherToPrvSim` and `transferDistinguisher` (`#6045`). -/
theorem composedProtocol_evaluator_indistinguishableWithin_of_transfer
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (OT : ∀ _n, Protocol 2 spec₂ sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ _n, MultiOracleWorld spec₂)
    (S₂ : ∀ _n, (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceG ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinG : ℕ → ResourceG → PrvSimAdversary Fn Unit → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (mapResG : ℕ → Resource → ResourceG)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_G : ℕ → ResourceG → ℝ≥0)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hgarble : Game.IndistinguishableWithin (prvSimGame G Φ S false) (prvSimGame G Φ S true)
      WithinG ε_G)
    (hot : ∀ n resOT r_coins D_OT, 0 < n → WithinOT n resOT D_OT →
      Game.advantage
        (batchOTIdealGame c.evaluatorLen (List Bool)
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (fun k => S₂ k () _) (transferQueries n c x r_coins) D_OT n)
        (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (transferQueries n c x r_coins) D_OT n) ≤ ε_OT n resOT)
    (hwithinG : ∀ n res D, 0 < n → Within n res D → WithinG n (mapResG n res)
      (evaluatorDistinguisherToPrvSim c x
        (composeDistinguisher (protocol G n c) (S₂ n) {1} x (D n))))
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        transferDistinguisher n c (S₂ n) {1} x r_coins (D n))) :
    Game.IndistinguishableWithin
      (yaoComposedIdealGame G c {1}
        (fun n => composeSim (protocol G n c) (evaluatorSim G Φ S n c) (S₂ n)) x)
      (yaoComposedRealGame G c OT W₂ {1} x)
      (fun n res D => 0 < n ∧ Within n res D)
      (fun n res => ε_G n (mapResG n res) + ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  have hle := semiHonestAdvantage_composedProtocol_evaluator_le_transfer
    hproj hcorrect hn c Φ S (OT n) (W₂ n) (S₂ n) x (D n)
  have hg : (prvSimAdvantage G Φ n (S n) (evaluatorDistinguisherToPrvSim c x
      (composeDistinguisher (protocol G n c) (S₂ n) {1} x (D n))) : ℝ≥0∞) ≤
      ε_G n (mapResG n res) :=
    ENNReal.coe_le_coe.mpr (hgarble n (mapResG n res) _ (hwithinG n res D hn hD))
  have hot' := transfer_tsum_le (ProbComp.eval (OracleComp.pi (protocol G n c).sampleCoins))
    c.evaluatorLen OT W₂ {1} S₂ (transferQueries n c x)
    (fun r_coins => transferDistinguisher n c (S₂ n) {1} x r_coins (D n)) n
    fun r_coins => hot n (mapResOT n res) r_coins _ hn (hwithinOT n res r_coins D hn hD)
  exact ENNReal.coe_le_coe.mp (hle.trans (by
    simpa only [← ENNReal.coe_add] using add_le_add hg hot'))

/-- **Conditional concrete-to-asymptotic corrupted-evaluator (`{1}`) transfer recovery**: assuming
concrete bounds `hgarble`, `hot`, caller-supplied admission premises `hwithinG` / `hwithinOT`,
eventual polynomial schedule existence `hsched`, and negligible mapped error schedules `hnegG` and
`hnegOT`, `composedProtocol` is asymptotically `Game.Indistinguishable` against `Admissible`
(`#6045`). -/
theorem composedProtocol_evaluator_indistinguishable_of_transfer
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂)
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceG ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinG : ℕ → ResourceG → PrvSimAdversary Fn Unit → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (Admissible : _ → Prop) (PolyResource : (ℕ → Resource) → Prop)
    (mapResG : ℕ → Resource → ResourceG) (mapResOT : ℕ → Resource → ResourceOT)
    (ε_G : ℕ → ResourceG → ℝ≥0) (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hgarble : Game.IndistinguishableWithin (prvSimGame G Φ S false) (prvSimGame G Φ S true)
      WithinG ε_G)
    (hot : ∀ n resOT r_coins D_OT, 0 < n → WithinOT n resOT D_OT →
      Game.advantage
        (batchOTIdealGame c.evaluatorLen (List Bool)
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (fun k => S₂ k () _) (transferQueries n c x r_coins) D_OT n)
        (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (transferQueries n c x r_coins) D_OT n) ≤ ε_OT n resOT)
    (hwithinG : ∀ n res D, 0 < n → Within n res D → WithinG n (mapResG n res)
      (evaluatorDistinguisherToPrvSim c x
        (composeDistinguisher (protocol G n c) (S₂ n) {1} x (D n))))
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        transferDistinguisher n c (S₂ n) {1} x r_coins (D n)))
    (hsched : ∀ D, Admissible D →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) D)
    (hnegG : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε_G n (mapResG n (r n))))
    (hnegOT : ∀ r : ℕ → Resource, PolyResource r →
      Negligible (fun n => ε_OT n (mapResOT n (r n)))) :
    Game.Indistinguishable
      (yaoComposedIdealGame G c {1}
        (fun n => composeSim (protocol G n c) (evaluatorSim G Φ S n c) (S₂ n)) x)
      (yaoComposedRealGame G c OT W₂ {1} x) Admissible := by
  intro D hD
  obtain ⟨r, hr, hwithin⟩ := hsched D hD
  have hconc := composedProtocol_evaluator_indistinguishableWithin_of_transfer
    hproj hcorrect c Φ S OT W₂ S₂ x Within WithinG WithinOT mapResG mapResOT ε_G ε_OT
    hgarble hot hwithinG hwithinOT
  exact negligible_of_eventually_le ((hnegG r hr).add (hnegOT r hr))
    (hwithin.mp (Filter.eventually_atTop.mpr ⟨1, fun n hn hw => hconc n (r n) D ⟨hn, hw⟩⟩))

end Composition

end Cslib.Crypto.Protocols.MPC.Yao
