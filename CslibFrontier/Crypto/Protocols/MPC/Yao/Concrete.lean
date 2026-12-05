/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
public import CslibFrontier.Crypto.Protocols.MPC.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `(t, q, ε)` `Game.IndistinguishableWithin` security for Yao garbled circuits

This module provides concrete `Game.IndistinguishableWithin` bounds across all layers of Yao's
two-party protocol:

1. **Garbling schemes (`PointPermute.scheme` and `HalfGates.scheme`):** wire-and-gate-scaled
   concrete `prv.sim` indistinguishability (`dyadicSize (P k) * εPRF`) and `2 * q ≤ 2 ^ k`
   circular correlation-robustness indistinguishability.
2. **Ideal OT hybrid model (`Yao.oneSidedFamily`, `Yao.family`):** `0`-error unconditional
   concrete garbler (`{0}`) security from `n ≥ 1`, concrete evaluator (`{1}`) security via
   `Yao.oneSidedEvaluatorToPrvSim` / `Yao.evaluatorToPrvSim`, and recovery of
   `Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure` /
   `yaoHybridSemiHonestSecure`.
3. **Plain-model OT composition (`Yao.composedOneSidedProtocol`, `Yao.composedProtocol`, and
   `Yao.kdfDDHProbFamily`):** concrete transfer composition bounds adding the expected OT
   subprotocol advantage, `kdfDDHProbFamily` statistical garbler security
   (`(c n).evaluatorLen * (2 / 2 ^ n)`), and `kdfDDHProbFamily` evaluator reduction with explicit
   `2 ^ L n` transfer-count scaling over concrete `PrvSim`, `KDF`, and `DDH` bounds plus
   `18 / 2 ^ n` fair-coin error.

## Main results

* `Cslib.Crypto.Garbling.PointPermute.prvSim_indistinguishableWithin`: concrete
  wire-and-gate-scaled PRF reduction (`dyadicSize (P k) * εPRF`) for point-and-permute garbling.
* `Cslib.Crypto.Garbling.HalfGates.prvSim_indistinguishableWithin`: concrete CCR reduction
  (`1 * εCCR`) for half-gates garbling.
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedFamily_garbler_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.Yao.family_garbler_indistinguishableWithin`: unconditional
  concrete hybrid-model garbler privacy.
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedFamily_evaluator_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.Yao.family_evaluator_indistinguishableWithin`: concrete evaluator
  reductions in the ideal `batchOTWorld` hybrid model.
* `Cslib.Crypto.Protocols.MPC.Yao.composedProtocol_garbler_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedProtocol_evaluator_indistinguishableWithin`: concrete
  composition with an arbitrary OT subprotocol (`Yao.PlainComposition`).
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_garbler_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_evaluator_indistinguishableWithin`: plain-model
  concrete garbler and `2 ^ L n`-scaled evaluator security for `Yao.kdfDDHProbFamily`.
-/

public section

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete gate-scaled `prv.sim` security for Point-and-Permute and Half-Gates -/

namespace Cslib.Crypto.Garbling.PointPermute

/-- **Concrete wire-and-gate-scaled `prv.sim` bound for point-and-permute garbling.** If every
circuit `B` chooses satisfies `n + q ≤ P k` and `8 * P k ≤ 2 ^ k`, then concrete PRF
indistinguishability with error `εPRF` against
`(labelCodec k).adapt (prvSimReduction family B P k [])` yields concrete `prv.sim` security with
factor `Probability.dyadicSize (P k)`. -/
theorem prvSim_indistinguishableWithin {family : List Bool → List Bool → List Bool}
    {σ : Type} {Adversary Resource : Type*}
    (P : ℕ → ℕ) (extract : Adversary → (ℕ → PrvSimAdversary ValidCircuit σ))
    (WithinB : ℕ → Resource → Adversary → Prop)
    (WithinPRF : (k : ℕ) → Resource →
      PRF.Adversary (BitString k) (BitString (k + 1) × Bool) → Prop)
    (εPRF : ℕ → Resource → ℝ≥0)
    (hPRF : ∀ k r (D : PRF.Adversary (BitString k) (BitString (k + 1) × Bool)),
      WithinPRF k r D →
      PRF.advantage (PRF.label (PRF.atLevel family (k + 1))) D ≤ εPRF k r)
    (hBound : ∀ k r adv, WithinB k r adv →
      (∀ query state, (query, state) ∈ (ProbComp.eval ((extract adv k).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ P k) ∧
      8 * P k ≤ 2 ^ k ∧
      WithinPRF k r ((labelCodec k).adapt (prvSimReduction family (extract adv) P k []))) :
    Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval
        (prvSimExperiment (scheme family) phiTopo k (simWord family k) (extract adv k) true))
      (fun adv k => ProbComp.eval
        (prvSimExperiment (scheme family) phiTopo k (simWord family k) (extract adv k) false))
      WithinB (fun k r => Probability.dyadicSize (P k) * εPRF k r) := by
  intro k r adv hadv
  obtain ⟨hP, hk, hprf⟩ := hBound k r adv hadv
  rw [Game.advantage_comm]
  change prvSimAdvantage (scheme family) phiTopo k (simWord family k) (extract adv k) ≤
    (Probability.dyadicSize (P k) : ℝ≥0) * εPRF k r
  rw [prvSimAdvantage_simWord_eq family (extract adv) P k hP hk]
  exact mul_le_mul_of_nonneg_left (hPRF k r _ hprf) zero_le

end Cslib.Crypto.Garbling.PointPermute

namespace Cslib.Crypto.Garbling.HalfGates

/-- **Concrete gate-bounded `prv.sim` bound for half-gates garbling.** Whenever every valid
circuit chosen by `B k` satisfies `2 * q ≤ 2 ^ k`, concrete CCR indistinguishability `εCCR`
transfers directly to `HalfGates.scheme hash` with `0` extra loss. -/
theorem prvSim_indistinguishableWithin {hash : List Bool → List Bool → List Bool}
    {σ : Type} {Adversary Resource : Type*}
    (extract : Adversary → (ℕ → PrvSimAdversary XorAndCircuit σ))
    (WithinB : ℕ → Resource → Adversary → Prop)
    (WithinCCR : (k : ℕ) → Resource →
      PRF.Adversary (CCR.Query (BitString (k + 1) × Bool) (BitString k))
        (BitString (k + 1) × Bool) → Prop)
    (εCCR : ℕ → Resource → ℝ≥0)
    (hCCR : ∀ k r (D : PRF.Adversary (CCR.Query (BitString (k + 1) × Bool) (BitString k))
        (BitString (k + 1) × Bool)),
      WithinCCR k r D →
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset D ≤ εCCR k r)
    (hBound : ∀ k r adv, WithinB k r adv →
      (∀ query state, (query, state) ∈ (ProbComp.eval ((extract adv k).choose ())).support →
        query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ k) ∧
      WithinCCR k r ((CCR.codec k).adapt (prvSimReduction hash (extract adv) k []))) :
    Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval
        (prvSimExperiment (scheme hash) (SideInfo.circ (scheme hash)) k
          (simWord hash k) (extract adv k) true))
      (fun adv k => ProbComp.eval
        (prvSimExperiment (scheme hash) (SideInfo.circ (scheme hash)) k
          (simWord hash k) (extract adv k) false))
      WithinB εCCR := by
  intro k r adv hadv
  obtain ⟨hq, hccr⟩ := hBound k r adv hadv
  rw [Game.advantage_comm]
  change prvSimAdvantage (scheme hash) (SideInfo.circ (scheme hash)) k
    (simWord hash k) (extract adv k) ≤ εCCR k r
  rw [prvSimAdvantage_simWord_eq hash (extract adv) k hq]
  exact hCCR k r _ hccr

end Cslib.Crypto.Garbling.HalfGates

/-! ### Ideal OT hybrid-model and plain-model concrete Yao security -/

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib.Crypto.Garbling

section HybridModel

variable {Fn Λ : Type} (G : Scheme Fn)

private theorem advantage_pos_or_zero {g₁ g₂ : Game} {n : ℕ}
    (h : 0 < n → g₁ = g₂) :
    Game.advantage g₁ g₂ ≤ if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn, Game.advantage_le_one]
  · simp [hn, h (Nat.pos_of_ne_zero hn)]

/-- **Unconditional concrete hybrid-model garbler privacy (`Yao.oneSidedFamily`)**: `0` error at
every `n ≥ 1` (`1` at `n = 0`) against arbitrary resource-bounded environments. -/
theorem oneSidedFamily_garbler_indistinguishableWithin {Resource : Type*}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (setup : ℕ → PMF (Params G))
    (Within : ℕ → Resource → Environment (oneSidedFamily G) {0} → Prop) :
    Game.IndistinguishableWithin ((oneSidedFamily G).realGame setup {0})
      ((oneSidedFamily G).idealGame setup {0} (oneSidedGarblerSim G))
      Within (fun n _ => if n = 0 then 1 else 0) := by
  intro n _ Z _
  refine advantage_pos_or_zero fun hn => ?_
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
    idealJoint_oneSidedGarblerSim hproj hcorrect hn]

/-- Concrete `ProtocolFamily.SemiHonestWithin` form of hybrid-model garbler privacy for
`Yao.oneSidedFamily`. -/
theorem oneSidedFamily_garbler_semiHonestWithin {Resource : Type*} {encFn : Fn ↪ List Bool}
    (hcoins : ComputableInPolyTime (fun (k, f) => G.coins k f)
      (encProd encUnary encFn) encUnary)
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (setup : ℕ → PMF (Params G))
    (Within : ℕ → Resource → Environment (oneSidedFamily G) {0} → Prop) :
    (oneSidedFamily G).SemiHonestWithin setup {0} (oneSidedEncoding G encFn) Within
      (fun n _ => if n = 0 then 1 else 0) :=
  ⟨oneSidedGarblerSim G, isPPT_oneSidedGarblerSim hcoins,
    oneSidedFamily_garbler_indistinguishableWithin G hproj hcorrect setup Within⟩

/-- **Unconditional concrete hybrid-model garbler privacy (`Yao.family`)**: `0` error at every
`n ≥ 1` (`1` at `n = 0`) against arbitrary resource-bounded environments. -/
theorem family_garbler_indistinguishableWithin {Resource : Type*}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (setup : ℕ → PMF (Params G))
    (Within : ℕ → Resource → Environment (family G) {0} → Prop) :
    Game.IndistinguishableWithin ((family G).realGame setup {0})
      ((family G).idealGame setup {0} (garblerSim G))
      Within (fun n _ => if n = 0 then 1 else 0) := by
  intro n _ Z _
  refine advantage_pos_or_zero fun hn => ?_
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
    idealJoint_garblerSim hproj hcorrect hn]

/-- Concrete `ProtocolFamily.SemiHonestWithin` form of hybrid-model garbler privacy for
`Yao.family`. -/
theorem family_garbler_semiHonestWithin {Resource : Type*} {encFn : Fn ↪ List Bool}
    (hcoins : ComputableInPolyTime (fun (k, f) => G.coins k f)
      (encProd encUnary encFn) encUnary)
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (setup : ℕ → PMF (Params G))
    (Within : ℕ → Resource → Environment (family G) {0} → Prop) :
    (family G).SemiHonestWithin setup {0} (encoding G encFn) Within
      (fun n _ => if n = 0 then 1 else 0) :=
  ⟨garblerSim G, isPPT_garblerSim hcoins,
    family_garbler_indistinguishableWithin G hproj hcorrect setup Within⟩

/-- **Concrete hybrid-model evaluator reduction (`Yao.oneSidedFamily`)**: concrete `prv.sim`
indistinguishability `εPrv` against `S` under `WithinPrv` transfers to `oneSidedFamily G` against
`{1}` via `oneSidedEvaluatorToPrvSim samp` at every `n ≥ 1` (`1` at `n = 0`). -/
theorem oneSidedFamily_evaluator_indistinguishableWithin {OTRes PrvRes : Type*}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (samp : ℕ → ProbComp (Params G)) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    {WithinOT : ℕ → OTRes → Environment (oneSidedFamily G) {1} → Prop}
    {WithinPrv : ℕ → PrvRes → PrvSimAdversary Fn (ReductionState G) → Prop}
    {εPrv : ℕ → PrvRes → ℝ≥0} (mapRes : ℕ → OTRes → PrvRes)
    (hPrv : Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) B true))
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) B false)) WithinPrv εPrv)
    (hMap : ∀ n r Z, WithinOT n r Z →
      WithinPrv n (mapRes n r) (oneSidedEvaluatorToPrvSim samp Z n)) :
    Game.IndistinguishableWithin ((oneSidedFamily G).realGame (fun n => ProbComp.eval (samp n)) {1})
      ((oneSidedFamily G).idealGame (fun n => ProbComp.eval (samp n)) {1}
        (oneSidedEvaluatorSim G Φ S))
      WithinOT (fun n r => if n = 0 then 1 else εPrv n (mapRes n r)) := by
  intro n r Z hZ
  by_cases hn : n = 0
  · simp [hn, Game.advantage_le_one]
  · simp only [hn, ↓reduceIte]
    rw [advantage_oneSidedEvaluator_eq hproj hcorrect (Nat.pos_of_ne_zero hn) samp Z Φ S]
    simpa only [prvSimAdvantage, Experiment.advantage, Game.advantage_comm] using
      hPrv n (mapRes n r) (oneSidedEvaluatorToPrvSim samp Z n) (hMap n r Z hZ)

/-- **Concrete hybrid-model evaluator reduction (`Yao.family`)**: concrete `prv.sim`
indistinguishability `εPrv` against `S` under `WithinPrv` transfers to `family G` against `{1}`
via `evaluatorToPrvSim samp` at every `n ≥ 1` (`1` at `n = 0`). -/
theorem family_evaluator_indistinguishableWithin {OTRes PrvRes : Type*}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (samp : ℕ → ProbComp (Params G)) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    {WithinOT : ℕ → OTRes → Environment (family G) {1} → Prop}
    {WithinPrv : ℕ → PrvRes → PrvSimAdversary Fn (ReductionState G) → Prop}
    {εPrv : ℕ → PrvRes → ℝ≥0} (mapRes : ℕ → OTRes → PrvRes)
    (hPrv : Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) B true))
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) B false)) WithinPrv εPrv)
    (hMap : ∀ n r Z, WithinOT n r Z →
      WithinPrv n (mapRes n r) (evaluatorToPrvSim samp Z n)) :
    Game.IndistinguishableWithin ((family G).realGame (fun n => ProbComp.eval (samp n)) {1})
      ((family G).idealGame (fun n => ProbComp.eval (samp n)) {1} (evaluatorSim G Φ S))
      WithinOT (fun n r => if n = 0 then 1 else εPrv n (mapRes n r)) := by
  intro n r Z hZ
  by_cases hn : n = 0
  · simp [hn, Game.advantage_le_one]
  · simp only [hn, ↓reduceIte]
    rw [advantage_evaluator_eq hproj hcorrect (Nat.pos_of_ne_zero hn) samp Z Φ S]
    simpa only [prvSimAdvantage, Experiment.advantage, Game.advantage_comm] using
      hPrv n (mapRes n r) (evaluatorToPrvSim samp Z n) (hMap n r Z hZ)

end HybridModel

/-! ### Plain-model composition with concrete OT protocols and `kdfDDHProbFamily` -/

section PlainComposition

variable {Fn Λ : Type} (G : Scheme Fn)

private theorem ennreal_tsum_mul_le {α : Type*} (p : PMF α) (f : α → ℝ≥0) (b : ℝ≥0)
    (hf : ∀ a ∈ p.support, f a ≤ b) :
    (∑' a, p a * (f a : ℝ≥0∞)) ≤ (b : ℝ≥0∞) := by
  calc (∑' a, p a * (f a : ℝ≥0∞))
      ≤ ∑' a, p a * (b : ℝ≥0∞) := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ p.support
        · exact mul_le_mul' le_rfl (ENNReal.coe_le_coe.mpr (hf a ha))
        · have hpa : p a = 0 := by simpa [PMF.mem_support_iff] using ha
          simp [hpa]
    _ = (∑' a, p a) * (b : ℝ≥0∞) := ENNReal.tsum_mul_right
    _ = (b : ℝ≥0∞) := by simp [PMF.tsum_coe]

/-- **Concrete OT composition for a corrupted garbler (`Yao.composedProtocol`)**: at `n ≥ 1`, any
concrete transfer bound `εOT` on the batch OT subprotocol gives error `εOT` with `0` garbling
overhead. -/
theorem composedProtocol_garbler_indistinguishableWithin {Resource : Type*}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n)
    (c : Params G)
    (OT : Protocol 2 spec₂ sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : MultiOracleWorld spec₂)
    (S₂ : (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    (Within : ℕ → Resource → (((i : ({0} : Finset (Fin 2))) →
      PartyView (Input c) (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
        (Schedule.compose (fun _ => sc₂) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool) → Prop)
    (εOT : ℕ → Resource → ℝ≥0)
    (hOT : ∀ k r D, Within k r D →
      ∀ rCoins ∈ (ProbComp.eval (OracleComp.pi (protocol G n c).sampleCoins)).support,
        semiHonestAdvantage OT W₂ (batchOTFunctionality c.evaluatorLen (List Bool))
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (S₂ () (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}))
          (transferQueries n c x rCoins) (transferDistinguisher n c S₂ {0} x rCoins D) ≤
          εOT k r) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame (functionality G c) {0}
        (composeSim (protocol G n c) (garblerSim G n c) S₂) x D)
      (fun D _ => semiHonestRealGame (composedProtocol G n c OT) W₂ {0} x D)
      Within εOT := by
  intro k r D hD
  rw [← ENNReal.coe_le_coe]
  exact (semiHonestAdvantage_composedProtocol_garbler_le_transfer hproj hcorrect hn c OT W₂ S₂ x
    D).trans (ennreal_tsum_mul_le _ _ (εOT k r) (hOT k r D hD))

/-- **Concrete OT composition for a corrupted evaluator (`Yao.composedProtocol`)**: at `n ≥ 1`, a
concrete `prv.sim` error `εPrv` and a concrete batch-OT subprotocol error `εOT` add directly to
bound `Yao.composedProtocol G n c OT`. -/
theorem composedProtocol_evaluator_indistinguishableWithin {Resource : Type*}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n)
    (c : Params G) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (OT : Protocol 2 spec₂ sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : MultiOracleWorld spec₂)
    (S₂ : (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    (Within : ℕ → Resource → (((i : ({1} : Finset (Fin 2))) →
      PartyView (Input c) (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
        (Schedule.compose (fun _ => sc₂) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool) → Prop)
    (εPrv εOT : ℕ → Resource → ℝ≥0)
    (hPrv : ∀ k r D, Within k r D →
      prvSimAdvantage G Φ n (S n) (evaluatorDistinguisherToPrvSim c x
        (composeDistinguisher (protocol G n c) S₂ {1} x D)) ≤ εPrv k r)
    (hOT : ∀ k r D, Within k r D →
      ∀ rCoins ∈ (ProbComp.eval (OracleComp.pi (protocol G n c).sampleCoins)).support,
        semiHonestAdvantage OT W₂ (batchOTFunctionality c.evaluatorLen (List Bool))
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (S₂ () (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1}))
          (transferQueries n c x rCoins) (transferDistinguisher n c S₂ {1} x rCoins D) ≤
          εOT k r) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame (functionality G c) {1}
        (composeSim (protocol G n c) (evaluatorSim G Φ S n c) S₂) x D)
      (fun D _ => semiHonestRealGame (composedProtocol G n c OT) W₂ {1} x D)
      Within (fun k r => εPrv k r + εOT k r) := by
  intro k r D hD
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add]
  refine (semiHonestAdvantage_composedProtocol_evaluator_le_transfer hproj hcorrect hn c Φ S OT W₂
    S₂ x D).trans ?_
  exact add_le_add (ENNReal.coe_le_coe.mpr (hPrv k r D hD))
    (ennreal_tsum_mul_le _ _ (εOT k r) (hOT k r D hD))

/-- **Concrete statistical garbler privacy for plain-model `kdfDDHProbFamily`**: at every `n ≥ 1`,
every environment (regardless of resources) has advantage at most `(c n).evaluatorLen * (2 / 2 ^ n)`
(`1` at `n = 0`). -/
theorem kdfDDHProbFamily_garbler_indistinguishableWithin {Resource : Type*}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params G)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hT₁ : ∀ n, 0 < n → T₁ n {0} = garblerSim G n (c n))
    (hSm : ∀ n d, Sm n d {0} = maskedOTSenderSim (F.kdfPadsProb n d))
    (hS₂ : ∀ n d, S₂ n d {0} = F.ddhOTSenderSimProb n d)
    (hH : ∀ n, 0 < n →
      ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (Within : ℕ → Resource → Environment (kdfDDHProbFamily G F H c) {0} → Prop) :
    Game.IndistinguishableWithin
      ((kdfDDHProbFamily G F H c).idealGame setup {0} (kdfDDHProbSim F H c T₁ Sm S₂ {0}))
      ((kdfDDHProbFamily G F H c).realGame setup {0})
      Within (fun n _ => if n = 0 then 1 else (c n).evaluatorLen * (2 / 2 ^ n)) := by
  intro n _ Z _
  by_cases hn : n = 0
  · simp [hn, Game.advantage_le_one]
  · have hpos := Nat.pos_of_ne_zero hn
    simp only [hn, ↓reduceIte]
    exact advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le hproj hcorrect F setup H msgLen
      c T₁ Sm S₂ Z hpos (hT₁ n hpos) (hSm n) (hS₂ n) (hH n hpos) (hlabel n hpos)

/-- Concrete statistical garbler privacy implies asymptotic negligibility of
`Yao.negligible_advantage_kdfDDHProbFamily_garbler` whenever `(c n).evaluatorLen` is polynomially
bounded. -/
theorem kdfDDHProbFamily_garbler_negligible_of_concrete
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params G)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hT₁ : ∀ n, 0 < n → T₁ n {0} = garblerSim G n (c n))
    (hSm : ∀ n d, Sm n d {0} = maskedOTSenderSim (F.kdfPadsProb n d))
    (hS₂ : ∀ n d, S₂ n d {0} = F.ddhOTSenderSimProb n d)
    (hH : ∀ n, 0 < n →
      ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (hlen : PolynomiallyBounded fun n => (c n).evaluatorLen)
    (Z : Environment (kdfDDHProbFamily G F H c) {0}) :
    Negligible fun n => Game.advantage
      ((kdfDDHProbFamily G F H c).idealGame setup {0} (kdfDDHProbSim F H c T₁ Sm S₂ {0}) Z n)
      ((kdfDDHProbFamily G F H c).realGame setup {0} Z n) := by
  have hconc := kdfDDHProbFamily_garbler_indistinguishableWithin G hproj hcorrect F setup H msgLen c
    T₁ Sm S₂ hT₁ hSm hS₂ hH hlabel (fun _ (_ : Unit) _ => True)
  have hneg :
      Negligible fun n => (if n = 0 then (1 : ℝ≥0) else (c n).evaluatorLen * (2 / 2 ^ n)) := by
    refine negligible_of_eventually_le
      (((negligible_inv_two_pow.const_mul 2).polynomiallyBounded_mul hlen)) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    simp only [Nat.ne_of_gt hn, ↓reduceIte]
    exact le_of_eq (by ring)
  exact negligible_of_le hneg fun n => hconc n () Z trivial

/-- **Concrete `2 ^ L n`-scaled evaluator security for plain-model `kdfDDHProbFamily`**: combines
concrete `prv.sim` error `εPrv`, concrete key-derivation error `εKDF`, concrete `DDH` error `εDDH`,
and exact `18 / 2 ^ n` fair-coin error scaled by `2 ^ L n` (`(c n).evaluatorLen ≤ 2 ^ L n`). -/
theorem kdfDDHProbFamily_evaluator_indistinguishableWithin
    {EnvRes PrvRes KDFRes DDHRes : Type*}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params G) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (L : ℕ → ℕ)
    (hT₁ : ∀ n, 0 < n → T₁ n {1} = evaluatorSim G Φ S n (c n))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ n d (r : F.Carrier d), (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (hL : ∀ n, (c n).evaluatorLen ≤ 2 ^ L n)
    (WithinEnv : ℕ → EnvRes → Environment (kdfDDHProbFamily G F H c) {1} → Prop)
    (WithinPrv : (n : ℕ) → PrvRes →
      PrvSimAdversary Fn (Σ d : F.Desc, InputChoice (kdfDDHProbFamily G F H c) n d) → Prop)
    (WithinKDF : ℕ → KDFRes → F.KDFDistinguisher → Prop)
    (WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop)
    (mapPrv : ℕ → EnvRes → PrvRes) (mapKDF : ℕ → EnvRes → KDFRes) (mapDDH : ℕ → EnvRes → DDHRes)
    (εPrv : ℕ → PrvRes → ℝ≥0) (εKDF : ℕ → KDFRes → ℝ≥0) (εDDH : ℕ → DDHRes → ℝ≥0)
    (hPrv : ∀ n rP B, WithinPrv n rP B → prvSimAdvantage G Φ n (S n) B ≤ εPrv n rP)
    (hKDF : Game.IndistinguishableWithin
      (F.kdfIdealGame (fun n => ProbComp.eval (setup n)) msgLen)
      (F.kdfRealGame (fun n => ProbComp.eval (setup n)) H) WithinKDF εKDF)
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun n => ProbComp.eval (setup n)))
      (F.ddhRandomGame (fun n => ProbComp.eval (setup n))) WithinDDH εDDH)
    (hMapPrv : ∀ n r Z, WithinEnv n r Z →
      WithinPrv n (mapPrv n r) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n))
    (hMapKDF : ∀ n r Z, WithinEnv n r Z → WithinKDF n (mapKDF n r)
      (F.roundEnvToKDFDistinguisher H
        (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))))
    (hMapDDH : ∀ n r Z, WithinEnv n r Z → WithinDDH n (mapDDH n r)
      (F.roundEnvToDDHDistinguisher
        (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) :
    Game.IndistinguishableWithin
      ((kdfDDHProbFamily G F H c).idealGame (fun n => ProbComp.eval (setup n)) {1}
        (kdfDDHProbSim F H c T₁ Sm S₂ {1}))
      ((kdfDDHProbFamily G F H c).realGame (fun n => ProbComp.eval (setup n)) {1})
      WithinEnv (fun n r => if n = 0 then 1 else
        εPrv n (mapPrv n r) +
          2 ^ L n * (εKDF n (mapKDF n r) + εDDH n (mapDDH n r) + 18 / 2 ^ n)) := by
  intro n r Z hZ
  by_cases hn : n = 0
  · simp [hn, Game.advantage_le_one]
  · have hpos := Nat.pos_of_ne_zero hn
    simp only [hn, ↓reduceIte]
    have hbase := advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul hproj hcorrect F
      setup H msgLen c Φ S T₁ Sm S₂ Z L hpos (hT₁ n hpos) (hSm n) (hS₂ n) (hH n) (hlabel n hpos)
      (hL n)
    refine hbase.trans (add_le_add (hPrv n (mapPrv n r) _ (hMapPrv n r Z hZ)) ?_)
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact (add_le_add (hKDF n (mapKDF n r) _ (hMapKDF n r Z hZ))
      (add_le_add (hDDH n (mapDDH n r) _ (hMapDDH n r Z hZ)) le_rfl)).trans_eq (by ring)

end PlainComposition

end Cslib.Crypto.Protocols.MPC.Yao
