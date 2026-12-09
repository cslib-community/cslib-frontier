/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPre

/-!
# Concrete tests for `UCAdaptiveOTPChannel` DDH hybrid hop (`p = 23, q = 11`)

Reachable trace regressions and non-triviality checks for `ErasingMid`, `ErasingPre`, and
`ErasingDDH` on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)` via
`schnorrDecodableGroups`:

* Ghost-flag initialization (`bhMidInit`), fresh pre-emission corruption (`bhMidHandle`), and
  early-corruption delegation (`bhPreHandle`).
* Reachable post-emission corruption views produced by `bhMidFinishSender` from `bhHonestStateBDel`,
  checking sender erasure (`sender none none true`), live receiver key before `deliverC`, and
  receiver key erasure after `deliverC` (all preserving `earlyCorrupt = false`).
* Concrete zero-pad distinguishing trace (`bhZeroPadEnv` from `UCAdaptiveOTPChannel.Concrete`)
  on the order-11 group: checks exact real acceptance `21 / 121` (`bhOTPChannel`), exact
  random-hybrid acceptance `11 / 121` (`bhMidWorld ... true`), exact advantage `10 / 121`, and
  concrete lower bound `10 / 121` on the DDH advantage of `bhDDHDistinguisher`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

/-! ### Ghost-flag initialization and pre-emission corruption boundaries -/

example : (bhMidInit ∅).earlyCorrupt = false ∧ (bhMidInit ∅).bothHonestAtSend = false :=
  ⟨rfl, rfl⟩

example : (bhMidInit {0}).earlyCorrupt = true ∧ (bhMidInit {0}).inner.corrupted = {0} :=
  ⟨rfl, rfl⟩

example :
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.corrupt 0)) (bhMidInit ∅) =
      pure (.corrupt (some { current := bhViewOf 0 { corrupted := {0} }, history := none }),
        { inner := { corrupted := {0} }, earlyCorrupt := true, bothHonestAtSend := false }) := by
  simp only [bhMidHandle, bhMidInit, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty,
    Bool.not_false, Bool.or_true]

example (a b z : ZMod (schnorrDecodableGroups.order d23)) :
    let ps : BHPreState (schnorrDecodableGroups.order d23) := ⟨a, b, z, bhMidInit {0}⟩
    bhPreHandle schnorrDecodableGroups d23 false (.inl .status) ps =
      pure (({0} : Finset (Fin 2)), ps) := by
  simp only [bhPreHandle, bhMidHandle, bhMidInit, ne_eq, pure_bind, ite_self]; rfl

/-! ### Reachable post-emission corruption views (before and after `deliverC`) -/

private theorem reachable_postEmission_views (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a b : ℕ) :
    let q := F.order desc; let g := F.generator desc
    let stBDel : BHMidState :=
      { inner := bhHonestStateBDel F desc 0 a b, earlyCorrupt := false, bothHonestAtSend := false }
    let stC : BHMidState :=
      { inner := bhHonestStateC F desc 0 a b, earlyCorrupt := false, bothHonestAtSend := true }
    let wK := F.encode desc ((b : ZMod q) • ((a : ZMod q) • g))
    let wC := F.encode desc (0 + (a : ZMod q) • ((b : ZMod q) • g))
    let stDel : BHMidState :=
      { stC with inner := { stC.inner with recvKey := none, delivered := some (F.encode desc 0) } }
    bhMidFinishSender F desc false stBDel = pure stC ∧
    bhMidHandle F desc false (.inr (.corrupt 0)) stC =
      pure (.corrupt (some { current := .sender none none true, history := none }),
        { stC with inner := { stC.inner with corrupted := {0} } }) ∧
    bhMidHandle F desc false (.inr (.corrupt 1)) stC =
      pure (.corrupt (some { current := .receiver (some wK) none, history := none }),
        { stC with inner := { stC.inner with corrupted := {1} } }) ∧
    bhMidHandle F desc false (.inr (.net (.deliverC wC))) stC = pure (.net .ack, stDel) ∧
    bhMidHandle F desc false (.inr (.corrupt 1)) stDel =
      pure (.corrupt (some { current := .receiver none (some (F.encode desc 0)), history := none }),
        { stDel with inner := { stDel.inner with corrupted := {1} } }) := by
  intro q g stBDel stC wK wC stDel
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [bhMidFinishSender, bhFinishArgs, stBDel, stC, bhHonestStateBDel, bhHonestStateC,
      F.decode_encode, Finset.notMem_empty, Bool.not_false, and_self, not_false_eq_true, ↓reduceIte,
      Bool.false_eq_true]
  · simp only [bhMidHandle, stC, bhHonestStateC, bhViewOf, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, ↓reduceIte]
  · simp only [bhMidHandle, stC, bhHonestStateC, bhViewOf, wK, g, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, h10, ↓reduceIte]
  · simp only [bhMidHandle, bhNetStep, bhDeliverC, stC, stDel, bhHonestStateC, wC, g,
      F.decode_encode, Option.isNone_none, Option.bind_some, decide_true, Bool.true_or,
      Bool.true_and, ↓reduceIte, smul_smul, mul_comm, add_sub_cancel_right, pure_bind]
  · simp only [bhMidHandle, stDel, stC, bhHonestStateC, bhViewOf, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, h10, ↓reduceIte]

/-! ### Exact `21 / 121` vs `11 / 121` (advantage `10 / 121`) trace on `d23` -/

-- Independently known numerical regression on the order-11 Schnorr group (`p = 23, q = 11, g = 2`):
-- real acceptance is `21 / 121`, random-hybrid acceptance is `11 / 121`, their exact advantage is
-- `10 / 121`, and `bhZeroPadEnv_ddh_lower_bound` yields `10 / 121 ≤ DDH advantage`.
example :
    let test := ⟨bhZeroPadEnv schnorrDecodableGroups constD23, []⟩
    let realG := adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) test 0
    let randG := bhMidWorld schnorrDecodableGroups constD23 (fun _ => ∅) true test 0
    (realG true).toReal = 21 / 121 ∧
    (randG true).toReal = 11 / 121 ∧
    Game.advantage realG randG = (10 / 121 : ℝ≥0) ∧
    (10 / 121 : ℝ≥0) ≤ Game.advantage
      (schnorrDecodableGroups.ddhRealGame (fun n => PMF.pure (constD23 n))
        (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
          (bhZeroPadEnv schnorrDecodableGroups constD23) []) 0)
      (schnorrDecodableGroups.ddhRandomGame (fun n => PMF.pure (constD23 n))
        (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
          (bhZeroPadEnv schnorrDecodableGroups constD23) []) 0) := by
  intro test realG randG
  have hrealS : Game.succProbability realG = (21 / 121 : ℝ≥0) := by
    rw [bhZeroPadEnv_real_succProbability schnorrDecodableGroups constD23 [] 0]
    change ((2 * 11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (21 / 121 : ℝ≥0)
    norm_num
  have hrandS : Game.succProbability randG = (11 / 121 : ℝ≥0) := by
    rw [bhZeroPadEnv_mid_true_succProbability schnorrDecodableGroups constD23 [] 0]
    change (11 : ℝ≥0)⁻¹ = (11 / 121 : ℝ≥0)
    norm_num
  have hrealR : (realG true).toReal = 21 / 121 := by
    rw [← Game.coe_succProbability, hrealS]
    norm_num
  have hrandR : (randG true).toReal = 11 / 121 := by
    rw [← Game.coe_succProbability, hrandS]
    norm_num
  have hadv : Game.advantage realG randG = (10 / 121 : ℝ≥0) := by
    rw [bhZeroPadEnv_advantage_eq schnorrDecodableGroups constD23 [] 0]
    change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0)
    norm_num
  refine ⟨hrealR, hrandR, hadv, ?_⟩
  have hddh := bhZeroPadEnv_ddh_lower_bound schnorrDecodableGroups constD23 [] 0
  rwa [show ((schnorrDecodableGroups.order (constD23 0) - 1 : ℕ) : ℝ≥0) /
      (schnorrDecodableGroups.order (constD23 0) : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0) by
    change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0)
    norm_num] at hddh

end CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH
