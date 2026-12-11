/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.MaskConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPre
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation
import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.IID
import Mathlib.Tactic.NormNum

/-!
# UC adaptive OTP channel separation, erasing DDH, dynamic concrete, and dummy-adversary tests
-/

set_option linter.privateModule false

/-!
## Behavioral and non-vacuity tests for `UCAdaptiveOTPChannel.{Core,Separation}`

Module-mode client exercising only `Core` and `Separation` (zero imports of `Erasing*` or the
barrel) on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)` via
`schnorrDecodableGroups`: satisfiability and non-vacuity of the write-once separation against
`(fsmtGroupAdaptive ...).withWriteOnce .nonErasing`, authenticated-slot rejection boundaries
(`bhDeliverA`, `bhDeliverB`, `bhDeliverC` under `honestSubmitted`), write-once coin extraction, and
concrete `bhSepCheck` acceptance/rejection exclusivity on a real DH transcript.
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveOTPChannelSep

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

private abbrev g23 : schnorrDecodableGroups.Carrier d23 :=
  schnorrDecodableGroups.generator d23

-- Satisfiability witness: honest completeness on `d23` with non-identity message `g23`.
example (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhHonestEnv schnorrDecodableGroups constD23 (fun _ => g23)) κ z).eval = PMF.pure true :=
  eval_adaptiveExec_bhOTP_honest_complete schnorrDecodableGroups constD23 (fun _ => g23) κ z

-- Satisfiability witness: concrete impossibility at `ε = 1 / 4 < 1 / 2`.
example (g : Polynomial ℕ) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        g (fun _ _ _ => 1 / 4) :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce schnorrDecodableGroups constD23 g
    (fun _ _ _ => 1 / 4) 0 (by norm_num)

-- Non-vacuity witness: `(fsmtGroupAdaptive ...).withWriteOnce .nonErasing` is emulatable by
-- itself (`AdaptiveEmulates.refl`), whereas `(bhOTPChannel ...).withWriteOnce .nonErasing` cannot
-- adaptively emulate it.
example :
    let Fwo := (fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing
    AdaptiveEmulates .adaptive Fwo Fwo ∧
    ¬ AdaptiveEmulates .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing) Fwo :=
  ⟨AdaptiveEmulates.refl .adaptive _,
   not_adaptiveEmulates_bhOTP_withWriteOnce schnorrDecodableGroups constD23⟩

-- Authenticated `0 → 1` slot: once `pubA = some wA`, `bhDeliverA` rejects any `w ≠ wA`.
example (wA w : List Bool) (hne : wA ≠ w) :
    let st : BHState := { pubA := some wA }
    bhDeliverA schnorrDecodableGroups d23 w st = pure (.ack, st) := by
  intro st
  simp only [bhDeliverA, st, Option.isNone_some, Bool.false_and, Bool.or_false, Option.some.injEq,
    hne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Authenticated `1 → 0` slot: once `pubB = some wB`, `bhDeliverB` rejects any `w ≠ wB`.
example (wB w : List Bool) (hne : wB ≠ w) :
    let st : BHState := { pubB := some wB }
    bhDeliverB schnorrDecodableGroups d23 w st = st := by
  intro st
  simp only [bhDeliverB, st, Option.isNone_some, Bool.false_and, Bool.or_false, Option.some.injEq,
    hne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Post-submission corruption integrity: when `honestSubmitted = true` and `pubC = none`,
-- `bhDeliverC` rejects an injected ciphertext even if sender `0` is corrupted.
example (wK wC : List Bool) :
    let st : BHState := { honestSubmitted := true, recvKey := some wK, corrupted := {0} }
    bhDeliverC schnorrDecodableGroups d23 wC st = st := by
  intro st
  simp [bhDeliverC, st]

-- Write-once coin extraction: returns `none` on `none`/empty tape and extracts the first logged
-- `ProbComp.unifFin` draw on a one-record tape.
example : firstLoggedCoin (In := SmtInput) (Out := List Bool) (View := BHView) none = none := rfl

example :
    firstLoggedCoin (In := SmtInput) (Out := List Bool) (View := BHView) (some []) = none := rfl

example :
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none, coins := [⟨10, ⟨3, by decide⟩⟩],
        postView := .receiver none none }
    firstLoggedCoin (some [r]) = some 3 := rfl

-- `bhSepCheck` rejects an `.erasing` report (`tape := none`).
example :
    bhSepCheck schnorrDecodableGroups d23 false [] [] []
      { current := { current := .receiver none none, tape := none }, history := none } = false := by
  simp only [bhSepCheck, bhSepCheckElem, firstLoggedCoin]
  cases schnorrDecodableGroups.decode d23 [] <;> rfl

-- Concrete DH exclusivity witness on `d23`: for the actual honest transcript `(A, B, c)` produced
-- by `bhHonestStateC` on `(m = g23, a = 2, b = 3)` with logged coin `b = 3`, `bhSepCheck` accepts
-- `bit = true` (`m = g23`) and rejects `bit = false` (`m = 0`).
private theorem bhSepCheck_honestStateC_exclusivity (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (a b : ℕ) (hb : b < F.order desc - 1 + 1) :
    let st := bhHonestStateC F desc (F.generator desc) a b
    let wA := st.pubA.getD []
    let wB := st.pubB.getD []
    let wC := st.pubC.getD []
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none, coins := [⟨F.order desc - 1, ⟨b, hb⟩⟩],
        postView := .receiver none none }
    let rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView) :=
      { current := { current := .receiver none none, tape := some [r] }, history := none }
    bhSepCheck F desc true wA wB wC rep = true ∧
    bhSepCheck F desc false wA wB wC rep = false := by
  intro st wA wB wC r rep
  have hne : (b : ZMod (F.order desc)) • ((a : ZMod (F.order desc)) • F.generator desc) ≠
      F.generator desc + (a : ZMod (F.order desc)) • ((b : ZMod (F.order desc)) •
        F.generator desc) := fun h => by
    rw [smul_smul, smul_smul, mul_comm] at h
    exact F.generator_ne_zero desc (add_right_cancel (h.symm.trans (zero_add _).symm))
  simp only [bhSepCheck, bhSepCheckElem, firstLoggedCoin, wA, wB, wC, st, bhHonestStateC,
    Option.getD_some, r, rep, F.decode_encode, ↓reduceIte, Bool.false_eq_true, zero_add,
    decide_eq_true_eq, decide_eq_false_iff_not, not_and]
  exact ⟨⟨trivial, by rw [smul_smul, smul_smul, mul_comm]⟩, fun _ => hne⟩

example :
    let st := bhHonestStateC schnorrDecodableGroups d23 g23 2 3
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none,
        coins := [⟨schnorrDecodableGroups.order d23 - 1, ⟨3, by decide⟩⟩],
        postView := .receiver none none }
    let rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView) :=
      { current := { current := .receiver none none, tape := some [r] }, history := none }
    bhSepCheck schnorrDecodableGroups d23 true (st.pubA.getD []) (st.pubB.getD [])
        (st.pubC.getD []) rep = true ∧
    bhSepCheck schnorrDecodableGroups d23 false (st.pubA.getD []) (st.pubB.getD [])
        (st.pubC.getD []) rep = false :=
  bhSepCheck_honestStateC_exclusivity schnorrDecodableGroups d23 2 3 (by decide)

end CslibFrontierTests.Crypto.UCAdaptiveOTPChannelSep

/-!
## Concrete tests for `UCAdaptiveOTPChannel` DDH hybrid hop (`p = 23, q = 11`)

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
namespace CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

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

/-! ### `ErasingSim`: concrete lazy `c - m` equivocation and `bhMidPlainMachine` trace on `d23` -/

-- Concrete lazy equivocation (`lazyRecvKey = true`) on `d23`: given simulated ciphertext `c = 7•g`
-- and ideal-functionality revealed plaintext `m = 3•g`, `bhSimBody (.corrupt 1)` computes
-- `recvKey = some (encode (4•g))` and clears `lazyRecvKey := false`; and `bhMidPlainMachine`
-- matches `bhMidMachine true` on `bhZeroPadEnv` (`11 / 121` acceptance through `bhPlainFinish`).
example :
    let g := schnorrDecodableGroups.generator d23
    let q := schnorrDecodableGroups.order d23
    let wC := schnorrDecodableGroups.encode d23 ((7 : ZMod q) • g)
    let wM := schnorrDecodableGroups.encode d23 ((3 : ZMod q) • g)
    let wK := schnorrDecodableGroups.encode d23 ((4 : ZMod q) • g)
    let stLazy : BHSimState :=
      { bh := { pubC := some wC, senderSent := true }, lazyRecvKey := true }
    let mockFsmt : Machine OracleSpec.empty FsmtNetSpec :=
      { State := Unit
        init := pure ()
        handle := fun q () => match q with
          | .party 1 .recv => pure (.party (some wM), ())
          | .corrupt _ => pure (.corrupt (some { current := none, history := none }), ())
          | .net _ => pure (.net { submitted := true, live := true, receiverActive := true }, ())
          | .party _ _ => pure (.party none, ()) }
    (mockFsmt.run (bhSimBody schnorrDecodableGroups d23 (.corrupt 1) stLazy)).eval =
      PMF.pure
        (.corrupt (some { current := .receiver (some wK) none, history := none }),
         { bh := { pubC := some wC, senderSent := true, corrupted := {1}, recvKey := some wK },
           lazyRecvKey := false }) ∧
    (((bhMidPlainMachine schnorrDecodableGroups d23 ∅).run
        (bhZeroPadEnv schnorrDecodableGroups constD23 0 [])).eval true).toReal = 11 / 121 := by
  intro g q wC wM wK stLazy mockFsmt
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsub : ((7 : ZMod q) • g) - ((3 : ZMod q) • g) = ((4 : ZMod q) • g) := by
    rw [← sub_smul]
    congr 1
  refine ⟨?_, ?_⟩
  · change Machine.closeEval (mockFsmt.link _) = _
    simp only [Machine.link, mockFsmt, bhSimBody, stLazy, bhViewOf, queryNet, StateT.run,
      Finset.notMem_empty, Finset.insert_empty, h10, ↓reduceIte, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, ProbOracleComp.sample_pure, pure_bind,
      Option.bind_some, schnorrDecodableGroups.decode_encode, fsmtPartyOutOf, hsub,
      Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map, wK, wC, wM]
  · rw [← eval_bhMid_true_eq_plain schnorrDecodableGroups d23 ∅ _]
    have hrandS : Game.succProbability
        (bhMidWorld schnorrDecodableGroups constD23 (fun _ => ∅) true
          ⟨bhZeroPadEnv schnorrDecodableGroups constD23, []⟩ 0) = (11 / 121 : ℝ≥0) := by
      rw [bhZeroPadEnv_mid_true_succProbability schnorrDecodableGroups constD23 [] 0]
      change (11 : ℝ≥0)⁻¹ = (11 / 121 : ℝ≥0)
      norm_num
    change ((bhMidWorld schnorrDecodableGroups constD23 (fun _ => ∅) true
        ⟨bhZeroPadEnv schnorrDecodableGroups constD23, []⟩ 0) true).toReal = 11 / 121
    rw [← Game.coe_succProbability, hrandS]
    norm_num

end CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH

/-!
## Concrete tests for adaptive UC OTP channel separation and `ReceiverAnd`

Exercises `UCAdaptiveOTPChannel.Separation` and `ReceiverAnd.MaskConcrete` on concrete instances
with zero computational assumptions:

1. Prime-order Schnorr group `d23` (`p = 23, q = 11, g = 2`) in `schnorrDecodableGroups`:
   `10 / 11` adaptive advantage (strictly tightening `1 / 2`), `¬ AdaptiveEmulatesWithin` against
   `9 / 10`, direct `Game.IndistinguishableWithin.not_of_lt` refutation at the sharp `10`-query
   external budget (`Game.WithinQueries`).
2. `ReceiverAnd.inOTNoRecvMask` (`C = {0}`): direct `Game.IndistinguishableWithin.not_of_lt`
   refutation at `4` external queries (`Game.WithinQueries`, threshold `1 / 2 < 1`).
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

private theorem order_d23 : schnorrDecodableGroups.order d23 = 11 := by
  decide

/-! ### Amplified adaptive separation on `d23` (`10 / 11 > 1 / 2`, `10` external queries) -/

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
    (AdaptiveNetQ 2 SmtInput BHNetQ)
    (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) :
    (10 / 11 : ℝ≥0) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11) κ [] := by
  have h := advantage_bhOTP_withWriteOnce_ge_one_sub_inv schnorrDecodableGroups constD23 S
    (M := 11) κ (by simp [constD23, order_d23]) []
  simp only [PNat.val_ofNat, Nat.cast_ofNat] at h
  have heq : (1 : ℝ≥0) - (11 : ℝ≥0)⁻¹ = 10 / 11 :=
    (tsub_eq_iff_eq_add_of_le (by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num)).mpr (by
        rw [← NNReal.coe_inj]
        push_cast
        norm_num)
  exact heq ▸ h

example (g : Polynomial ℕ) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        g (fun _ _ _ => 9 / 10) :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound schnorrDecodableGroups constD23 g
    (fun _ _ _ => 9 / 10) (M := 11) 0 (by decide) (by simp [constD23, order_d23])
    (lt_tsub_iff_right.mpr (by
      rw [PNat.val_ofNat, Nat.cast_ofNat, ← NNReal.coe_lt_coe]
      push_cast
      norm_num))

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
    (AdaptiveNetQ 2 SmtInput BHNetQ)
    (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView))) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (adaptiveExec .adaptive
          ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z k []).eval)
        (fun Z k => (adaptiveExec .adaptive
          ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
          S Z k []).eval)
        Game.WithinQueries (fun _ _ => 9 / 10) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 10
    (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11)
    (bhWriteOnceSepEnvGen_isQueryBounded schnorrDecodableGroups constD23 11 0 []) ?_
  have h := advantage_bhOTP_withWriteOnce_ge_one_sub_inv schnorrDecodableGroups constD23 S
    (M := 11) 0 (by simp [constD23, order_d23]) []
  simp only [PNat.val_ofNat, Nat.cast_ofNat] at h
  refine lt_of_lt_of_le ?_ h
  exact lt_tsub_iff_right.mpr (by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num)

/-! ### Direct `4`-query `Game.IndistinguishableWithin` refutation for `inOTNoRecvMask` -/

example (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply
    ReceiverAnd.NetQ ReceiverAnd.NetR) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (exec (compose ReceiverAnd.inOTNoRecvMask (fot Bool).toProtocol)
          (dummyAdversary 2 _ _) {0} Z k []).eval)
        (fun Z k => (exec ReceiverAnd.functionality.toProtocol S {0} Z k []).eval)
        Game.WithinQueries (fun _ _ => 1 / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 4 ReceiverAnd.noRecvMaskSepEnv
    (ReceiverAnd.noRecvMaskSepEnv_isQueryBounded 0 []) ?_
  rw [← advantage, ReceiverAnd.advantage_noRecvMask_eq_one]
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

end CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete

/-!
## Checks for `AdaptiveConcrete`, `DynamicMultiSessionConcrete`, and `SigmaZK.Concrete`

Standalone private test module providing:
1. Direct `Game.IndistinguishableWithin` adaptive UC non-vacuity separation (`probePartyZeroEnv`
   achieving `1 > 1 / 4` at `qZ = 1`), alongside round-trip bridges (`adaptiveEmulatesDummyWithin`,
   `adaptiveEmulatesDummy`, `adaptiveEmulatesWithin`, `adaptiveEmulates`), `compAdaptiveSim`, and
   `composeAdaptive` concrete composition with non-constant `κ`-dependent simulator schedules.
2. Concrete `SigmaZK` instantiation on the **non-surjective** relation
   `schnorr7Rel w x := w • (1, 0) = x` in `ZMod 7 × ZMod 7` (with checked invalid statement
   `(0, 1)` and valid witness `(3, 0)`), using fully explicit `ProbComp.uniform` parallel
   commitment and simulator samplers for `46`-fold repetition achieving
   `(7 : ℝ≥0)⁻¹ ^ 46 ≤ (2 : ℝ≥0)⁻¹ ^ 128`, plus parametric dummy and general-adversary vertical
   composition over any concrete commitment realization `π_com` of `fcomVal 1 (Fin 46 → ZMod 7)`.
3. Concrete dynamic multi-session composition (`SID = ℕ`) via
   `indistinguishableWithin_composeDyn_dummy_of_routerBound` instantiated with single-round
   `schnorr7` `sigmaZKProtocol` (genuine nonzero concrete error `((b + 1 : ℕ) : ℝ≥0) * 7⁻¹`,
   strictly below `1` for `b ≤ 5`).

(Behavioral equivocation and `n = 4, t = 1` threshold tightness separation for Dolev–Strong live in
`CslibFrontierTests/Crypto/UCDolevStrongProtocol.lean`.)
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveDynConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. Adaptive concrete UC witnesses (`AdaptiveConcrete`) -/

private def trivialIdFunc : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure none
  onBackdoor _ := pure ()

private def trivialIdProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  trivialIdFunc.toAdaptive fun _ _ _ => ()

private def idleErasingHybrid : AdaptiveHybridProtocol 1 Unit Bool Unit Unit Unit Bool Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | Sum.inl _ => pure (none, ())
      | Sum.inr _ => pure ((), ())
  }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private theorem trivialIdProto_adaptiveConcrete_roundTrip :
    (∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)),
        (∀ κ, (S_D.machine κ).IsBounded (κ + 2)) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto)
              (adaptiveDummyAdversary C₀ (Unit ⊕ RoutedNetQ 1 Unit Unit)
                (Unit ⊕ RoutedNetR Bool Unit)))
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S_D)
            AdaptiveEnvWithin (fun _ _ => 0)) ∧
      AdaptiveEmulatesDummy .adaptive trivialIdProto trivialIdProto ∧
      AdaptiveEmulates .adaptive trivialIdProto trivialIdProto := by
  have hDW : AdaptiveEmulatesDummyWithin .adaptive trivialIdProto trivialIdProto 1
      (fun _ _ => 0) :=
    fun C₀ => ⟨adaptiveDummyAdversary C₀ Unit Unit,
      fun κ => by simpa using adaptiveDummyAdversary_polyBounded C₀ Unit Unit κ,
      fun _ _ _ _ _ => by simp [adaptiveAdvantage]⟩
  have hHybridB : ∀ κ, (idleErasingHybrid.machine κ).IsBounded 0 := fun _ =>
    ⟨.pure _ _, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  have hDummy : ∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)),
        (∀ κ, (S_D.machine κ).IsBounded (κ + 2)) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto)
              (adaptiveDummyAdversary C₀ _ _))
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S_D)
            AdaptiveEnvWithin (fun _ _ => 0) := fun C₀ => by
    obtain ⟨S_D, hSD, hIndD⟩ := adaptiveEmulatesDummyWithin_to_game hDW C₀
    have hSD' : ∀ κ, (S_D.machine κ).IsBounded (κ + 1) := fun κ =>
      (hSD κ).mono (by simp only [Polynomial.eval_one]; omega)
    obtain ⟨hHD, hComp⟩ := composeAdaptive_dummy_indistinguishableWithin (.of_erasing rfl)
      (.of_erasing rfl) (.of_erasing rfl) hHybridB hSD' hIndD
    exact ⟨adaptiveHybridSim .adaptive C₀ S_D, hHD, hComp⟩
  have hDummy0 : ∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
          (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit),
        (∀ κ, (S_D.machine κ).IsBounded 1) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive trivialIdProto (adaptiveDummyAdversary C₀ Unit Unit))
            (adaptiveWorld .adaptive trivialIdProto S_D) AdaptiveEnvWithin (fun _ _ => 0) :=
    fun C₀ =>
      let ⟨S_D, hSD, hInd⟩ := adaptiveEmulatesDummyWithin_to_game hDW C₀
      ⟨S_D, fun κ => by simpa only [Polynomial.eval_one] using hSD κ, hInd⟩
  have _ : AdaptiveEmulatesDummyWithin .adaptive trivialIdProto trivialIdProto 1 (fun _ _ => 0) :=
    adaptiveEmulatesDummyWithin_of_game fun C₀ =>
      let ⟨S_D, hSD, hInd⟩ := hDummy0 C₀
      ⟨S_D, fun κ => by simpa only [Polynomial.eval_one] using hSD κ, hInd⟩
  have hDummyAsym : AdaptiveEmulatesDummy .adaptive trivialIdProto trivialIdProto :=
    adaptiveEmulatesDummy_of_game (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩)
      (fun _ => negligible_zero) hDummy0
  have _ : AdaptiveEmulatesWithin .adaptive trivialIdProto trivialIdProto Polynomial.X
      (fun _ _ _ => 0) :=
    adaptiveEmulatesWithin_of_game (g := Polynomial.X) fun _ _ A qA hA => by
      obtain ⟨S, hS, hInd⟩ := adaptiveEmulatesWithin_to_game
        (AdaptiveEmulatesWithin.refl .adaptive trivialIdProto) A qA hA
      exact ⟨S, fun κ => by simpa only [Polynomial.eval_X] using hS κ, hInd⟩
  have _ : ∀ (AdvQ AdvR : Type)
      (A : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
        (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit) AdvQ AdvR)
      (qA : ℕ → ℕ), (∀ κ, (A.machine κ).IsBounded (qA κ)) →
      ∃ S, (∀ κ, (S.machine κ).IsBounded (ucCompSimBound 2 (qA κ))) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) A)
          (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S)
          AdaptiveEnvWithin (fun _ _ => 0) := by
    intro AdvQ AdvR A qA hA
    obtain ⟨S_D, hSD, hIndD⟩ := hDummy0 A.initial
    exact ⟨_, composeAdaptive_indistinguishableWithin A (.of_erasing rfl) (.of_erasing rfl)
      (.of_erasing rfl) hHybridB hSD hA hIndD⟩
  have hAsym : AdaptiveEmulates .adaptive trivialIdProto trivialIdProto :=
    adaptiveEmulates_of_game (simOverhead := fun _ q => q)
      (fun _ _ A qA hA => ⟨A, hA, Game.IndistinguishableWithin.refl _ _⟩)
      (fun pA => ⟨pA, fun _ => le_rfl⟩) (fun _ _ => negligible_zero)
  exact ⟨hDummy, hDummyAsym, hAsym⟩

private def trueOutputProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | Sum.inl _ => pure (some true, ())
      | Sum.inr _ => pure ((), ())
  }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private def probePartyZeroEnv : AdaptiveEnvironment 1 Unit Bool
    (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit) := fun _ _ => do
  let out : Option Bool ← ProbOracleComp.query
    (spec := adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (Sum.inl (AdaptivePartyQ.party 0 ()))
  pure (match out with | some true => true | _ => false)

private theorem probePartyZeroEnv_bounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (probePartyZeroEnv κ z) 1 := by
  change OracleComp.IsQueryBounded
    (OracleComp.query (spec := probOracleSpec
      (adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)))
      (Sum.inr (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))) >>= fun out =>
        pure (match out with | some true => true | _ => false)) 1
  exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem eval_trueOutputProto_dummy :
    (adaptiveExec .adaptive trueOutputProto (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      probePartyZeroEnv 0 []).eval true = 1 := by
  rw [adaptiveExec_dummyAdversary]
  simp only [probePartyZeroEnv]
  have hstep :
      ((adaptiveRouter .adaptive trueOutputProto 0 ∅).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run
        { inner := (), corrupted := ∅, trace := fun _ => [()] } =
      pure (some true,
        { inner := (), corrupted := ∅, trace := fun _ => [(), ()] }) := by
    simp [adaptiveRouter, trueOutputProto, AdaptiveProtocol.recordSnapshot, StateT.run]
    rfl
  rw [Machine.run]
  change (Machine.closeProgram (ProbOracleComp.sample _ >>= fun s =>
    Prod.fst <$> (adaptiveRouter .adaptive trueOutputProto 0 ∅).runFrom
      (ProbOracleComp.query
        (spec := adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit)
          (AdaptiveNetR Bool Unit Unit))
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ())) >>= fun out =>
        pure (match out with | some true => true | _ => false)) s)).eval true = 1
  have hinit : (adaptiveRouter .adaptive trueOutputProto 0 ∅).init =
      pure { inner := (), corrupted := ∅, trace := fun _ => [()] } := by
    simp [adaptiveRouter, trueOutputProto, AdaptiveProtocol.applyInitialCorruptions]
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    hstep, pure_bind, Machine.runFrom_pure, map_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_apply]
  simp

private theorem eval_trivialIdProto_any
    (S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)) :
    (adaptiveExec .adaptive trivialIdProto S_D probePartyZeroEnv 0 []).eval true = 0 := by
  have hnone : ∀ s, ∃ s',
      ((adaptiveRouter .adaptive trivialIdProto 0 (S_D.initial 0)).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run s =
      pure (none, s') := fun s => by
    simp only [adaptiveRouter, trivialIdProto, IdealFunctionality.toAdaptive, trivialIdFunc,
      StateT.run]
    split_ifs
    · exact ⟨s, rfl⟩
    · exact ⟨_, rfl⟩
  have hstep : ∀ s, ∃ s',
      ((adaptiveExecMachine .adaptive trivialIdProto S_D 0).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run s =
      pure (none, s') := fun s => by
    obtain ⟨s', hs'⟩ := hnone s.2
    refine ⟨(s.1, s'), ?_⟩
    simp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      StateT.run, StateT.lift]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hs', pure_bind, Machine.runFrom_pure,
      map_pure]
    rfl
  have hzero : ∀ s,
      (Machine.closeProgram (Prod.fst <$>
        (adaptiveExecMachine .adaptive trivialIdProto S_D 0).runFrom
          (probePartyZeroEnv 0 []) s)).eval true = 0 := fun s => by
    obtain ⟨s', hs'⟩ := hstep s
    simp only [probePartyZeroEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hs', pure_bind, Machine.runFrom_pure,
      map_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_apply]
    simp
  rw [adaptiveExec, Machine.run, Machine.link, Machine.closeProgram_bind, ProbComp.eval_bind,
    PMF.bind_apply, tsum_eq_zero_iff]
  intro s
  rw [hzero s, mul_zero]

private theorem not_adaptiveWorld_indistinguishableWithin_leak
    (S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)) :
    ¬ Game.IndistinguishableWithin
      (adaptiveWorld .adaptive trueOutputProto (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
      (adaptiveWorld .adaptive trivialIdProto S_D)
      AdaptiveEnvWithin (fun _ _ => 1 / 4) := by
  intro hadv
  have hle := hadv 0 1 ⟨probePartyZeroEnv, []⟩ (probePartyZeroEnv_bounded 0 [])
  have hadv1 : Game.advantage
      (adaptiveWorld .adaptive trueOutputProto
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨probePartyZeroEnv, []⟩ 0)
      (adaptiveWorld .adaptive trivialIdProto S_D ⟨probePartyZeroEnv, []⟩ 0) = 1 := by
    rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    simp only [adaptiveWorld]
    rw [eval_trueOutputProto_dummy, eval_trivialIdProto_any S_D]
    norm_num
  rw [hadv1, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-! ### 2. Non-surjective `ZMod 7 × ZMod 7` Schnorr `SigmaZK` (`2 ^ (-128)`) -/

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev schnorr7Gen : ZMod 7 × ZMod 7 := (1, 0)

private def schnorr7Rel (w : ZMod 7) (x : ZMod 7 × ZMod 7) : Prop :=
  w • schnorr7Gen = x

private instance : DecidableRel schnorr7Rel := fun w x =>
  inferInstanceAs (Decidable (w • schnorr7Gen = x))

private theorem schnorr7Rel_mem_and_not_mem :
    (∃ w : ZMod 7, schnorr7Rel w (3, 0)) ∧ ¬ ∃ w : ZMod 7, schnorr7Rel w (0, 1) := by
  refine ⟨⟨3, by decide⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h2 := congrArg Prod.snd hw
  simp [schnorr7Gen] at h2

private noncomputable abbrev schnorr7 :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) schnorr7Gen

private noncomputable def schnorr7ParCommit (k : ℕ) (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((Fin k → ZMod 7 × ZMod 7) × (Fin k → ZMod 7)) := do
  let r ← ProbComp.uniform (Fin k → ZMod 7)
  return (fun i => r i • schnorr7Gen, r)

private noncomputable def schnorr7ParSim (k : ℕ) (x : ZMod 7 × ZMod 7) (e : Fin k → ZMod 7) :
    ProbComp ((Fin k → ZMod 7 × ZMod 7) × (Fin k → ZMod 7)) := do
  let z ← ProbComp.uniform (Fin k → ZMod 7)
  return (fun i => z i • schnorr7Gen - e i • x, z)

private theorem schnorr7ParCommit_realized (k : ℕ) :
    (schnorr7.parallelRepetition k).CommitRealizedBy (schnorr7ParCommit k) := by
  classical
  intro w x
  simp only [schnorr7ParCommit, SigmaProtocol.parallelRepetition, schnorr7, schnorr, linear,
    LinearMap.toSpanSingleton_apply, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    Probability.PMF.iid_map, Probability.PMF.iid_uniformOfFintype, PMF.map_comp, Function.comp_def]
  rfl

private theorem schnorr7ParSim_eval (k : ℕ) (x : ZMod 7 × ZMod 7) (e : Fin k → ZMod 7) :
    (schnorr7ParSim k x e).eval =
      SigmaProtocol.parallelSimulate
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7Gen)
          id (Function.Embedding.refl (ZMod 7))) k x e := by
  classical
  simp only [schnorr7ParSim, SigmaProtocol.parallelSimulate, linearSimulate,
    LinearMap.toSpanSingleton_apply, Function.Embedding.refl_apply, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, Probability.PMF.piFin_eq_pi,
    Probability.PMF.pi_map, Probability.PMF.pi_uniformOfFintype, PMF.map_comp, Function.comp_def]
  rfl

private theorem sigmaZK_schnorr46_128bit {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7))
      (SigmaZKFullNetQ (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7)
        (Fin 46 → ZMod 7))
      (SigmaZKFullNetR (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7)
        (Fin 46 → ZMod 7))
      AdvQ AdvR) :
    Game.IndistinguishableWithin
      (ucGame (sigmaZKProtocol
        (constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46))) A)
      (ucGame (fzkMembership schnorr7Rel).toProtocol
        (compSim (sigmaZKSim
          (constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46))
          fun _ => schnorr7ParSim 46) A))
      (fun (_ _ : ℕ) _ => True)
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 128) := by
  have hrep := sigmaZK_parallelRepetition_indistinguishableWithin 46 schnorr7
    (schnorr7ParCommit 46) (schnorr7ParSim 46) (schnorr7ParCommit_realized 46)
    schnorr_specialSoundness schnorr_specialHVZK (schnorr7ParSim_eval 46) A
    (Within := fun (_ _ : ℕ) _ => True)
  refine hrep.mono fun _ _ => ?_
  rw [ZMod.card, ← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem sigmaZK_schnorr46_compose_128bit {NQ NR : Type}
    {π_com : Protocol 2 (ValComInput (Fin 46 → ZMod 7)) (ValComOutput (Fin 46 → ZMod 7)) NQ NR}
    (S_com : Adversary 2
      (RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) NQ)
      (RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) NR)
      (RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) CommitmentBackdoor)
      (RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) (Option (ValComOutput (Fin 46 → ZMod 7)))))
    {ε_com : ℕ → ℕ → ℝ≥0}
    (hcom : Game.IndistinguishableWithin
      (ucDummyGame π_com) (ucGame (fcomVal 1 (Fin 46 → ZMod 7)).toProtocol S_com)
      ucWithinCalls ε_com) :
    let cfg := constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46)
    Game.IndistinguishableWithin
      (ucDummyGame (compose (sigmaZKHybrid cfg) π_com))
      (ucGame (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg fun _ => schnorr7ParSim 46) (hybridSim S_com)))
      ucWithinCalls
      (fun κ qZ => ε_com κ (ucAbsorbBound qZ 4) + (2 : ℝ≥0)⁻¹ ^ 128) ∧
      ∀ (AdvQ AdvR : Type)
        (A : ExecAdversary 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7))
          (SigmaZKNetQ (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7) ⊕
            RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) NQ)
          (SigmaZKNetR (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7) ⊕
            RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) NR) AdvQ AdvR)
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        Game.IndistinguishableWithin
          (ucGame (compose (sigmaZKHybrid cfg) π_com) A)
          (ucGame (fzkMembership cfg.rel).toProtocol
            (compSim (compSim (sigmaZKSim cfg fun _ => schnorr7ParSim 46) (hybridSim S_com)) A))
          ucWithinCalls
          (fun κ qZ => ε_com κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) 4) +
            (2 : ℝ≥0)⁻¹ ^ 128) := by
  classical
  intro cfg
  have hsec := sigmaZKSecurity_const (R := schnorr7Rel) (schnorr7.parallelRepetition 46)
    (schnorr7ParCommit 46) (schnorr7ParSim 46) (schnorr7ParCommit_realized 46)
    (SigmaProtocol.parallelRepetition_specialSoundness schnorr_specialSoundness)
    (SigmaProtocol.parallelRepetition_specialHVZK schnorr_specialHVZK) (schnorr7ParSim_eval 46)
  have hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded 1 := fun _ _ _ => by
    simp only [cfg, constParams, schnorr7ParCommit]
    exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded 1 := fun _ =>
    ProbComp.isQueryBounded_uniform _
  have h7 : (Fintype.card (Fin 46 → ZMod 7) : ℝ≥0)⁻¹ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, inv_pow, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  refine ⟨?_, fun _ _ A _ hA => ?_⟩
  · refine (sigmaZK_compose_indistinguishableWithin_dummy cfg hsec hCom hCh S_com hcom).mono
      fun _ _ => ?_
    rw [show 1 + 1 + 2 = 4 from rfl, max_eq_right zero_le]
    exact add_le_add_right h7 _
  · refine (sigmaZK_compose_indistinguishableWithin cfg hsec hCom hCh S_com A hA hcom).mono
      fun _ _ => ?_
    rw [show 1 + 1 + 2 = 4 from rfl, max_eq_right zero_le]
    exact add_le_add_right h7 _

/-! ### 3. Concrete dynamic multi-session UC with genuine `7⁻¹` single-session error -/

private noncomputable def schnorr7Commit (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let r ← ProbComp.uniform (ZMod 7)
  return (r • schnorr7Gen, r)

private noncomputable def schnorr7Sim (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let z ← ProbComp.uniform (ZMod 7)
  return (z • schnorr7Gen - e • x, z)

private def idleSchnorrDynHybrid : DynHybridProtocol ℕ 2 Unit Unit Unit Unit
    (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7)) := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q _ => match q with
    | Sum.inl _ => pure (none, ())
    | Sum.inr _ => pure ((), ())
}

private theorem composeDyn_schnorr7_routerBound :
    let cfg := constParams schnorr7Rel schnorr7 schnorr7Commit
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn idleSchnorrDynHybrid (sigmaZKProtocol cfg)))
      (ucGame (composeDyn idleSchnorrDynHybrid (fzkMembership schnorr7Rel).toProtocol)
        (dynHybridSim (sigmaZKSim cfg fun _ => schnorr7Sim)))
      (StaticDynRouterWithin idleSchnorrDynHybrid)
      (fun _κ b => ((b + 1 : ℕ) : ℝ≥0) * (7 : ℝ≥0)⁻¹) ∧
      ∀ (AdvQ AdvR : Type)
        (A : ExecAdversary 2 Unit Unit
          (DynNetQ ℕ Unit (RoutedNetQ 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7))
            (SigmaZKFullNetQ (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7))))
          (Unit ⊕ RoutedNetR (ZKOutput (ZMod 7 × ZMod 7))
            (SigmaZKFullNetR (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7)))
          AdvQ AdvR)
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        Game.IndistinguishableWithin
          (ucGame (composeDyn idleSchnorrDynHybrid (sigmaZKProtocol cfg)) A)
          (ucGame (composeDyn idleSchnorrDynHybrid (fzkMembership schnorr7Rel).toProtocol)
            (compSim (dynHybridSim (sigmaZKSim cfg fun _ => schnorr7Sim)) A))
          ucWithinCalls
          (fun κ qZ =>
            ((ucAbsorbBound (ucAbsorbBound qZ (qA κ)) 0 + 1 : ℕ) : ℝ≥0) * (7 : ℝ≥0)⁻¹) := by
  intro cfg
  have hcom : schnorr7.CommitRealizedBy schnorr7Commit := fun w x => by
    simp only [schnorr7Commit, schnorr7, schnorr, linear, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply]
  have hsim : ∀ x e, (schnorr7Sim x e).eval =
      linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7Gen)
        id (Function.Embedding.refl (ZMod 7)) x e := fun x e => by
    simp only [schnorr7Sim, linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply,
      Function.Embedding.refl_apply, id_eq]
  have hsec := sigmaZKSecurity_const (R := schnorr7Rel) schnorr7 schnorr7Commit schnorr7Sim
    hcom schnorr_specialSoundness schnorr_specialHVZK hsim
  have hComB : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ _ _ => by
      simp only [cfg, constParams, schnorr7Commit, Polynomial.eval_one]
      exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hChB : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ => by
      simp only [cfg, Polynomial.eval_one]
      exact ProbComp.isQueryBounded_uniform _
  have hSimB : ∀ κ x e, (schnorr7Sim x e).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ _ _ => by
      simp only [schnorr7Sim, Polynomial.eval_one]
      exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hρ : ∀ κ C, (idleSchnorrDynHybrid κ C).IsBounded 0 := fun _ _ =>
    ⟨.pure _ _, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  have hπ : ∀ κ C, (sigmaZKProtocol cfg κ C).IsBounded 5 := fun κ C => by
    simpa [sigmaZKProtocol] using compose_polyBounded (sigmaZKHybrid_polyBounded cfg hComB hChB)
      (fcomVal_polyBounded 1 (ZMod 7)) κ C
  have hφ : ∀ κ C, ((fzkMembership schnorr7Rel).toProtocol κ C).IsBounded 0 := fun κ C => by
    simpa using fzkMembership_polyBounded schnorr7Rel κ C
  have hS : ∀ κ C, (sigmaZKSim cfg (fun _ => schnorr7Sim) κ C).IsBounded 4 := fun κ C => by
    simpa using sigmaZKSim_polyBounded cfg hChB hSimB κ C
  have hInd1 := (sigmaZK_indistinguishableWithin_dummy cfg hsec (Within := ucWithinCalls)).mono
    (fun _ _ => by rw [max_eq_right zero_le, ZMod.card])
  refine ⟨indistinguishableWithin_composeDyn_dummy_of_routerBound (SID := ℕ)
      (ρ := idleSchnorrDynHybrid) hπ hφ hS hInd1, fun _ _ A _ hA => ?_⟩
  exact indistinguishableWithin_composeDyn (SID := ℕ) A hρ hπ hφ hS hA hInd1

end CslibFrontierTests.Crypto.UCAdaptiveDynConcrete

/-!
## Module-mode client of `AdaptiveToStatic` and `AdaptiveDummyAdversary`

Ordinary `module` client exercising `AdaptiveAdversary.clampStatic`, the static-from-adaptive
emulation bridges (`AdaptiveEmulatesWithin.static_of_adaptive`,
`AdaptiveEmulates.static_of_adaptive`), and adaptive dummy-adversary completeness
(`adaptiveDummyAdversary`, `compAdaptiveSim`, `absorbAdaptiveAdversary`,
`adaptiveEmulates_iff_adaptiveEmulatesDummy`) through public exports alone.
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveDummyModule

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

-- Clamping any adversary enforces `NoNewCorrupt` and preserves `PolyBounded`, and `.static`
-- execution matches `.adaptive` execution with `clampStatic`.
example (P : AdaptiveProtocol 1 Unit Unit Unit Unit Unit)
    (Z : AdaptiveEnvironment 1 Unit Unit Unit (AdaptiveNetR Unit Unit Unit))
    (κ : ℕ) (z : List Bool) :
    let eagerCorruptAdv : AdaptiveAdversary 1 Unit Unit Unit Unit Unit
        Unit (AdaptiveNetR Unit Unit Unit) :=
      { initial := fun _ => ∅
        machine := fun _ =>
          { State := Unit
            init := pure ()
            handle := fun _ _ => do
              let r ← ProbOracleComp.query
                (spec := netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Unit))
                (.corrupt 0)
              pure (r, ()) } }
    eagerCorruptAdv.clampStatic.NoNewCorrupt ∧
      (eagerCorruptAdv.PolyBounded 1 → eagerCorruptAdv.clampStatic.PolyBounded 1) ∧
      adaptiveExec .static P eagerCorruptAdv Z κ z =
        adaptiveExec .adaptive P eagerCorruptAdv.clampStatic Z κ z := by
  intro eagerCorruptAdv
  exact ⟨eagerCorruptAdv.noNewCorrupt_clampStatic,
    fun hA => hA.clampStatic,
    adaptiveExec_static_eq_adaptive_clampStatic P eagerCorruptAdv Z κ z⟩

-- An ordinary client can compose `AdaptiveEmulatesWithin.refl`, `static_of_adaptive`, and
-- `emulatesDummyWithin` / `adaptiveEmulates_iff_adaptiveEmulatesDummy`.
example :
    let trivialIdeal : IdealFunctionality 1 Unit Unit Unit Unit :=
      { State := Unit
        init := fun _ _ => pure ()
        onInput := fun _ _ => pure none
        onBackdoor := fun _ => pure () }
    let trivialProtocol : AdaptiveProtocol 1 Unit Unit Unit Unit Unit :=
      trivialIdeal.toAdaptive fun _ _ _ => ()
    AdaptiveEmulatesWithin .static trivialProtocol trivialProtocol Polynomial.X (fun _ _ _ => 0) ∧
      AdaptiveEmulates .static trivialProtocol trivialProtocol ∧
      AdaptiveEmulatesDummyWithin .adaptive trivialProtocol trivialProtocol
        (Polynomial.X.comp (Polynomial.X + 1)) (fun _ _ => 0) ∧
      AdaptiveEmulatesDummy .adaptive trivialProtocol trivialProtocol := by
  intro trivialIdeal trivialProtocol
  have hwithin := AdaptiveEmulatesWithin.refl .adaptive trivialProtocol
  have hemul : AdaptiveEmulates .adaptive trivialProtocol trivialProtocol :=
    hwithin.emulates fun _ _ _ => by simp
  exact ⟨hwithin.static_of_adaptive, hemul.static_of_adaptive,
    hwithin.emulatesDummyWithin,
    (adaptiveEmulates_iff_adaptiveEmulatesDummy .adaptive trivialProtocol trivialProtocol).mp hemul⟩

-- Dummy-adversary execution and simulator composition work through ordinary imports.
example (P : AdaptiveProtocol 1 Unit Unit Unit Unit Unit)
    (A : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit (AdaptiveNetR Unit Unit Unit))
    (Zdummy : AdaptiveEnvironment 1 Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Unit))
    (Z : AdaptiveEnvironment 1 Unit Unit Unit (AdaptiveNetR Unit Unit Unit))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .adaptive P (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        Zdummy κ z =
      (adaptiveRouter .adaptive P κ ∅).run (Zdummy κ z) ∧
      adaptiveAdvantage .adaptive P P A
        (compAdaptiveSim (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) A)
        Z κ z =
      adaptiveAdvantage .adaptive P P
        (adaptiveDummyAdversary A.initial Unit Unit)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (absorbAdaptiveAdversary A Z) κ z :=
  ⟨adaptiveExec_dummyAdversary .adaptive P (fun _ => ∅) Zdummy κ z,
    adaptiveAdvantage_compAdaptiveSim .adaptive P P
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) A Z κ z⟩

end CslibFrontierTests.Crypto.UCAdaptiveDummyModule
