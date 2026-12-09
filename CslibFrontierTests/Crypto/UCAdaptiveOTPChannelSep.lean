/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation

/-!
# Behavioral and non-vacuity tests for `UCAdaptiveOTPChannel.{Core,Separation}`

Module-mode client exercising only `Core` and `Separation` (zero imports of `Erasing*` or the
barrel) on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)` via
`schnorrDecodableGroups`: satisfiability and non-vacuity of the write-once separation against
`(fsmtGroupAdaptive ...).withWriteOnce .nonErasing`, authenticated-slot rejection boundaries
(`bhDeliverA`, `bhDeliverB`, `bhDeliverC` under `honestSubmitted`), write-once coin extraction, and
concrete `bhSepCheck` acceptance/rejection exclusivity on a real DH transcript.
-/

set_option linter.privateModule false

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
example : bhExtractFirstCoin none = none := rfl

example : bhExtractFirstCoin (some []) = none := rfl

example :
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none, coins := [⟨10, ⟨3, by decide⟩⟩],
        postView := .receiver none none }
    bhExtractFirstCoin (some [r]) = some 3 := rfl

-- `bhSepCheck` rejects an `.erasing` report (`tape := none`).
example :
    bhSepCheck schnorrDecodableGroups d23 false [] [] []
      { current := { current := .receiver none none, tape := none }, history := none } = false := by
  simp only [bhSepCheck, bhSepCheckElem, bhExtractFirstCoin]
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
  simp only [bhSepCheck, bhSepCheckElem, bhExtractFirstCoin, wA, wB, wC, st, bhHonestStateC,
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
