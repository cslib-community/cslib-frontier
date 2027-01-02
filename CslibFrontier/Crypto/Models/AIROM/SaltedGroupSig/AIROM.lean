/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM
import Mathlib.Tactic.Positivity

/-!
# Concrete and Pure-ROM `AI-ROM` Reduction Steps for Salted Group Signatures

This module lifts the concrete `(P, T)`-`BF-ROM` signer-anonymity reduction steps of
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM` and adaptive traceability reduction
steps of `CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM` to the `(S, T)`-`AI-ROM`.
For `T >= 1`, these are query-bounded intermediate reduction steps over computationally unbounded
`AIROMAdversary` without a certified reduction efficiency witness (not standalone computational
security theorems; tracked in #25914), proving:

* Junk-free `S = 0` pure-ROM corollaries (no `P`, no `slack`, no `2 ^ (-slack)`).
* Concrete `(S, T)`-`AI-ROM` full-key-exposure signer-anonymity bounds (real-vs-ideal and
  left-vs-right, in opener-seed-hitting and opener-header-inversion forms) for all `1 <= P` and
  `0 < slack`.
* Concrete `(S, T)`-`AI-ROM` adaptive `q`-query traceability bounds in both general exponential-
  factor and standard `<= 2` regimes (arbitrary `mskGen`, bounded max public-key probability
  `pMax`, and uniform `msk` with injective `spec.mpkOf`).

## Main results

* `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_zero_advice`: junk-free `S = 0` pure-ROM
  corollaries.
* `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le_invert`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le_invert`: concrete `AI-ROM` anonymity bounds.
* `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_mpkProb`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_injective`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_two_of_injective`: concrete `AI-ROM`
  traceability bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Junk-Free `S = 0` Pure-ROM Corollaries -/

section PureROM

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}

/-- **Pure-ROM (`S = 0`) Real-vs-Ideal Signer-Anonymity Reduction Step** (query-bounded
intermediate reduction, not a standalone computational anonymity theorem; tracked in #25914; zero
presampling or slack terms). -/
public theorem airom_saltedGroupSigAnonRealIdeal_le_of_zero_advice {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedGroupSigAnonRealGame spec mskGen oskGen side A)
      (saltedGroupSigAnonIdealGame spec mskGen oskGen A) : ℝ) ≤
      (T : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (airomGame (saltedGroupSigAnonHitExperiment spec mskGen oskGen) A) : ℝ) := by
  let v₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen :=
    fun _ _ => false
  have hb := bfrom_saltedGroupSigAnonRealIdeal_le
    (O := (⟨∅, Nat.zero_le 0, v₀⟩ : BitFixingOracle _ _ 0)) spec mskGen oskGen side
    (hA.online_bounded fun _ => false)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigAnonRealExperiment spec mskGen oskGen side) A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigAnonIdealExperiment spec mskGen oskGen) A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigAnonHitExperiment spec mskGen oskGen) A v₀ (fun _ => false)] at hb
  simpa only [saltedGroupSigAnonRealGame, saltedGroupSigAnonIdealGame, Nat.cast_zero, zero_div,
    zero_add] using hb

/-- **Pure-ROM (`S = 0`) Left-vs-Right Signer-Anonymity Reduction Step** (query-bounded
intermediate reduction, not a standalone computational anonymity theorem; tracked in #25914; zero
presampling or slack terms). -/
public theorem airom_saltedGroupSigAnonLR_le_of_zero_advice {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedGroupSigAnonRealGame spec mskGen oskGen false A)
      (saltedGroupSigAnonRealGame spec mskGen oskGen true A) : ℝ) ≤
      2 * ((T : ℝ) / (2 : ℝ) ^ kLen) +
        2 * (Game.succProbability
          (airomGame (saltedGroupSigAnonHitExperiment spec mskGen oskGen) A) : ℝ) := by
  let v₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen :=
    fun _ _ => false
  have hb := bfrom_saltedGroupSigAnonLR_le
    (O := (⟨∅, Nat.zero_le 0, v₀⟩ : BitFixingOracle _ _ 0)) spec mskGen oskGen
    (hA.online_bounded fun _ => false)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigAnonRealExperiment spec mskGen oskGen false) A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigAnonRealExperiment spec mskGen oskGen true) A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigAnonHitExperiment spec mskGen oskGen) A v₀ (fun _ => false)] at hb
  simpa only [saltedGroupSigAnonRealGame, Nat.cast_zero, zero_div, mul_zero, zero_add] using hb

/-- **Pure-ROM (`S = 0`) Adaptive Traceability Reduction Step** (query-bounded intermediate
reduction, not a standalone computational traceability theorem; tracked in #25914; zero presampling
or slack terms). -/
public theorem airom_saltedGroupSigTrace_le_of_zero_advice {q : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigTraceAdversary Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen 0) :
    (Game.succProbability (saltedGroupSigTraceGame spec mskGen oskGen q A) : ℝ) ≤
      1 / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (airomGame (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q) A) : ℝ) := by
  let v₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen :=
    fun _ _ => false
  have hb := bfrom_saltedGroupSigTrace_le (q := q)
    (O := (⟨∅, Nat.zero_le 0, v₀⟩ : BitFixingOracle _ _ 0)) spec mskGen oskGen
    (A.online fun _ => false)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigTraceExperiment spec mskGen oskGen q) A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0)
        (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q) A v₀ (fun _ => false)] at hb
  simpa only [saltedGroupSigTraceGame, Nat.cast_zero, zero_div, zero_add] using hb

end PureROM

/-! ### Concrete `(S, T)`-`AI-ROM` Signer-Anonymity and Traceability Bounds -/

section ConcreteAIROM

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype OPK] [DecidableEq OPK] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]
  [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}

/-- **Conditional `AI-ROM` Real-vs-Ideal Signer-Anonymity Reduction Step** (not a standalone
computational anonymity theorem; query-bounded intermediate reduction over computationally
unbounded `AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914;
opener-seed-hitting form). -/
public theorem airom_saltedGroupSigAnonRealIdeal_le {S T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigAnonHitExperiment spec mskGen oskGen) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedGroupSigAnonRealGame spec mskGen oskGen side A)
      (saltedGroupSigAnonIdealGame spec mskGen oskGen A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen) +
        (T : ℝ) / (2 : ℝ) ^ kLen + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedGroupSigAnonRealExperiment spec mskGen oskGen side)
    (saltedGroupSigAnonIdealExperiment spec mskGen oskGen)
    (fun _ hB => isQueryBounded_saltedGroupSigAnonRealExperiment spec mskGen oskGen side hB)
    (fun _ hB => (isQueryBounded_saltedGroupSigAnonIdealExperiment spec mskGen oskGen hB).mono
      (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedGroupSigAnonRealIdeal_le O spec mskGen oskGen side
        (hA.online_bounded σ)).trans (add_le_add le_rfl (hHit O σ))

/-- **Conditional `AI-ROM` Real-vs-Ideal Signer-Anonymity Reduction Step** (not a standalone
computational anonymity theorem; query-bounded intermediate reduction over computationally
unbounded `AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914;
opener header one-wayness inversion form). -/
public theorem airom_saltedGroupSigAnonRealIdeal_le_invert {S T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigAnonInvertExperiment spec mskGen oskGen) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedGroupSigAnonRealGame spec mskGen oskGen side A)
      (saltedGroupSigAnonIdealGame spec mskGen oskGen A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen) +
        (T : ℝ) / (2 : ℝ) ^ kLen + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedGroupSigAnonRealIdeal_le spec mskGen oskGen side A hA hP hslack fun O σ => by
    rw [bfrom_saltedGroupSigAnonHit_eq_invert O spec mskGen oskGen (A.online σ)]
    exact hOW O σ

/-- **Conditional `AI-ROM` Left-vs-Right Signer-Anonymity Reduction Step** (not a standalone
computational anonymity theorem; query-bounded intermediate reduction over computationally
unbounded `AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914;
opener-seed-hitting form). -/
public theorem airom_saltedGroupSigAnonLR_le {S T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigAnonHitExperiment spec mskGen oskGen) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedGroupSigAnonRealGame spec mskGen oskGen false A)
      (saltedGroupSigAnonRealGame spec mskGen oskGen true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
        2 * ((T : ℝ) / (2 : ℝ) ^ kLen) + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedGroupSigAnonRealExperiment spec mskGen oskGen false)
    (saltedGroupSigAnonRealExperiment spec mskGen oskGen true)
    (fun _ hB => isQueryBounded_saltedGroupSigAnonRealExperiment spec mskGen oskGen false hB)
    (fun _ hB => isQueryBounded_saltedGroupSigAnonRealExperiment spec mskGen oskGen true hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedGroupSigAnonLR_le O spec mskGen oskGen (hA.online_bounded σ)).trans <|
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hHit O σ) zero_le_two)

/-- **Conditional `AI-ROM` Left-vs-Right Signer-Anonymity Reduction Step** (not a standalone
computational anonymity theorem; query-bounded intermediate reduction over computationally
unbounded `AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914;
opener header one-wayness inversion form). -/
public theorem airom_saltedGroupSigAnonLR_le_invert {S T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigAnonInvertExperiment spec mskGen oskGen) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedGroupSigAnonRealGame spec mskGen oskGen false A)
      (saltedGroupSigAnonRealGame spec mskGen oskGen true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ kLen)) +
        2 * ((T : ℝ) / (2 : ℝ) ^ kLen) + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedGroupSigAnonLR_le spec mskGen oskGen A hA hP hslack fun O σ => by
    rw [bfrom_saltedGroupSigAnonHit_eq_invert O spec mskGen oskGen (A.online σ)]
    exact hOW O σ

/-- **Conditional `AI-ROM` Adaptive Traceability Reduction Step** (not a standalone computational
traceability theorem; query-bounded intermediate reduction over computationally unbounded
`AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914; general
`mskGen` with max public-key probability `pMax`, valid for all `1 <= P` and `0 < slack`). -/
public theorem airom_saltedGroupSigTrace_le_of_mpkProb {S q T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) {pMax : ℝ}
    (hpMax : ∀ mpk : MPK, (ProbComp.eval (spec.mpkOf <$> mskGen) mpk).toReal ≤ pMax)
    (A : SaltedGroupSigTraceAdversary Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hExt : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q)
          (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedGroupSigTraceGame spec mskGen oskGen q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) * pMax / (Fintype.card Salt : ℝ) + 1 / (2 : ℝ) ^ kLen + ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedGroupSigTraceExperiment spec mskGen oskGen q)
    (fun _ hB => isQueryBounded_saltedGroupSigTraceExperiment spec mskGen oskGen hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedGroupSigTrace_le_of_mpkProb O spec mskGen oskGen hpMax
        (A.online σ)).trans (add_le_add le_rfl (hExt O σ))

/-- **Conditional `AI-ROM` Adaptive Traceability Reduction Step** (not a standalone computational
traceability theorem; query-bounded intermediate reduction over computationally unbounded
`AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914; arbitrary
`mskGen`). -/
public theorem airom_saltedGroupSigTrace_le {S q T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigTraceAdversary Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hExt : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q)
          (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedGroupSigTraceGame spec mskGen oskGen q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (2 : ℝ) ^ kLen + ε) +
        (2 : ℝ) ^ (-slack) := by
  simpa only [mul_one] using airom_saltedGroupSigTrace_le_of_mpkProb spec mskGen oskGen (pMax := 1)
    (fun mpk => Probability.PMF.toReal_apply_le_one _ mpk) A hA hP hslack hExt

/-- **Conditional `AI-ROM` Adaptive Traceability Reduction Step** (not a standalone computational
traceability theorem; query-bounded intermediate reduction over computationally unbounded
`AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914; uniform `msk`,
injective `spec.mpkOf`). -/
public theorem airom_saltedGroupSigTrace_le_of_injective [Fintype MSK] [Nonempty MSK] {S q T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (hinj : Function.Injective spec.mpkOf) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigTraceAdversary Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hExt : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigTraceExtractExperiment spec ($ᵗ MSK) oskGen q)
          (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedGroupSigTraceGame spec ($ᵗ MSK) oskGen q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card MSK : ℝ)) + 1 / (2 : ℝ) ^ kLen + ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedGroupSigTraceExperiment spec ($ᵗ MSK) oskGen q)
    (fun _ hB => isQueryBounded_saltedGroupSigTraceExperiment spec ($ᵗ MSK) oskGen hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedGroupSigTrace_le_of_injective O spec hinj oskGen (A.online σ)).trans
        (add_le_add le_rfl (hExt O σ))

/-- **Conditional `AI-ROM` Adaptive Traceability Reduction Step** (not a standalone computational
traceability theorem; query-bounded intermediate reduction over computationally unbounded
`AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914;
standard-regime `<= 2` form, arbitrary `mskGen`). -/
public theorem airom_saltedGroupSigTrace_le_two {S q T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigTraceAdversary Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) {slack ε : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ))
    (hExt : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q)
          (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedGroupSigTraceGame spec mskGen oskGen q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (2 : ℝ) ^ kLen + ε) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack
    (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos (T + 1))) hregime
  have hε : 0 ≤ ε := le_trans (NNReal.coe_nonneg _)
    (hExt ⟨∅, Nat.zero_le P, fun _ _ => false⟩ (fun _ => false))
  exact (airom_saltedGroupSigTrace_le spec mskGen oskGen A hA hP hslack hExt).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Conditional `AI-ROM` Adaptive Traceability Reduction Step** (not a standalone computational
traceability theorem; query-bounded intermediate reduction over computationally unbounded
`AIROMAdversary` without a certified reduction efficiency witness, tracked in #25914;
standard-regime `<= 2` form, uniform `msk` with injective `spec.mpkOf`). -/
public theorem airom_saltedGroupSigTrace_le_two_of_injective [Fintype MSK] [Nonempty MSK]
    {S q T P : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (hinj : Function.Injective spec.mpkOf) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigTraceAdversary Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen S)
    (hA : A.IsQueryBounded T) {slack ε : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ))
    (hExt : ∀ (O : BitFixingOracle (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)
        (BitString kLen) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupSigTraceExtractExperiment spec ($ᵗ MSK) oskGen q)
          (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedGroupSigTraceGame spec ($ᵗ MSK) oskGen q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card MSK : ℝ)) +
            1 / (2 : ℝ) ^ kLen + ε) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack
    (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos (T + 1))) hregime
  have hε : 0 ≤ ε := le_trans (NNReal.coe_nonneg _)
    (hExt ⟨∅, Nat.zero_le P, fun _ _ => false⟩ (fun _ => false))
  exact (airom_saltedGroupSigTrace_le_of_injective spec hinj oskGen A hA hP hslack hExt).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

end ConcreteAIROM

end Cslib.Crypto.AIROM
