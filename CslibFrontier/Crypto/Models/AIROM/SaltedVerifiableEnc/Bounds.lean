/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyBFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SoundnessBFROM
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` and Pure-ROM Bounds for Salted Verifiable Encryption

This module lifts the `(P, T)`-`BF-ROM` secrecy bounds (`SecrecyBFROM`) and unconditional
soundness / decryption-extractability bounds (`SoundnessBFROM`) through the CDGS bit-fixing
presampling theorems (`Cslib.Crypto.AIROM.Core` and `Cslib.Crypto.AIROM.PolyLift`) to concrete
`(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM corollaries, and asymptotic `Negligible`
bounds.

**Scope disclosure for secrecy bounds:** `airom_saltedVEncRealRand_of_cdh_le`,
`airom_saltedVEncLR_of_cdh_le`, `rom_saltedVEncRealRand_of_cdh_le`, `rom_saltedVEncLR_of_cdh_le`,
`negligible_airom_saltedVEncRealRand_of_cdh`, and `negligible_airom_saltedVEncLR_of_cdh` are
conditional reduction steps, not standalone computational security theorems. Their `hcdh` premise
directly bounds the proof-built query-extraction game `saltedVEncExtractCDHGame` against every
`P`-bit-fixing oracle `O` and advice string `sigma`, for a computationally unbounded
`AIROMAdversary` with no adversary efficiency class or inverter runtime certificate.

By contrast, all soundness and decryption-extractability theorems (`airom_saltedVEncSound_le`,
`airom_saltedVEncSound_le_two`, `rom_saltedVEncSound_le`, `airom_saltedVEncFalseStmt_le`,
`rom_saltedVEncFalseStmt_le`, `negligible_airom_saltedVEncSound`, and
`negligible_airom_saltedVEncFalseStmt`) are completely unconditional.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncRealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncLR_of_cdh_le`: concrete `(S, T)`-`AI-ROM`
  `IND$-CPA` and `IND-CPA` secrecy reduction steps.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncRealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncLR_of_cdh_le`: junk-free `S = 0` pure-ROM
  secrecy corollaries.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncSound_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncSound_le_two`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncSound_le`: concrete unconditional `AI-ROM`
  and `S = 0` pure-ROM decryption-extractability bounds.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.airom_saltedVEncFalseStmt_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.rom_saltedVEncFalseStmt_le`: concrete unconditional
  `AI-ROM` and `S = 0` pure-ROM false-statement soundness bounds (prime `q`).
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncRealRand_of_cdh`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncLR_of_cdh`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncSound`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.negligible_airom_saltedVEncFalseStmt`: asymptotic
  `Negligible` lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM Secrecy Bounds -/

section ConcreteSecrecy

variable {Salt G Lbl State : Type} {q κ : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
  [Fintype Lbl] [DecidableEq Lbl]

/-- **AI-ROM Salted Verifiable Encryption `IND$-CPA` Reduction Step.**
Lifts `bfrom_saltedVEncRealRand_le` through `airom_to_bfrom_distinguish_exp_of_le` for any
`1 <= P` and `0 < slack`.

**Scope disclosure:** Intermediate reduction step, not a standalone computational security theorem.
The premise `hcdh` directly bounds `saltedVEncExtractCDHGame g T O (A.online sigma)` for every
`P`-bit-fixing oracle `O` and advice string `sigma`, without an adversary efficiency class. -/
public theorem airom_saltedVEncRealRand_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncAdversary Salt G Lbl State (Lbl × ZMod q) q κ S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
      (σ : BitString S),
      (Game.succProbability (saltedVEncExtractCDHGame g T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVEncRealGame g A) (saltedVEncRandGame g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 2 * (T : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * κ : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedVEncRealExp g Prod.fst Prod.snd)
    (saltedVEncRandExp g)
    (fun _ hB => isQueryBounded_saltedVEncRealExp g Prod.fst Prod.snd hB)
    (fun _ hB => (isQueryBounded_saltedVEncRandExp g hB).mono (by omega))
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedVEncRealRand_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ) (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
      linarith

/-- **AI-ROM Salted Verifiable Encryption Left-vs-Right `IND-CPA` Reduction Step.**
Lifts `bfrom_saltedVEncLR_le` through `airom_to_bfrom_distinguish_exp_of_le` for any `1 <= P` and
`0 < slack`, charging fixed coordinates once (`P / (|Salt| * q ^ 2)`).

**Scope disclosure:** Intermediate reduction step, not a standalone computational security theorem.
The premise `hcdh` directly bounds `saltedVEncExtractCDHGame g T O (A.online sigma)` for every
`P`-bit-fixing oracle `O` and advice string `sigma`, without an adversary efficiency class. -/
public theorem airom_saltedVEncLR_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncAdversary Salt G Lbl State (VEncLRReq Lbl q) q κ S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
      (σ : BitString S),
      (Game.succProbability (saltedVEncExtractCDHGame g T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVEncLRGame g false A) (saltedVEncLRGame g true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 4 * (T : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * κ : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedVEncLRExp g false) (saltedVEncLRExp g true)
    (fun _ hB => isQueryBounded_saltedVEncLRExp g false hB)
    (fun _ hB => isQueryBounded_saltedVEncLRExp g true hB)
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedVEncLR_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ) (by positivity : (0 : ℝ) ≤ 4 * (T : ℝ))
      linarith

/-- **Junk-Free Pure-ROM (`S = 0`) `IND$-CPA` Secrecy Corollary.**
Without preprocessing advice, there is no `P`, `slack`, or presampling loss.

**Scope disclosure:** Intermediate reduction step conditioned on `hcdh` over empty (`0`-fixed)
bit-fixing oracles. -/
public theorem rom_saltedVEncRealRand_of_cdh_le {T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncAdversary Salt G Lbl State (Lbl × ZMod q) q κ 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hcdh : ∀ (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) 0)
      (σ : BitString 0),
      (Game.succProbability (saltedVEncExtractCDHGame g T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVEncRealGame g A) (saltedVEncRandGame g A) : ℝ) ≤
      2 * (T : ℝ) * ε := by
  let σ0 : BitString 0 := fun _ => false
  let O0 : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) 0 :=
    ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
  rw [saltedVEncRealGame, saltedVEncRandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedVEncRealExp g Prod.fst Prod.snd) A O0.vals
      σ0,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedVEncRandExp g) A O0.vals σ0]
  have h := bfrom_saltedVEncRealRand_le g hg O0 (A.online σ0) (hA.online_bounded σ0)
  have hm := mul_le_mul_of_nonneg_left (hcdh O0 σ0) (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  linarith

/-- **Junk-Free Pure-ROM (`S = 0`) Left-vs-Right `IND-CPA` Secrecy Corollary.**
Without preprocessing advice, there is no `P`, `slack`, or presampling loss.

**Scope disclosure:** Intermediate reduction step conditioned on `hcdh` over empty (`0`-fixed)
bit-fixing oracles. -/
public theorem rom_saltedVEncLR_of_cdh_le {T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncAdversary Salt G Lbl State (VEncLRReq Lbl q) q κ 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hcdh : ∀ (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) 0)
      (σ : BitString 0),
      (Game.succProbability (saltedVEncExtractCDHGame g T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVEncLRGame g false A) (saltedVEncLRGame g true A) : ℝ) ≤
      4 * (T : ℝ) * ε := by
  let σ0 : BitString 0 := fun _ => false
  let O0 : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) 0 :=
    ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
  rw [saltedVEncLRGame, saltedVEncLRGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedVEncLRExp g false) A O0.vals σ0,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedVEncLRExp g true) A O0.vals σ0]
  have h := bfrom_saltedVEncLR_le g hg O0 (A.online σ0) (hA.online_bounded σ0)
  have hm := mul_le_mul_of_nonneg_left (hcdh O0 σ0) (by positivity : (0 : ℝ) ≤ 4 * (T : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  linarith

end ConcreteSecrecy

/-! ### Concrete Unconditional `AI-ROM` and Pure-ROM Soundness Bounds -/

section ConcreteSoundness

variable {Salt G Lbl : Type} {q κ : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
  [Fintype Lbl] [DecidableEq Lbl]

/-- **AI-ROM Unconditional Decryption-Extractability / Soundness Bound.**
For every `(S, T)`-`AI-ROM` adversary `A`, every `1 <= P`, and every `0 < slack`, the probability
of producing a verifying `(ct, proof)` whose checked trustee decryption fails is bounded
unconditionally via `airom_to_bfrom_search_of_le`. -/
public theorem airom_saltedVEncSound_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedVEncSoundGame g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * κ + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) + ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ κ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedVEncSoundExp g)
    (fun _ hB => isQueryBounded_saltedVEncSoundExp g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVEncSound_le g hg O (hA.online_bounded σ)

/-- **AI-ROM Unconditional Decryption-Extractability Bound (Factor-2 Regime).**
Specializes `airom_saltedVEncSound_le` when `(S + slack) * (T + 2 * kappa + 1) <= P`. -/
public theorem airom_saltedVEncSound_le_two {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * κ + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedVEncSoundGame g A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) + ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ κ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedVEncSoundExp g)
    (fun _ hB => isQueryBounded_saltedVEncSoundExp g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVEncSound_le g hg O (hA.online_bounded σ)

/-- **Junk-Free Pure-ROM (`S = 0`) Unconditional Decryption-Extractability Corollary.**
Without preprocessing advice, a `T`-query soundness adversary succeeds with probability at most
`(T + 1) / 2 ^ kappa`, with no `P`, `slack`, or presampling factor. -/
public theorem rom_saltedVEncSound_le {T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedVEncSoundGame g A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ κ := by
  let σ0 : BitString 0 := fun _ => false
  let O0 : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) 0 :=
    ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
  rw [saltedVEncSoundGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedVEncSoundExp g) A O0.vals σ0]
  have h := bfrom_saltedVEncSound_le g hg O0 (hA.online_bounded σ0)
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

/-- **AI-ROM Unconditional False-Statement Soundness Bound (Prime `q`).** -/
public theorem airom_saltedVEncFalseStmt_le [Fact q.Prime] {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedVEncFalseStmtGame g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + κ + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / ((q : ℝ) * (2 : ℝ) ^ κ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedVEncFalseStmtExp g)
    (fun _ hB => isQueryBounded_saltedVEncFalseStmtExp g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVEncFalseStmt_le g hg O (hA.online_bounded σ)

/-- **AI-ROM Unconditional False-Statement Soundness Bound (Prime `q`, Factor-2 Regime).** -/
public theorem airom_saltedVEncFalseStmt_le_two [Fact q.Prime] {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + κ + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedVEncFalseStmtGame g A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / ((q : ℝ) * (2 : ℝ) ^ κ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedVEncFalseStmtExp g)
    (fun _ hB => isQueryBounded_saltedVEncFalseStmtExp g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVEncFalseStmt_le g hg O (hA.online_bounded σ)

/-- **Junk-Free Pure-ROM (`S = 0`) Unconditional False-Statement Soundness Corollary (Prime `q`).**
-/
public theorem rom_saltedVEncFalseStmt_le [Fact q.Prime] {T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedVEncFalseStmtGame g A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / ((q : ℝ) * (2 : ℝ) ^ κ) := by
  let σ0 : BitString 0 := fun _ => false
  let O0 : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) 0 :=
    ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
  rw [saltedVEncFalseStmtGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedVEncFalseStmtExp g) A O0.vals σ0]
  have h := bfrom_saltedVEncFalseStmt_le g hg O0 (hA.online_bounded σ0)
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

end ConcreteSoundness

/-! ### Sharp `Filter.Eventually` Asymptotic `Negligible` Lifts -/

section Asymptotic

variable {Salt G Lbl State : ℕ → Type} {q κ : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Module (ZMod (q n)) (G n)] [∀ n, NeZero (q n)]
  [∀ n, Fintype (Lbl n)] [∀ n, DecidableEq (Lbl n)]

private theorem zero_advice_realRand_le {Salt G Lbl State : Type} {q κ S T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    [Fintype Lbl] [DecidableEq Lbl] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncAdversary Salt G Lbl State (Lbl × ZMod q) q κ S)
    (hA : A.IsQueryBounded T) {ε : ℝ≥0}
    (hcdh : ∀ (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
      (σ : BitString S),
      Game.succProbability (saltedVEncExtractCDHGame g T O (A.online σ)) ≤ ε)
    (hS : S = 0) :
    (Game.advantage (saltedVEncRealGame g A) (saltedVEncRandGame g A) : ℝ) ≤
      ((2 : ℝ≥0) : ℝ) * (((T : ℝ≥0) * ε : ℝ≥0) : ℝ) := by
  subst hS
  have h := rom_saltedVEncRealRand_of_cdh_le g hg A hA (ε := (ε : ℝ)) fun O σ => by
    let OP : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P :=
      ⟨O.fixed, O.card_le.trans (Nat.zero_le _), O.vals⟩
    have hO : OP.toPMF = O.toPMF := by
      have hempty : O.fixed = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp O.card_le)
      rw [OP.toPMF_of_fixed_eq_empty hempty, O.toPMF_of_fixed_eq_empty hempty]
    simpa only [saltedVEncExtractCDHGame, bfromGame, hO] using NNReal.coe_le_coe.mpr (hcdh OP σ)
  push_cast at h ⊢
  linarith

private theorem zero_advice_lr_le {Salt G Lbl State : Type} {q κ S T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    [Fintype Lbl] [DecidableEq Lbl] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncAdversary Salt G Lbl State (VEncLRReq Lbl q) q κ S)
    (hA : A.IsQueryBounded T) {ε : ℝ≥0}
    (hcdh : ∀ (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
      (σ : BitString S),
      Game.succProbability (saltedVEncExtractCDHGame g T O (A.online σ)) ≤ ε)
    (hS : S = 0) :
    (Game.advantage (saltedVEncLRGame g false A) (saltedVEncLRGame g true A) : ℝ) ≤
      ((4 : ℝ≥0) : ℝ) * (((T : ℝ≥0) * ε : ℝ≥0) : ℝ) := by
  subst hS
  have h := rom_saltedVEncLR_of_cdh_le g hg A hA (ε := (ε : ℝ)) fun O σ => by
    let OP : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P :=
      ⟨O.fixed, O.card_le.trans (Nat.zero_le _), O.vals⟩
    have hO : OP.toPMF = O.toPMF := by
      have hempty : O.fixed = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp O.card_le)
      rw [OP.toPMF_of_fixed_eq_empty hempty, O.toPMF_of_fixed_eq_empty hempty]
    simpa only [saltedVEncExtractCDHGame, bfromGame, hO] using NNReal.coe_le_coe.mpr (hcdh OP σ)
  push_cast at h ⊢
  linarith

/-- **Asymptotic `AI-ROM` `IND$-CPA` Secrecy Lift.**
Lifts `airom_saltedVEncRealRand_of_cdh_le` via `negligible_of_airom_poly` along the budget family
`P_d n = (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2 * kappa n + 1)`.

**Scope disclosure:** Intermediate reduction step conditioned on `hcdh` for
`saltedVEncExtractCDHGame`, without an adversary efficiency class. -/
public theorem negligible_airom_saltedVEncRealRand_of_cdh {S T : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T) (hκ : PolynomiallyBounded κ)
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2))
    (hε : ∀ d, Negligible (ε d))
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, Function.Injective (fun k : ZMod (q n) => k • g n))
    (A : ∀ n, VEncAdversary (Salt n) (G n) (Lbl n) (State n) (Lbl n × ZMod (q n)) (q n) (κ n)
      (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hcdh : ∀ d, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (VEncDomain (Salt n) (G n) (Lbl n) (q n) (κ n))
          (VEncRange (q n) (κ n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2 * κ n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (saltedVEncExtractCDHGame (g n) (T n) O ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVEncRealGame (g n) (A n)) (saltedVEncRandGame (g n) (A n)) := by
  let T_exp : ℕ → ℕ := fun n => 2 * T n + 2 * κ n + 1
  have hT_exp : PolynomiallyBounded T_exp := by fun_prop
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2)
    (ε := fun d n => (T n : ℝ≥0) * ε d n) (c := 2) hT_exp (fun n => Nat.succ_pos _) hSD
    (fun d => (hε d).polynomiallyBounded_mul hT) ?_ ?_
  · intro d
    filter_upwards [hg, hA, hcdh d] with n hgn hAn hcn hS0
    exact zero_advice_realRand_le (g n) hgn (A n) hAn hcn hS0
  · intro d
    filter_upwards [hg, hA, hcdh d] with n hgn hAn hcn _
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) (d + 1))
      (Nat.succ_pos _)) (Nat.succ_pos _)
    have hb := airom_saltedVEncRealRand_of_cdh_le (g n) hgn (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hcn O σ)
    have hlin := Real.add_one_le_exp
      (-(Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 * κ n : ℕ) : ℝ) / (P : ℝ)))
    have hmono : 2 * (Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((2 * T n + 2 * κ n : ℕ) : ℝ) / (P : ℝ)) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) := by
      have hle : ((2 * T n + 2 * κ n : ℕ) : ℝ) ≤ (T_exp n : ℝ) := by
        exact_mod_cast Nat.le_succ (2 * T n + 2 * κ n)
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hmul : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            ((2 * T n + 2 * κ n : ℕ) : ℝ) ≤
          2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg P)
      linarith [show 2 * (Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((2 * T n + 2 * κ n : ℕ) : ℝ) / (P : ℝ)) =
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 * κ n : ℕ) : ℝ) /
          (P : ℝ) by ring]
    rw [Game.coe_advantage] at hb ⊢
    push_cast at hb hlin hmono ⊢
    linarith

/-- **Asymptotic `AI-ROM` Left-vs-Right `IND-CPA` Secrecy Lift.**
Lifts `airom_saltedVEncLR_of_cdh_le` via `negligible_of_airom_poly` along the budget family
`P_d n = (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2 * kappa n + 1)`.

**Scope disclosure:** Intermediate reduction step conditioned on `hcdh` for
`saltedVEncExtractCDHGame`, without an adversary efficiency class. -/
public theorem negligible_airom_saltedVEncLR_of_cdh {S T : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T) (hκ : PolynomiallyBounded κ)
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2))
    (hε : ∀ d, Negligible (ε d))
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, Function.Injective (fun k : ZMod (q n) => k • g n))
    (A : ∀ n, VEncAdversary (Salt n) (G n) (Lbl n) (State n) (VEncLRReq (Lbl n) (q n)) (q n)
      (κ n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hcdh : ∀ d, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (VEncDomain (Salt n) (G n) (Lbl n) (q n) (κ n))
          (VEncRange (q n) (κ n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2 * κ n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (saltedVEncExtractCDHGame (g n) (T n) O ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVEncLRGame (g n) false (A n)) (saltedVEncLRGame (g n) true (A n)) := by
  let T_exp : ℕ → ℕ := fun n => 2 * T n + 2 * κ n + 1
  have hT_exp : PolynomiallyBounded T_exp := by fun_prop
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 2)
    (ε := fun d n => (T n : ℝ≥0) * ε d n) (c := 4) hT_exp (fun n => Nat.succ_pos _) hSD
    (fun d => (hε d).polynomiallyBounded_mul hT) ?_ ?_
  · intro d
    filter_upwards [hg, hA, hcdh d] with n hgn hAn hcn hS0
    exact zero_advice_lr_le (g n) hgn (A n) hAn hcn hS0
  · intro d
    filter_upwards [hg, hA, hcdh d] with n hgn hAn hcn _
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) (d + 1))
      (Nat.succ_pos _)) (Nat.succ_pos _)
    have hb := airom_saltedVEncLR_of_cdh_le (g n) hgn (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hcn O σ)
    have hlin := Real.add_one_le_exp
      (-(Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 * κ n : ℕ) : ℝ) / (P : ℝ)))
    have hmono : 2 * (Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((2 * T n + 2 * κ n : ℕ) : ℝ) / (P : ℝ)) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) := by
      have hle : ((2 * T n + 2 * κ n : ℕ) : ℝ) ≤ (T_exp n : ℝ) := by
        exact_mod_cast Nat.le_succ (2 * T n + 2 * κ n)
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hmul : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            ((2 * T n + 2 * κ n : ℕ) : ℝ) ≤
          2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg P)
      linarith [show 2 * (Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((2 * T n + 2 * κ n : ℕ) : ℝ) / (P : ℝ)) =
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 * κ n : ℕ) : ℝ) /
          (P : ℝ) by ring]
    rw [Game.coe_advantage] at hb ⊢
    push_cast at hb hlin hmono ⊢
    linarith

private theorem zero_advice_sound_le {Salt G Lbl : Type} {q κ S T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    [Fintype Lbl] [DecidableEq Lbl] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ S) (hA : A.IsQueryBounded T) (hS : S = 0) :
    (Game.succProbability (saltedVEncSoundGame g A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ κ := by
  subst hS
  exact rom_saltedVEncSound_le g hg A hA

private theorem zero_advice_falseStmt_le {Salt G Lbl : Type} {q κ S T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q] [Fact q.Prime]
    [Fintype Lbl] [DecidableEq Lbl] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : VEncSoundAdversary Salt G Lbl q κ S) (hA : A.IsQueryBounded T) (hS : S = 0) :
    (Game.succProbability (saltedVEncFalseStmtGame g A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / ((q : ℝ) * (2 : ℝ) ^ κ) := by
  subst hS
  exact rom_saltedVEncFalseStmt_le g hg A hA

/-- **Asymptotic Unconditional `AI-ROM` Decryption-Extractability Lift.**
Uses the tight search presampling budget `P n = (S n + n + 1) * (T n + 2 * kappa n + 1)` with no
spurious polynomial-degree inflation, and requires only `Negligible (S n / (|Salt n| * q n))`
(handling `S n = 0` via `rom_saltedVEncSound_le`). -/
public theorem negligible_airom_saltedVEncSound {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T) (hκ : PolynomiallyBounded κ)
    (hSaltQ : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0)))
    (hκExp : Negligible fun n => ((2 : ℝ≥0) ^ κ n)⁻¹)
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, Function.Injective (fun k : ZMod (q n) => k • g n))
    (A : ∀ n, VEncSoundAdversary (Salt n) (G n) (Lbl n) (q n) (κ n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible fun n => Game.succProbability (saltedVEncSoundGame (g n) (A n)) := by
  let polyQ : ℕ → ℕ := fun n => (n + 2) * (T n + 2 * κ n + 1)
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  let polyT1 : ℕ → ℕ := fun n => T n + 1
  have hpolyT1 : PolynomiallyBounded polyT1 := by fun_prop
  let bound : ℕ → ℝ≥0 := fun n =>
    (2 : ℝ≥0) * ((polyQ n : ℝ≥0) *
      ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0))) +
      (polyT1 n : ℝ≥0) * ((2 : ℝ≥0) ^ κ n)⁻¹) + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hbound : Negligible bound := by
    have h1 := (hSaltQ.polynomiallyBounded_mul hpolyQ).add
      (hκExp.polynomiallyBounded_mul hpolyT1)
    have h2 : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by negligible
    simpa only [bound, Nat.cast_ofNat, Pi.add_def, Pi.add_apply] using
      (h1.polynomiallyBounded_mul (PolynomiallyBounded.const 2)).add h2
  refine negligible_of_eventually_le hbound ?_
  filter_upwards [hg, hA] with n hgn hAn
  apply NNReal.coe_le_coe.mp
  dsimp only [bound]
  by_cases hS : S n = 0
  · have h0 := zero_advice_sound_le (g n) hgn (A n) hAn hS
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_ofNat, div_eq_mul_inv, polyT1] at h0 ⊢
    have hnn1 : 0 ≤ (polyQ n : ℝ) * ((S n : ℝ) * ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))⁻¹) :=
      by positivity
    have hnn2 : 0 ≤ ((T n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ κ n)⁻¹ := by positivity
    have hnn3 : 0 ≤ (((2 : ℝ) ^ (n + 1))⁻¹) := by positivity
    linarith
  · have hS1 : 1 ≤ S n := Nat.one_le_iff_ne_zero.mpr hS
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 2 * κ n + 1 : ℕ) : ℝ) ≤
        (((S n + n + 1) * (T n + 2 * κ n + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hb := airom_saltedVEncSound_le_two (g n) hgn (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
    have hmul : S n + n + 1 ≤ (n + 2) * S n := by nlinarith
    have hdiv : (((S n + n + 1) * (T n + 2 * κ n + 1) : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) ≤
        (polyQ n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))) := by
      have hmul' : (((S n + n + 1) * (T n + 2 * κ n + 1) : ℕ) : ℝ) ≤
          (polyQ n : ℝ) * (S n : ℝ) := by
        calc (((S n + n + 1) * (T n + 2 * κ n + 1) : ℕ) : ℝ)
            ≤ ((((n + 2) * S n) * (T n + 2 * κ n + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right (T n + 2 * κ n + 1) hmul
          _ = (polyQ n : ℝ) * (S n : ℝ) := by
            simp only [polyQ]
            push_cast
            ring
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hmul' (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_ofNat, div_eq_mul_inv, polyT1] at hb hdiv ⊢
    linarith

/-- **Asymptotic Unconditional `AI-ROM` False-Statement Soundness Lift (Prime `q`).**
Uses the tight search presampling budget `P n = (S n + n + 1) * (T n + kappa n + 1)` and requires
only `Negligible (S n / (|Salt n| * q n))` (handling `S n = 0` via `rom_saltedVEncFalseStmt_le`).
-/
public theorem negligible_airom_saltedVEncFalseStmt [∀ n, Fact (q n).Prime] {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T) (hκ : PolynomiallyBounded κ)
    (hSaltQ : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0)))
    (hκQExp : Negligible fun n => ((q n : ℝ≥0) * (2 : ℝ≥0) ^ κ n)⁻¹)
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, Function.Injective (fun k : ZMod (q n) => k • g n))
    (A : ∀ n, VEncSoundAdversary (Salt n) (G n) (Lbl n) (q n) (κ n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible fun n => Game.succProbability (saltedVEncFalseStmtGame (g n) (A n)) := by
  let polyQ : ℕ → ℕ := fun n => (n + 2) * (T n + κ n + 1)
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  let polyT1 : ℕ → ℕ := fun n => T n + 1
  have hpolyT1 : PolynomiallyBounded polyT1 := by fun_prop
  let bound : ℕ → ℝ≥0 := fun n =>
    (2 : ℝ≥0) * ((polyQ n : ℝ≥0) *
      ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0))) +
      (polyT1 n : ℝ≥0) * ((q n : ℝ≥0) * (2 : ℝ≥0) ^ κ n)⁻¹) + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hbound : Negligible bound := by
    have h1 := (hSaltQ.polynomiallyBounded_mul hpolyQ).add
      (hκQExp.polynomiallyBounded_mul hpolyT1)
    have h2 : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by negligible
    simpa only [bound, Nat.cast_ofNat, Pi.add_def, Pi.add_apply] using
      (h1.polynomiallyBounded_mul (PolynomiallyBounded.const 2)).add h2
  refine negligible_of_eventually_le hbound ?_
  filter_upwards [hg, hA] with n hgn hAn
  apply NNReal.coe_le_coe.mp
  dsimp only [bound]
  by_cases hS : S n = 0
  · have h0 := zero_advice_falseStmt_le (g n) hgn (A n) hAn hS
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_ofNat, div_eq_mul_inv, polyT1] at h0 ⊢
    have hnn1 : 0 ≤ (polyQ n : ℝ) * ((S n : ℝ) * ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))⁻¹) :=
      by positivity
    have hnn2 : 0 ≤ ((T n + 1 : ℕ) : ℝ) * ((q n : ℝ) * (2 : ℝ) ^ κ n)⁻¹ := by positivity
    have hnn3 : 0 ≤ (((2 : ℝ) ^ (n + 1))⁻¹) := by positivity
    linarith
  · have hS1 : 1 ≤ S n := Nat.one_le_iff_ne_zero.mpr hS
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + κ n + 1 : ℕ) : ℝ) ≤
        (((S n + n + 1) * (T n + κ n + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hb := airom_saltedVEncFalseStmt_le_two (g n) hgn (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
    have hmul : S n + n + 1 ≤ (n + 2) * S n := by nlinarith
    have hdiv : (((S n + n + 1) * (T n + κ n + 1) : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) ≤
        (polyQ n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))) := by
      have hmul' : (((S n + n + 1) * (T n + κ n + 1) : ℕ) : ℝ) ≤
          (polyQ n : ℝ) * (S n : ℝ) := by
        calc (((S n + n + 1) * (T n + κ n + 1) : ℕ) : ℝ)
            ≤ ((((n + 2) * S n) * (T n + κ n + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right (T n + κ n + 1) hmul
          _ = (polyQ n : ℝ) * (S n : ℝ) := by
            simp only [polyQ]
            push_cast
            ring
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hmul' (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_ofNat, div_eq_mul_inv, polyT1] at hb hdiv ⊢
    linarith

end Asymptotic

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
