/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.BFROM

/-!
# Concrete `AI-ROM` and Pure-ROM (`S = 0`) Bounds for Salted Group Key Agreement

Lifts the `(P, T)`-`BF-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.BFROM` through
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` and
`Cslib.Crypto.AIROM.airomGame_zero_advice_eq_bfromGame` to:

* Unconditional `T = 0` `(S, 0)`-`AI-ROM` real-vs-random and left-vs-right bounds (`1 <= P`,
  `0 < slack`).
* Conditional `#25914` `(S, T)`-`AI-ROM` hitting and BD-CDH reduction steps (`1 <= P`,
  `0 < slack`).
* Junk-free `S = 0` pure-ROM corollaries (no `P` or `slack`).

**Scope disclosure (tracking issue #25914):** Every conditional `*_of_hit_le` and `*_of_cdh_le`
theorem is an intermediate reduction step, not a standalone computational security theorem: each
premise directly bounds the proof-built hitting / query-extraction experiment for computationally
unbounded `A.online sigma` without an adversary efficiency class or reduction efficiency
certificate. Standalone computational BD-CDH security of salted group key agreement remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_zero_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKALR_zero_le`: unconditional `T = 0` `AI-ROM`
  bounds.
* `Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_le_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKALR_le_of_cdh_le`: concrete `(S, T)`-`AI-ROM`
  reduction steps.
* `Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKARealRand_pure_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.airom_saltedGroupKALR_pure_le_of_cdh_le`: junk-free `S = 0`
  pure-ROM corollaries.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupKA

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Concrete `(S, T)`-`AI-ROM` and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {G Salt Sid State : Type} {m kLen : ℕ}
  [AddCommGroup G] [NeZero m]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Sid] [DecidableEq Sid] [Fintype G] [DecidableEq G]

/-- **Unconditional `T = 0` `AI-ROM` Real-vs-Random Bound.** Valid for every `1 <= P` and
`0 < slack`, with no hardness assumption and no injectivity assumption on `k |-> k * g`. -/
public theorem airom_saltedGroupKARealRand_zero_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S q P : ℕ} (g : G) (testSid : Sid)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (BitString kLen) State S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (saltedGroupKARealGame F g testSid q A)
      (saltedGroupKARandGame F g testSid q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedGroupKARealExperiment F g testSid q)
    (saltedGroupKARandExperiment F g testSid q)
    (fun _ hB => by simpa using isQueryBounded_saltedGroupKARealExperiment F g testSid hB)
    (fun _ hB => (isQueryBounded_saltedGroupKARandExperiment F g testSid hB).mono (by omega))
    A hA hP hslack fun O σ =>
      bfrom_saltedGroupKARealRand_zero_le F g testSid O (hA.online_bounded σ)

/-- **Unconditional `T = 0` `AI-ROM` Left-vs-Right Bound.** Valid for every `1 <= P` and
`0 < slack`, charging fixed salts once (`P / |Salt|`). -/
public theorem airom_saltedGroupKALR_zero_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S q P : ℕ} (g : G) (testSid : Sid)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (SessionKeyPair kLen) State S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (saltedGroupKALRGame F g testSid q false A)
      (saltedGroupKALRGame F g testSid q true A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedGroupKALRExperiment F g testSid q false)
    (saltedGroupKALRExperiment F g testSid q true)
    (fun _ hB => by simpa using isQueryBounded_saltedGroupKALRExperiment F g testSid false hB)
    (fun _ hB => by simpa using isQueryBounded_saltedGroupKALRExperiment F g testSid true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedGroupKALR_zero_le F g testSid O (hA.online_bounded σ)

/-- Conditional `(S, T)`-`AI-ROM` real-vs-random hitting reduction step (not a standalone
computational security theorem; tracking issue #25914): assumes `hHit` directly on
`saltedGroupKAHitExperiment` for computationally unbounded `A.online sigma` (no adversary
efficiency class or reduction efficiency certificate). Standalone computational BD-CDH security
remains open. -/
public theorem airom_saltedGroupKARealRand_le_of_hit_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S q T P : ℕ} (g : G) (testSid : Sid)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (BitString kLen) State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack epsHit : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupKAHitExperiment F g testSid q) (A.online σ)) : ℝ) ≤ epsHit) :
    (Game.advantage
      (saltedGroupKARealGame F g testSid q A)
      (saltedGroupKARandGame F g testSid q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + epsHit +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedGroupKARealExperiment F g testSid q)
    (saltedGroupKARandExperiment F g testSid q)
    (fun _ hB => isQueryBounded_saltedGroupKARealExperiment F g testSid hB)
    (fun _ hB => (isQueryBounded_saltedGroupKARandExperiment F g testSid hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      bfrom_saltedGroupKARealRand_le_of_hit_le F g testSid O (A.online σ) (hHit O σ)

/-- Conditional `(S, T)`-`AI-ROM` real-vs-random BD-CDH reduction step (not a standalone
computational security theorem; tracking issue #25914): assumes `hCdh` directly on
`saltedGroupKAExtractCDHExperiment` for computationally unbounded `A.online sigma` (no adversary
efficiency class or reduction efficiency certificate). Standalone computational BD-CDH security
remains open. -/
public theorem airom_saltedGroupKARealRand_le_of_cdh_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S q T P : ℕ} (g : G) (testSid : Sid)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (BitString kLen) State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack epsCdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupKAExtractCDHExperiment F g testSid q T) (A.online σ)) : ℝ) ≤
          epsCdh) :
    (Game.advantage
      (saltedGroupKARealGame F g testSid q A)
      (saltedGroupKARandGame F g testSid q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 2) * T : ℕ) : ℝ) * epsCdh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedGroupKARealExperiment F g testSid q)
    (saltedGroupKARandExperiment F g testSid q)
    (fun _ hB => isQueryBounded_saltedGroupKARealExperiment F g testSid hB)
    (fun _ hB => (isQueryBounded_saltedGroupKARandExperiment F g testSid hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      bfrom_saltedGroupKARealRand_le_of_cdh_le F g testSid O (hA.online_bounded σ) (hCdh O σ)

/-- Conditional `(S, T)`-`AI-ROM` left-vs-right BD-CDH reduction step (not a standalone
computational security theorem; tracking issue #25914): assumes `hCdh` directly on
`saltedGroupKALRExtractCDHExperiment` for computationally unbounded `A.online sigma` (no adversary
efficiency class or reduction efficiency certificate). Standalone computational BD-CDH security
remains open. -/
public theorem airom_saltedGroupKALR_le_of_cdh_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {S q T P : ℕ} (g : G) (testSid : Sid)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (SessionKeyPair kLen) State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack epsCdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedGroupKALRExtractCDHExperiment F g testSid q T) (A.online σ)) : ℝ) ≤
          epsCdh) :
    (Game.advantage
      (saltedGroupKALRGame F g testSid q false A)
      (saltedGroupKALRGame F g testSid q true A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (((q + 2) * T : ℕ) : ℝ) * epsCdh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedGroupKALRExperiment F g testSid q false)
    (saltedGroupKALRExperiment F g testSid q true)
    (fun _ hB => isQueryBounded_saltedGroupKALRExperiment F g testSid false hB)
    (fun _ hB => isQueryBounded_saltedGroupKALRExperiment F g testSid true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedGroupKALR_le_of_cdh_le F g testSid O (hA.online_bounded σ) (hCdh O σ)

omit [AddCommGroup G] [Nonempty Salt] in
private theorem advantage_airom_zero_advice_le_of_bfrom {Key : Type}
    (exp₀ exp₁ : SaltedGroupKAOnline Salt Sid m kLen G Key State →
      ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) Bool)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G Key State 0) {rhs : ℝ}
    (hbf : (Game.advantage
      (bfromGame (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) 0)
        exp₀ (A.online Fin.elim0))
      (bfromGame (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) 0)
        exp₁ (A.online Fin.elim0)) : ℝ) ≤ (0 : ℕ) / (Fintype.card Salt : ℝ) + rhs) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) ≤ rhs := by
  let v0 : SaltedGroupKADomain Salt Sid m G → BitString kLen := fun _ _ => false
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) exp₀ A v0 Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) exp₁ A v0 Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using hbf

/-- Junk-free `S = 0` pure-ROM real-vs-random reduction step (no `P` or `slack`; tracking issue
#25914; not a standalone computational security theorem). Routes directly through
`airomGame_zero_advice_eq_bfromGame` and the empty bit-fixing oracle. -/
public theorem airom_saltedGroupKARealRand_pure_le_of_cdh_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {q T : ℕ} (g : G) (testSid : Sid)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (BitString kLen) State 0)
    (hA : A.IsQueryBounded T) {epsCdh : ℝ}
    (hCdh : (Game.succProbability
      (bfromGame (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) 0)
        (saltedGroupKAExtractCDHExperiment F g testSid q T) (A.online Fin.elim0)) : ℝ) ≤ epsCdh) :
    (Game.advantage
      (saltedGroupKARealGame F g testSid q A)
      (saltedGroupKARandGame F g testSid q A) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) * epsCdh :=
  advantage_airom_zero_advice_le_of_bfrom _ _ A
    (bfrom_saltedGroupKARealRand_le_of_cdh_le F g testSid
      ⟨∅, le_rfl, fun _ _ => false⟩ (hA.online_bounded Fin.elim0) hCdh)

/-- Junk-free `S = 0` pure-ROM left-vs-right reduction step (no `P` or `slack`; tracking issue
#25914; not a standalone computational security theorem). Routes directly through
`airomGame_zero_advice_eq_bfromGame` and the empty bit-fixing oracle. -/
public theorem airom_saltedGroupKALR_pure_le_of_cdh_le (F : Type) [CommRing F] [Fintype F]
    [Module F G] {q T : ℕ} (g : G) (testSid : Sid)
    (A : SaltedGroupKAAdversary Salt Sid m kLen G (SessionKeyPair kLen) State 0)
    (hA : A.IsQueryBounded T) {epsCdh : ℝ}
    (hCdh : (Game.succProbability
      (bfromGame (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) 0)
        (saltedGroupKALRExtractCDHExperiment F g testSid q T) (A.online Fin.elim0)) : ℝ) ≤
          epsCdh) :
    (Game.advantage
      (saltedGroupKALRGame F g testSid q false A)
      (saltedGroupKALRGame F g testSid q true A) : ℝ) ≤
      2 * (((q + 2) * T : ℕ) : ℝ) * epsCdh :=
  advantage_airom_zero_advice_le_of_bfrom _ _ A
    (bfrom_saltedGroupKALR_le_of_cdh_le F g testSid
      ⟨∅, le_rfl, fun _ _ => false⟩ (hA.online_bounded Fin.elim0) hCdh)

end ConcreteAIROM

end Cslib.Crypto.AIROM.SaltedGroupKA
