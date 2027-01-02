/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDefs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDDH
import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisZeroQuery
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi -- shake: keep
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Invisibility / Opacity Bounds

Lifts the `(P, T)`-`BF-ROM` invisibility / opacity bounds in
`CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDDH` and
`CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisZeroQuery` through the bit-fixing
presampling engine (`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`) and
`Cslib.Crypto.AIROM.negligible_of_airom_poly` to concrete `(S, T)`-`AI-ROM` bounds, junk-free
`S = 0` pure-ROM specializations, sharp asymptotic `Negligible` lifts (requiring no `|Salt n|`
lower bound), closed negative witnesses for all public invisibility and DDH target games, and a
closed `T = 1` non-vacuity witness.

Per `#25914`, the `T >= 1` DDH theorems below are conditional reduction steps rather than
standalone computational DDH security theorems, because `hDdh` / `hDdhBound` bounds the
proof-built trapdoor-free DDH target games without an adversary efficiency class or reduction
efficiency witness.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisRealIdeal_zeroQuery_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisLR_zeroQuery_le`: unconditional
  `T = 0` `AI-ROM` invisibility bounds.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisRealIdeal_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisLR_le_of_ddh_le`: concrete
  `(S, T)`-`AI-ROM` conditional DDH reduction steps.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisRealIdeal_zero_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisLR_zero_le_of_ddh_le`:
  junk-free `S = 0` pure-ROM specializations.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerInvisRealIdeal_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerInvisLR_of_ddh_le`:
  sharp asymptotic `Negligible` conditional reduction steps.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal

/-! ### Concrete `AI-ROM` and Pure-ROM Invisibility Bounds -/

section ConcreteAIROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- **Unconditional Zero-Query (`T = 0`) `AI-ROM` Real-vs-Random Invisibility.** Valid for all
`1 <= P` and `0 < slack`, with no DDH term and no generator-bijectivity hypothesis. -/
public theorem airom_saltedConfirmerInvisRealIdeal_zeroQuery_le {S q P : ℕ} (g₀ : G₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State M S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedConfirmerInvisRealGame g₀ g₁ q A)
      (saltedConfirmerInvisIdealGame g₀ g₁ q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedConfirmerInvisRealExp g₀ g₁ q)
    (saltedConfirmerInvisIdealExp g₀ g₁ q)
    (fun _ hB => by simpa using isQueryBounded_saltedConfirmerInvisRealExp g₀ g₁ hB)
    (fun _ hB => (isQueryBounded_saltedConfirmerInvisIdealExp g₀ g₁ hB).mono (by omega))
    A hA hP hslack fun O σ =>
      bfrom_saltedConfirmerInvisRealIdeal_zero_le g₀ g₁ q O (A.online σ) (hA.online_bounded σ)

/-- **Unconditional Zero-Query (`T = 0`) `AI-ROM` Left-vs-Right Invisibility.** Valid for all
`1 <= P` and `0 < slack`, with no DDH term and no generator-bijectivity hypothesis. -/
public theorem airom_saltedConfirmerInvisLR_zeroQuery_le {S q P : ℕ} (g₀ : G₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M) S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedConfirmerInvisLRGame g₀ g₁ false q A)
      (saltedConfirmerInvisLRGame g₀ g₁ true q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedConfirmerInvisLRExp g₀ g₁ false q)
    (saltedConfirmerInvisLRExp g₀ g₁ true q)
    (fun _ hB => by simpa using isQueryBounded_saltedConfirmerInvisLRExp g₀ g₁ false hB)
    (fun _ hB => by simpa using isQueryBounded_saltedConfirmerInvisLRExp g₀ g₁ true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedConfirmerInvisLR_zero_le g₀ g₁ q O (A.online σ) (hA.online_bounded σ)

/-- **Conditional `(S, T)`-`AI-ROM` Real-vs-Random Invisibility Reduction Step.** Under `#25914`,
this is a conditional reduction step given `hDdh` on `(saltedConfirmerInvisDDHRealGame,
saltedConfirmerInvisDDHRandGame)`. -/
public theorem airom_saltedConfirmerInvisRealIdeal_le_of_ddh_le {S q T P : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State M S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDdh : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
      (σ : BitString S),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O (A.online σ))
        : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedConfirmerInvisRealGame g₀ g₁ q A)
      (saltedConfirmerInvisIdealGame g₀ g₁ q A) : ℝ) ≤
      eps_ddh + 2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedConfirmerInvisRealExp g₀ g₁ q)
    (saltedConfirmerInvisIdealExp g₀ g₁ q)
    (fun _ hB => isQueryBounded_saltedConfirmerInvisRealExp g₀ g₁ hB)
    (fun _ hB => (isQueryBounded_saltedConfirmerInvisIdealExp g₀ g₁ hB).mono (by omega))
    A hA hP hslack fun O σ =>
      bfrom_saltedConfirmerInvisRealIdeal_le_of_ddh_le g₀ hg₀ g₁ q O (A.online σ) (hDdh O σ)

/-- **Junk-Free Pure-ROM (`S = 0`) Real-vs-Random Invisibility.** With `0` advice bits,
invisibility advantage is bounded directly by `eps_ddh` with no presampling overhead. Under
`#25914`, this is a conditional reduction step. -/
public theorem airom_saltedConfirmerInvisRealIdeal_zero_le_of_ddh_le {q : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State M 0) {eps_ddh : ℝ}
    (hDdh : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString 0),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O (A.online σ))
        : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedConfirmerInvisRealGame g₀ g₁ q A)
      (saltedConfirmerInvisIdealGame g₀ g₁ q A) : ℝ) ≤ eps_ddh := by
  rw [saltedConfirmerInvisRealGame, saltedConfirmerInvisIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0]
  exact bfrom_saltedConfirmerInvisRealIdeal_le_of_ddh_le g₀ hg₀ g₁ q ⟨∅, le_rfl, fun _ => (0, 0)⟩
    (A.online Fin.elim0) (hDdh _ Fin.elim0)

/-- **Conditional `(S, T)`-`AI-ROM` Left-vs-Right Invisibility Reduction Step.** Under `#25914`,
this is a conditional reduction step given `hDdhL` and `hDdhR` on the left/right DDH target games.
-/
public theorem airom_saltedConfirmerInvisLR_le_of_ddh_le {S q T P : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M) S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDdhL : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
      (σ : BitString S),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.left)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.left)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ)) : ℝ) ≤ eps_ddh)
    (hDdhR : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
      (σ : BitString S),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.right)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.right)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedConfirmerInvisLRGame g₀ g₁ false q A)
      (saltedConfirmerInvisLRGame g₀ g₁ true q A) : ℝ) ≤
      2 * eps_ddh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedConfirmerInvisLRExp g₀ g₁ false q)
    (saltedConfirmerInvisLRExp g₀ g₁ true q)
    (fun _ hB => isQueryBounded_saltedConfirmerInvisLRExp g₀ g₁ false hB)
    (fun _ hB => isQueryBounded_saltedConfirmerInvisLRExp g₀ g₁ true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedConfirmerInvisLR_le_of_ddh_le g₀ hg₀ g₁ q O (A.online σ) (hDdhL O σ) (hDdhR O σ)

/-- **Junk-Free Pure-ROM (`S = 0`) Left-vs-Right Invisibility.** With `0` advice bits,
left-vs-right invisibility advantage is bounded directly by `2 * eps_ddh` with no presampling
overhead. Under `#25914`, this is a conditional reduction step. -/
public theorem airom_saltedConfirmerInvisLR_zero_le_of_ddh_le {q : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M) 0) {eps_ddh : ℝ}
    (hDdhL : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString 0),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.left)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.left)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ)) : ℝ) ≤ eps_ddh)
    (hDdhR : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString 0),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.right)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.right)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedConfirmerInvisLRGame g₀ g₁ false q A)
      (saltedConfirmerInvisLRGame g₀ g₁ true q A) : ℝ) ≤ 2 * eps_ddh := by
  rw [saltedConfirmerInvisLRGame, saltedConfirmerInvisLRGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0]
  exact bfrom_saltedConfirmerInvisLR_le_of_ddh_le g₀ hg₀ g₁ q ⟨∅, le_rfl, fun _ => (0, 0)⟩
    (A.online Fin.elim0) (hDdhL _ Fin.elim0) (hDdhR _ Fin.elim0)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Negligible` Invisibility Lifts -/

section Asymptotic

private theorem invisRealIdeal_eq_zero_advice {F G₀ G₁ Gₜ Salt M State : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {q s : ℕ}
    (hs : s = 0) (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State M s) {eps_ddh : ℝ}
    (hDdh : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString s),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O (A.online σ))
        : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedConfirmerInvisRealGame g₀ g₁ q A)
      (saltedConfirmerInvisIdealGame g₀ g₁ q A) : ℝ) ≤ eps_ddh := by
  subst hs
  exact airom_saltedConfirmerInvisRealIdeal_zero_le_of_ddh_le g₀ hg₀ g₁ A hDdh

private theorem invisLR_eq_zero_advice {F G₀ G₁ Gₜ Salt M State : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {q s : ℕ}
    (hs : s = 0) (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (A : ConfirmerInvisAdversary F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M) s) {eps_ddh : ℝ}
    (hDdhL : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString s),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.left)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.left)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ)) : ℝ) ≤ eps_ddh)
    (hDdhR : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString s),
      (Game.advantage
        (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.right)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ))
        (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.right)
          (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedConfirmerInvisLRGame g₀ g₁ false q A)
      (saltedConfirmerInvisLRGame g₀ g₁ true q A) : ℝ) ≤ 2 * eps_ddh := by
  subst hs
  exact airom_saltedConfirmerInvisLR_zero_le_of_ddh_le g₀ hg₀ g₁ A hDdhL hDdhR

private theorem negligible_div_succ_two_pow (S : ℕ → ℕ) :
    Negligible fun n => (S n : ℝ≥0) / (((S n + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ n) := by
  have hle : ∀ᶠ n in Filter.atTop,
      (((S n : ℝ≥0) / (((S n + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
    filter_upwards with n
    push_cast
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (S n : ℝ) ≤ (S n : ℝ) + 1 := by linarith
    calc (S n : ℝ) * (2 : ℝ) ^ n ≤ ((S n : ℝ) + 1) * (2 : ℝ) ^ n := by gcongr
      _ = 1 * (((S n : ℝ) + 1) * (2 : ℝ) ^ n) := (one_mul _).symm
  negligible eventually hle

private theorem negligible_airom_invis_of_cases {S q T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0}
    {gL gR : ℕ → Game} (c : ℝ≥0) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hEps : ∀ d, Negligible (eps_ddh d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 →
      (Game.advantage (gL n) (gR n) : ℝ) ≤ (c : ℝ) * (eps_ddh d n : ℝ))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, S n ≠ 0 →
      1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) →
        (Game.advantage (gL n) (gR n) : ℝ) ≤
          (c : ℝ) * (eps_ddh d n : ℝ) +
            2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
              (((q n + 2) * T n + (q n + 1) : ℕ) : ℝ) /
              (((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) : ℕ) : ℝ) +
            (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible fun n => Game.advantage (gL n) (gR n) := by
  let T_exp : ℕ → ℕ := fun n => (q n + 2) * T n + (q n + 1)
  have hTexp : PolynomiallyBounded T_exp := by fun_prop
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => ((S n + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ n) (ε := eps_ddh) (c := c)
    hTexp (fun n => Nat.succ_pos _) (negligible_div_succ_two_pow S) hEps hzero fun d => ?_
  filter_upwards [hpos d] with n hp hS1
  have hP1 : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega)) (Nat.succ_pos _)
  have hnn : 0 ≤ (((n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n : ℕ) : ℝ) /
      ((((S n + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by positivity
  exact (hp (by omega) hP1).trans (by linarith)

/-- **Sharp Asymptotic `AI-ROM` Real-vs-Random Invisibility Reduction Step.** Requires only
`PolynomiallyBounded q`, `PolynomiallyBounded T`, and negligible DDH target-game bounds along the
polynomial budget family `P_d(n)` (no `|Salt n|` lower bound needed). Under `#25914`, this is a
conditional reduction step. -/
public theorem negligible_airom_saltedConfirmerInvisRealIdeal_of_ddh_le
    {F G₀ G₁ Gₜ Salt M State : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
    [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)] [∀ n, AddCommGroup (G₁ n)]
    [∀ n, Module (F n) (G₁ n)] [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, Fintype (Gₜ n)] [∀ n, DecidableEq (Gₜ n)] [∀ n, Fintype (Salt n)]
    [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)] [∀ n, Fintype (M n)]
    [∀ n, DecidableEq (M n)] {S q T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0} (g₀ : ∀ n, G₀ n)
    (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, ConfirmerInvisAdversary (F n) (G₀ n) (G₁ n) (Gₜ n) (Salt n) (M n) (State n) (M n)
      (S n)) (hA : ∀ n, (A n).IsQueryBounded (T n)) (hq : PolynomiallyBounded q)
    (hT : PolynomiallyBounded T) (hEps : ∀ d, Negligible (eps_ddh d))
    (hDdhBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ :=
        if S n = 0 then 0
        else (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))
      ∀ (O : BitFixingOracle (ConfirmerRoDomain (Salt n) (G₀ n) (G₁ n) (Gₜ n) (M n))
          (ConfirmerRoOut (G₀ n) (F n)) P) (σ : BitString (S n)),
        (Game.advantage
          (saltedConfirmerInvisDDHRealGame (g₀ n) (g₁ n) id (fun m log => decide (m ∉ log))
            (q n) O ((A n).online σ))
          (saltedConfirmerInvisDDHRandGame (g₀ n) (g₁ n) id (fun m log => decide (m ∉ log))
            (q n) O ((A n).online σ)) : ℝ) ≤ (eps_ddh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedConfirmerInvisRealGame (g₀ n) (g₁ n) (q n) (A n))
        (saltedConfirmerInvisIdealGame (g₀ n) (g₁ n) (q n) (A n)) :=
  negligible_airom_invis_of_cases (S := S) (q := q) (T := T) 1 hq hT hEps
    (fun d => by
      filter_upwards [hDdhBound d] with n hDdh hS0
      dsimp only at hDdh
      rw [ite_eq_left hS0] at hDdh
      simpa only [NNReal.coe_one, one_mul] using
        invisRealIdeal_eq_zero_advice hS0 (g₀ n) (hg₀ n) (g₁ n) (A n) hDdh)
    (fun d => by
      filter_upwards [hDdhBound d] with n hDdh hSne hP1
      dsimp only at hDdh
      rw [ite_eq_right hSne] at hDdh
      simpa only [NNReal.coe_one, one_mul] using
        airom_saltedConfirmerInvisRealIdeal_le_of_ddh_le (g₀ n) (hg₀ n) (g₁ n) (A n) (hA n) hP1
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hDdh)

/-- **Sharp Asymptotic `AI-ROM` Left-vs-Right Invisibility Reduction Step.** Requires only
`PolynomiallyBounded q`, `PolynomiallyBounded T`, and negligible DDH target-game bounds along the
polynomial budget family `P_d(n)` (no `|Salt n|` lower bound needed). Under `#25914`, this is a
conditional reduction step. -/
public theorem negligible_airom_saltedConfirmerInvisLR_of_ddh_le
    {F G₀ G₁ Gₜ Salt M State : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
    [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)] [∀ n, AddCommGroup (G₁ n)]
    [∀ n, Module (F n) (G₁ n)] [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, Fintype (Gₜ n)] [∀ n, DecidableEq (Gₜ n)] [∀ n, Fintype (Salt n)]
    [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)] [∀ n, Fintype (M n)]
    [∀ n, DecidableEq (M n)] {S q T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0} (g₀ : ∀ n, G₀ n)
    (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, ConfirmerInvisAdversary (F n) (G₀ n) (G₁ n) (Gₜ n) (Salt n) (M n) (State n)
      (ConfirmerMsgPair (M n)) (S n)) (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hEps : ∀ d, Negligible (eps_ddh d))
    (hDdhLBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ :=
        if S n = 0 then 0
        else (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))
      ∀ (O : BitFixingOracle (ConfirmerRoDomain (Salt n) (G₀ n) (G₁ n) (Gₜ n) (M n))
          (ConfirmerRoOut (G₀ n) (F n)) P) (σ : BitString (S n)),
        (Game.advantage
          (saltedConfirmerInvisDDHRealGame (g₀ n) (g₁ n) (fun p => p.left)
            (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) (q n) O ((A n).online σ))
          (saltedConfirmerInvisDDHRandGame (g₀ n) (g₁ n) (fun p => p.left)
            (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) (q n) O ((A n).online σ)) : ℝ) ≤
          (eps_ddh d n : ℝ))
    (hDdhRBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ :=
        if S n = 0 then 0
        else (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))
      ∀ (O : BitFixingOracle (ConfirmerRoDomain (Salt n) (G₀ n) (G₁ n) (Gₜ n) (M n))
          (ConfirmerRoOut (G₀ n) (F n)) P) (σ : BitString (S n)),
        (Game.advantage
          (saltedConfirmerInvisDDHRealGame (g₀ n) (g₁ n) (fun p => p.right)
            (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) (q n) O ((A n).online σ))
          (saltedConfirmerInvisDDHRandGame (g₀ n) (g₁ n) (fun p => p.right)
            (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) (q n) O ((A n).online σ)) : ℝ) ≤
          (eps_ddh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedConfirmerInvisLRGame (g₀ n) (g₁ n) false (q n) (A n))
        (saltedConfirmerInvisLRGame (g₀ n) (g₁ n) true (q n) (A n)) :=
  negligible_airom_invis_of_cases (S := S) (q := q) (T := T) 2 hq hT hEps
    (fun d => by
      filter_upwards [hDdhLBound d, hDdhRBound d] with n hL hR hS0
      dsimp only at hL hR
      rw [ite_eq_left hS0] at hL hR
      simpa only [NNReal.coe_ofNat] using
        invisLR_eq_zero_advice hS0 (g₀ n) (hg₀ n) (g₁ n) (A n) hL hR)
    (fun d => by
      filter_upwards [hDdhLBound d, hDdhRBound d] with n hL hR hSne hP1
      dsimp only at hL hR
      rw [ite_eq_right hSne] at hL hR
      simpa only [NNReal.coe_ofNat] using
        airom_saltedConfirmerInvisLR_le_of_ddh_le (g₀ n) (hg₀ n) (g₁ n) (A n) (hA n) hP1
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hL hR)

end Asymptotic

/-! ### Negative Witnesses and Closed `T = 1` Non-Vacuity Example -/

private theorem prob_uniform_eq_const {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (c : α) :
    ((PMF.uniformOfFintype α).bind fun x => PMF.pure (decide (x = c))) true =
      (Fintype.card α : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single c]
  · simp [PMF.uniformOfFintype_apply]
  · intro x _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem prob_uniform_fst_eq_const {α β : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    [Fintype β] [Nonempty β] (c : α) :
    ((PMF.uniformOfFintype (α × β)).bind fun p => PMF.pure (decide (p.1 = c))) true =
      (Fintype.card α : ENNReal)⁻¹ := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [show (fun a : α => (PMF.uniformOfFintype β).bind fun _ => PMF.pure (decide (a = c))) =
      fun a => PMF.pure (decide (a = c)) from funext fun _ => PMF.bind_const _ _]
  exact prob_uniform_eq_const c

/-- Closed distinguishing witness (`= 16 / 17`) for `(saltedConfirmerInvisRealGame,
saltedConfirmerInvisIdealGame)` on `ZMod 17` (`S = 0, q = 0, T = 1`). -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let B : ConfirmerInvisOnline (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) Unit Unit Unit Unit :=
      fun c => match c.reply with
        | .start => pure (.challenge () ())
        | .signReply _ _ => pure (.finish false)
        | .challengeReply _ sig =>
          ProbOracleComp.query (c.salt, ConfirmerRoTag.msg ()) >>= fun hOut =>
            pure (.finish (decide (sig.masked - c.pkC * sig.ephem = c.pkS * hOut.1)))
    let A : ConfirmerInvisAdversary (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) Unit Unit Unit Unit 0 :=
      { preprocess := fun _ i => Fin.elim0 i, online := fun _ => B }
    (Game.advantage (saltedConfirmerInvisRealGame (1 : ZMod 17) (1 : ZMod 17) 0 A)
      (saltedConfirmerInvisIdealGame (1 : ZMod 17) (1 : ZMod 17) 0 A) : ℝ) = 16 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro B A
  have hreal : saltedConfirmerInvisRealGame (1 : ZMod 17) (1 : ZMod 17) 0 A = PMF.pure true := by
    unfold saltedConfirmerInvisRealGame airomGame saltedConfirmerInvisRealExp
      saltedConfirmerInvisSelExp saltedConfirmerInvisRealLoop
    simp only [A, B, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true, decide_true, ↓reduceIte,
      smul_eq_mul, mul_one, mul_comm _ (_ : ZMod 17), add_sub_cancel_right, PMF.bind_const]
  have hideal : (saltedConfirmerInvisIdealGame (1 : ZMod 17) (1 : ZMod 17) 0 A) true =
      (17 : ENNReal)⁻¹ := by
    unfold saltedConfirmerInvisIdealGame airomGame saltedConfirmerInvisIdealExp
      saltedConfirmerInvisIdealSelExp saltedConfirmerInvisIdealLoop
    simp only [A, B, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true, decide_true,
      ↓reduceIte, smul_eq_mul, mul_one]
    have hinner (c d : ZMod 17) :
        ((PMF.uniformOfFintype (ZMod 17)).bind fun v => PMF.pure (decide (v - c = d))) true =
          (17 : ENNReal)⁻¹ := by
      simpa only [sub_eq_iff_eq_add, ZMod.card 17, Nat.cast_ofNat] using
        prob_uniform_eq_const (d + c)
    exact Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ => hinner _ _
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hideal,
    PMF.pure_apply_self, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Closed distinguishing witness (`= 16 / 17`) for `(saltedConfirmerInvisDDHRealGame,
saltedConfirmerInvisDDHRandGame)` on `ZMod 17` (`P = 0, q = 0, T = 1`). -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let B : ConfirmerInvisOnline (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) Unit Unit Unit Unit :=
      fun c => match c.reply with
        | .start => pure (.challenge () ())
        | .signReply _ _ => pure (.finish false)
        | .challengeReply _ sig =>
          ProbOracleComp.query (c.salt, ConfirmerRoTag.msg ()) >>= fun hOut =>
            pure (.finish (decide (sig.masked - c.pkC * sig.ephem = c.pkS * hOut.1)))
    let O₀ : BitFixingOracle (ConfirmerRoDomain Unit (ZMod 17) (ZMod 17) (ZMod 17) Unit)
        (ConfirmerRoOut (ZMod 17) (ZMod 17)) 0 := ⟨∅, le_rfl, fun _ => (0, 0)⟩
    (Game.advantage
      (saltedConfirmerInvisDDHRealGame (1 : ZMod 17) (1 : ZMod 17) id
        (fun m log => decide (m ∉ log)) 0 O₀ B)
      (saltedConfirmerInvisDDHRandGame (1 : ZMod 17) (1 : ZMod 17) id
        (fun m log => decide (m ∉ log)) 0 O₀ B) : ℝ) = 16 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro B O₀
  have hddhR : saltedConfirmerInvisDDHRealGame (1 : ZMod 17) (1 : ZMod 17) id
      (fun m log => decide (m ∉ log)) 0 O₀ B = PMF.pure true := by
    unfold saltedConfirmerInvisDDHRealGame bfromGame evalAgainstOracle saltedConfirmerInvisDDHLoop
    simp only [B, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true, decide_true, ↓reduceIte,
      smul_eq_mul, mul_one, mul_comm _ (_ : ZMod 17), add_sub_cancel_right, PMF.bind_const]
  have hddhI : (saltedConfirmerInvisDDHRandGame (1 : ZMod 17) (1 : ZMod 17) id
      (fun m log => decide (m ∉ log)) 0 O₀ B) true = (17 : ENNReal)⁻¹ := by
    unfold saltedConfirmerInvisDDHRandGame bfromGame evalAgainstOracle saltedConfirmerInvisDDHLoop
    simp only [B, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true, decide_true,
      ↓reduceIte, smul_eq_mul, mul_one]
    have hpull (skC r : ZMod 17) :
        ((PMF.uniformOfFintype (ZMod 17)).bind fun z => O₀.toPMF.bind fun H =>
          (PMF.uniformOfFintype (ZMod 17)ˣ).bind fun skS =>
            (PMF.uniformOfFintype Unit).bind fun a =>
              PMF.pure (decide (↑skS * (H (a, ConfirmerRoTag.msg ())).1 + z - skC * r =
                ↑skS * (H (a, ConfirmerRoTag.msg ())).1))) true = (17 : ENNReal)⁻¹ := by
      have hiff (skS : (ZMod 17)ˣ) (h z : ZMod 17) :
          (↑skS * h + z - skC * r = ↑skS * h) ↔ z = skC * r :=
        ⟨fun heq => eq_of_sub_eq_zero (by linear_combination heq),
          fun heq => by linear_combination heq⟩
      simp_rw [decide_eq_decide.mpr (hiff _ _ _), PMF.bind_const]
      simpa only [ZMod.card 17, Nat.cast_ofNat] using prob_uniform_eq_const (skC * r)
    exact Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ => hpull _ _
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hddhR, hddhI,
    PMF.pure_apply_self, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Closed distinguishing witness (`= 16 / 17`) for `saltedConfirmerInvisLRGame` on `ZMod 17`
with `M = Bool` (`S = 0, q = 0, T = 1`): tests the challenge signature against `H_msg((), false)`.
-/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let A : ConfirmerInvisAdversary (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) Unit Bool Unit
        (ConfirmerMsgPair Bool) 0 :=
      { preprocess := fun _ i => Fin.elim0 i
        online := fun _ c => match c.reply with
          | .start => pure (.challenge ⟨false, true⟩ ())
          | .signReply _ _ => pure (.finish false)
          | .challengeReply _ sig =>
            ProbOracleComp.query (c.salt, ConfirmerRoTag.msg false) >>= fun hOut =>
              pure (.finish (decide (sig.masked - c.pkC * sig.ephem = c.pkS * hOut.1))) }
    (Game.advantage (saltedConfirmerInvisLRGame (1 : ZMod 17) (1 : ZMod 17) false 0 A)
      (saltedConfirmerInvisLRGame (1 : ZMod 17) (1 : ZMod 17) true 0 A) : ℝ) = 16 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro A
  have hL : saltedConfirmerInvisLRGame (1 : ZMod 17) (1 : ZMod 17) false 0 A = PMF.pure true := by
    unfold saltedConfirmerInvisLRGame airomGame saltedConfirmerInvisLRExp
      saltedConfirmerInvisSelExp saltedConfirmerInvisRealLoop
    simp only [A, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, run_query, run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true,
      and_self, decide_true, smul_eq_mul, mul_one, mul_comm _ (_ : ZMod 17),
      add_sub_cancel_right, PMF.bind_const]
  have hR : (saltedConfirmerInvisLRGame (1 : ZMod 17) (1 : ZMod 17) true 0 A) true =
      (17 : ENNReal)⁻¹ := by
    unfold saltedConfirmerInvisLRGame airomGame saltedConfirmerInvisLRExp
      saltedConfirmerInvisSelExp saltedConfirmerInvisRealLoop
    simp only [A, ↓reduceIte, run_bind, run_sample, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, List.not_mem_nil,
      not_false_eq_true, and_self, decide_true, smul_eq_mul, mul_one,
      mul_comm _ (_ : ZMod 17), add_sub_cancel_right, Units.mul_right_inj, PMF.bind_const]
    have hne : ((), ConfirmerRoTag.msg true) ≠
        ((), ConfirmerRoTag.msg (G₀ := ZMod 17) (G₁ := ZMod 17) (Gₜ := ZMod 17) false) := by
      intro h
      have := (Prod.mk.inj h).2
      cases this
    let O₀ : BitFixingOracle (ConfirmerRoDomain Unit (ZMod 17) (ZMod 17) (ZMod 17) Bool)
        (ConfirmerRoOut (ZMod 17) (ZMod 17)) 0 := ⟨∅, le_rfl, fun _ => (0, 0)⟩
    have hres := O₀.toPMF_bind_update_uniform (x := ((), ConfirmerRoTag.msg true))
      (Finset.notMem_empty _)
    rw [BitFixingOracle.toPMF_empty_eq_uniformOracle] at hres
    conv_lhs => rw [← hres, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def, Function.update_self, Function.update_of_ne hne.symm]
    have hpair (c : ZMod 17) :
        ((PMF.uniformOfFintype (ConfirmerRoOut (ZMod 17) (ZMod 17))).bind fun p =>
          PMF.pure (decide (p.1 = c))) true = (17 : ENNReal)⁻¹ := by
      simpa only [ZMod.card 17, Nat.cast_ofNat] using prob_uniform_fst_eq_const (β := ZMod 17) c
    simp only [PMF.bind_const]
    exact Probability.PMF.bind_apply_of_forall _ fun _ => hpair _
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hL, hR,
    PMF.pure_apply_self, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Closed `T = 1` concrete `AI-ROM` invisibility non-vacuity witness on `ZMod 257` (`S = 4`,
`q = 0`, `T = 1`, `P = 1024`, `slack = 4`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : ConfirmerInvisAdversary (ZMod 257) (ZMod 257) (ZMod 257) (ZMod 257) Unit Unit Unit
        Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ _ => pure (.finish false) }
    (Game.advantage (saltedConfirmerInvisRealGame (1 : ZMod 257) (1 : ZMod 257) 0 A)
      (saltedConfirmerInvisIdealGame (1 : ZMod 257) (1 : ZMod 257) 0 A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have hg₀ : Function.Bijective fun k : ZMod 257 => k • (1 : ZMod 257) := by
    simp [smul_eq_mul]
  have h := airom_saltedConfirmerInvisRealIdeal_le_of_ddh_le (S := 4) (q := 0) (T := 1) (P := 1024)
    (slack := 4) (eps_ddh := 0) (1 : ZMod 257) hg₀ (1 : ZMod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by decide) (by norm_num)
    fun O _ => by
      simp [A, advantage_saltedConfirmerInvisDDH_const]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hbound : (0 : ℝ) + 2 * Real.log 2 * ((4 : ℝ) + 4) * (((0 + 2) * 1 + (0 + 1) : ℕ) : ℝ) /
      (1024 : ℝ) + (2 : ℝ) ^ (-(4 : ℝ)) < 1 / 8 := by
    rw [h2pow]
    push_cast
    linarith
  exact h.trans_lt hbound

end Cslib.Crypto.AIROM.SaltedConfirmerSig
