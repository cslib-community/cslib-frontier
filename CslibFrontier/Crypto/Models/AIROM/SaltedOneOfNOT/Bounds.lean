/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Security
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic AI-ROM Reduction Steps for Salted 1-out-of-n OT

Lifts the `(P, T)`-`BF-ROM` sender-security bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Security` through bit-fixing presampling
(`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`) to:

1. Concrete `(S, T)`-`AI-ROM` multi-message hiding reduction steps (both Square-DH and CDH forms).
2. Junk-free `S = 0` pure-ROM corollaries (no presampling budget `P` or failure `slack`, via
   `airomGame_zero_advice_eq_bfromGame`).
3. Sharp `Filter.Eventually` `Negligible` lifts via `PolyLift.negligible_of_airom_poly`, requiring
   no `2 ^ lam <= |Salt lam|` hypothesis (only `Negligible (S lam / (|Salt lam| * q lam ^ 2))`,
   `PolynomiallyBounded n`, `PolynomiallyBounded T`, and negligible `eps_sqdh d`).

**Scope disclosure (intermediate reduction steps, #25914):** These `AI-ROM` theorems are
intermediate reduction steps, not standalone computational security theorems. Every conditional
theorem assumes a bound directly on the proof-built query-extraction experiment
(`saltedOneOfNOTExtractSqDHExp` or `saltedOneOfNOTExtractCDHExp`) for a computationally unbounded
`AIROMAdversary`, without an adversary efficiency class or reduction efficiency certificate.
Standalone computational Square-DH / CDH security of salted 1-out-of-`n` OT remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTRealRand_of_sqdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTLR_of_sqdh_le`: concrete `(S, T)`-`AI-ROM`
  Square-DH reduction steps.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTRealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTLR_of_cdh_le`: concrete `(S, T)`-`AI-ROM`
  CDH reduction steps via `Real.sqrt`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTRealRand_zero_of_sqdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTLR_zero_of_sqdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTTwoIndex_zero_of_sqdh_le`: junk-free
  `S = 0` pure-ROM corollaries.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.negligible_airom_saltedOneOfNOTRealRand_of_sqdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.negligible_airom_saltedOneOfNOTLR_of_sqdh_le`: sharp
  asymptotic `Negligible` reduction steps without `2 ^ lam <= |Salt lam|`.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `(S, T)`-`AI-ROM` and Junk-Free `S = 0` Pure-ROM Reduction Steps -/

section Concrete

variable {Salt G State : Type} {q n mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): lifts
`bfrom_saltedOneOfNOTRealRand_le` through `airom_to_bfrom_distinguish_of_le`, assuming `hsqdh`
directly on the proof-built `saltedOneOfNOTExtractSqDHExp` with no adversary efficiency class or
reduction efficiency certificate. -/
public theorem airom_saltedOneOfNOTRealRand_of_sqdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (A : SaltedOneOfNOTAdversary Salt G State (Fin n → BitString mLen) q n mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hsqdh : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractSqDHExp g c (fun req => req c) T (A.online σ))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTRealGame q g c A) (saltedOneOfNOTRandGame q g c A) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 2 * (T : ℝ) * eps +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + n : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedOneOfNOTRealExp q g c id)
    (saltedOneOfNOTRandExp q g c id)
    (fun _ hB => isQueryBounded_saltedOneOfNOTRealExp g c id hB)
    (fun _ hB => isQueryBounded_saltedOneOfNOTRandExp g c id hB)
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedOneOfNOTRealRand_le g hg c hunit O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hsqdh O σ) (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
      linarith

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): lifts
`bfrom_saltedOneOfNOTLR_le` through `airom_to_bfrom_distinguish_of_le`, charging fixed challenge
coordinates once and assuming `hsqdh` directly on `saltedOneOfNOTExtractSqDHExp`. -/
public theorem airom_saltedOneOfNOTLR_of_sqdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (A : SaltedOneOfNOTAdversary Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hsqdh : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractSqDHExp g c (fun p => p.1 c) T (A.online σ))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTLRGame q g c false A)
      (saltedOneOfNOTLRGame q g c true A) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 4 * (T : ℝ) * eps +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + n : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedOneOfNOTLRExp q g c false)
    (saltedOneOfNOTLRExp q g c true)
    (fun _ hB => isQueryBounded_saltedOneOfNOTLRExp g c false hB)
    (fun _ hB => isQueryBounded_saltedOneOfNOTLRExp g c true hB)
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedOneOfNOTLR_le g hg c hunit O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hsqdh O σ) (by positivity : (0 : ℝ) ≤ 4 * (T : ℝ))
      linarith

end Concrete

section PrimeConcrete

variable {Salt G State : Type} {q n mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): prime-
order CDH corollary of `airom_saltedOneOfNOTRealRand_of_sqdh_le` via `Real.sqrt`. -/
public theorem airom_saltedOneOfNOTRealRand_of_cdh_le {S T P : ℕ} (hnq : n ≤ q)
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (A : SaltedOneOfNOTAdversary Salt G State (Fin n → BitString mLen) q n mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractCDHExp g c (fun req => req c) T (A.online σ))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTRealGame q g c A) (saltedOneOfNOTRandGame q g c A) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) * Real.sqrt eps +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + n : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_saltedOneOfNOTRealRand_of_sqdh_le g hg c (fun _ _ h => isUnit_sub_of_prime hnq h)
    A hA hP hslack (eps := Real.sqrt eps) fun O σ => by
      have hsq := succProbability_saltedSqDH_le_sqrt_cdh g hg O
        (oneOfNOTToSqDH g c (fun req => req c) T (A.online σ))
      rw [bfromGame_eq, bfromGame_eq] at hsq
      exact hsq.trans (Real.sqrt_le_sqrt (hcdh O σ))

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): prime-
order CDH corollary of `airom_saltedOneOfNOTLR_of_sqdh_le` via `Real.sqrt`. -/
public theorem airom_saltedOneOfNOTLR_of_cdh_le {S T P : ℕ} (hnq : n ≤ q)
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (A : SaltedOneOfNOTAdversary Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractCDHExp g c (fun p => p.1 c) T (A.online σ))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTLRGame q g c false A)
      (saltedOneOfNOTLRGame q g c true A) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      4 * (T : ℝ) * Real.sqrt eps +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + n : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_saltedOneOfNOTLR_of_sqdh_le g hg c (fun _ _ h => isUnit_sub_of_prime hnq h)
    A hA hP hslack (eps := Real.sqrt eps) fun O σ => by
      have hsq := succProbability_saltedSqDH_le_sqrt_cdh g hg O
        (oneOfNOTToSqDH g c (fun p => p.1 c) T (A.online σ))
      rw [bfromGame_eq, bfromGame_eq] at hsq
      exact hsq.trans (Real.sqrt_le_sqrt (hcdh O σ))

end PrimeConcrete

section ZeroAdvice

variable {Salt G State : Type} {q n mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

omit [Nonempty Salt] [AddCommGroup G] [Module (ZMod q) G] [NeZero q] in
private theorem airom_zero_of_bfrom_le {T : ℕ} {Req : Type} {k : ℝ}
    {E₁ E₂ : SaltedOneOfNOTOnline Salt G State Req q n mLen →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool}
    (A : SaltedOneOfNOTAdversary Salt G State Req q n mLen 0) {eps : ℝ}
    (hbd : (Game.advantage
      (bfromGame (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0) E₁ (A.online Fin.elim0))
      (bfromGame (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0) E₂ (A.online Fin.elim0))
      : ℝ) ≤
      (((n - 1) * 0 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        k * (T : ℝ) * eps) :
    (Game.advantage (airomGame E₁ A) (airomGame E₂ A) : ℝ) ≤ k * (T : ℝ) * eps := by
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0]
  simp only [Nat.mul_zero, Nat.cast_zero, zero_div, zero_add] at hbd
  exact hbd

/-- Junk-free pure-ROM (`S = 0`) specialization of `airom_saltedOneOfNOTRealRand_of_sqdh_le`
with no presampling budget `P` or failure `slack`. Still an intermediate reduction step (#25914). -/
public theorem airom_saltedOneOfNOTRealRand_zero_of_sqdh_le {T : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (A : SaltedOneOfNOTAdversary Salt G State (Fin n → BitString mLen) q n mLen 0)
    (hA : A.IsQueryBounded T) {eps : ℝ}
    (hsqdh : (Game.succProbability (evalAgainstOracle
      (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0).toPMF
      (saltedOneOfNOTExtractSqDHExp g c (fun req => req c) T (A.online Fin.elim0))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTRealGame q g c A) (saltedOneOfNOTRandGame q g c A) : ℝ) ≤
      2 * (T : ℝ) * eps :=
  let O0 : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  airom_zero_of_bfrom_le A <|
    (bfrom_saltedOneOfNOTRealRand_le g hg c hunit O0
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqdh (by positivity)))

/-- Junk-free pure-ROM (`S = 0`) specialization of `airom_saltedOneOfNOTLR_of_sqdh_le` with no
presampling budget `P` or failure `slack`. Still an intermediate reduction step (#25914). -/
public theorem airom_saltedOneOfNOTLR_zero_of_sqdh_le {T : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (A : SaltedOneOfNOTAdversary Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen 0)
    (hA : A.IsQueryBounded T) {eps : ℝ}
    (hsqdh : (Game.succProbability (evalAgainstOracle
      (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0).toPMF
      (saltedOneOfNOTExtractSqDHExp g c (fun p => p.1 c) T (A.online Fin.elim0))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTLRGame q g c false A)
      (saltedOneOfNOTLRGame q g c true A) : ℝ) ≤ 4 * (T : ℝ) * eps :=
  let O0 : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  airom_zero_of_bfrom_le A <|
    (bfrom_saltedOneOfNOTLR_le g hg c hunit O0
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqdh (by positivity)))

/-- Junk-free pure-ROM (`S = 0`) zero-loss specialization of
`bfrom_saltedOneOfNOTTwoIndex_le_sqdh` with no presampling loss. -/
public theorem airom_saltedOneOfNOTTwoIndex_zero_of_sqdh_le (g : G)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (A : AIROMAdversary (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0
      (SaltedPKInput Salt G) (SaltedOneOfNOTTwoIndexOutput G n))
    {eps : ℝ}
    (hsqdh : (Game.succProbability (bfromGame
      (⟨∅, le_rfl, fun _ _ => false⟩ :
        BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0)
      (saltedSqDHExperiment q g) (twoIndexToSqDH (q := q) (A.online Fin.elim0))) : ℝ) ≤ eps) :
    (Game.succProbability (saltedOneOfNOTTwoIndexGame q g A) : ℝ) ≤ eps := by
  let O0 : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  rw [saltedOneOfNOTTwoIndexGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0]
  exact (bfrom_saltedOneOfNOTTwoIndex_le_sqdh (q := q) g hunit O0 (A.online Fin.elim0)).trans hsqdh

end ZeroAdvice

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts (No `2 ^ lam <= |Salt lam|`) -/

section Asymptotic

variable {Salt G State : ℕ → Type} {q n mLen S T : ℕ → ℕ}
  [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
  [∀ lam, AddCommGroup (G lam)] [∀ lam, Fintype (G lam)] [∀ lam, DecidableEq (G lam)]
  [∀ lam, NeZero (q lam)] [∀ lam, Module (ZMod (q lam)) (G lam)]

omit [∀ lam, DecidableEq (Salt lam)] in
private theorem n_sub_one_mul_div_le_div_denom {lam P : ℕ} (hnPos : 0 < n lam) :
    (((n lam - 1) * P : ℕ) : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (q lam : ℝ) ^ 2) ≤
    (P : ℝ) / ((((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2) / (n lam : ℝ≥0)) : ℝ) := by
  have hSn : (0 : ℝ) < (Fintype.card (Salt lam) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt lam)
  have hqn : (0 : ℝ) < (q lam : ℝ) := by exact_mod_cast NeZero.pos (q lam)
  have hnn : (0 : ℝ) < (n lam : ℝ) := by exact_mod_cast hnPos
  have hsub : ((n lam - 1 : ℕ) : ℝ) ≤ (n lam : ℝ) := by exact_mod_cast Nat.sub_le (n lam) 1
  simp only [Nat.cast_mul, NNReal.coe_natCast]
  rw [div_div_eq_mul_div, mul_comm (P : ℝ) (n lam : ℝ)]
  gcongr

omit [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)] [∀ lam, NeZero (q lam)] in
private theorem negligible_sd_of_salted (hn : PolynomiallyBounded n)
    (hSD : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2)) :
    Negligible fun lam =>
      (S lam : ℝ≥0) / (((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2) / (n lam : ℝ≥0)) := by
  have heq : (fun lam => (S lam : ℝ≥0) /
        (((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2) / (n lam : ℝ≥0))) =
      fun lam => (n lam : ℝ≥0) *
        ((S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2)) :=
    funext fun lam => by rw [div_div_eq_mul_div, mul_div_assoc', mul_comm (S lam : ℝ≥0)]
  rw [heq]
  exact hSD.polynomiallyBounded_mul hn

private theorem negligible_airom_ot_aux {Req : ℕ → Type} {eps : ℕ → ℕ → ℝ≥0} {coeff : ℝ≥0}
    (hn : PolynomiallyBounded n) (hT : PolynomiallyBounded T)
    (hSD : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2))
    (hEps : ∀ d, Negligible (eps d))
    (c : ∀ lam, Fin (n lam)) (g : ∀ lam, G lam) (selC : ∀ lam, Req lam → BitString (mLen lam))
    (G₁ G₂ : ℕ → Game)
    (A : ∀ lam, SaltedOneOfNOTAdversary (Salt lam) (G lam) (State lam) (Req lam)
      (q lam) (n lam) (mLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam))
    (hSqDHBound : ∀ d, ∀ᶠ lam in Filter.atTop,
      let P : ℕ := if S lam = 0 then 0
        else (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)
      ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam)) P) (σ : BitString (S lam)),
        (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (selC lam)
            (T lam) ((A lam).online σ))) : ℝ) ≤ (eps d lam : ℝ))
    (hZero : ∀ d lam, S lam = 0 →
      (A lam).IsQueryBounded (T lam) →
      (∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam)) 0) (σ : BitString (S lam)),
        (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (selC lam)
            (T lam) ((A lam).online σ))) : ℝ) ≤ (eps d lam : ℝ)) →
      (Game.advantage (G₁ lam) (G₂ lam) : ℝ) ≤ (coeff : ℝ) * (T lam : ℝ) * (eps d lam : ℝ))
    (hPos : ∀ d lam,
      let P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)
      (A lam).IsQueryBounded (T lam) → 1 ≤ P →
      (∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam)) P) (σ : BitString (S lam)),
        (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (selC lam)
            (T lam) ((A lam).online σ))) : ℝ) ≤ (eps d lam : ℝ)) →
      (Game.advantage (G₁ lam) (G₂ lam) : ℝ) ≤
        (((n lam - 1) * P : ℕ) : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (q lam : ℝ) ^ 2) +
          (coeff : ℝ) * (T lam : ℝ) * (eps d lam : ℝ) +
          2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
            ((2 * T lam + n lam : ℕ) : ℝ) / (P : ℝ) +
          (2 : ℝ) ^ (-((lam + 1 : ℕ) : ℝ))) :
    Negligible fun lam => Game.advantage (G₁ lam) (G₂ lam) := by
  let T_exp := fun lam => 2 * T lam + n lam
  have hTexp : PolynomiallyBounded T_exp := ((PolynomiallyBounded.const 2).mul hT).add hn
  have hT0 : ∀ lam, 0 < T_exp lam := fun lam => Nat.add_pos_right _ (Nat.pos_of_ne_zero
    fun h => absurd (c lam).isLt (by simp [h]))
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun lam => ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2) / (n lam : ℝ≥0))
    (ε := fun d lam => (T lam : ℝ≥0) * eps d lam) (c := coeff) hTexp hT0
    (negligible_sd_of_salted hn hSD) (fun d => (hEps d).polynomiallyBounded_mul hT) ?_ ?_
  · intro d
    filter_upwards [hA, hSqDHBound d] with lam hAlam hBd hS0
    dsimp only at hBd
    rw [ite_eq_left hS0] at hBd
    have h0 := hZero d lam hS0 hAlam hBd
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, mul_assoc] using h0
  · intro d
    filter_upwards [hA, hSqDHBound d] with lam hAlam hBd hS1
    dsimp only at hBd ⊢
    rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hS1)] at hBd
    let P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * T_exp lam
    have hPpos : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos lam) _) (by omega))
      (hT0 lam)
    have h := hPos d lam hAlam hPpos hBd
    have hd := n_sub_one_mul_div_le_div_denom (Salt := Salt) (q := q) (n := n) (P := P)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (c lam).isLt)
    dsimp only [P, T_exp] at h hd ⊢
    push_cast at h hd ⊢
    linarith

private theorem airom_realRand_zero_at {lam : ℕ} {eps : ℝ}
    (g : ∀ lam, G lam) (hg : ∀ lam, Function.Injective fun k : ZMod (q lam) => k • g lam)
    (c : ∀ lam, Fin (n lam))
    (hunit : ∀ lam (i j : Fin (n lam)), i ≠ j →
      IsUnit ((j.val : ZMod (q lam)) - (i.val : ZMod (q lam))))
    (s : ℕ) (As : SaltedOneOfNOTAdversary (Salt lam) (G lam) (State lam)
      (Fin (n lam) → BitString (mLen lam)) (q lam) (n lam) (mLen lam) s)
    (hS : s = 0) (hAs : As.IsQueryBounded (T lam))
    (hBd : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam)) 0) (σ : BitString s),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (fun req => req (c lam))
          (T lam) (As.online σ))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTRealGame (q lam) (g lam) (c lam) As)
      (saltedOneOfNOTRandGame (q lam) (g lam) (c lam) As) : ℝ) ≤
    ((2 : ℝ≥0) : ℝ) * (T lam : ℝ) * eps := by
  subst hS
  rw [NNReal.coe_ofNat]
  exact airom_saltedOneOfNOTRealRand_zero_of_sqdh_le (g lam) (hg lam) (c lam) (hunit lam)
    As hAs (hBd ⟨∅, le_rfl, fun _ _ => false⟩ Fin.elim0)

private theorem airom_lr_zero_at {lam : ℕ} {eps : ℝ}
    (g : ∀ lam, G lam) (hg : ∀ lam, Function.Injective fun k : ZMod (q lam) => k • g lam)
    (c : ∀ lam, Fin (n lam))
    (hunit : ∀ lam (i j : Fin (n lam)), i ≠ j →
      IsUnit ((j.val : ZMod (q lam)) - (i.val : ZMod (q lam))))
    (s : ℕ) (As : SaltedOneOfNOTAdversary (Salt lam) (G lam) (State lam)
      ((Fin (n lam) → BitString (mLen lam)) × (Fin (n lam) → BitString (mLen lam)))
      (q lam) (n lam) (mLen lam) s)
    (hS : s = 0) (hAs : As.IsQueryBounded (T lam))
    (hBd : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam)) 0) (σ : BitString s),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (fun p => p.1 (c lam))
          (T lam) (As.online σ))) : ℝ) ≤ eps) :
    (Game.advantage (saltedOneOfNOTLRGame (q lam) (g lam) (c lam) false As)
      (saltedOneOfNOTLRGame (q lam) (g lam) (c lam) true As) : ℝ) ≤
    ((4 : ℝ≥0) : ℝ) * (T lam : ℝ) * eps := by
  subst hS
  rw [NNReal.coe_ofNat]
  exact airom_saltedOneOfNOTLR_zero_of_sqdh_le (g lam) (hg lam) (c lam) (hunit lam)
    As hAs (hBd ⟨∅, le_rfl, fun _ _ => false⟩ Fin.elim0)

private theorem airom_realRand_pos_at {d lam : ℕ} {eps : ℝ}
    (g : ∀ lam, G lam) (hg : ∀ lam, Function.Injective fun k : ZMod (q lam) => k • g lam)
    (c : ∀ lam, Fin (n lam))
    (hunit : ∀ lam (i j : Fin (n lam)), i ≠ j →
      IsUnit ((j.val : ZMod (q lam)) - (i.val : ZMod (q lam))))
    (A : ∀ lam, SaltedOneOfNOTAdversary (Salt lam) (G lam) (State lam)
      (Fin (n lam) → BitString (mLen lam)) (q lam) (n lam) (mLen lam) (S lam))
    (hAlam : (A lam).IsQueryBounded (T lam))
    (hPpos : 1 ≤ (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam))
    (hBd : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam))
        ((lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)))
        (σ : BitString (S lam)),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (fun req => req (c lam))
          (T lam) ((A lam).online σ))) : ℝ) ≤ eps) :
    let P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)
    (Game.advantage (saltedOneOfNOTRealGame (q lam) (g lam) (c lam) (A lam))
      (saltedOneOfNOTRandGame (q lam) (g lam) (c lam) (A lam)) : ℝ) ≤
      (((n lam - 1) * P : ℕ) : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (q lam : ℝ) ^ 2) +
        ((2 : ℝ≥0) : ℝ) * (T lam : ℝ) * eps +
        2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
          ((2 * T lam + n lam : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((lam + 1 : ℕ) : ℝ)) := by
  rw [NNReal.coe_ofNat]
  exact airom_saltedOneOfNOTRealRand_of_sqdh_le (g lam) (hg lam) (c lam) (hunit lam)
    (A lam) hAlam hPpos (slack := ((lam + 1 : ℕ) : ℝ)) (by positivity) hBd

private theorem airom_lr_pos_at {d lam : ℕ} {eps : ℝ}
    (g : ∀ lam, G lam) (hg : ∀ lam, Function.Injective fun k : ZMod (q lam) => k • g lam)
    (c : ∀ lam, Fin (n lam))
    (hunit : ∀ lam (i j : Fin (n lam)), i ≠ j →
      IsUnit ((j.val : ZMod (q lam)) - (i.val : ZMod (q lam))))
    (A : ∀ lam, SaltedOneOfNOTAdversary (Salt lam) (G lam) (State lam)
      ((Fin (n lam) → BitString (mLen lam)) × (Fin (n lam) → BitString (mLen lam)))
      (q lam) (n lam) (mLen lam) (S lam))
    (hAlam : (A lam).IsQueryBounded (T lam))
    (hPpos : 1 ≤ (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam))
    (hBd : ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam))
        ((lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)))
        (σ : BitString (S lam)),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (fun p => p.1 (c lam))
          (T lam) ((A lam).online σ))) : ℝ) ≤ eps) :
    let P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)
    (Game.advantage (saltedOneOfNOTLRGame (q lam) (g lam) (c lam) false (A lam))
      (saltedOneOfNOTLRGame (q lam) (g lam) (c lam) true (A lam)) : ℝ) ≤
      (((n lam - 1) * P : ℕ) : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (q lam : ℝ) ^ 2) +
        ((4 : ℝ≥0) : ℝ) * (T lam : ℝ) * eps +
        2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
          ((2 * T lam + n lam : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((lam + 1 : ℕ) : ℝ)) := by
  rw [NNReal.coe_ofNat]
  exact airom_saltedOneOfNOTLR_of_sqdh_le (g lam) (hg lam) (c lam) (hunit lam)
    (A lam) hAlam hPpos (slack := ((lam + 1 : ℕ) : ℝ)) (by positivity) hBd

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): sharp
asymptotic `Filter.Eventually` `Negligible` lift for `IND$-CPA` (except `c`) via
`PolyLift.negligible_of_airom_poly`, requiring no `2 ^ lam <= |Salt lam|` hypothesis. -/
public theorem negligible_airom_saltedOneOfNOTRealRand_of_sqdh_le
    {eps : ℕ → ℕ → ℝ≥0}
    (hn : PolynomiallyBounded n) (hT : PolynomiallyBounded T)
    (hSD : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2))
    (hEps : ∀ d, Negligible (eps d))
    (g : ∀ lam, G lam) (hg : ∀ lam, Function.Injective fun k : ZMod (q lam) => k • g lam)
    (c : ∀ lam, Fin (n lam))
    (hunit : ∀ lam (i j : Fin (n lam)), i ≠ j →
      IsUnit ((j.val : ZMod (q lam)) - (i.val : ZMod (q lam))))
    (A : ∀ lam, SaltedOneOfNOTAdversary (Salt lam) (G lam) (State lam)
      (Fin (n lam) → BitString (mLen lam)) (q lam) (n lam) (mLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam))
    (hSqDHBound : ∀ d, ∀ᶠ lam in Filter.atTop,
      let P : ℕ := if S lam = 0 then 0
        else (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)
      ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam)) P) (σ : BitString (S lam)),
        (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (fun req => req (c lam))
            (T lam) ((A lam).online σ))) : ℝ) ≤ (eps d lam : ℝ)) :
    Negligible fun lam =>
      Game.advantage (saltedOneOfNOTRealGame (q lam) (g lam) (c lam) (A lam))
        (saltedOneOfNOTRandGame (q lam) (g lam) (c lam) (A lam)) := by
  refine negligible_airom_ot_aux (Req := fun lam => Fin (n lam) → BitString (mLen lam))
    (coeff := (2 : ℝ≥0)) hn hT hSD hEps c g (fun lam req => req (c lam))
    (fun lam => saltedOneOfNOTRealGame (q lam) (g lam) (c lam) (A lam))
    (fun lam => saltedOneOfNOTRandGame (q lam) (g lam) (c lam) (A lam))
    A hA hSqDHBound ?_ ?_
  · intro _ lam hS hAlam hBd
    exact airom_realRand_zero_at g hg c hunit (S lam) (A lam) hS hAlam hBd
  · intro _ _ _ hAlam hPpos hBd
    exact airom_realRand_pos_at g hg c hunit A hAlam hPpos hBd

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): sharp
asymptotic `Filter.Eventually` `Negligible` lift for left-vs-right `IND-CPA` (agreeing at `c`) via
`PolyLift.negligible_of_airom_poly`, requiring no `2 ^ lam <= |Salt lam|` hypothesis. -/
public theorem negligible_airom_saltedOneOfNOTLR_of_sqdh_le
    {eps : ℕ → ℕ → ℝ≥0}
    (hn : PolynomiallyBounded n) (hT : PolynomiallyBounded T)
    (hSD : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2))
    (hEps : ∀ d, Negligible (eps d))
    (g : ∀ lam, G lam) (hg : ∀ lam, Function.Injective fun k : ZMod (q lam) => k • g lam)
    (c : ∀ lam, Fin (n lam))
    (hunit : ∀ lam (i j : Fin (n lam)), i ≠ j →
      IsUnit ((j.val : ZMod (q lam)) - (i.val : ZMod (q lam))))
    (A : ∀ lam, SaltedOneOfNOTAdversary (Salt lam) (G lam) (State lam)
      ((Fin (n lam) → BitString (mLen lam)) × (Fin (n lam) → BitString (mLen lam)))
      (q lam) (n lam) (mLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam))
    (hSqDHBound : ∀ d, ∀ᶠ lam in Filter.atTop,
      let P : ℕ := if S lam = 0 then 0
        else (lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + n lam)
      ∀ (O : BitFixingOracle (SaltedOneOfNOTDomain (Salt lam) (G lam) (n lam))
        (BitString (mLen lam)) P) (σ : BitString (S lam)),
        (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedOneOfNOTExtractSqDHExp (g lam) (c lam) (fun p => p.1 (c lam))
            (T lam) ((A lam).online σ))) : ℝ) ≤ (eps d lam : ℝ)) :
    Negligible fun lam =>
      Game.advantage (saltedOneOfNOTLRGame (q lam) (g lam) (c lam) false (A lam))
        (saltedOneOfNOTLRGame (q lam) (g lam) (c lam) true (A lam)) := by
  refine negligible_airom_ot_aux
    (Req := fun lam => (Fin (n lam) → BitString (mLen lam)) × (Fin (n lam) → BitString (mLen lam)))
    (coeff := (4 : ℝ≥0)) hn hT hSD hEps c g (fun lam p => p.1 (c lam))
    (fun lam => saltedOneOfNOTLRGame (q lam) (g lam) (c lam) false (A lam))
    (fun lam => saltedOneOfNOTLRGame (q lam) (g lam) (c lam) true (A lam))
    A hA hSqDHBound ?_ ?_
  · intro _ lam hS hAlam hBd
    exact airom_lr_zero_at g hg c hunit (S lam) (A lam) hS hAlam hBd
  · intro _ _ _ hAlam hPpos hBd
    exact airom_lr_pos_at g hg c hunit A hAlam hPpos hBd

end Asymptotic

end Cslib.Crypto.AIROM.SaltedOneOfNOT
