/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.SaltFresh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` and `AI-ROM` Bounds for Salted Linkable Ring Signatures

This module instantiates the salt-freshness reduction of
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.SaltFresh` for the unforgeability and
signer-anonymity experiments of the salted linkable ring signature, and lifts the resulting
`(P, T)`-`BF-ROM` bounds to `(S, T)`-`AI-ROM` bounds through the bit-fixing presampling theorems
of `CslibFrontier.Crypto.Models.AIROM.Core`.

Every bound is conditional on a *salt-fresh* premise (`SaltFreshSearchBound` or
`SaltFreshDistBound`): the online stage of the same adversary succeeds with probability (or
distinguishes with advantage) at most `eps` against every `P`-bit-fixing oracle whose fixed
coordinates avoid the experiment salt. This premise is assumed, not derived from a computational
assumption on the underlying group. With no advice (`S = 0`) the bounds collapse to the plain
random-oracle premise, with no presampling or salt terms.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedLrsForge_le`, `Cslib.Crypto.AIROM.bfrom_saltedLrsAnon_le`:
  `(P, T)`-`BF-ROM` bounds `P / |Salt| + eps`.
* `Cslib.Crypto.AIROM.airom_saltedLrsForge_le`, `Cslib.Crypto.AIROM.airom_saltedLrsForge_le_two`:
  `(S, T)`-`AI-ROM` unforgeability in the multiplicative search form, and its factor-`2`
  specialization `2 * (P / |Salt| + eps) + 2 ^ (-slack)` when `(S + slack) * T_exp <= P`.
* `Cslib.Crypto.AIROM.airom_saltedLrsAnon_le`: `(S, T)`-`AI-ROM` anonymity in the additive
  distinguishing form.
* `Cslib.Crypto.AIROM.airom_saltedLrsForge_le_of_advice_eq_zero`,
  `Cslib.Crypto.AIROM.airom_saltedLrsAnon_le_of_advice_eq_zero`: junk-free `S = 0` corollaries
  in terms of the plain random-oracle premise alone.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K G R Tg M State : Type} {n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Tg] [DecidableEq Tg]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]

/-- Nonnegativity of a salt-fresh search bound. -/
private theorem nonneg_of_saltFreshSearchBound {P : ℕ}
    {body : Salt → SaltedLRSComp Salt Tg M G R n Bool} {ε : ℝ}
    (h : SaltFreshSearchBound P body ε) : 0 ≤ ε := by
  obtain ⟨a⟩ := ‹Nonempty Salt›
  let O : BitFixingOracle (SaltedLRSDomain Salt Tg M G n) R P :=
    ⟨∅, Nat.zero_le P, fun _ => Classical.arbitrary R⟩
  exact ENNReal.toReal_nonneg.trans (h O a fun d hd => absurd hd (by simp [O]))

omit [Nonempty Salt] in
/-- The salt-fresh premise at budget `0` is the plain random-oracle premise. -/
private theorem saltFreshSearchBound_zero {body : Salt → SaltedLRSComp Salt Tg M G R n Bool}
    {ε : ℝ}
    (h : ∀ a : Salt, Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
      (body a)] ≤ ε) :
    SaltFreshSearchBound 0 body ε := fun O a _ => by
  rw [O.toPMF_of_fixed_eq_empty (Finset.card_eq_zero.mp (Nat.le_zero.mp O.card_le))]
  exact h a

omit [Nonempty Salt] in
/-- The salt-fresh distinguishing premise at budget `0` is the plain random-oracle premise. -/
private theorem saltFreshDistBound_zero {body₀ body₁ : Salt → SaltedLRSComp Salt Tg M G R n Bool}
    {ε : ℝ}
    (h : ∀ a : Salt,
      |Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R) (body₀ a)] -
        Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R) (body₁ a)]| ≤ ε) :
    SaltFreshDistBound 0 body₀ body₁ ε := fun O a _ => by
  rw [O.toPMF_of_fixed_eq_empty (Finset.card_eq_zero.mp (Nat.le_zero.mp O.card_le))]
  exact h a

variable [NeZero n] [CommRing K] [AddCommGroup G] [Module K G] [Fintype K] [Nonempty K]

/-! ### Unforgeability -/

section Forge

variable [DecidableEq K]

/-- **`BF-ROM` unforgeability.** Against every `P`-bit-fixing oracle, the forging probability is
at most `P / |Salt| + eps` whenever the salt-fresh forging probability is at most `eps`. -/
public theorem bfrom_saltedLrsForge_le {P q : ℕ}
    (O : BitFixingOracle (SaltedLRSDomain Salt Tg M G n) R P) (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (B : SaltedLRSOnline Salt Tg M K G R State n) {ε : ℝ}
    (hfresh : SaltFreshSearchBound P (saltedLrsForgeBody spec keyGen q B) ε) :
    (Game.succProbability (bfromGame O (saltedLrsForgeExperiment spec keyGen q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  rw [Game.coe_succProbability]
  exact bfrom_salted_search_le O (saltedLrsForgeBody spec keyGen q B) hfresh

/-- **`AI-ROM` unforgeability (multiplicative search form).** For every `1 <= P` and
`0 < slack`, with total experiment query count `T_exp = (q + 1) * T + (4 * q + 2) * n`. -/
public theorem airom_saltedLrsForge_le {S q T P : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (A : SaltedLRSForgeAdversary Salt Tg M K G R State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hfresh : ∀ σ : BitString S,
      SaltFreshSearchBound P (saltedLrsForgeBody spec keyGen q (A.online σ)) ε) :
    (Game.succProbability (saltedLrsForgeGame spec keyGen q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) *
          (((q + 1) * T + (4 * q + 2) * n : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) + ε) + (2 : ℝ) ^ (-slack) := by
  rw [Game.coe_succProbability]
  refine airom_to_bfrom_search_of_le (saltedLrsForgeExperiment spec keyGen q)
    (fun _ hB => isQueryBounded_saltedLrsForgeExperiment spec keyGen hB) A hA hP hslack
    fun O σ => ?_
  rw [← Game.coe_succProbability]
  exact bfrom_saltedLrsForge_le O spec keyGen (A.online σ) (hfresh σ)

/-- **`AI-ROM` unforgeability (factor-`2` form).** When `(S + slack) * T_exp <= P`, the forging
probability is at most `2 * (P / |Salt| + eps) + 2 ^ (-slack)`. -/
public theorem airom_saltedLrsForge_le_two {S q T P : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (A : SaltedLRSForgeAdversary Salt Tg M K G R State n S)
    (hA : A.IsQueryBounded T) {slack ε : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * T + (4 * q + 2) * n : ℕ) : ℝ) ≤ (P : ℝ))
    (hfresh : ∀ σ : BitString S,
      SaltFreshSearchBound P (saltedLrsForgeBody spec keyGen q (A.online σ)) ε) :
    (Game.succProbability (saltedLrsForgeGame spec keyGen q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ε) + (2 : ℝ) ^ (-slack) := by
  set Texp : ℝ := (((q + 1) * T + (4 * q + 2) * n : ℕ) : ℝ)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hT : (0 : ℝ) < Texp := by
    have h0 : (0 : ℝ) < (((4 * q + 2) * n : ℕ) : ℝ) := by
      push_cast
      positivity
    refine h0.trans_le ?_
    dsimp only [Texp]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) q]
  have hPpos : (0 : ℝ) < P := lt_of_lt_of_le (mul_pos (by positivity) hT) hregime
  have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hPpos
  have hε := nonneg_of_saltFreshSearchBound (hfresh fun _ => false)
  have hx : Real.log 2 * ((S : ℝ) + slack) * Texp / (P : ℝ) ≤ Real.log 2 := by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_of_le_one_right (Real.log_nonneg one_le_two) ((div_le_one hPpos).mpr hregime)
  have hexp : Real.exp (Real.log 2 * ((S : ℝ) + slack) * Texp / (P : ℝ)) ≤ 2 :=
    (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log two_pos)
  refine (airom_saltedLrsForge_le spec keyGen A hA hP hslack hfresh).trans ?_
  gcongr

/-- **`AI-ROM` unforgeability without advice.** For `S = 0`, the forging probability is at most
the plain random-oracle forging bound `eps`, with no salt or presampling terms. -/
public theorem airom_saltedLrsForge_le_of_advice_eq_zero {S q : ℕ}
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K))
    (A : SaltedLRSForgeAdversary Salt Tg M K G R State n S) {ε : ℝ} (hS : S = 0)
    (hROM : ∀ (σ : BitString S) (a : Salt),
      Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
        (saltedLrsForgeBody spec keyGen q (A.online σ) a)] ≤ ε) :
    (Game.succProbability (saltedLrsForgeGame spec keyGen q A) : ℝ) ≤ ε := by
  subst hS
  let v : SaltedLRSDomain Salt Tg M G n → R := fun _ => Classical.arbitrary R
  have h := bfrom_saltedLrsForge_le (⟨∅, le_rfl, v⟩ : BitFixingOracle _ R 0) spec keyGen
    (A.online fun _ => false) (saltFreshSearchBound_zero (hROM fun _ => false))
  rw [Nat.cast_zero, zero_div, zero_add] at h
  rwa [saltedLrsForgeGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v fun _ => false]

end Forge

/-! ### Signer Anonymity -/

section Anon

/-- **`BF-ROM` signer anonymity.** Against every `P`-bit-fixing oracle, the anonymity advantage is
at most `P / |Salt| + eps` whenever the salt-fresh advantage is at most `eps`. -/
public theorem bfrom_saltedLrsAnon_le {P : ℕ}
    (O : BitFixingOracle (SaltedLRSDomain Salt Tg M G n) R P) (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (B : SaltedLRSAnonOnline Salt Tg M K G R State n) {ε : ℝ}
    (hfresh : SaltFreshDistBound P (saltedLrsAnonBody spec keyGen false B)
      (saltedLrsAnonBody spec keyGen true B) ε) :
    (Game.advantage (bfromGame O (saltedLrsAnonExperiment spec keyGen false) B)
      (bfromGame O (saltedLrsAnonExperiment spec keyGen true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε :=
  bfrom_salted_dist_le O _ _ hfresh

/-- **`AI-ROM` signer anonymity.** For every `1 <= P` and `0 < slack`, with total experiment query
count `T_exp = 2 * T + 4 * n`. -/
public theorem airom_saltedLrsAnon_le {S T P : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (A : SaltedLRSAnonAdversary Salt Tg M K G R State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hfresh : ∀ σ : BitString S, SaltFreshDistBound P (saltedLrsAnonBody spec keyGen false
      (A.online σ)) (saltedLrsAnonBody spec keyGen true (A.online σ)) ε) :
    (Game.advantage (saltedLrsAnonGame spec keyGen false A)
      (saltedLrsAnonGame spec keyGen true A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 4 * n : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedLrsAnonExperiment spec keyGen false)
    (saltedLrsAnonExperiment spec keyGen true)
    (fun _ hB => isQueryBounded_saltedLrsAnonExperiment spec keyGen false hB)
    (fun _ hB => isQueryBounded_saltedLrsAnonExperiment spec keyGen true hB) A hA hP hslack
    fun O σ => bfrom_saltedLrsAnon_le O spec keyGen (A.online σ) (hfresh σ)

/-- **`AI-ROM` signer anonymity without advice.** For `S = 0`, the anonymity advantage is at most
the plain random-oracle anonymity bound `eps`. -/
public theorem airom_saltedLrsAnon_le_of_advice_eq_zero {S : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (A : SaltedLRSAnonAdversary Salt Tg M K G R State n S)
    {ε : ℝ} (hS : S = 0)
    (hROM : ∀ (σ : BitString S) (a : Salt),
      |Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
          (saltedLrsAnonBody spec keyGen false (A.online σ) a)] -
        Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
          (saltedLrsAnonBody spec keyGen true (A.online σ) a)]| ≤ ε) :
    (Game.advantage (saltedLrsAnonGame spec keyGen false A)
      (saltedLrsAnonGame spec keyGen true A) : ℝ) ≤ ε := by
  subst hS
  let v : SaltedLRSDomain Salt Tg M G n → R := fun _ => Classical.arbitrary R
  have h := bfrom_saltedLrsAnon_le (⟨∅, le_rfl, v⟩ : BitFixingOracle _ R 0) spec keyGen
    (A.online fun _ => false) (saltFreshDistBound_zero (hROM fun _ => false))
  rw [Nat.cast_zero, zero_div, zero_add] at h
  rwa [saltedLrsAnonGame, saltedLrsAnonGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v fun _ => false,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v fun _ => false]

end Anon

end Cslib.Crypto.AIROM
