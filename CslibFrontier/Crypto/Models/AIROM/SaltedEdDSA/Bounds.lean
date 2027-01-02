/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.ZeroQuery
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted EdDSA

Lifts the `(P, T)`-`BF-ROM` bounds from `NonceHiding` and `ZeroQuery` through
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` and
`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` / `airom_to_bfrom_search_two_of_le` to concrete
`(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM corollaries (via
`airomGame_zero_advice_eq_bfromGame`, without `P` or `slack`), and sharp `Filter.Eventually`
`Negligible` lifts requiring no redundant `2 ^ n <= |Salt n|` hypothesis.

**Scope disclosure (intermediate reduction steps, tracking issue #25914):** The unconditional
theorems (`airom_eddsaDet_vs_rand_*`, `airom_eddsaEufCma_zero_*`, `airom_eddsaSufCma_zero_*`,
`negligible_airom_eddsaDet_vs_rand`, `negligible_airom_eddsaEufCma_zero`,
`negligible_airom_eddsaSufCma_zero`) carry no computational assumptions. The `T >= 1` unforgeability
theorems (`*_of_rand_le`) are conditional reduction steps assuming a per-adversary bound `hRand`
directly on the randomized-nonce game (`eddsaRandEufCmaExp` / `eddsaRandSufCmaExp`), with no
adversary efficiency class or reduction efficiency certificate. Standalone computational
discrete-logarithm security of salted EdDSA remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaDet_vs_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaDet_vs_rand_zero_advice_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaDet_vs_rand`: unconditional `AI-ROM`,
  pure-ROM, and asymptotic deterministic-vs-randomized nonce indistinguishability.
* `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaEufCma_zero_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaEufCma_zero_le_two`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaSufCma_zero_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaSufCma_zero_le_two`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaEufCma_zero`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaSufCma_zero`: unconditional `T = 0`
  `AI-ROM` and asymptotic bounds.
* `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaEufCma_le_of_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaEufCma_zero_advice_le_of_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaSufCma_le_of_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaSufCma_zero_advice_le_of_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaEufCma_of_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.negligible_airom_eddsaSufCma_of_rand_le`: conditional `#25914`
  `AI-ROM`, pure-ROM, and asymptotic reduction steps to randomized-nonce salted EdDSA.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability
open scoped NNReal

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {Salt Seed G M F State : Type}
  [AddCommGroup G] [Field F] [Fintype F] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]

/-- Unconditional concrete `(S, T)`-`AI-ROM` deterministic-vs-randomized nonce
indistinguishability bound, valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_eddsaDet_vs_rand_le {S q T P : ℕ} (g : G)
    (A : EddsaDistAdversary Salt Seed G M F State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (eddsaDetDistGame g q A) (eddsaRandDistGame g q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (eddsaDetDistExp g q) (eddsaRandDistExp g q)
    (fun _ hB => isQueryBounded_eddsaDetDistExp g hB)
    (fun _ hB => (isQueryBounded_eddsaRandDistExp g hB).mono (by omega))
    A hA hP hslack fun O σ => by
      have h := bfrom_eddsaDet_vs_rand_le (q := q) g O (A.online σ) (hA.online_bounded σ)
      have hcard : (O.fixed.filter fun d => d.isLeft = true).card ≤ P :=
        (Finset.card_filter_le _ _).trans O.card_le
      have hfrac : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      linarith

/-- Junk-free `S = 0` pure-ROM deterministic-vs-randomized nonce indistinguishability (no `P` or
`slack` parameters). -/
public theorem airom_eddsaDet_vs_rand_zero_advice_le {q T : ℕ} (g : G)
    (A : EddsaDistAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (eddsaDetDistGame g q A) (eddsaRandDistGame g q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  let O₀ : BitFixingOracle (EddsaDomain Salt Seed G M) F 0 := ⟨∅, le_rfl, fun _ => 0⟩
  rw [eddsaDetDistGame, eddsaRandDistGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa [O₀] using
    bfrom_eddsaDet_vs_rand_le (q := q) g O₀ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- Unconditional concrete `(S, 0)`-`AI-ROM` `SUF-CMA` bound for `T = 0`, valid for all `1 <= P`
and `0 < slack`. -/
public theorem airom_eddsaSufCma_zero_le {S q P : ℕ} {g : G} (hg : g ≠ 0)
    (A : EddsaAdversary Salt Seed G M F State S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (eddsaSufCmaGame g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * q + 1 : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (eddsaSufCmaExp g q)
    (fun _ hB => by simpa using isQueryBounded_eddsaSufCmaExp g hB)
    A hA hP hslack fun O σ =>
      bfrom_eddsaSufCma_zero_le_simple hg O (A.online σ) (hA.online_bounded σ)

/-- Unconditional factor-2 `(S, 0)`-`AI-ROM` `SUF-CMA` bound when
`(S + slack) * (2 * q + 1) <= P`. -/
public theorem airom_eddsaSufCma_zero_le_two {S q P : ℕ} {g : G} (hg : g ≠ 0)
    (A : EddsaAdversary Salt Seed G M F State S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * q + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (eddsaSufCmaGame g q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (eddsaSufCmaExp g q)
    (fun _ hB => by simpa using isQueryBounded_eddsaSufCmaExp g hB)
    A hA hslack hregime fun O σ =>
      bfrom_eddsaSufCma_zero_le_simple hg O (A.online σ) (hA.online_bounded σ)

/-- Unconditional concrete `(S, 0)`-`AI-ROM` `EUF-CMA` bound for `T = 0`, valid for all `1 <= P`
and `0 < slack`. -/
public theorem airom_eddsaEufCma_zero_le {S q P : ℕ} {g : G} (hg : g ≠ 0)
    (A : EddsaAdversary Salt Seed G M F State S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (eddsaEufCmaGame g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * q + 1 : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (eddsaEufCmaExp g q)
    (fun _ hB => by simpa using isQueryBounded_eddsaEufCmaExp g hB)
    A hA hP hslack fun O σ =>
      bfrom_eddsaEufCma_zero_le_simple hg O (A.online σ) (hA.online_bounded σ)

/-- Unconditional factor-2 `(S, 0)`-`AI-ROM` `EUF-CMA` bound when
`(S + slack) * (2 * q + 1) <= P`. -/
public theorem airom_eddsaEufCma_zero_le_two {S q P : ℕ} {g : G} (hg : g ≠ 0)
    (A : EddsaAdversary Salt Seed G M F State S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * q + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (eddsaEufCmaGame g q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (eddsaEufCmaExp g q)
    (fun _ hB => by simpa using isQueryBounded_eddsaEufCmaExp g hB)
    A hA hslack hregime fun O σ =>
      bfrom_eddsaEufCma_zero_le_simple hg O (A.online σ) (hA.online_bounded σ)

private theorem airom_eddsaForge_zero_advice_zero_le {q : ℕ} (strong : Bool) {g : G}
    (hg : g ≠ 0) (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded 0) :
    (Game.succProbability (airomGame
      (if strong then eddsaSufCmaExp g q else eddsaEufCmaExp g q) A) : ℝ) ≤
      1 / (Fintype.card F : ℝ) := by
  let O₀ : BitFixingOracle (EddsaDomain Salt Seed G M) F 0 := ⟨∅, le_rfl, fun _ => 0⟩
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  cases strong
  · simpa [O₀] using
      bfrom_eddsaEufCma_zero_le (q := q) hg O₀ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  · simpa [O₀] using
      bfrom_eddsaSufCma_zero_le (q := q) hg O₀ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- Junk-free `S = 0, T = 0` pure-ROM `SUF-CMA` bound `<= 1 / |F|`. -/
public theorem airom_eddsaSufCma_zero_advice_zero_le {q : ℕ} {g : G} (hg : g ≠ 0)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded 0) :
    (Game.succProbability (eddsaSufCmaGame g q A) : ℝ) ≤ 1 / (Fintype.card F : ℝ) :=
  airom_eddsaForge_zero_advice_zero_le true hg A hA

/-- Junk-free `S = 0, T = 0` pure-ROM `EUF-CMA` bound `<= 1 / |F|`. -/
public theorem airom_eddsaEufCma_zero_advice_zero_le {q : ℕ} {g : G} (hg : g ≠ 0)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded 0) :
    (Game.succProbability (eddsaEufCmaGame g q A) : ℝ) ≤ 1 / (Fintype.card F : ℝ) :=
  airom_eddsaForge_zero_advice_zero_le false hg A hA

/-- Conditional `(S, T)`-`AI-ROM` `EUF-CMA` reduction step (tracking issue #25914; no adversary
efficiency class or reduction efficiency certificate). -/
public theorem airom_eddsaEufCma_le_of_rand_le {S q T P : ℕ} (g : G)
    (A : EddsaAdversary Salt Seed G M F State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack epsRand : ℝ} (hslack : 0 < slack)
    (hRand : ∀ (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) (σ : BitString S),
      (Game.succProbability (bfromGame O (eddsaRandEufCmaExp g q) (A.online σ)) : ℝ) ≤ epsRand) :
    (Game.succProbability (eddsaEufCmaGame g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q + 1 : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (eddsaEufCmaExp g q)
    (fun _ hB => isQueryBounded_eddsaEufCmaExp g hB)
    A hA hP hslack fun O σ => by
      have hcard : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans O.card_le
      have hfrac : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) :=
        div_le_div_of_nonneg_right hcard (by positivity)
      rw [← Game.coe_succProbability]
      exact (bfrom_eddsaEufCma_le_rand (q := q) g O (A.online σ) (hA.online_bounded σ)).trans
        (by linarith [hRand O σ])

private theorem airom_eddsaForge_zero_advice_le_of_rand_le {q T : ℕ} (strong : Bool) (g : G)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded T) {epsRand : ℝ}
    (hRand : (Game.succProbability (airomGame
      (if strong then eddsaRandSufCmaExp g q else eddsaRandEufCmaExp g q) A) : ℝ) ≤ epsRand) :
    (Game.succProbability (airomGame
      (if strong then eddsaSufCmaExp g q else eddsaEufCmaExp g q) A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand := by
  let O₀ : BitFixingOracle (EddsaDomain Salt Seed G M) F 0 := ⟨∅, le_rfl, fun _ => 0⟩
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0] at hRand ⊢
  cases strong with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRand ⊢
    have h := bfrom_eddsaEufCma_le_rand (q := q) g O₀ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)
    simp only [O₀, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div, add_zero] at h
    linarith
  | true =>
    simp only [↓reduceIte] at hRand ⊢
    have h := bfrom_eddsaSufCma_le_rand (q := q) g O₀ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)
    simp only [O₀, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div, add_zero] at h
    linarith

/-- Junk-free `S = 0` pure-ROM `EUF-CMA` reduction step (no `P` or `slack`, tracking #25914). -/
public theorem airom_eddsaEufCma_zero_advice_le_of_rand_le {q T : ℕ} (g : G)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (eddsaRandEufCmaGame g q A) : ℝ) ≤ epsRand) :
    (Game.succProbability (eddsaEufCmaGame g q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand :=
  airom_eddsaForge_zero_advice_le_of_rand_le false g A hA hRand

/-- Conditional `(S, T)`-`AI-ROM` `SUF-CMA` reduction step (tracking issue #25914; no adversary
efficiency class or reduction efficiency certificate). -/
public theorem airom_eddsaSufCma_le_of_rand_le {S q T P : ℕ} (g : G)
    (A : EddsaAdversary Salt Seed G M F State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack epsRand : ℝ} (hslack : 0 < slack)
    (hRand : ∀ (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) (σ : BitString S),
      (Game.succProbability (bfromGame O (eddsaRandSufCmaExp g q) (A.online σ)) : ℝ) ≤ epsRand) :
    (Game.succProbability (eddsaSufCmaGame g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q + 1 : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (eddsaSufCmaExp g q)
    (fun _ hB => isQueryBounded_eddsaSufCmaExp g hB)
    A hA hP hslack fun O σ => by
      have hcard : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans O.card_le
      have hfrac : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) :=
        div_le_div_of_nonneg_right hcard (by positivity)
      rw [← Game.coe_succProbability]
      exact (bfrom_eddsaSufCma_le_rand (q := q) g O (A.online σ) (hA.online_bounded σ)).trans
        (by linarith [hRand O σ])

/-- Junk-free `S = 0` pure-ROM `SUF-CMA` reduction step (no `P` or `slack`, tracking #25914). -/
public theorem airom_eddsaSufCma_zero_advice_le_of_rand_le {q T : ℕ} (g : G)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (eddsaRandSufCmaGame g q A) : ℝ) ≤ epsRand) :
    (Game.succProbability (eddsaSufCmaGame g q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand :=
  airom_eddsaForge_zero_advice_le_of_rand_le true g A hA hRand

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {Salt Seed G M F State : ℕ → Type}
  [∀ n, AddCommGroup (G n)] [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Module (F n) (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)] [∀ n, DecidableEq (Seed n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, DecidableEq (F n)]

/-- Sharp asymptotic deterministic-vs-randomized nonce indistinguishability in `AI-ROM` with no
`2 ^ n <= |Salt n|` assumption and no computational assumption. -/
public theorem negligible_airom_eddsaDet_vs_rand {S q T : ℕ → ℕ}
    (g : ∀ n, G n)
    (A : ∀ n, EddsaDistAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltSeed : Negligible fun n =>
      ((S n + 1 : ℕ) : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0)))
    (hSeed : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0)) :
    Negligible fun n =>
      Game.advantage (eddsaDetDistGame (g n) (q n) (A n))
        (eddsaRandDistGame (g n) (q n) (A n)) := by
  let Texp (n : ℕ) : ℕ := (q n + 1) * T n + 2 * q n + 1
  let ε (_ : ℕ) (n : ℕ) : ℝ≥0 :=
    (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0)
  have hzeroAux : ∀ (n s : ℕ) (A' : EddsaDistAdversary (Salt n) (Seed n) (G n) (M n) (F n)
      (State n) s), A'.IsQueryBounded (T n) → s = 0 →
      (Game.advantage (eddsaDetDistGame (g n) (q n) A')
        (eddsaRandDistGame (g n) (q n) A') : ℝ) ≤ (1 : ℝ≥0) * (ε 0 n : ℝ) := by
    rintro n _ A' hA' rfl
    simpa [ε] using airom_eddsaDet_vs_rand_zero_advice_le (q := q n) (g n) A' hA'
  refine negligible_of_airom_poly (S := S) (T_exp := Texp) (ε := ε) (c := 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0))
    ((((hq.add (PolynomiallyBounded.const 1)).mul hT).add
      ((PolynomiallyBounded.const 2).mul hq)).add (PolynomiallyBounded.const 1))
    (fun _ => Nat.succ_pos _)
    (fun c => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hSaltSeed c)
      (fun _ => zero_le) fun n => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (S n)) zero_le) zero_le)
    (fun _ => by
      simpa [ε, mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hSeed.mul_polynomiallyBounded ((hq.add (PolynomiallyBounded.const 1)).mul hT))
    (fun _ => by
      filter_upwards [hA] with n hAn hS0
      exact hzeroAux n (S n) (A n) hAn hS0)
    (fun d => by
      filter_upwards [hA] with n hAn _
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n
      have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega))
        (Nat.succ_pos _)
      have hmain := airom_eddsaDet_vs_rand_le (q := q n) (P := P) (g n) (A n) hAn hP
        (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)
      have hTle : (((q n + 1) * T n + 2 * q n : ℕ) : ℝ) ≤ (Texp n : ℝ) := by
        exact_mod_cast Nat.le_succ _
      have hterm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTle (show 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ))
          by positivity)) (Nat.cast_nonneg P)
      dsimp only
      simp only [P, ε, NNReal.coe_one, one_mul, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
        at hmain hterm ⊢
      exact hmain.trans (by linarith))

/-- Sharp asymptotic unconditional `T = 0` `AI-ROM` `SUF-CMA` bound with no `2 ^ n <= |Salt n|`
hypothesis. -/
public theorem negligible_airom_eddsaSufCma_zero {S q : ℕ → ℕ}
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, g n ≠ 0)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded 0)
    (hq : PolynomiallyBounded q)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hField : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :
    Negligible fun n => Game.succProbability (eddsaSufCmaGame (g n) (q n) (A n)) := by
  let poly : ℕ → ℕ := fun n => (n + 1) * (2 * q n + 1)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).mul
      (((PolynomiallyBounded.const 2).mul hq).add (PolynomiallyBounded.const 1))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (eddsaSufCmaGame (g n) (q n) (A n)) : ℝ) ≤
      2 * ((poly n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) +
        ((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
        1 / (Fintype.card (F n) : ℝ)) + (2 : ℝ)⁻¹ ^ n := by
    filter_upwards [hg, hA, Filter.eventually_ge_atTop 1] with n hgn hAn hn1
    let P : ℕ := max 1 (Nat.ceil (((S n : ℝ) + (n : ℝ)) * ((2 * q n + 1 : ℕ) : ℝ)))
    have hregime : ((S n : ℝ) + (n : ℝ)) * ((2 * q n + 1 : ℕ) : ℝ) ≤ (P : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hP_le : (P : ℝ) ≤ ((poly n : ℝ) + 1) * ((S n + 1 : ℕ) : ℝ) := by
      have h1 : (P : ℝ) ≤ ((S n : ℝ) + (n : ℝ)) * ((2 * q n + 1 : ℕ) : ℝ) + 1 := by
        rw [show (P : ℝ) = max (1 : ℝ)
          (Nat.ceil (((S n : ℝ) + (n : ℝ)) * ((2 * q n + 1 : ℕ) : ℝ)) : ℝ) by simp [P]]
        have hnn : (0 : ℝ) ≤ ((S n : ℝ) + (n : ℝ)) * ((2 * q n + 1 : ℕ) : ℝ) := by positivity
        exact max_le (by linarith) (Nat.ceil_lt_add_one hnn).le
      have hSn : (S n : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) * ((S n : ℝ) + 1) := by
        have hS0 : (0 : ℝ) ≤ (S n : ℝ) := Nat.cast_nonneg _
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc (P : ℝ)
          ≤ ((S n : ℝ) + (n : ℝ)) * ((2 * q n + 1 : ℕ) : ℝ) + 1 := h1
        _ ≤ (((n : ℝ) + 1) * ((S n : ℝ) + 1)) * ((2 * q n + 1 : ℕ) : ℝ) + ((S n : ℝ) + 1) :=
            add_le_add (mul_le_mul_of_nonneg_right hSn (Nat.cast_nonneg _))
              (by linarith [show (0 : ℝ) ≤ (S n : ℝ) from Nat.cast_nonneg _])
        _ = ((poly n : ℝ) + 1) * ((S n + 1 : ℕ) : ℝ) := by
            dsimp only [poly]
            push_cast
            ring
    have hmain := airom_eddsaSufCma_zero_le_two hgn (A n) hAn
      (show (0 : ℝ) < (n : ℝ) by positivity) hregime
    have h2eq : (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ)⁻¹ ^ n := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    rw [h2eq] at hmain
    have hdiv : (P : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
        (poly n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          ((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
      refine (div_le_div_of_nonneg_right hP_le (by positivity)).trans_eq ?_
      ring
    linarith
  negligible eventually hle

/-- Sharp asymptotic unconditional `T = 0` `AI-ROM` `EUF-CMA` bound with no `2 ^ n <= |Salt n|`
hypothesis. -/
public theorem negligible_airom_eddsaEufCma_zero {S q : ℕ → ℕ}
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, g n ≠ 0)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded 0)
    (hq : PolynomiallyBounded q)
    (hSalt : Negligible fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hField : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :
    Negligible fun n => Game.succProbability (eddsaEufCmaGame (g n) (q n) (A n)) := by
  have hsuf := negligible_airom_eddsaSufCma_zero g hg A hA hq hSalt hField
  have hle : ∀ n, Game.succProbability (eddsaEufCmaGame (g n) (q n) (A n)) ≤
      Game.succProbability (eddsaSufCmaGame (g n) (q n) (A n)) :=
    fun n => airom_eddsaEufCma_le_eddsaSufCma (g n) (A n)
  negligible using hle

private theorem negligible_airom_eddsaForge_of_rand_le {S q T P : ℕ → ℕ} (strong : Bool)
    (g : ∀ n, G n)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hregime : ∀ᶠ n in Filter.atTop,
      ((S n : ℝ) + (n : ℝ)) * (((q n + 1) * T n + 2 * q n + 1 : ℕ) : ℝ) ≤ (P n : ℝ))
    (hPSaltSeed : Negligible fun n =>
      (P n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0)))
    (hSeed : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0))
    {epsRand : ℕ → ℝ≥0} (heps : Negligible epsRand)
    (hRand : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EddsaDomain (Salt n) (Seed n) (G n) (M n)) (F n) (P n))
        (σ : BitString (S n)),
        (Game.succProbability (bfromGame O
          (if strong then eddsaRandSufCmaExp (g n) (q n) else eddsaRandEufCmaExp (g n) (q n))
          ((A n).online σ)) : ℝ) ≤ (epsRand n : ℝ)) :
    Negligible fun n => Game.succProbability (airomGame
      (if strong then eddsaSufCmaExp (g n) (q n) else eddsaEufCmaExp (g n) (q n)) (A n)) := by
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (airomGame
        (if strong then eddsaSufCmaExp (g n) (q n) else eddsaEufCmaExp (g n) (q n)) (A n)) : ℝ) ≤
      2 * ((P n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Seed n) : ℝ)) +
        (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (Seed n) : ℝ) +
        (epsRand n : ℝ)) + (2 : ℝ)⁻¹ ^ n := by
    filter_upwards [hA, hregime, hRand, Filter.eventually_ge_atTop 1] with n hAn hreg hRn hn1
    have hmain := airom_to_bfrom_search_two_of_le
      (ε := (P n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Seed n) : ℝ)) +
        (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (Seed n) : ℝ) + (epsRand n : ℝ))
      (if strong then eddsaSufCmaExp (g n) (q n) else eddsaEufCmaExp (g n) (q n))
      (fun _ hB => by
        cases strong
        · exact isQueryBounded_eddsaEufCmaExp (g n) hB
        · exact isQueryBounded_eddsaSufCmaExp (g n) hB)
      (A n) hAn (show (0 : ℝ) < (n : ℝ) by positivity) hreg fun O σ => by
        have hcard : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) ≤ (P n : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans O.card_le
        have hfrac : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
            ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Seed n) : ℝ)) ≤
            (P n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Seed n) : ℝ)) :=
          div_le_div_of_nonneg_right hcard (by positivity)
        rw [← Game.coe_succProbability]
        cases strong
        · simp only [Bool.false_eq_true, ↓reduceIte] at hRn ⊢
          exact (bfrom_eddsaEufCma_le_rand (q := q n) (g n) O ((A n).online σ)
            (hAn.online_bounded σ)).trans (by linarith [hRn O σ])
        · simp only [↓reduceIte] at hRn ⊢
          exact (bfrom_eddsaSufCma_le_rand (q := q n) (g n) O ((A n).online σ)
            (hAn.online_bounded σ)).trans (by linarith [hRn O σ])
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow] at hmain
    exact hmain
  have hPS : Negligible fun n => (P n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (Seed n) : ℕ) : ℝ≥0) := by
    simpa only [Nat.cast_mul] using hPSaltSeed
  have hSd : Negligible fun n => (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm, mul_one] using
      hSeed.mul_polynomiallyBounded ((hq.add (PolynomiallyBounded.const 1)).mul hT)
  have hbound : Negligible fun n =>
      2 * ((P n : ℝ≥0) / ((Fintype.card (Salt n) * Fintype.card (Seed n) : ℕ) : ℝ≥0) +
        (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0) +
        epsRand n) + (2 : ℝ≥0)⁻¹ ^ n :=
    (((hPS.add hSd).add heps).const_mul 2).add (by negligible)
  exact fun d => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbound d)
    (Filter.Eventually.of_forall fun _ => zero_le) (by
      filter_upwards [hle] with n hn
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hn' : (Game.succProbability (airomGame
          (if strong then eddsaSufCmaExp (g n) (q n) else eddsaEufCmaExp (g n) (q n)) (A n)) : ℝ) ≤
        ((2 * ((P n : ℝ≥0) / ((Fintype.card (Salt n) * Fintype.card (Seed n) : ℕ) : ℝ≥0) +
          (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0) +
          epsRand n) + (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ) := by
        simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div,
          NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv, Nat.cast_mul] using hn
      exact_mod_cast hn')

/-- Sharp conditional asymptotic `AI-ROM` `EUF-CMA` reduction step (tracking issue #25914; no
`2 ^ n <= |Salt n|` hypothesis). -/
public theorem negligible_airom_eddsaEufCma_of_rand_le {S q T P : ℕ → ℕ}
    (g : ∀ n, G n)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hregime : ∀ᶠ n in Filter.atTop,
      ((S n : ℝ) + (n : ℝ)) * (((q n + 1) * T n + 2 * q n + 1 : ℕ) : ℝ) ≤ (P n : ℝ))
    (hPSaltSeed : Negligible fun n =>
      (P n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0)))
    (hSeed : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0))
    {epsRand : ℕ → ℝ≥0} (heps : Negligible epsRand)
    (hRand : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EddsaDomain (Salt n) (Seed n) (G n) (M n)) (F n) (P n))
        (σ : BitString (S n)),
        (Game.succProbability (bfromGame O (eddsaRandEufCmaExp (g n) (q n)) ((A n).online σ)) : ℝ) ≤
          (epsRand n : ℝ)) :
    Negligible fun n => Game.succProbability (eddsaEufCmaGame (g n) (q n) (A n)) :=
  negligible_airom_eddsaForge_of_rand_le false g A hA hq hT hregime hPSaltSeed hSeed heps hRand

/-- Sharp conditional asymptotic `AI-ROM` `SUF-CMA` reduction step (tracking issue #25914; no
`2 ^ n <= |Salt n|` hypothesis). -/
public theorem negligible_airom_eddsaSufCma_of_rand_le {S q T P : ℕ → ℕ}
    (g : ∀ n, G n)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hregime : ∀ᶠ n in Filter.atTop,
      ((S n : ℝ) + (n : ℝ)) * (((q n + 1) * T n + 2 * q n + 1 : ℕ) : ℝ) ≤ (P n : ℝ))
    (hPSaltSeed : Negligible fun n =>
      (P n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0)))
    (hSeed : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0))
    {epsRand : ℕ → ℝ≥0} (heps : Negligible epsRand)
    (hRand : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EddsaDomain (Salt n) (Seed n) (G n) (M n)) (F n) (P n))
        (σ : BitString (S n)),
        (Game.succProbability (bfromGame O (eddsaRandSufCmaExp (g n) (q n)) ((A n).online σ)) : ℝ) ≤
          (epsRand n : ℝ)) :
    Negligible fun n => Game.succProbability (eddsaSufCmaGame (g n) (q n) (A n)) :=
  negligible_airom_eddsaForge_of_rand_le true g A hA hq hT hregime hPSaltSeed hSeed heps hRand

end Asymptotic

end Cslib.Crypto.AIROM.SaltedEdDSA
