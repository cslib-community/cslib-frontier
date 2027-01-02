/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Reduction
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted EdDSA

Lifts the `(P, T)`-`BF-ROM` bounds from `NonceHiding`, `ZeroQuery`, and `Reduction` through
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
open scoped NNReal Probability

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
        ((P : ℝ) / (Fintype.card Salt : ℝ) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (eddsaEufCmaExp g q)
    (fun _ hB => isQueryBounded_eddsaEufCmaExp g hB)
    A hA hP hslack fun O σ =>
      bfrom_eddsaEufCma_le_of_rand_le_simple g O (A.online σ) (hA.online_bounded σ) (hRand O σ)

private theorem airom_eddsaForge_zero_advice_le_of_rand_le {q T : ℕ} (strong : Bool) (g : G)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded T) {epsRand : ℝ}
    (hRand : (Game.succProbability (bfromGame ⟨∅, le_rfl, fun _ => 0⟩
      (if strong then eddsaRandSufCmaExp g q else eddsaRandEufCmaExp g q)
      (A.online Fin.elim0)) : ℝ) ≤ epsRand) :
    (Game.succProbability (airomGame
      (if strong then eddsaSufCmaExp g q else eddsaEufCmaExp g q) A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand := by
  let O₀ : BitFixingOracle (EddsaDomain Salt Seed G M) F 0 := ⟨∅, le_rfl, fun _ => 0⟩
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  cases strong with
  | false =>
    simpa [O₀] using bfrom_eddsaEufCma_le_of_rand_le g O₀ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0) hRand
  | true =>
    simpa [O₀] using bfrom_eddsaSufCma_le_of_rand_le g O₀ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0) hRand

/-- Junk-free `S = 0` pure-ROM `EUF-CMA` reduction step (no `P` or `slack`, tracking #25914). -/
public theorem airom_eddsaEufCma_zero_advice_le_of_rand_le {q T : ℕ} (g : G)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (bfromGame
      ⟨∅, le_rfl, fun _ => 0⟩ (eddsaRandEufCmaExp g q) (A.online Fin.elim0)) : ℝ) ≤ epsRand) :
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
        ((P : ℝ) / (Fintype.card Salt : ℝ) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (eddsaSufCmaExp g q)
    (fun _ hB => isQueryBounded_eddsaSufCmaExp g hB)
    A hA hP hslack fun O σ =>
      bfrom_eddsaSufCma_le_of_rand_le_simple g O (A.online σ) (hA.online_bounded σ) (hRand O σ)

/-- Junk-free `S = 0` pure-ROM `SUF-CMA` reduction step (no `P` or `slack`, tracking #25914). -/
public theorem airom_eddsaSufCma_zero_advice_le_of_rand_le {q T : ℕ} (g : G)
    (A : EddsaAdversary Salt Seed G M F State 0) (hA : A.IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (bfromGame
      ⟨∅, le_rfl, fun _ => 0⟩ (eddsaRandSufCmaExp g q) (A.online Fin.elim0)) : ℝ) ≤ epsRand) :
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

private theorem sqrt_balance_bounds {num SK : ℝ} (hnum : 0 ≤ num) (hSK : 0 < SK) :
    let P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
    (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK ∧ num / (P : ℝ) ≤ Real.sqrt (num / SK) := by
  intro P
  refine ⟨(div_le_div_of_nonneg_right (show (P : ℝ) ≤ Real.sqrt (num * SK) + 1 from by
      rw [show (P : ℝ) = max 1 (Nat.ceil (Real.sqrt (num * SK)) : ℝ) by simp [P]]
      exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le) hSK.le).trans_eq (by
      rw [add_div, Real.sqrt_div hnum, Real.sqrt_mul hnum]
      field_simp [(Real.sqrt_pos.mpr hSK).ne', hSK.ne']
      rw [mul_add, mul_left_comm, Real.mul_self_sqrt hSK.le, mul_one]), ?_⟩
  by_cases h0 : num = 0
  · simp [h0]
  · have hp : 0 < num := lt_of_le_of_ne hnum (Ne.symm h0)
    exact (div_le_div_of_nonneg_left hp.le (Real.sqrt_pos.mpr (mul_pos hp hSK))
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))).trans_eq (by
        rw [Real.sqrt_mul hp.le, Real.sqrt_div hp.le]
        field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr hSK).ne']
        exact (Real.sq_sqrt hp.le).symm)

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
  let poly (n : ℕ) : ℕ := (n + 1) * ((q n + 1) * T n + 2 * q n + 1)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).mul
      ((((hq.add (PolynomiallyBounded.const 1)).mul hT).add
        ((PolynomiallyBounded.const 2).mul hq)).add (PolynomiallyBounded.const 1))
  let ss (n : ℕ) : ℝ≥0 :=
    ((S n + 1 : ℕ) : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Seed n) : ℝ≥0))
  let inner (n : ℕ) : ℝ≥0 := (poly n : ℝ≥0) * ss n
  let qSeed (n : ℕ) : ℝ≥0 := (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0)
  have hbound : Negligible fun n => Real.toNNReal (1 + 2 * Real.log 2) * NNReal.sqrt (inner n) +
      ss n + qSeed n + (2⁻¹ : ℝ≥0) ^ n :=
    ((((by simpa [inner, ss, mul_comm] using hSaltSeed.mul_polynomiallyBounded hpoly :
        Negligible inner).sqrt.const_mul _).add hSaltSeed).add
      (by simpa [qSeed, mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hSeed.mul_polynomiallyBounded ((hq.add (PolynomiallyBounded.const 1)).mul hT))).add
      (negligible_geometric (by norm_num : (2⁻¹ : ℝ≥0) < 1))
  intro c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbound c)
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hA, Filter.eventually_ge_atTop 1] with n hAn hn1
  refine mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mp ?_) zero_le
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  let SK : ℝ := (Fintype.card (Salt n) : ℝ) * Fintype.card (Seed n)
  let Texp : ℕ := (q n + 1) * T n + 2 * q n
  let num : ℝ := ((S n : ℝ) + n) * Texp
  let P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK : 0 < SK := by positivity
  have hsq : Real.sqrt (num / SK) ≤ Real.sqrt (inner n : ℝ) := Real.sqrt_le_sqrt (by
    rw [show (inner n : ℝ) = (poly n : ℝ) * (((S n + 1 : ℕ) : ℝ) / SK) by simp [inner, ss, SK],
      ← mul_div_assoc]
    have hmul1 : ((S n : ℝ) + n) * Texp ≤ (poly n : ℝ) * ((S n + 1 : ℕ) : ℝ) :=
      (mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) (S n), Nat.cast_nonneg (α := ℝ) n] :
          (S n : ℝ) + n ≤ (n + 1) * (S n + 1)) (by linarith : (Texp : ℝ) ≤ Texp + 1)
        (Nat.cast_nonneg _) (by positivity)).trans_eq (by
          dsimp [poly, Texp]
          push_cast
          ring)
    exact div_le_div_of_nonneg_right hmul1 hSK.le)
  have ⟨h1, h2⟩ := sqrt_balance_bounds (num := num) (SK := SK) (by positivity) hSK
  have ht1 : (P : ℝ) / SK ≤ Real.sqrt (inner n : ℝ) + ss n := by
    linarith [div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (S n)) :
      (1 : ℝ) ≤ ((S n + 1 : ℕ) : ℝ)) hSK.le,
      show (ss n : ℝ) = ((S n + 1 : ℕ) : ℝ) / SK by simp [ss, SK]]
  have hmain := airom_eddsaDet_vs_rand_le (q := q n) (P := P) (g n) (A n) hAn (le_max_left 1 _)
    (show (0 : ℝ) < n by positivity)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow] at hmain
  have hmul : 2 * Real.log 2 * ((S n : ℝ) + n) * Texp / P ≤
      2 * Real.log 2 * Real.sqrt (inner n : ℝ) := by
    simpa [P, num, mul_div_assoc, mul_assoc] using
      mul_le_mul_of_nonneg_left (h2.trans hsq) (show 0 ≤ 2 * Real.log 2 by positivity)
  dsimp only [SK, Texp] at ht1 hmul
  rw [show (qSeed n : ℝ) = (((q n + 1) * T n : ℕ) : ℝ) / Fintype.card (Seed n) by simp [qSeed]]
  exact hmain.trans (by linarith)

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
      Game.succProbability (eddsaSufCmaGame (g n) (q n) (A n)) := fun n => by
    have hr : (Game.succProbability (eddsaEufCmaGame (g n) (q n) (A n)) : ℝ) ≤
        (Game.succProbability (eddsaSufCmaGame (g n) (q n) (A n)) : ℝ) := by
      simp only [eddsaEufCmaGame, eddsaSufCmaGame, airomGame, Game.coe_succProbability,
        Probability.PMF.bind_apply_toReal]
      refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hb := bfrom_eddsaEufCma_le_eddsaSufCma (q := q n) (g n)
        ⟨Finset.univ, le_rfl, H⟩ ((A n).online ((A n).preprocess H))
      have hdet : ∀ (exp : (EddsaChallenge (Salt n) (G n) (F n) (State n) →
          ProbOracleComp (fun _ : EddsaDomain (Salt n) (Seed n) (G n) (M n) => F n)
            (EddsaQuery (G n) (M n) (F n) (State n))) →
          ProbOracleComp (fun _ : EddsaDomain (Salt n) (Seed n) (G n) (M n) => F n) Bool),
          (BitFixingOracle.toPMF ⟨Finset.univ, le_rfl, H⟩ : PMF _).bind
            (fun H' =>
              ProbComp.eval ((exp ((A n).online ((A n).preprocess H))).run fun x => pure (H' x))) =
          ProbComp.eval ((exp ((A n).online ((A n).preprocess H))).run fun x => pure (H x)) :=
        fun exp => by
          have hpure : (BitFixingOracle.toPMF ⟨Finset.univ, le_rfl, H⟩ : PMF _) = PMF.pure H := by
            ext H'
            rw [BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply, PMF.pure_apply]
            by_cases hH : H' = H
            · subst hH
              simp
            · rw [ite_eq_right hH]
              obtain ⟨d, hd⟩ : ∃ d, H' d ≠ H d := by
                by_contra hc
                push Not at hc
                exact hH (funext hc)
              exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [PMF.pure_apply, hd])
          rw [hpure, PMF.pure_bind]
      simpa only [Game.coe_succProbability, bfromGame, evalAgainstOracle, hdet] using hb
    exact_mod_cast hr
  negligible using hle

private theorem negligible_airom_eddsaForge_of_rand_le {S q T P : ℕ → ℕ} (strong : Bool)
    (g : ∀ n, G n)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hregime : ∀ᶠ n in Filter.atTop,
      ((S n : ℝ) + (n : ℝ)) * (((q n + 1) * T n + 2 * q n + 1 : ℕ) : ℝ) ≤ (P n : ℝ))
    (hPSalt : Negligible fun n => (P n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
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
      2 * ((P n : ℝ) / (Fintype.card (Salt n) : ℝ) +
        (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (Seed n) : ℝ) +
        (epsRand n : ℝ)) + (2 : ℝ)⁻¹ ^ n := by
    filter_upwards [hA, hregime, hRand, Filter.eventually_ge_atTop 1] with n hAn hreg hRn hn1
    have hmain := airom_to_bfrom_search_two_of_le
      (if strong then eddsaSufCmaExp (g n) (q n) else eddsaEufCmaExp (g n) (q n))
      (fun _ hB => by
        cases strong
        · exact isQueryBounded_eddsaEufCmaExp (g n) hB
        · exact isQueryBounded_eddsaSufCmaExp (g n) hB)
      (A n) hAn (show (0 : ℝ) < (n : ℝ) by positivity) hreg fun O σ => by
        cases strong
        · exact bfrom_eddsaEufCma_le_of_rand_le_simple (g n) O ((A n).online σ)
            (hAn.online_bounded σ) (hRn O σ)
        · exact bfrom_eddsaSufCma_le_of_rand_le_simple (g n) O ((A n).online σ)
            (hAn.online_bounded σ) (hRn O σ)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow] at hmain
    exact hmain
  negligible eventually hle

/-- Sharp conditional asymptotic `AI-ROM` `EUF-CMA` reduction step (tracking issue #25914; no
`2 ^ n <= |Salt n|` hypothesis). -/
public theorem negligible_airom_eddsaEufCma_of_rand_le {S q T P : ℕ → ℕ}
    (g : ∀ n, G n)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hregime : ∀ᶠ n in Filter.atTop,
      ((S n : ℝ) + (n : ℝ)) * (((q n + 1) * T n + 2 * q n + 1 : ℕ) : ℝ) ≤ (P n : ℝ))
    (hPSalt : Negligible fun n => (P n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSeed : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0))
    {epsRand : ℕ → ℝ≥0} (heps : Negligible epsRand)
    (hRand : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EddsaDomain (Salt n) (Seed n) (G n) (M n)) (F n) (P n))
        (σ : BitString (S n)),
        (Game.succProbability (bfromGame O (eddsaRandEufCmaExp (g n) (q n)) ((A n).online σ)) : ℝ) ≤
          (epsRand n : ℝ)) :
    Negligible fun n => Game.succProbability (eddsaEufCmaGame (g n) (q n) (A n)) :=
  negligible_airom_eddsaForge_of_rand_le false g A hA hq hT hregime hPSalt hSeed heps hRand

/-- Sharp conditional asymptotic `AI-ROM` `SUF-CMA` reduction step (tracking issue #25914; no
`2 ^ n <= |Salt n|` hypothesis). -/
public theorem negligible_airom_eddsaSufCma_of_rand_le {S q T P : ℕ → ℕ}
    (g : ∀ n, G n)
    (A : ∀ n, EddsaAdversary (Salt n) (Seed n) (G n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hregime : ∀ᶠ n in Filter.atTop,
      ((S n : ℝ) + (n : ℝ)) * (((q n + 1) * T n + 2 * q n + 1 : ℕ) : ℝ) ≤ (P n : ℝ))
    (hPSalt : Negligible fun n => (P n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSeed : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Seed n) : ℝ≥0))
    {epsRand : ℕ → ℝ≥0} (heps : Negligible epsRand)
    (hRand : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (EddsaDomain (Salt n) (Seed n) (G n) (M n)) (F n) (P n))
        (σ : BitString (S n)),
        (Game.succProbability (bfromGame O (eddsaRandSufCmaExp (g n) (q n)) ((A n).online σ)) : ℝ) ≤
          (epsRand n : ℝ)) :
    Negligible fun n => Game.succProbability (eddsaSufCmaGame (g n) (q n) (A n)) :=
  negligible_airom_eddsaForge_of_rand_le true g A hA hq hT hregime hPSalt hSeed heps hRand

end Asymptotic

end Cslib.Crypto.AIROM.SaltedEdDSA
