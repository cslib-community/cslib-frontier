/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMQuery
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `(S, T)`-`AI-ROM` Bounds, Pure-ROM Corollaries, and `Negligible` Lifts

Lifts the unconditional `(P, T)`-`BF-ROM` pre-depth-`d` security bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROM` to:

* Concrete `(S, T)`-`AI-ROM` bounds via `Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`,
  `airom_to_bfrom_search_of_le`, and `airom_to_bfrom_search_two_of_le` (zero computational
  assumptions).
* Junk-free `S = 0` pure-ROM corollaries (no presampling budget `P` or failure `slack`) via
  `airomGame_zero_advice_eq_bfromGame`.
* Sharp `Filter.Eventually` `Negligible` lifts via `Cslib.Crypto.AIROM.negligible_of_airom_poly`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeLR_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeLR_zero_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeRealIdeal_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeRealIdeal_zero_le`: concrete
  `AI-ROM` and pure-ROM IND-CPA / IND$-CPA bounds.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeSolve_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeSolve_le_two`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeSolve_zero_le`: concrete `AI-ROM`
  and pure-ROM chain-endpoint recovery bounds (`T < d`).
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeKey_le`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeKey_le_two`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeKey_zero_le`: concrete `AI-ROM`
  and pure-ROM mask recovery bounds (`T <= d`).
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeLR`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeRealIdeal`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeSolve`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeKey`: sharp
  `Filter.Eventually` asymptotic `AI-ROM` security theorems.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open scoped NNReal

/-! ### Concrete `(S, T)`-`AI-ROM` and Pure-ROM (`S = 0`) Confidentiality Bounds -/

section ConcreteAIROM

variable {Salt X State : Type} {mLen d S P T₁ T₂ T : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]

/-- **Unconditional `(S, T1, T2)`-`AI-ROM` left-vs-right IND-CPA bound** (`T2 <= d`, `1 <= P`,
`0 < slack`). Zero computational assumptions. -/
public theorem airom_saltedVdeLR_le
    (A : VdeAdversary Salt X State mLen d S) (hA : A.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedVdeLRGame false d A) (saltedVdeLRGame true d A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * max T₁ T₂ + d + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hrew : ((P + 2 * T₁ : ℕ) : ℝ) / (Fintype.card Salt : ℝ) +
      2 * (T₂ : ℝ) / (Fintype.card X : ℝ) =
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
    push_cast
    ring
  exact airom_to_bfrom_distinguish_of_le (saltedVdeLRExp false d) (saltedVdeLRExp true d)
    (fun _ hB => isQueryBounded_saltedVdeLRExp false hB)
    (fun _ hB => isQueryBounded_saltedVdeLRExp true hB)
    A hA.isQueryBounded_max hP hslack fun O σ =>
      (bfrom_saltedVdeLR_le O (A.online σ) (hA σ) hTd).trans_eq hrew

/-- **Unconditional pure-ROM (`S = 0`) left-vs-right IND-CPA bound** (`T2 <= d`), with no
presampling budget `P` or failure `slack`. -/
public theorem airom_saltedVdeLR_zero_le
    (A : VdeAdversary Salt X State mLen d 0) (hA : A.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (saltedVdeLRGame false d A) (saltedVdeLRGame true d A) : ℝ) ≤
      2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  classical
  rw [saltedVdeLRGame, saltedVdeLRGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A
      (fun _ => (Classical.arbitrary X, fun _ => false)) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A
      (fun _ => (Classical.arbitrary X, fun _ => false)) Fin.elim0]
  have h := bfrom_saltedVdeLR_le (P := 0)
    ⟨∅, le_rfl, fun _ => (Classical.arbitrary X, fun _ => false)⟩
    (A.online Fin.elim0) (hA Fin.elim0) hTd
  simpa only [Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- **Unconditional `(S, T1, T2)`-`AI-ROM` real-vs-ideal IND$-CPA bound** (`T2 <= d`, `1 <= P`,
`0 < slack`). Zero computational assumptions. -/
public theorem airom_saltedVdeRealIdeal_le
    (A : VdeAdversary Salt X State mLen d S) (hA : A.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedVdeLRGame false d A) (saltedVdeIdealGame d A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * max T₁ T₂ + d + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hrew : ((P + 2 * T₁ : ℕ) : ℝ) / (Fintype.card Salt : ℝ) +
      2 * (T₂ : ℝ) / (Fintype.card X : ℝ) =
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ)) := by
    push_cast
    ring
  exact airom_to_bfrom_distinguish_of_le (saltedVdeLRExp false d) (saltedVdeIdealExp d)
    (fun _ hB => isQueryBounded_saltedVdeLRExp false hB)
    (fun _ hB => isQueryBounded_saltedVdeIdealExp hB)
    A hA.isQueryBounded_max hP hslack fun O σ =>
      (bfrom_saltedVdeRealIdeal_le O (A.online σ) (hA σ) hTd).trans_eq hrew

/-- **Unconditional pure-ROM (`S = 0`) real-vs-ideal IND$-CPA bound** (`T2 <= d`), with no
presampling budget `P` or failure `slack`. -/
public theorem airom_saltedVdeRealIdeal_zero_le
    (A : VdeAdversary Salt X State mLen d 0) (hA : A.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (saltedVdeLRGame false d A) (saltedVdeIdealGame d A) : ℝ) ≤
      2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  classical
  rw [saltedVdeLRGame, saltedVdeIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A
      (fun _ => (Classical.arbitrary X, fun _ => false)) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A
      (fun _ => (Classical.arbitrary X, fun _ => false)) Fin.elim0]
  have h := bfrom_saltedVdeRealIdeal_le (P := 0)
    ⟨∅, le_rfl, fun _ => (Classical.arbitrary X, fun _ => false)⟩
    (A.online Fin.elim0) (hA Fin.elim0) hTd
  simpa only [Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- **Unconditional `(S, T)`-`AI-ROM` chain-endpoint recovery (`Solve`) bound** (`T < d`, `1 <= P`,
`0 < slack`). -/
public theorem airom_saltedVdeSolve_le
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) X)
    (hA : A.IsQueryBounded T) (hTd : T < d) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedVdeSolveGame d A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + d : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_search_of_le (saltedVdeSolveExp d)
    (fun _ hB => isQueryBounded_saltedVdeSolveExp hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVdeSolve_le O (A.online σ) (hA.online_bounded σ) hTd

/-- **Factor-2 `(S, T)`-`AI-ROM` `Solve` bound** via `airom_to_bfrom_search_two_of_le` when
`(S + slack) * (T + d) <= P` (`T < d`, `0 < slack`). -/
public theorem airom_saltedVdeSolve_le_two
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) X)
    (hA : A.IsQueryBounded T) (hTd : T < d) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + d : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedVdeSolveGame d A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_search_two_of_le (saltedVdeSolveExp d)
    (fun _ hB => isQueryBounded_saltedVdeSolveExp hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVdeSolve_le O (A.online σ) (hA.online_bounded σ) hTd

/-- **Unconditional pure-ROM (`S = 0`) `Solve` bound** (`T < d`), with no `P` or `slack`. -/
public theorem airom_saltedVdeSolve_zero_le
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) 0 (Salt × X) X)
    (hA : A.IsQueryBounded T) (hTd : T < d) :
    (Game.succProbability (saltedVdeSolveGame d A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  classical
  rw [saltedVdeSolveGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A
      (fun _ => (Classical.arbitrary X, fun _ => false)) Fin.elim0]
  have h := bfrom_saltedVdeSolve_le (P := 0)
    ⟨∅, le_rfl, fun _ => (Classical.arbitrary X, fun _ => false)⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0) hTd
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

/-- **Unconditional `(S, T)`-`AI-ROM` mask recovery (`Key`) bound** (`T <= d`, `1 <= P`,
`0 < slack`). -/
public theorem airom_saltedVdeKey_le
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) (BitString mLen))
    (hA : A.IsQueryBounded T) (hTd : T ≤ d) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedVdeKeyGame d A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + d + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + (T : ℝ) / (Fintype.card X : ℝ) +
            (Fintype.card (BitString mLen) : ℝ)⁻¹) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_search_of_le (saltedVdeKeyExp d)
    (fun _ hB => isQueryBounded_saltedVdeKeyExp hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVdeKey_le O (A.online σ) (hA.online_bounded σ) hTd

/-- **Factor-2 `(S, T)`-`AI-ROM` `Key` bound** via `airom_to_bfrom_search_two_of_le` when
`(S + slack) * (T + d + 1) <= P` (`T <= d`, `0 < slack`). -/
public theorem airom_saltedVdeKey_le_two
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) (BitString mLen))
    (hA : A.IsQueryBounded T) (hTd : T ≤ d) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + d + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedVdeKeyGame d A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + (T : ℝ) / (Fintype.card X : ℝ) +
            (Fintype.card (BitString mLen) : ℝ)⁻¹) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_search_two_of_le (saltedVdeKeyExp d)
    (fun _ hB => isQueryBounded_saltedVdeKeyExp hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedVdeKey_le O (A.online σ) (hA.online_bounded σ) hTd

/-- **Unconditional pure-ROM (`S = 0`) `Key` bound** (`T <= d`), with no `P` or `slack`. -/
public theorem airom_saltedVdeKey_zero_le
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) 0 (Salt × X) (BitString mLen))
    (hA : A.IsQueryBounded T) (hTd : T ≤ d) :
    (Game.succProbability (saltedVdeKeyGame d A) : ℝ) ≤
      (T : ℝ) / (Fintype.card X : ℝ) + (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
  classical
  rw [saltedVdeKeyGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A
      (fun _ => (Classical.arbitrary X, fun _ => false)) Fin.elim0]
  have h := bfrom_saltedVdeKey_le (P := 0)
    ⟨∅, le_rfl, fun _ => (Classical.arbitrary X, fun _ => false)⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0) hTd
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

private theorem negligible_poly_div_of_exp {p card : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (hc : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ card n) :
    Negligible (fun n => (p n : ℝ≥0) / (card n : ℝ≥0)) := by
  have hle : ∀ᶠ n in Filter.atTop,
      ((p n : ℝ≥0) / (card n : ℝ≥0) : ℝ) ≤ (p n : ℝ) / (2 : ℝ) ^ n := by
    filter_upwards [hc] with n hn
    have hcp : (2 : ℝ) ^ n ≤ (card n : ℝ) := by exact_mod_cast hn
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2 hcp
  negligible eventually hle

private theorem negligible_inv_of_exp {card : ℕ → ℕ}
    (hc : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ card n) :
    Negligible (fun n => ((card n : ℝ≥0))⁻¹) := by
  simpa only [Nat.cast_one, one_div] using negligible_poly_div_of_exp (.const 1) hc

private theorem negligible_div_half_of_negligible_div {S card : ℕ → ℕ}
    (h : Negligible (fun n => (S n : ℝ≥0) / (card n : ℝ≥0))) :
    Negligible (fun n => (S n : ℝ≥0) / ((card n : ℝ≥0) / 2)) := by
  have hle : ∀ n, (S n : ℝ≥0) / ((card n : ℝ≥0) / 2) =
      2 * ((S n : ℝ≥0) / (card n : ℝ≥0)) := fun n => by
    simp [div_eq_mul_inv]
    ring
  simpa only [hle, Nat.cast_ofNat] using h.polynomiallyBounded_mul (.const 2)

variable {Salt X State : ℕ → Type} {mLen d S T₁ T₂ T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

private theorem airom_lr_zero_of_eq {Salt X State : Type} {mLen d S T₁ T₂ : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (hS : S = 0)
    (A : VdeAdversary Salt X State mLen d S) (hA : A.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (saltedVdeLRGame false d A) (saltedVdeLRGame true d A) : ℝ) ≤
      2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  subst hS
  exact airom_saltedVdeLR_zero_le A hA hTd

private theorem airom_ri_zero_of_eq {Salt X State : Type} {mLen d S T₁ T₂ : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (hS : S = 0)
    (A : VdeAdversary Salt X State mLen d S) (hA : A.IsQueryBoundedTwo T₁ T₂) (hTd : T₂ ≤ d) :
    (Game.advantage (saltedVdeLRGame false d A) (saltedVdeIdealGame d A) : ℝ) ≤
      2 * (T₁ : ℝ) / (Fintype.card Salt : ℝ) + 2 * (T₂ : ℝ) / (Fintype.card X : ℝ) := by
  subst hS
  exact airom_saltedVdeRealIdeal_zero_le A hA hTd

private theorem airom_solve_zero_of_eq {Salt X : Type} {mLen d S T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (hS : S = 0)
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) X)
    (hA : A.IsQueryBounded T) (hTd : T < d) :
    (Game.succProbability (saltedVdeSolveGame d A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  subst hS
  exact airom_saltedVdeSolve_zero_le A hA hTd

private theorem airom_key_zero_of_eq {Salt X : Type} {mLen d S T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (hS : S = 0)
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) (BitString mLen))
    (hA : A.IsQueryBounded T) (hTd : T ≤ d) :
    (Game.succProbability (saltedVdeKeyGame d A) : ℝ) ≤
      (T : ℝ) / (Fintype.card X : ℝ) + (Fintype.card (BitString mLen) : ℝ)⁻¹ := by
  subst hS
  exact airom_saltedVdeKey_zero_le A hA hTd

/-- **Unconditional asymptotic `AI-ROM` left-vs-right IND-CPA security** via `PolyLift`.
Requires only polynomially bounded `T1`, `d`, negligible `S n / |Salt n|`, eventually
`2 ^ n <= |Salt n|` and `2 ^ n <= |X n|`, and eventually `T2 n <= d n`. -/
public theorem negligible_airom_saltedVdeLR
    (hT₁ : PolynomiallyBounded T₁) (hd : PolynomiallyBounded d)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hTd : ∀ᶠ n in Filter.atTop, T₂ n ≤ d n)
    (A : ∀ n, VdeAdversary (Salt n) (X n) (State n) (mLen n) (d n) (S n))
    (hA : ∀ n, (A n).IsQueryBoundedTwo (T₁ n) (T₂ n)) :
    Negligible (fun n => Game.advantage (saltedVdeLRGame false (d n) (A n))
      (saltedVdeLRGame true (d n) (A n))) := by
  let ε : ℕ → ℝ≥0 := fun n =>
    (2 * T₁ n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0) +
      (2 * d n : ℝ≥0) / (Fintype.card (X n) : ℝ≥0)
  have hε1 : Negligible (fun n => (2 * T₁ n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      negligible_poly_div_of_exp ((PolynomiallyBounded.const 2).mul hT₁) hSalt
  have hε2 : Negligible (fun n => (2 * d n : ℝ≥0) / (Fintype.card (X n) : ℝ≥0)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      negligible_poly_div_of_exp ((PolynomiallyBounded.const 2).mul hd) hX
  have hε : Negligible ε := hε1.add hε2
  let Texp : ℕ → ℕ := fun n => 2 * max (T₁ n) (d n) + d n + 1
  have hTexp : PolynomiallyBounded Texp :=
    ((PolynomiallyBounded.const 2).mul (hT₁.max hd)).add (hd.add (.const 1))
  refine negligible_of_airom_poly (S := S) (T_exp := Texp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := fun _ => ε) (c := 1)
    hTexp (fun _ => Nat.succ_pos _) hSaltS (fun _ => hε) ?_ ?_
  · intro _
    filter_upwards [hTd] with n hTdn hSn
    have h := airom_lr_zero_of_eq hSn (A n) (hA n) hTdn
    have hle : 2 * (T₂ n : ℝ) / (Fintype.card (X n) : ℝ) ≤
        2 * (d n : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hTdn) (by norm_num)) (Nat.cast_nonneg _)
    simp only [ε, NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_ofNat, NNReal.coe_natCast]
    linarith
  · intro k
    filter_upwards [hTd] with n hTdn _
    have hP : 1 ≤ (n + 1) ^ (k + 1) * (S n + n + 1) * Texp n :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.succ_pos _)) (Nat.succ_pos _)
    have h := airom_saltedVdeLR_le (A n) (hA n) hTdn hP
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    have hle1 : 2 * (T₂ n : ℝ) / (Fintype.card (X n) : ℝ) ≤
        2 * (d n : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hTdn) (by norm_num)) (Nat.cast_nonneg _)
    have hle2 : ((2 * max (T₁ n) (T₂ n) + d n + 1 : ℕ) : ℝ) ≤ (Texp n : ℝ) := by
      exact_mod_cast Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le_max_left _ hTdn)) _) 1
    have hlin : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((2 * max (T₁ n) (T₂ n) + d n + 1 : ℕ) : ℝ) /
          (((n + 1) ^ (k + 1) * (S n + n + 1) * Texp n : ℕ) : ℝ) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) /
          (((n + 1) ^ (k + 1) * (S n + n + 1) * Texp n : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle2 (by positivity)) (Nat.cast_nonneg _)
    simp only [ε, NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one] at h hlin ⊢
    linarith

/-- **Unconditional asymptotic `AI-ROM` real-vs-ideal IND$-CPA security** via `PolyLift`. -/
public theorem negligible_airom_saltedVdeRealIdeal
    (hT₁ : PolynomiallyBounded T₁) (hd : PolynomiallyBounded d)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hTd : ∀ᶠ n in Filter.atTop, T₂ n ≤ d n)
    (A : ∀ n, VdeAdversary (Salt n) (X n) (State n) (mLen n) (d n) (S n))
    (hA : ∀ n, (A n).IsQueryBoundedTwo (T₁ n) (T₂ n)) :
    Negligible (fun n => Game.advantage (saltedVdeLRGame false (d n) (A n))
      (saltedVdeIdealGame (d n) (A n))) := by
  let ε : ℕ → ℝ≥0 := fun n =>
    (2 * T₁ n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0) +
      (2 * d n : ℝ≥0) / (Fintype.card (X n) : ℝ≥0)
  have hε1 : Negligible (fun n => (2 * T₁ n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      negligible_poly_div_of_exp ((PolynomiallyBounded.const 2).mul hT₁) hSalt
  have hε2 : Negligible (fun n => (2 * d n : ℝ≥0) / (Fintype.card (X n) : ℝ≥0)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      negligible_poly_div_of_exp ((PolynomiallyBounded.const 2).mul hd) hX
  have hε : Negligible ε := hε1.add hε2
  let Texp : ℕ → ℕ := fun n => 2 * max (T₁ n) (d n) + d n + 1
  have hTexp : PolynomiallyBounded Texp :=
    ((PolynomiallyBounded.const 2).mul (hT₁.max hd)).add (hd.add (.const 1))
  refine negligible_of_airom_poly (S := S) (T_exp := Texp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := fun _ => ε) (c := 1)
    hTexp (fun _ => Nat.succ_pos _) hSaltS (fun _ => hε) ?_ ?_
  · intro _
    filter_upwards [hTd] with n hTdn hSn
    have h := airom_ri_zero_of_eq hSn (A n) (hA n) hTdn
    have hle : 2 * (T₂ n : ℝ) / (Fintype.card (X n) : ℝ) ≤
        2 * (d n : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hTdn) (by norm_num)) (Nat.cast_nonneg _)
    simp only [ε, NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_ofNat, NNReal.coe_natCast]
    linarith
  · intro k
    filter_upwards [hTd] with n hTdn _
    have hP : 1 ≤ (n + 1) ^ (k + 1) * (S n + n + 1) * Texp n :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.succ_pos _)) (Nat.succ_pos _)
    have h := airom_saltedVdeRealIdeal_le (A n) (hA n) hTdn hP
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    have hle1 : 2 * (T₂ n : ℝ) / (Fintype.card (X n) : ℝ) ≤
        2 * (d n : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hTdn) (by norm_num)) (Nat.cast_nonneg _)
    have hle2 : ((2 * max (T₁ n) (T₂ n) + d n + 1 : ℕ) : ℝ) ≤ (Texp n : ℝ) := by
      exact_mod_cast Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le_max_left _ hTdn)) _) 1
    have hlin : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((2 * max (T₁ n) (T₂ n) + d n + 1 : ℕ) : ℝ) /
          (((n + 1) ^ (k + 1) * (S n + n + 1) * Texp n : ℕ) : ℝ) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) /
          (((n + 1) ^ (k + 1) * (S n + n + 1) * Texp n : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle2 (by positivity)) (Nat.cast_nonneg _)
    simp only [ε, NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one] at h hlin ⊢
    linarith

/-- **Unconditional asymptotic `AI-ROM` `Solve` hardness** via `PolyLift` (`T n < d n`). -/
public theorem negligible_airom_saltedVdeSolve
    (hd : PolynomiallyBounded d)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hTd : ∀ᶠ n in Filter.atTop, T n < d n)
    (A : ∀ n, AIROMAdversary (VdeDomain (Salt n) (X n) (d n)) (VdeRange (X n) (mLen n))
      (S n) (Salt n × X n) (X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedVdeSolveGame (d n) (A n))) := by
  let ε : ℕ → ℝ≥0 := fun n => ((d n + 1 : ℕ) : ℝ≥0) / (Fintype.card (X n) : ℝ≥0)
  have hε : Negligible ε := negligible_poly_div_of_exp (hd.add (.const 1)) hX
  let Texp : ℕ → ℕ := fun n => 2 * d n + 1
  have hTexp : PolynomiallyBounded Texp := ((PolynomiallyBounded.const 2).mul hd).add (.const 1)
  refine negligible_of_airom_poly (S := S) (T_exp := Texp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2) (ε := fun _ => ε) (c := 2)
    hTexp (fun _ => Nat.succ_pos _) (negligible_div_half_of_negligible_div hSaltS)
    (fun _ => hε) ?_ ?_
  · intro _
    filter_upwards [hTd] with n hTdn hSn
    have h := airom_solve_zero_of_eq hSn (A n) (hA n) hTdn
    have hle : ((T n + 1 : ℕ) : ℝ) / (Fintype.card (X n) : ℝ) ≤
        ((d n + 1 : ℕ) : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hTdn.le 1)
        (Nat.cast_nonneg _)
    have hnn : (0 : ℝ) ≤ (ε n : ℝ) := NNReal.coe_nonneg _
    simp only [ε, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat] at hnn ⊢
    linarith
  · intro k
    filter_upwards [hTd] with n hTdn _
    set P : ℕ := (n + 1) ^ (k + 1) * (S n + n + 1) * Texp n
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + d n : ℕ) : ℝ) ≤ (P : ℝ) := by
      have h1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.pow_pos (Nat.succ_pos n)
      have hnat : (S n + (n + 1)) * (T n + d n) ≤ P :=
        calc (S n + (n + 1)) * (T n + d n)
            = 1 * (S n + n + 1) * (T n + d n) := by ring
          _ ≤ (n + 1) ^ (k + 1) * (S n + n + 1) * (2 * d n + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (by omega)
      exact_mod_cast hnat
    have h := airom_saltedVdeSolve_le_two (A n) (hA n) hTdn
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hreg
    have hle : ((T n + 1 : ℕ) : ℝ) / (Fintype.card (X n) : ℝ) ≤
        ((d n + 1 : ℕ) : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hTdn.le 1)
        (Nat.cast_nonneg _)
    have hlin : 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) := by
      positivity
    have hdiv : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) =
        (P : ℝ) / ((Fintype.card (Salt n) : ℝ) / 2) := by ring
    simp only [ε, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat] at h ⊢
    linarith

/-- **Unconditional asymptotic `AI-ROM` `Key` hardness** via `PolyLift` (`T n <= d n`, eventually
`2 ^ n <= |BitString (mLen n)|`). -/
public theorem negligible_airom_saltedVdeKey
    (hd : PolynomiallyBounded d)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ mLen n)
    (hTd : ∀ᶠ n in Filter.atTop, T n ≤ d n)
    (A : ∀ n, AIROMAdversary (VdeDomain (Salt n) (X n) (d n)) (VdeRange (X n) (mLen n))
      (S n) (Salt n × X n) (BitString (mLen n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedVdeKeyGame (d n) (A n))) := by
  have hmCard : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (BitString (mLen n)) := by
    filter_upwards [hm] with n hn
    simpa [BitString] using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  let ε : ℕ → ℝ≥0 := fun n =>
    (d n : ℝ≥0) / (Fintype.card (X n) : ℝ≥0) + (Fintype.card (BitString (mLen n)) : ℝ≥0)⁻¹
  have hε : Negligible ε :=
    (negligible_poly_div_of_exp hd hX).add (negligible_inv_of_exp hmCard)
  let Texp : ℕ → ℕ := fun n => 2 * d n + 1
  have hTexp : PolynomiallyBounded Texp := ((PolynomiallyBounded.const 2).mul hd).add (.const 1)
  refine negligible_of_airom_poly (S := S) (T_exp := Texp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2) (ε := fun _ => ε) (c := 2)
    hTexp (fun _ => Nat.succ_pos _) (negligible_div_half_of_negligible_div hSaltS)
    (fun _ => hε) ?_ ?_
  · intro _
    filter_upwards [hTd] with n hTdn hSn
    have h := airom_key_zero_of_eq hSn (A n) (hA n) hTdn
    have hle : (T n : ℝ) / (Fintype.card (X n) : ℝ) ≤ (d n : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hTdn) (Nat.cast_nonneg _)
    have hnn : (0 : ℝ) ≤ (ε n : ℝ) := NNReal.coe_nonneg _
    simp only [ε, NNReal.coe_add, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_natCast,
      NNReal.coe_ofNat] at hnn ⊢
    linarith
  · intro k
    filter_upwards [hTd] with n hTdn _
    set P : ℕ := (n + 1) ^ (k + 1) * (S n + n + 1) * Texp n
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + d n + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
      have h1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.pow_pos (Nat.succ_pos n)
      have hnat : (S n + (n + 1)) * (T n + d n + 1) ≤ P :=
        calc (S n + (n + 1)) * (T n + d n + 1)
            = 1 * (S n + n + 1) * (T n + d n + 1) := by ring
          _ ≤ (n + 1) ^ (k + 1) * (S n + n + 1) * (2 * d n + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (by omega)
      exact_mod_cast hnat
    have h := airom_saltedVdeKey_le_two (A n) (hA n) hTdn
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hreg
    have hle : (T n : ℝ) / (Fintype.card (X n) : ℝ) ≤ (d n : ℝ) / (Fintype.card (X n) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hTdn) (Nat.cast_nonneg _)
    have hlin : 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) := by
      positivity
    have hdiv : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) =
        (P : ℝ) / ((Fintype.card (Salt n) : ℝ) / 2) := by ring
    simp only [ε, NNReal.coe_add, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_natCast,
      NNReal.coe_ofNat] at h ⊢
    linarith

end Asymptotic

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
