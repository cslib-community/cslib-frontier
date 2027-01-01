/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.ProxyUnforge
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Foundations.Data.BitString.Basic -- shake: keep
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic Unforgeability Bounds for Salted Proxy Re-Signatures

Lifts the exact bridges in `DelegatorUnforge` and `ProxyUnforge`
through `SaltedFDH` and the bit-fixing presampling engine to concrete `(P, T)`-`BF-ROM`,
`(S, T)`-`AI-ROM`, junk-free `S = 0` pure-ROM, and sharp `Filter.Eventually` asymptotic
`Negligible` bounds for both:

1. **Delegator Unforgeability & Non-Transferability** (`delegatorExp` / `delegatorGame`):
   forging a direct signature under `pkB` or transferring delegation to an unauthorized `pkC`.
2. **Limited-Proxy / Delegatee Unforgeability** (`proxyExp` / `proxyGame`):
   forging a re-signed signature under `pkB` attributed to honest delegatee `pkA` on a fresh
   message `m`, even when the proxy colludes with delegator `B`.

Every bound below is a reduction step conditioned on the proof-built co-CDH target game
(`delegatorCoCdhGame` / `proxyCoCdhGame`), without an adversary efficiency class or inverter
efficiency witness; computational co-CDH security of the pairing group remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_delegatorUnforge_le`,
  `.bfrom_proxyUnforge_le`: concrete `(P, T)`-`BF-ROM` bounds (valid for all `P, q, T : Nat`).
* `Cslib.Crypto.AIROM.SaltedProxyReSig.airom_delegatorUnforge_le_of_coCdh_le`,
  `.airom_delegatorUnforge_le_two_of_coCdh_le`, `.airom_proxyUnforge_le_of_coCdh_le`,
  `.airom_proxyUnforge_le_two_of_coCdh_le`: concrete `(S, T)`-`AI-ROM` bounds (`1 <= P`,
  `0 < slack`).
* `Cslib.Crypto.AIROM.SaltedProxyReSig.rom_delegatorUnforge_le_of_coCdh_le`,
  `.rom_proxyUnforge_le_of_coCdh_le`: junk-free `S = 0` pure-ROM corollaries.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.negligible_airom_delegatorUnforge_of_coCdh_le`,
  `.negligible_airom_proxyUnforge_of_coCdh_le`: sharp `Filter.Eventually` `Negligible` lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedProxyReSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal Probability

/-! ### Concrete `BF-ROM`, `AI-ROM`, and Pure-ROM Bounds -/

section ConcreteBounds

variable {SK PK Salt M X GT State : Type} [AddCommGroup X] [AddCommGroup GT]
  [Fintype SK] [Nonempty SK] [Fintype PK] [DecidableEq PK]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq GT]

private theorem exp_log_two_le_two {S T_exp P : ℕ} {slack : ℝ} (hslack : 0 < slack)
    (hT : 0 < T_exp) (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
  have hT_pos : (0 : ℝ) < (T_exp : ℝ) := by exact_mod_cast hT
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hP, ?_⟩
  calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ))
      ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
    _ = 2 := Real.exp_log two_pos

/-- **BF-ROM Delegator Unforgeability & Non-Transferability Reduction.** Valid unconditionally for
all `P, q, T : Nat` (including `P = 0`, `T = 0`, `q = 0`, and `|Salt| = 1`). -/
public theorem bfrom_delegatorUnforge_le {P q T : ℕ} (G : PrsPairing SK PK X GT)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : DelegatorChallenge PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (DelegatorQuery PK M Salt X State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (delegatorExp G q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) * (Game.succProbability (delegatorCoCdhGame G q T O B) : ℝ) := by
  rw [bfromGame_eq, delegatorExp_eq_saltedFdhExp, ← bfromGame_eq]
  exact bfrom_saltedFdh_le (prsPerm G) O (delegatorToFdhAdv G B)
    (isQueryBounded_delegatorToFdhAdv G hB)

/-- Reduction step (not a standalone security theorem): lifts `bfrom_delegatorUnforge_le` to
`(S, T)`-`AI-ROM` for every `P >= 1` and `slack > 0`, assuming `hInv` on `delegatorCoCdhGame`. -/
public theorem airom_delegatorUnforge_le_of_coCdh_le {S q T P : ℕ} (G : PrsPairing SK PK X GT)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (DelegatorChallenge PK Salt X State)
      (DelegatorQuery PK M Salt X State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (ReSigDomain Salt PK M) X P) (σ : BitString S),
      (Game.succProbability (delegatorCoCdhGame G q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (delegatorGame G q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  rw [delegatorGame_eq_saltedFdhGame]
  exact airom_saltedFdh_le_of_targetInvert_le (prsPerm G) (delegatorToFdhAirom G A)
    (isQueryBounded_delegatorToFdhAirom G hA) hP hslack hInv

/-- Reduction step (not a standalone security theorem): specializes
`airom_delegatorUnforge_le_of_coCdh_le` to `(S + slack) * (q + 1) * (T + 1) <= P`. -/
public theorem airom_delegatorUnforge_le_two_of_coCdh_le {S q T P : ℕ}
    (G : PrsPairing SK PK X GT)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (DelegatorChallenge PK Salt X State)
      (DelegatorQuery PK M Salt X State))
    (hA : A.IsQueryBounded T) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (ReSigDomain Salt PK M) X P) (σ : BitString S),
      (Game.succProbability (delegatorCoCdhGame G q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (delegatorGame G q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) +
          (((q + 1) * T : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  rw [delegatorGame_eq_saltedFdhGame]
  exact airom_saltedFdh_le_two_of_targetInvert_le (prsPerm G) (delegatorToFdhAirom G A)
    (isQueryBounded_delegatorToFdhAirom G hA) hslack hregime hInv

/-- **Pure-ROM Delegator Unforgeability & Non-Transferability (zero advice).** For `S = 0`,
achieves `1 / |X| + ((q + 1) * T) * eps_inv` with no `P` or `slack`. -/
public theorem rom_delegatorUnforge_le_of_coCdh_le {q T : ℕ} (G : PrsPairing SK PK X GT)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X 0 (DelegatorChallenge PK Salt X State)
      (DelegatorQuery PK M Salt X State))
    (hA : A.IsQueryBounded T) {eps_inv : ℝ}
    (hInv : ∀ (v : ReSigDomain Salt PK M → X) (σ : BitString 0),
      (Game.succProbability (delegatorCoCdhGame G q T
        (⟨∅, le_rfl, v⟩ : BitFixingOracle (ReSigDomain Salt PK M) X 0) (A.online σ)) : ℝ) ≤
        eps_inv) :
    (Game.succProbability (delegatorGame G q A) : ℝ) ≤
      1 / (Fintype.card X : ℝ) + (((q + 1) * T : ℕ) : ℝ) * eps_inv := by
  let v : ReSigDomain Salt PK M → X := fun _ => Classical.arbitrary X
  let σ : BitString 0 := fun _ => false
  rw [delegatorGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ]
  have h := bfrom_delegatorUnforge_le (P := 0) (q := q) G ⟨∅, le_rfl, v⟩ (A.online σ)
    (hA.online_bounded σ)
  rw [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hInv v σ) (Nat.cast_nonneg _)))

/-- **BF-ROM Limited-Proxy / Delegatee Unforgeability Reduction.** Valid unconditionally for all
`P, q, T : Nat`: every adaptive proxy adversary (even colluding with delegator `B`) forges a
re-signed signature attributed to honest delegatee `A` with probability at most
`P / |Salt| + 1 / |X| + ((q + 1) * (T + 1)) * Pr[proxyCoCdhGame G q T O B]`. -/
public theorem bfrom_proxyUnforge_le {P q T : ℕ} (G : PrsPairing SK PK X GT)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : ProxyChallenge SK PK Salt X State →
      ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) (ProxyQuery M PK Salt X State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (proxyExp G q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) +
        (((q + 1) * (T + 1) : ℕ) : ℝ) * (Game.succProbability (proxyCoCdhGame G q T O B) : ℝ) := by
  rw [Game.coe_succProbability]
  exact (bfrom_proxyExp_le_saltedFdhExp G q O B).trans <| by
    rw [← Game.coe_succProbability]
    exact bfrom_saltedFdh_le (prsPerm G) O (proxyToFdhAdv G B) (isQueryBounded_proxyToFdhAdv G hB)

/-- Reduction step (not a standalone security theorem): lifts `bfrom_proxyUnforge_le` to
`(S, T)`-`AI-ROM` for every `P >= 1` and `slack > 0`, assuming `hInv` on `proxyCoCdhGame`. -/
public theorem airom_proxyUnforge_le_of_coCdh_le {S q T P : ℕ} (G : PrsPairing SK PK X GT)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (ProxyChallenge SK PK Salt X State)
      (ProxyQuery M PK Salt X State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (ReSigDomain Salt PK M) X P) (σ : BitString S),
      (Game.succProbability (proxyCoCdhGame G q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (proxyGame G q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) +
            (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (proxyExp G q) (fun _ hB => isQueryBounded_proxyExp G hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_proxyUnforge_le G O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hInv O σ) (by positivity)) _)

/-- Reduction step (not a standalone security theorem): specializes
`airom_proxyUnforge_le_of_coCdh_le` to `(S + slack) * ((q + 1) * (T + 1) + 2) <= P`. -/
public theorem airom_proxyUnforge_le_two_of_coCdh_le {S q T P : ℕ} (G : PrsPairing SK PK X GT)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (ProxyChallenge SK PK Salt X State)
      (ProxyQuery M PK Salt X State))
    (hA : A.IsQueryBounded T) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) + 2 : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (ReSigDomain Salt PK M) X P) (σ : BitString S),
      (Game.succProbability (proxyCoCdhGame G q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (proxyGame G q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) +
          (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos _) hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty X›⟩ (fun _ => false))
  exact (airom_proxyUnforge_le_of_coCdh_le G A hA hP hslack hInv).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Pure-ROM Limited-Proxy Unforgeability (zero advice).** For `S = 0`, achieves
`1 / |X| + ((q + 1) * (T + 1)) * eps_inv` with no `P` or `slack`. -/
public theorem rom_proxyUnforge_le_of_coCdh_le {q T : ℕ} (G : PrsPairing SK PK X GT)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X 0 (ProxyChallenge SK PK Salt X State)
      (ProxyQuery M PK Salt X State))
    (hA : A.IsQueryBounded T) {eps_inv : ℝ}
    (hInv : ∀ (v : ReSigDomain Salt PK M → X) (σ : BitString 0),
      (Game.succProbability (proxyCoCdhGame G q T
        (⟨∅, le_rfl, v⟩ : BitFixingOracle (ReSigDomain Salt PK M) X 0) (A.online σ)) : ℝ) ≤
        eps_inv) :
    (Game.succProbability (proxyGame G q A) : ℝ) ≤
      1 / (Fintype.card X : ℝ) + (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_inv := by
  let v : ReSigDomain Salt PK M → X := fun _ => Classical.arbitrary X
  let σ : BitString 0 := fun _ => false
  rw [proxyGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ]
  have h := bfrom_proxyUnforge_le (P := 0) (q := q) G ⟨∅, le_rfl, v⟩ (A.online σ)
    (hA.online_bounded σ)
  rw [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hInv v σ) (Nat.cast_nonneg _)))

end ConcreteBounds

/-! ### Sharp Asymptotic `AI-ROM` Unforgeability Lifts -/

section AsymptoticBounds

private theorem negligible_of_airom_prs_bound {Salt X : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (X n)]
    {S polyQ : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0} {g : ℕ → Game}
    (hpolyQ : PolynomiallyBounded polyQ)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hInv : Negligible eps_inv)
    (hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          1 / (Fintype.card (X n) : ℝ) + (polyQ n : ℝ) * (eps_inv n : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible fun n => Game.succProbability (g n) := by
  let polyD : ℕ → ℕ := fun n => (n + 1) * polyQ n + 1
  have hpolyD : PolynomiallyBounded polyD :=
    ((PolynomiallyBounded.id.add (.const 1)).mul hpolyQ).add (.const 1)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyD n : ℝ) / (2 : ℝ) ^ n + (polyQ n : ℝ) * (eps_inv n : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSalt, hX, hbound] with n hSaltn hXn hb
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSaltn
    have hX' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hXn
    have hPeq : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) =
        (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
      push_cast
      ring
    have hPsplit : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
        (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n := hPeq ▸ by gcongr
    have ht2 : 1 / (Fintype.card (X n) : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hD : (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n =
        (polyD n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyD, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    linarith
  negligible eventually hle

variable {SK PK Salt M X GT State : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (GT n)]
  [∀ n, Fintype (SK n)] [∀ n, Nonempty (SK n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
  [∀ n, DecidableEq (GT n)]

/-- Reduction step (not a standalone security theorem): asymptotic `Negligible` lift for delegator
unforgeability & non-transferability under `Filter.Eventually` hypotheses on `delegatorCoCdhGame`
at `P n = (S n + n + 1) * (q n + 1) * (T n + 1)`. -/
public theorem negligible_airom_delegatorUnforge_of_coCdh_le {S q T : ℕ → ℕ}
    {eps_inv : ℕ → ℝ≥0} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hInv : Negligible eps_inv)
    (G : ∀ n, PrsPairing (SK n) (PK n) (X n) (GT n))
    (A : ∀ n, AIROMAdversary (ReSigDomain (Salt n) (PK n) (M n)) (X n) (S n)
      (DelegatorChallenge (PK n) (Salt n) (X n) (State n))
      (DelegatorQuery (PK n) (M n) (Salt n) (X n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (ReSigDomain (Salt n) (PK n) (M n)) (X n)
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        (Game.succProbability (delegatorCoCdhGame (G n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible fun n => Game.succProbability (delegatorGame (G n) (q n) (A n)) := by
  have heq : (fun n => Game.succProbability (delegatorGame (G n) (q n) (A n))) =
      fun n => Game.succProbability (saltedFdhGame (prsPerm (G n)) (q n)
        (delegatorToFdhAirom (G n) (A n))) :=
    funext fun n => congrArg Game.succProbability (delegatorGame_eq_saltedFdhGame (G n) (q n) (A n))
  rw [heq]
  exact negligible_airom_saltedFdh_of_targetInvert_le hq hT hSaltS hSalt hX hInv
    (fun n => prsPerm (G n)) (fun n => delegatorToFdhAirom (G n) (A n))
    (fun n => isQueryBounded_delegatorToFdhAirom (G n) (hA n)) hInvBound

/-- Reduction step (not a standalone security theorem): asymptotic `Negligible` lift for
limited-proxy / delegatee unforgeability under `Filter.Eventually` hypotheses on `proxyCoCdhGame`
at `P n = (S n + n + 1) * ((q n + 1) * (T n + 1) + 2)`. -/
public theorem negligible_airom_proxyUnforge_of_coCdh_le {S q T : ℕ → ℕ}
    {eps_inv : ℕ → ℝ≥0} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hInv : Negligible eps_inv)
    (G : ∀ n, PrsPairing (SK n) (PK n) (X n) (GT n))
    (A : ∀ n, AIROMAdversary (ReSigDomain (Salt n) (PK n) (M n)) (X n) (S n)
      (ProxyChallenge (SK n) (PK n) (Salt n) (X n) (State n))
      (ProxyQuery (M n) (PK n) (Salt n) (X n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (ReSigDomain (Salt n) (PK n) (M n)) (X n)
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1) + 2)))
        (σ : BitString (S n)),
        (Game.succProbability (proxyCoCdhGame (G n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible fun n => Game.succProbability (proxyGame (G n) (q n) (A n)) := by
  refine negligible_of_airom_prs_bound (Salt := Salt) (X := X) (S := S)
    (polyQ := fun n => (q n + 1) * (T n + 1) + 2)
    (((hq.add (.const 1)).mul (hT.add (.const 1))).add (.const 2)) hSaltS hSalt hX hInv ?_
  filter_upwards [hInvBound] with n hInvn
  have hb := airom_proxyUnforge_le_two_of_coCdh_le (G n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      (((q n + 1) * (T n + 1) + 2 : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * ((q n + 1) * (T n + 1) + 2) : ℕ) : ℝ)) hInvn
  have ht3 : (((q n + 1) * (T n + 1) : ℕ) : ℝ) * (eps_inv n : ℝ) ≤
      (((q n + 1) * (T n + 1) + 2 : ℕ) : ℝ) * (eps_inv n : ℝ) := by
    gcongr
    exact Nat.le_add_right _ 2
  linarith

end AsymptoticBounds

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

/-- Closed `T = 1` concrete `AI-ROM` delegator-unforgeability witness exercising
`((q + 1) * T) * eps_inv > 0` (`Salt = BitString 16`, `X = BitString 8`, `S = 4`, `q = 1`,
`T = 1`, `P = 32`, `eps_inv = 1 / 256`, bound `89 / 1024 < 1`). -/
private example :
    let G := PrsPairing.identity (BitString 8)
    let A : AIROMAdversary (ReSigDomain (BitString 16) Unit (BitString 4)) (BitString 8) 4
        (DelegatorChallenge Unit (BitString 16) (BitString 8) Unit)
        (DelegatorQuery Unit (BitString 4) (BitString 16) (BitString 8) Unit) :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forgeDirect (fun _ => false) ⟨fun _ => false, fun _ => false⟩) }
    (Game.succProbability (delegatorGame G 1 A) : ℝ) ≤ 89 / 1024 := by
  intro G A
  have h := airom_delegatorUnforge_le_two_of_coCdh_le (q := 1) (T := 1) (P := 32)
    (slack := 4) (eps_inv := 1 / 256) G A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ => by
      rw [succProbability_delegatorCoCdhGame_const (hT := Nat.one_pos)
        G O (fun _ => false) (fun _ => false) (fun _ => false)]
      simp [BitString]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hX : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hX, h2pow] at h
  exact le_trans h (by norm_num)

/-- Closed `T = 1` concrete `AI-ROM` limited-proxy unforgeability witness exercising
`((q + 1) * (T + 1)) * eps_inv > 0` via `constProxyForger` (`Salt = BitString 16`,
`X = BitString 8`, `S = 4`, `q = 1`, `T = 1`, `P = 48`, `eps_inv = 1 / 256`, bound `1 / 8`). -/
private example :
    let G := PrsPairing.identity (BitString 8)
    let A : AIROMAdversary (ReSigDomain (BitString 16) Unit (BitString 4)) (BitString 8) 4
        (ProxyChallenge Unit Unit (BitString 16) (BitString 8) Unit)
        (ProxyQuery (BitString 4) Unit (BitString 16) (BitString 8) Unit) :=
      { preprocess := fun _ _ => false
        online := fun _ =>
          constProxyForger (fun _ => false) (fun _ => false) () (fun _ => false) }
    (Game.succProbability (proxyGame G 1 A) : ℝ) ≤ 1 / 8 := by
  intro G A
  have h := airom_proxyUnforge_le_two_of_coCdh_le (q := 1) (T := 1) (P := 48)
    (slack := 4) (eps_inv := 1 / 256) G A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ => by
      rw [succProbability_proxyCoCdhGame_const
        G O (fun _ => false) (fun _ => false) () (fun _ => false)]
      simp [BitString]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hX : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hX, h2pow] at h
  exact le_trans h (by norm_num)

/-- Closed `T = 1` asymptotic non-vacuity witness for `negligible_airom_proxyUnforge_of_coCdh_le`
via `succProbability_proxyCoCdhGame_const` (`Salt n = X n = BitString n`, `S n = n`, `q n = n`,
`T n = 1`, `eps_inv n = 1 / 2 ^ n`). -/
private example :
    let G (n : ℕ) := PrsPairing.identity (BitString n)
    let A (n : ℕ) : AIROMAdversary (ReSigDomain (BitString n) Unit Unit) (BitString n) n
        (ProxyChallenge Unit Unit (BitString n) (BitString n) Unit)
        (ProxyQuery Unit Unit (BitString n) (BitString n) Unit) :=
      { preprocess := fun _ _ => false
        online := fun _ =>
          constProxyForger () (fun _ => false) () (fun _ => false) }
    Negligible fun n => Game.succProbability (proxyGame (G n) n (A n)) := by
  intro G A
  have hSaltS : Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hInv : Negligible fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_proxyUnforge_of_coCdh_le
    (eps_inv := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) (by fun_prop) (by fun_prop) hSaltS
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) hInv G A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ => by
      rw [succProbability_proxyCoCdhGame_const (G n) O () (fun _ => false) () (fun _ => false)]
      simp [BitString])

end Cslib.Crypto.AIROM.SaltedProxyReSig
