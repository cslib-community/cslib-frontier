/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted Full-Domain Hash

Lifts the `(P, T)`-`BF-ROM` Bellare-Rogaway reductions in
`CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction` through the bit-fixing presampling engine
(`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`) to concrete `(S, T)`-`AI-ROM` bounds and sharp
asymptotic `Negligible` corollaries for both adaptive `EUF-CMA` and key-only `EUF-KOA` salted FDH.

## Main results

* `Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdh_le`,
  `Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdh_le_two`: concrete `(S, T)`-`AI-ROM` EUF-CMA bounds
  reducing forgery to `saltedFdhTargetInvertGame`.
* `Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdhKoa_le`,
  `Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdhKoa_le_two`: concrete `(S, T)`-`AI-ROM` EUF-KOA
  bounds reducing forgery to `saltedFdhKoaTargetInvertGame`.
* `Cslib.Crypto.AIROM.SaltedFDH.negligible_airom_saltedFdh`,
  `Cslib.Crypto.AIROM.SaltedFDH.negligible_airom_saltedFdhKoa`: sharp asymptotic `Negligible`
  corollaries using `Filter.Eventually` hypotheses.
-/

namespace Cslib.Crypto.AIROM.SaltedFDH

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` EUF-CMA and EUF-KOA Bounds -/

section ConcreteAIROM

variable {PK Salt M X State : Type}
  [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]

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

/-- **AI-ROM Salted FDH EUF-CMA Bound.** Lifts `bfrom_saltedFdh_le` via bit-fixing presampling:
whenever every `(P, T)`-`BF-ROM` Bellare-Rogaway target-inversion simulation of `A.online advice`
succeeds with probability at most `eps_inv`, the `(S, T)`-`AI-ROM` EUF-CMA forgery probability is
at most `exp(log 2 * (S + slack) * (q + 1) * (T + 1) / P) * (P / |Salt| + 1 / |X| + (q + 1) * T *
eps_inv) + 2 ^ (-slack)`. -/
public theorem airom_saltedFdh_le {S q T P : ℕ} (f : PK → X ≃ X)
    (A : AIROMAdversary (Salt × M) X S (SaltedFdhChallenge PK Salt X State)
      (SaltedFdhQuery M Salt X State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (Salt × M) X P) (σ : BitString S),
      (Game.succProbability (saltedFdhTargetInvertGame (fun pk => f pk) q T O (A.online σ)) : ℝ) ≤
        eps_inv) :
    (Game.succProbability (saltedFdhGame f q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card X : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedFdhExp f q) (fun _ hB => isQueryBounded_saltedFdhExp f hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedFdh_le f O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hInv O σ) (by positivity)) _)

/-- **AI-ROM Salted FDH EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 1) <= P`.** -/
public theorem airom_saltedFdh_le_two {S q T P : ℕ} (f : PK → X ≃ X)
    (A : AIROMAdversary (Salt × M) X S (SaltedFdhChallenge PK Salt X State)
      (SaltedFdhQuery M Salt X State))
    (hA : A.IsQueryBounded T) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (Salt × M) X P) (σ : BitString S),
      (Game.succProbability (saltedFdhTargetInvertGame (fun pk => f pk) q T O (A.online σ)) : ℝ) ≤
        eps_inv) :
    (Game.succProbability (saltedFdhGame f q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card X : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T))
    hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty X›⟩ (fun _ => false))
  exact (airom_saltedFdh_le f A hA hP hslack hInv).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **AI-ROM Salted FDH Key-Only (`EUF-KOA`) Bound.** -/
public theorem airom_saltedFdhKoa_le {S T P : ℕ} (f : PK → X ≃ X)
    (A : AIROMAdversary (Salt × M) X S (PK × Salt) (M × SaltedFdhSig Salt X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (Salt × M) X P) (σ : BitString S),
      (Game.succProbability (saltedFdhKoaTargetInvertGame (fun pk => f pk) T O (A.online σ)) : ℝ) ≤
        eps_inv) :
    (Game.succProbability (saltedFdhKoaGame f A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) + (T : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedFdhKoaExp f) (fun _ hB => isQueryBounded_saltedFdhKoaExp f hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedFdhKoa_le f O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hInv O σ) (by positivity)) _)

/-- **AI-ROM Salted FDH Key-Only (`EUF-KOA`) Bound in the Standard Regime
`(S + slack) * (T + 1) <= P`.** -/
public theorem airom_saltedFdhKoa_le_two {S T P : ℕ} (f : PK → X ≃ X)
    (A : AIROMAdversary (Salt × M) X S (PK × Salt) (M × SaltedFdhSig Salt X))
    (hA : A.IsQueryBounded T) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (Salt × M) X P) (σ : BitString S),
      (Game.succProbability (saltedFdhKoaTargetInvertGame (fun pk => f pk) T O (A.online σ)) : ℝ) ≤
        eps_inv) :
    (Game.succProbability (saltedFdhKoaGame f A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card X : ℝ) + (T : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos T) hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty X›⟩ (fun _ => false))
  exact (airom_saltedFdhKoa_le f A hA hP hslack hInv).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

end ConcreteAIROM

/-! ### Sharp Asymptotic `AI-ROM` Security -/

section Asymptotic

private theorem negligible_of_airom_fdh_bound {Salt X : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (X n)]
    {S polyQ : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0} {g : ℕ → Game}
    (hpolyQ : PolynomiallyBounded polyQ)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hInv : Negligible eps_inv)
    (hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          1 / (Fintype.card (X n) : ℝ) + (polyQ n : ℝ) * (eps_inv n : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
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

variable {PK Salt M X State : ℕ → Type}
  [∀ n, Fintype (PK n)] [∀ n, Nonempty (PK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]

/-- **Asymptotic `AI-ROM` Salted FDH EUF-CMA Security.** For polynomially bounded signing queries
`q` and per-round RO queries `T`, advice `S` with negligible `S n / |Salt n|`, eventually
`2 ^ n <= |Salt n|` and `2 ^ n <= |X n|`, and a negligible upper bound `eps_inv` on the
trapdoor-free Bellare-Rogaway target-inversion probability at
`P n = (S n + n + 1) * (q n + 1) * (T n + 1)`, every `(S n, T n)`-`AI-ROM` adversary family has
negligible EUF-CMA forgery probability. -/
public theorem negligible_airom_saltedFdh {S q T : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hInv : Negligible eps_inv)
    (f : ∀ n, PK n → X n ≃ X n)
    (A : ∀ n, AIROMAdversary (Salt n × M n) (X n) (S n)
      (SaltedFdhChallenge (PK n) (Salt n) (X n) (State n))
      (SaltedFdhQuery (M n) (Salt n) (X n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × M n) (X n) ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        (Game.succProbability (saltedFdhTargetInvertGame (fun pk => f n pk) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible (fun n => Game.succProbability (saltedFdhGame (f n) (q n) (A n))) := by
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := X) (S := S)
    (polyQ := fun n => (q n + 1) * (T n + 1)) ((hq.add (.const 1)).mul (hT.add (.const 1)))
    hSaltS hSalt hX hInv ?_
  filter_upwards [hInvBound] with n hInvn
  have hb := airom_saltedFdh_le_two (f n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ)) hInvn
  have ht3 : (((q n + 1) * T n : ℕ) : ℝ) * (eps_inv n : ℝ) ≤
      (((q n + 1) * (T n + 1) : ℕ) : ℝ) * (eps_inv n : ℝ) := by
    gcongr
    exact Nat.le_succ _
  linarith

/-- **Asymptotic `AI-ROM` Salted FDH Key-Only (`EUF-KOA`) Security.** -/
public theorem negligible_airom_saltedFdhKoa {S T : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hInv : Negligible eps_inv)
    (f : ∀ n, PK n → X n ≃ X n)
    (A : ∀ n, AIROMAdversary (Salt n × M n) (X n) (S n) (PK n × Salt n)
      (M n × SaltedFdhSig (Salt n) (X n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × M n) (X n) ((S n + (n + 1)) * (T n + 1)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedFdhKoaTargetInvertGame (fun pk => f n pk) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible (fun n => Game.succProbability (saltedFdhKoaGame (f n) (A n))) := by
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := X) (S := S)
    (polyQ := fun n => T n + 1) (hT.add (.const 1)) hSaltS hSalt hX hInv ?_
  filter_upwards [hInvBound] with n hInvn
  have hb := airom_saltedFdhKoa_le_two (f n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ)) hInvn
  have ht3 : (T n : ℝ) * (eps_inv n : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) * (eps_inv n : ℝ) := by
    gcongr
    exact Nat.le_succ _
  linarith

/-! ### Closed Non-Vacuity Witnesses -/

/-- Canonical `n`-bit EUF-CMA non-vacuity witness (`Salt n = X n = BitString n`, polynomial advice
`S n = n`, zero online RO queries `T n = 0` so `eps_inv = 0`). -/
private example {PK M State : ℕ → Type}
    [∀ n, Fintype (PK n)] [∀ n, Nonempty (PK n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    (f : ∀ n, PK n → BitString n ≃ BitString n)
    (A : ∀ n, AIROMAdversary (BitString n × M n) (BitString n) n
      (SaltedFdhChallenge (PK n) (BitString n) (BitString n) (State n))
      (SaltedFdhQuery (M n) (BitString n) (BitString n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.succProbability (saltedFdhGame (f n) n (A n))) := by
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  refine negligible_airom_saltedFdh (eps_inv := fun _ => 0) (by fun_prop) (by fun_prop) hSaltS
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString])
    (by simp) f A hA (.of_forall fun n O σ => by simp [Game.succProbability])

/-- Large-advice `S n <= 2 ^ n` EUF-CMA non-vacuity witness (`Salt n = BitString (2 * n)`,
`X n = BitString n`). -/
private example {PK M State : ℕ → Type}
    [∀ n, Fintype (PK n)] [∀ n, Nonempty (PK n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {S : ℕ → ℕ} (hS : ∀ n, S n ≤ 2 ^ n)
    (f : ∀ n, PK n → BitString n ≃ BitString n)
    (A : ∀ n, AIROMAdversary (BitString (2 * n) × M n) (BitString n) (S n)
      (SaltedFdhChallenge (PK n) (BitString (2 * n)) (BitString n) (State n))
      (SaltedFdhQuery (M n) (BitString (2 * n)) (BitString n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.succProbability (saltedFdhGame (f n) 1 (A n))) := by
  have hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (BitString (2 * n)) : ℝ≥0)) := by
    have hle : ∀ n, (S n : ℝ≥0) / (Fintype.card (BitString (2 * n)) : ℝ≥0) ≤
        (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      have hcard : (Fintype.card (BitString (2 * n)) : ℝ≥0) = (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n := by
        simp [BitString, two_mul, pow_add]
      rw [hcard, ← div_div, div_le_div_iff_of_pos_right (by positivity)]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hS n)
    negligible using hle
  refine negligible_airom_saltedFdh (eps_inv := fun _ => 0) (by fun_prop) (by fun_prop) hSaltS
    (.of_forall fun n => by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
    (.of_forall fun n => by simp [BitString]) (by simp) f A hA
    (.of_forall fun n O σ => by simp [Game.succProbability])

/-- Concrete `BF-ROM` non-vacuity witness on `BitString 8` with `P = 4`, `q = 2`, `T = 0`. -/
private example :
    let O : BitFixingOracle (BitString 8 × BitString 4) (BitString 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let f : Unit → BitString 8 ≃ BitString 8 := fun _ => Equiv.refl _
    let B : SaltedFdhChallenge Unit (BitString 8) (BitString 8) Unit →
        ProbOracleComp (fun _ : BitString 8 × BitString 4 => BitString 8)
          (SaltedFdhQuery (BitString 4) (BitString 8) (BitString 8) Unit) :=
      fun c => pure (.forge (fun _ => false) ⟨c.salt, fun _ => false⟩)
    (Game.succProbability (bfromGame O (saltedFdhExp f 2) B) : ℝ) ≤ 5 / 256 := by
  intro O f B
  refine (bfrom_saltedFdh_le (q := 2) (T := 0) f O B fun _ => .pure _ 0).trans_eq ?_
  simp [BitString]
  norm_num

end Asymptotic

end Cslib.Crypto.AIROM.SaltedFDH
