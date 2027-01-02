/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Bounds
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Sharp Asymptotic `Negligible` Lifts and Non-Vacuity Witnesses for Salted HIBE

Lifts the concrete `(S, T)`-`AI-ROM` and pure-ROM (`S = 0`) bounds from `Bounds` to sharp
`Filter.Eventually` `Negligible` security statements via `PolyLift.negligible_of_airom_poly`
(without redundant `2 ^ n <= |Salt n|` hypotheses) and `Negligible.sqrt`, and provides closed
`T = 1` concrete (`ZMod 2053` / `ZMod 257`, `L = 2`) and asymptotic (`ZMod (p n)`) non-vacuity
witnesses.

**Scope disclosure (intermediate reduction steps, #25914):** Every positive computational theorem
in this module is conditioned directly on `saltedHibeBDHGame` or `saltedHibeAdaptBDHGame` without
an adversary efficiency class or reduction efficiency certificate; standalone computational BDH
security of salted HIBE remains open.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {F G₁ G₂ Gₜ Salt Id State : ℕ → Type} {L mLen S q T : ℕ → ℕ}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (F n) (G₂ n)] [∀ n, Fintype (G₂ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, Fintype (Gₜ n)]
  [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Id n)] [∀ n, DecidableEq (Id n)]

private theorem poly_hibeExpQueryBound (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q)
    (hT : PolynomiallyBounded T) :
    PolynomiallyBounded fun n => hibeExpQueryBound (L n) (q n) (T n) := by
  unfold hibeExpQueryBound
  fun_prop

private theorem saltedHibeBDHGame_empty_eq {L' mLen' P : ℕ}
    {F' G₁' G₂' Gₜ' Salt' Id' St' Req : Type}
    [Field F'] [Fintype F'] [AddCommGroup G₁'] [Module F' G₁'] [AddCommGroup G₂'] [Module F' G₂']
    [Fintype G₂'] [AddCommGroup Gₜ'] [Module F' Gₜ'] [Fintype Gₜ'] [DecidableEq Gₜ']
    [Fintype Salt'] [Nonempty Salt'] [DecidableEq Salt'] [Fintype Id'] [DecidableEq Id']
    (pair : G₁' →ₗ[F'] G₂' →ₗ[F'] Gₜ') (g₁ : G₁') (g₂ : G₂') (idStar : HibeId L' Id') (q' T' : ℕ)
    (v : SaltedHibeDomain L' Salt' Id' Gₜ' → SaltedHibeRange G₂' mLen')
    (B : SaltedHibeOnline L' Salt' G₁' G₂' Gₜ' Id' St' Req mLen') :
    saltedHibeBDHGame pair g₁ g₂ idStar q' T' ⟨∅, le_rfl, v⟩ B =
      saltedHibeBDHGame pair g₁ g₂ idStar q' T' ⟨∅, Nat.zero_le P, v⟩ B := by
  simp only [saltedHibeBDHGame, saltedHibeBDHGameAt, BitFixingOracle.toPMF_empty_eq_uniformOracle]

private theorem saltedHibeAdaptBDHGame_empty_eq {L' mLen' P : ℕ}
    {F' G₁' G₂' Gₜ' Salt' Id' St' Req : Type}
    [Field F'] [Fintype F'] [AddCommGroup G₁'] [Module F' G₁'] [AddCommGroup G₂'] [Module F' G₂']
    [Fintype G₂'] [AddCommGroup Gₜ'] [Module F' Gₜ'] [Fintype Gₜ'] [DecidableEq Gₜ']
    [Fintype Salt'] [Nonempty Salt'] [DecidableEq Salt'] [Fintype Id'] [Nonempty Id']
    [DecidableEq Id']
    (pair : G₁' →ₗ[F'] G₂' →ₗ[F'] Gₜ') (g₁ : G₁') (g₂ : G₂') (q' T' : ℕ)
    (v : SaltedHibeDomain L' Salt' Id' Gₜ' → SaltedHibeRange G₂' mLen')
    (B : SaltedHibeAdaptOnline L' Salt' G₁' G₂' Gₜ' Id' St' Req mLen') :
    saltedHibeAdaptBDHGame pair g₁ g₂ q' T' ⟨∅, le_rfl, v⟩ B =
      saltedHibeAdaptBDHGame pair g₁ g₂ q' T' ⟨∅, Nat.zero_le P, v⟩ B := by
  simp only [saltedHibeAdaptBDHGame, saltedHibeAdaptBDHGameAt, saltedHibeBDHGameAt,
    BitFixingOracle.toPMF_empty_eq_uniformOracle]

private theorem one_le_poly_budget (d n S' L' q' T' : ℕ) :
    1 ≤ (n + 1) ^ (d + 1) * (S' + n + 1) * hibeExpQueryBound L' q' T' :=
  Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos _) _)
    (Nat.add_pos_right _ (Nat.succ_pos _))) (Nat.succ_pos _))

private theorem airom_zero_eq_step {D R γ α : Type} {S' T' P' : ℕ}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (exp₀ exp₁ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (bdh : ∀ (P : ℕ), BitFixingOracle D R P → (γ → ProbOracleComp (fun _ : D => R) α) → Game)
    (v₀ : D → R) (A : AIROMAdversary D R S' γ α) (hA : A.IsQueryBounded T') (hS0 : S' = 0)
    {eps bound : ℝ}
    (hBdh : ∀ (O : BitFixingOracle D R P') (σ : BitString S'),
      (Game.succProbability (bdh P' O (A.online σ)) : ℝ) ≤ eps)
    (hbdh_eq : ∀ B, bdh 0 ⟨∅, le_rfl, v₀⟩ B = bdh P' ⟨∅, Nat.zero_le P', v₀⟩ B)
    (hzero : ∀ (A0 : AIROMAdversary D R 0 γ α), A0.IsQueryBounded T' →
      (Game.succProbability (bdh 0 ⟨∅, le_rfl, v₀⟩ (A0.online Fin.elim0)) : ℝ) ≤ eps →
      (Game.advantage (airomGame exp₀ A0) (airomGame exp₁ A0) : ℝ) ≤ bound) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) ≤ bound := by
  subst hS0
  exact hzero A hA (by rw [hbdh_eq]; exact hBdh ⟨∅, Nat.zero_le P', v₀⟩ Fin.elim0)

omit [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)] in
private theorem negligible_airom_hibe_of_steps {adv : ℕ → ℝ≥0} {mult : ℕ → ℕ}
    {eps_bdh : ℕ → ℕ → ℝ≥0} {c : ℝ≥0} {P_A : ℕ → Prop} {P_B : ℕ → ℕ → Prop}
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hmult : PolynomiallyBounded mult)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hBdhNeg : ∀ d, Negligible (eps_bdh d))
    (hA : ∀ᶠ n in Filter.atTop, P_A n) (hB : ∀ d, ∀ᶠ n in Filter.atTop, P_B d n)
    (h0 : ∀ d n, P_A n → P_B d n → S n = 0 →
      (adv n : ℝ) ≤ (c : ℝ) * ((mult n : ℝ) * (eps_bdh d n : ℝ)))
    (h1 : ∀ d n, P_A n → P_B d n → 0 < S n →
      (adv n : ℝ) ≤
        (((n + 1) ^ (d + 1) * (S n + n + 1) * hibeExpQueryBound (L n) (q n) (T n) : ℕ) : ℝ) /
          (Fintype.card (Salt n) : ℝ) +
        (c : ℝ) * ((mult n : ℝ) * (eps_bdh d n : ℝ)) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          (hibeExpQueryBound (L n) (q n) (T n) : ℝ) /
          (((n + 1) ^ (d + 1) * (S n + n + 1) * hibeExpQueryBound (L n) (q n) (T n) : ℕ) : ℝ) +
        (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ)))) :
    Negligible adv :=
  negligible_of_airom_poly (S := S) (T_exp := fun n => hibeExpQueryBound (L n) (q n) (T n))
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0))
    (ε := fun d n => (mult n : ℝ≥0) * eps_bdh d n) (c := c)
    (poly_hibeExpQueryBound hL hq hT) (fun _ => Nat.succ_pos _) hSaltS
    (fun d => (hBdhNeg d).polynomiallyBounded_mul hmult)
    (fun d => by
      filter_upwards [hA, hB d] with n hAn hBn hS0
      simpa only [NNReal.coe_mul, NNReal.coe_natCast] using h0 d n hAn hBn hS0)
    (fun d => by
      filter_upwards [hA, hB d] with n hAn hBn hSpos
      simpa only [NNReal.coe_mul, NNReal.coe_natCast] using h1 d n hAn hBn hSpos)

/-- **Sharp Asymptotic `AI-ROM` Selective-ID `IND$-CPA` Lift.** Requires only polynomially bounded
`L`, `q`, `T`, `Negligible (S n / |Salt n|)` (no redundant `2 ^ n <= |Salt n|` assumption), and
negligible `BDH` bounds along the polynomial-factor budget family `P_d(n)`. -/
public theorem negligible_airom_saltedHibeRealRand_of_bdh_le
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {eps_bdh : ℕ → ℕ → ℝ≥0} (hBdhNeg : ∀ d, Negligible (eps_bdh d))
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ n, Function.Bijective fun k : F n => k • g₂ n)
    (idStar : ∀ n, HibeId (L n) (Id n))
    (A : ∀ n, SaltedHibeAdversary (L n) (Salt n) (G₁ n) (G₂ n) (Gₜ n) (Id n) (State n)
      (BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedHibeDomain (L n) (Salt n) (Id n) (Gₜ n))
          (SaltedHibeRange (G₂ n) (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * hibeExpQueryBound (L n) (q n) (T n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedHibeBDHGame (pair n) (g₁ n) (g₂ n) (idStar n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_bdh d n : ℝ)) :
    Negligible fun n => Game.advantage
      (saltedHibeRealGame (pair n) (g₁ n) (idStar n) (q n) (A n))
      (saltedHibeRandGame (pair n) (g₁ n) (idStar n) (q n) (A n)) :=
  negligible_airom_hibe_of_steps (c := 1) (mult := fun n => (q n + 2) * T n)
    hL hq hT (by fun_prop) hSaltS hBdhNeg hA hBdh
    (fun _ n hAn hBdhn hS0 =>
      airom_zero_eq_step _ _ (fun _ O B =>
        saltedHibeBDHGame (pair n) (g₁ n) (g₂ n) (idStar n) (q n) (T n) O B)
        (fun _ => (0, fun _ => false)) (A n) hAn hS0 hBdhn
        (fun B => saltedHibeBDHGame_empty_eq (pair n) (g₁ n) (g₂ n) (idStar n) (q n) (T n) _ B)
        fun A0 hA0 h0 => by
          simpa only [saltedHibeRealGame, saltedHibeRandGame, NNReal.coe_one, one_mul] using
            airom_saltedHibeRealRand_zero_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n) (idStar n)
              A0 hA0 h0)
    (fun d n hAn hBdhn _ => by
      simpa only [NNReal.coe_one, one_mul] using
        airom_saltedHibeRealRand_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n) (idStar n) (A n) hAn
          (one_le_poly_budget d n (S n) (L n) (q n) (T n))
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn)

/-- **Sharp Asymptotic `AI-ROM` Selective-ID Left-vs-Right `IND-CPA` Lift.** -/
public theorem negligible_airom_saltedHibeLR_of_bdh_le
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {eps_bdh : ℕ → ℕ → ℝ≥0} (hBdhNeg : ∀ d, Negligible (eps_bdh d))
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ n, Function.Bijective fun k : F n => k • g₂ n)
    (idStar : ∀ n, HibeId (L n) (Id n))
    (A : ∀ n, SaltedHibeAdversary (L n) (Salt n) (G₁ n) (G₂ n) (Gₜ n) (Id n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedHibeDomain (L n) (Salt n) (Id n) (Gₜ n))
          (SaltedHibeRange (G₂ n) (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * hibeExpQueryBound (L n) (q n) (T n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedHibeBDHGame (pair n) (g₁ n) (g₂ n) (idStar n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_bdh d n : ℝ)) :
    Negligible fun n => Game.advantage
      (saltedHibeLRGame (pair n) (g₁ n) false (idStar n) (q n) (A n))
      (saltedHibeLRGame (pair n) (g₁ n) true (idStar n) (q n) (A n)) :=
  negligible_airom_hibe_of_steps (c := 2) (mult := fun n => (q n + 2) * T n)
    hL hq hT (by fun_prop) hSaltS hBdhNeg hA hBdh
    (fun _ n hAn hBdhn hS0 =>
      airom_zero_eq_step _ _ (fun _ O B =>
        saltedHibeBDHGame (pair n) (g₁ n) (g₂ n) (idStar n) (q n) (T n) O B)
        (fun _ => (0, fun _ => false)) (A n) hAn hS0 hBdhn
        (fun B => saltedHibeBDHGame_empty_eq (pair n) (g₁ n) (g₂ n) (idStar n) (q n) (T n) _ B)
        fun A0 hA0 h0 => by
          simpa only [saltedHibeLRGame, NNReal.coe_ofNat, mul_assoc] using
            airom_saltedHibeLR_zero_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n) (idStar n)
              A0 hA0 h0)
    (fun d n hAn hBdhn _ => by
      simpa only [NNReal.coe_ofNat, mul_assoc] using
        airom_saltedHibeLR_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n) (idStar n) (A n) hAn
          (one_le_poly_budget d n (S n) (L n) (q n) (T n))
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn)

/-- **Unconditional Zero-Query (`T = 0`) Square-Root `Negligible` Lift** via
`airom_saltedHibeRealRand_sqrt_le_of_bdh_le` and `Negligible.sqrt`, with no `BDH` hypothesis and
no `2 ^ n <= |Salt n|` assumption. -/
public theorem negligible_airom_saltedHibeRealRand_zero_query
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q)
    (hSalt : Negligible fun n => ((S n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ n, Function.Bijective fun k : F n => k • g₂ n)
    (idStar : ∀ n, HibeId (L n) (Id n))
    (A : ∀ n, SaltedHibeAdversary (L n) (Salt n) (G₁ n) (G₂ n) (Gₜ n) (Id n) (State n)
      (BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded 0) :
    Negligible fun n => Game.advantage
      (saltedHibeRealGame (pair n) (g₁ n) (idStar n) (q n) (A n))
      (saltedHibeRandGame (pair n) (g₁ n) (idStar n) (q n) (A n)) := by
  have hTexp : PolynomiallyBounded fun n => hibeExpQueryBound (L n) (q n) 0 :=
    poly_hibeExpQueryBound hL hq (PolynomiallyBounded.const 0)
  have hrad : Negligible fun n =>
      (hibeExpQueryBound (L n) (q n) 0 : ℝ≥0) *
        (((S n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) :=
    hSalt.polynomiallyBounded_mul hTexp
  have hsqrt : Negligible fun n =>
      3 * NNReal.sqrt ((hibeExpQueryBound (L n) (q n) 0 : ℝ≥0) *
        (((S n + (n + 1) : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))) :=
    hrad.sqrt.polynomiallyBounded_mul (PolynomiallyBounded.const 3)
  have hinv2 : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by negligible
  refine negligible_of_eventually_le (hsqrt.add (hSalt.add hinv2)) ?_
  filter_upwards [hA] with n hAn
  have h := airom_saltedHibeRealRand_sqrt_le_of_bdh_le (q := q n) (eps_bdh := 0) (pair n) (g₁ n)
    (g₂ n) (hg₂ n) (idStar n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun _ _ _ _ =>
    by simp [Game.succProbability]
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1le : (1 : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
      ((S n + (n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
    gcongr
    exact_mod_cast Nat.le_add_left 1 (S n + n)
  have hradEq : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (hibeExpQueryBound (L n) (q n) 0 : ℝ) /
      (Fintype.card (Salt n) : ℝ) =
      (hibeExpQueryBound (L n) (q n) 0 : ℝ) *
        (((S n + (n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
    push_cast
    ring
  rw [hradEq, mul_zero, add_zero, Real.rpow_neg zero_le_two, Real.rpow_natCast] at h
  rw [← NNReal.coe_le_coe]
  have hsqrtEq (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt]
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_inv,
    NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast, hsqrtEq]
  have hsqle := mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg
    ((hibeExpQueryBound (L n) (q n) 0 : ℝ) *
      (((S n + (n + 1) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ))))
  linarith

variable [∀ n, Nonempty (Id n)]

/-- **Sharp Asymptotic `AI-ROM` Adaptive-ID `IND$-CPA` Lift.** -/
public theorem negligible_airom_saltedHibeAdaptRealRand_of_bdh_le
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hId : PolynomiallyBounded fun n => Fintype.card (HibeId (L n) (Id n)))
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {eps_bdh : ℕ → ℕ → ℝ≥0} (hBdhNeg : ∀ d, Negligible (eps_bdh d))
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ n, Function.Bijective fun k : F n => k • g₂ n)
    (A : ∀ n, SaltedHibeAdaptAdversary (L n) (Salt n) (G₁ n) (G₂ n) (Gₜ n) (Id n) (State n)
      (BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedHibeDomain (L n) (Salt n) (Id n) (Gₜ n))
          (SaltedHibeRange (G₂ n) (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * hibeExpQueryBound (L n) (q n) (T n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedHibeAdaptBDHGame (pair n) (g₁ n) (g₂ n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_bdh d n : ℝ)) :
    Negligible fun n => Game.advantage
      (saltedHibeAdaptRealGame (pair n) (g₁ n) (q n) (A n))
      (saltedHibeAdaptRandGame (pair n) (g₁ n) (q n) (A n)) :=
  negligible_airom_hibe_of_steps (c := 1)
    (mult := fun n => Fintype.card (HibeId (L n) (Id n)) * ((q n + 2) * T n))
    hL hq hT (by fun_prop) hSaltS hBdhNeg hA hBdh
    (fun _ n hAn hBdhn hS0 =>
      airom_zero_eq_step _ _ (fun _ O B =>
        saltedHibeAdaptBDHGame (pair n) (g₁ n) (g₂ n) (q n) (T n) O B)
        (fun _ => (0, fun _ => false)) (A n) hAn hS0 hBdhn
        (fun B => saltedHibeAdaptBDHGame_empty_eq (pair n) (g₁ n) (g₂ n) (q n) (T n) _ B)
        fun A0 hA0 h0 => by
          simpa only [saltedHibeAdaptRealGame, saltedHibeAdaptRandGame, NNReal.coe_one,
            one_mul] using
            airom_saltedHibeAdaptRealRand_zero_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n)
              A0 hA0 h0)
    (fun d n hAn hBdhn _ => by
      simpa only [NNReal.coe_one, one_mul] using
        airom_saltedHibeAdaptRealRand_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n) (A n) hAn
          (one_le_poly_budget d n (S n) (L n) (q n) (T n))
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn)

/-- **Sharp Asymptotic `AI-ROM` Adaptive-ID Left-vs-Right `IND-CPA` Lift.** -/
public theorem negligible_airom_saltedHibeAdaptLR_of_bdh_le
    (hL : PolynomiallyBounded L) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hId : PolynomiallyBounded fun n => Fintype.card (HibeId (L n) (Id n)))
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {eps_bdh : ℕ → ℕ → ℝ≥0} (hBdhNeg : ∀ d, Negligible (eps_bdh d))
    (pair : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (hg₂ : ∀ n, Function.Bijective fun k : F n => k • g₂ n)
    (A : ∀ n, SaltedHibeAdaptAdversary (L n) (Salt n) (G₁ n) (G₂ n) (Gₜ n) (Id n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hBdh : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedHibeDomain (L n) (Salt n) (Id n) (Gₜ n))
          (SaltedHibeRange (G₂ n) (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * hibeExpQueryBound (L n) (q n) (T n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedHibeAdaptBDHGame (pair n) (g₁ n) (g₂ n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_bdh d n : ℝ)) :
    Negligible fun n => Game.advantage
      (saltedHibeAdaptLRGame (pair n) (g₁ n) false (q n) (A n))
      (saltedHibeAdaptLRGame (pair n) (g₁ n) true (q n) (A n)) :=
  negligible_airom_hibe_of_steps (c := 2)
    (mult := fun n => Fintype.card (HibeId (L n) (Id n)) * ((q n + 2) * T n))
    hL hq hT (by fun_prop) hSaltS hBdhNeg hA hBdh
    (fun _ n hAn hBdhn hS0 =>
      airom_zero_eq_step _ _ (fun _ O B =>
        saltedHibeAdaptBDHGame (pair n) (g₁ n) (g₂ n) (q n) (T n) O B)
        (fun _ => (0, fun _ => false)) (A n) hAn hS0 hBdhn
        (fun B => saltedHibeAdaptBDHGame_empty_eq (pair n) (g₁ n) (g₂ n) (q n) (T n) _ B)
        fun A0 hA0 h0 => by
          simpa only [saltedHibeAdaptLRGame, NNReal.coe_ofNat, mul_assoc] using
            airom_saltedHibeAdaptLR_zero_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n) A0 hA0 h0)
    (fun d n hAn hBdhn _ => by
      simpa only [NNReal.coe_ofNat, mul_assoc] using
        airom_saltedHibeAdaptLR_le_of_bdh_le (pair n) (g₁ n) (g₂ n) (hg₂ n) (A n) hAn
          (one_le_poly_budget d n (S n) (L n) (q n) (T n))
          (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hBdhn)

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  simp [smul_eq_mul]

private theorem prob_mul_triple_eq_one_le (p : ℕ) [Fact p.Prime] :
    Pr[(PMF.uniformOfFintype (ZMod p)).bind fun a_sk =>
      (PMF.uniformOfFintype (ZMod p)).bind fun b =>
        (PMF.uniformOfFintype (ZMod p)).map fun c =>
          decide ((1 : ZMod p) = (a_sk * b * c) • LinearMap.mul (ZMod p) (ZMod p) 1 1)] ≤
      (p : ℝ)⁻¹ := by
  have hinner (a_sk b : ZMod p) :
      Pr[(PMF.uniformOfFintype (ZMod p)).map fun c =>
        decide ((1 : ZMod p) = (a_sk * b * c) • LinearMap.mul (ZMod p) (ZMod p) 1 1)] ≤
        (p : ℝ)⁻¹ := by
    rw [PMF.map, Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card p]
    dsimp only [Function.comp_def]
    by_cases hab : a_sk * b = 0
    · have hsum : ∑ c : ZMod p, (PMF.pure (decide ((1 : ZMod p) =
          (a_sk * b * c) • LinearMap.mul (ZMod p) (ZMod p) 1 1)) true).toReal = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [hab]
      rw [hsum, zero_div]
      positivity
    · have hsum : ∑ c : ZMod p, (PMF.pure (decide ((1 : ZMod p) =
          (a_sk * b * c) • LinearMap.mul (ZMod p) (ZMod p) 1 1)) true).toReal = 1 := by
        rw [Finset.sum_eq_single (a_sk * b)⁻¹]
        · simp only [LinearMap.mul_apply', smul_eq_mul, mul_one, mul_inv_cancel₀ hab,
            decide_true, PMF.pure_apply_self, ENNReal.toReal_one]
        · intro c _ hne
          have hneq : (1 : ZMod p) ≠ a_sk * b * c := fun heq => hne <| by
            have h := congrArg ((a_sk * b)⁻¹ * ·) heq.symm
            rw [← mul_assoc, inv_mul_cancel₀ hab, one_mul, mul_one] at h
            exact h
          simp [hneq]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum, one_div]
  have hmid (a_sk : ZMod p) :
      Pr[(PMF.uniformOfFintype (ZMod p)).bind fun b =>
        (PMF.uniformOfFintype (ZMod p)).map fun c =>
          decide ((1 : ZMod p) = (a_sk * b * c) • LinearMap.mul (ZMod p) (ZMod p) 1 1)] ≤
        (p : ℝ)⁻¹ := by
    rw [Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hinner a_sk b) ENNReal.toReal_nonneg).trans_eq ?_
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun a_sk _ =>
    mul_le_mul_of_nonneg_left (hmid a_sk) ENNReal.toReal_nonneg).trans_eq ?_
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem inv_mul_prob_triple_le (n p : ℕ) [Fact p.Prime] (hp : 2 ^ n ≤ p) :
    (((n + 2) * 1 : ℕ) : ℝ)⁻¹ *
      Pr[(PMF.uniformOfFintype (ZMod p)).bind fun a_sk =>
        (PMF.uniformOfFintype (ZMod p)).bind fun b =>
          (PMF.uniformOfFintype (ZMod p)).map fun c =>
            decide ((1 : ZMod p) = (a_sk * b * c) • LinearMap.mul (ZMod p) (ZMod p) 1 1)] ≤
      ((1 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ) := by
  have h1 : (((n + 2) * 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ (n + 2) * 1))
  have h2 : (p : ℝ)⁻¹ ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hp)
  calc (((n + 2) * 1 : ℕ) : ℝ)⁻¹ * _
      ≤ 1 * (p : ℝ)⁻¹ :=
        mul_le_mul h1 (prob_mul_triple_eq_one_le p) ENNReal.toReal_nonneg zero_le_one
    _ ≤ ((1 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ) := by simpa using h2

private theorem neg_n_div_card_bitString :
    Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
  have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
      (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
  negligible using hle

private theorem neg_inv_two_pow : Negligible fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
  negligible using hle

/-- Closed `T = 1` concrete selective-ID `AI-ROM` non-vacuity witness on depth-`2` `ZMod 2053`
(`S = 4`, `q = 1`, `T = 1`, `P = 1024 < 2053`, `slack = 4`, `Salt = BitString 16`, `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 2053) := ⟨by norm_num⟩
    let idStar : HibeId 2 (Fin 2) := HibeId.ofRoot 2 0
    let A : SaltedHibeAdversary 2 (BitString 16) (ZMod 2053) (ZMod 2053) (ZMod 2053) (Fin 2) Unit
        (BitString 1) 1 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod 2053)) >>= fun _ => pure (.halt false) }
    (Game.advantage
      (saltedHibeRealGame (LinearMap.mul (ZMod 2053) (ZMod 2053)) (1 : ZMod 2053) idStar 1 A)
      (saltedHibeRandGame (LinearMap.mul (ZMod 2053) (ZMod 2053)) (1 : ZMod 2053) idStar 1 A) :
      ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 2053) := ⟨by norm_num⟩
  intro idStar A
  have h := airom_saltedHibeRealRand_le_of_bdh_le (S := 4) (q := 1) (T := 1) (P := 1024)
    (slack := 4) (eps_bdh := ((3 : ℝ)⁻¹ * (2053 : ℝ)⁻¹))
    (LinearMap.mul (ZMod 2053) (ZMod 2053)) (1 : ZMod 2053) (1 : ZMod 2053)
    (bijective_smul_one_zmod 2053) idStar A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      ((IsQueryBounded.query (c.salt, Sum.inr (1 : ZMod 2053))).bind (m := 0) fun _ =>
        .pure _ 0).mono le_rfl)
    (by norm_num) (by norm_num) fun O σ => by
      rw [succProbability_saltedHibeBDHGame_singleQuery Nat.one_pos]
      have h0 : (0 : ℝ) ≤ (((1 + 2) * 1 : ℕ) : ℝ)⁻¹ := by norm_num
      simpa using mul_le_mul_of_nonneg_left (prob_mul_triple_eq_one_le 2053) h0
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnum : (1024 : ℝ) / (2 ^ 16 : ℝ) + ((1 + 2) * 1 : ℕ) * ((3 : ℝ)⁻¹ * (2053 : ℝ)⁻¹) +
      2 * Real.log 2 * ((4 : ℝ) + 4) * (hibeExpQueryBound 2 1 1 : ℝ) / (1024 : ℝ) + 1 / 16 <
      1 / 4 := by
    dsimp only [hibeExpQueryBound]
    push_cast
    linarith
  rw [hSalt, h2pow] at h
  exact lt_of_le_of_lt (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h) hnum

/-- Closed `T = 1` concrete pure-ROM (`S = 0`) selective-ID witness on depth-`2` `ZMod 257`
(`q = 1`, `T = 1`, proving `<= 1 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let idStar : HibeId 2 (Fin 2) := HibeId.ofRoot 2 0
    let A : SaltedHibeAdversary 2 (BitString 8) (ZMod 257) (ZMod 257) (ZMod 257) (Fin 2) Unit
        (BitString 1) 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c =>
          ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod 257)) >>= fun _ => pure (.halt false) }
    (Game.advantage
      (saltedHibeRealGame (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) idStar 1 A)
      (saltedHibeRandGame (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) idStar 1 A) : ℝ) ≤
      1 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro idStar A
  have h := airom_saltedHibeRealRand_zero_le_of_bdh_le (q := 1) (T := 1)
    (eps_bdh := ((3 : ℝ)⁻¹ * (257 : ℝ)⁻¹))
    (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) (1 : ZMod 257)
    (bijective_smul_one_zmod 257) idStar A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      ((IsQueryBounded.query (c.salt, Sum.inr (1 : ZMod 257))).bind (m := 0) fun _ =>
        .pure _ 0).mono le_rfl) (by
      rw [succProbability_saltedHibeBDHGame_singleQuery Nat.one_pos]
      have h0 : (0 : ℝ) ≤ (((1 + 2) * 1 : ℕ) : ℝ)⁻¹ := by norm_num
      simpa using mul_le_mul_of_nonneg_left (prob_mul_triple_eq_one_le 257) h0)
  linarith

/-- Closed `T = 1` asymptotic selective-ID `Negligible` non-vacuity witness on a prime-order family
`ZMod (p n)` (`2 ^ n <= p n`, `L n = 2`, `Id n = Fin 2`, `Salt n = BitString n`, `S n = n`,
`q n = n`, `T n = 1`). -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 2 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 2 (2 ^ n)))).2⟩
    let idStar : HibeId 2 (Fin 2) := HibeId.ofRoot 2 0
    let A (n : ℕ) : SaltedHibeAdversary 2 (BitString n) (ZMod (p n)) (ZMod (p n)) (ZMod (p n))
        (Fin 2) Unit (BitString 1) 1 n :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod (p n))) >>= fun _ => pure (.halt false) }
    Negligible fun n => Game.advantage
      (saltedHibeRealGame (LinearMap.mul (ZMod (p n)) (ZMod (p n))) (1 : ZMod (p n)) idStar n
        (A n))
      (saltedHibeRandGame (LinearMap.mul (ZMod (p n)) (ZMod (p n))) (1 : ZMod (p n)) idStar n
        (A n)) := by
  intro p idStar A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 2 (2 ^ n)))).2⟩
  refine negligible_airom_saltedHibeRealRand_of_bdh_le
    (eps_bdh := fun _ n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n)
    (PolynomiallyBounded.const 2) PolynomiallyBounded.id (PolynomiallyBounded.const 1)
    neg_n_div_card_bitString (fun _ => neg_inv_two_pow)
    (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n)))
    (fun _ => (1 : ZMod _)) (fun _ => (1 : ZMod _)) (fun n => bijective_smul_one_zmod (p n))
    (fun _ => idStar) A
    (.of_forall fun n => AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      ((IsQueryBounded.query (c.salt, Sum.inr (1 : ZMod (p n)))).bind (m := 0) fun _ =>
        .pure _ 0).mono le_rfl)
    fun _ => .of_forall fun n O _ => by
      rw [succProbability_saltedHibeBDHGame_singleQuery Nat.one_pos]
      exact inv_mul_prob_triple_le n (p n) ((le_max_right 2 (2 ^ n)).trans
        (Classical.choose_spec (Nat.exists_infinite_primes (max 2 (2 ^ n)))).1)

/-- Closed `T = 1` asymptotic adaptive-ID `Negligible` non-vacuity witness on the same prime-order
family `ZMod (p n)`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 2 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 2 (2 ^ n)))).2⟩
    let A (n : ℕ) : SaltedHibeAdaptAdversary 2 (BitString n) (ZMod (p n)) (ZMod (p n)) (ZMod (p n))
        (Fin 2) Unit (BitString 1) 1 n :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod (p n))) >>= fun _ => pure (.halt false) }
    Negligible fun n => Game.advantage
      (saltedHibeAdaptRealGame (LinearMap.mul (ZMod (p n)) (ZMod (p n))) (1 : ZMod (p n)) n (A n))
      (saltedHibeAdaptRandGame (LinearMap.mul (ZMod (p n)) (ZMod (p n))) (1 : ZMod (p n)) n
        (A n)) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 2 (2 ^ n)))).2⟩
  refine negligible_airom_saltedHibeAdaptRealRand_of_bdh_le
    (eps_bdh := fun _ n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n)
    (PolynomiallyBounded.const 2) PolynomiallyBounded.id (PolynomiallyBounded.const 1)
    (PolynomiallyBounded.const _) neg_n_div_card_bitString (fun _ => neg_inv_two_pow)
    (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n)))
    (fun _ => (1 : ZMod _)) (fun _ => (1 : ZMod _)) (fun n => bijective_smul_one_zmod (p n)) A
    (.of_forall fun n => AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      ((IsQueryBounded.query (c.salt, Sum.inr (1 : ZMod (p n)))).bind (m := 0) fun _ =>
        .pure _ 0).mono le_rfl)
    fun _ => .of_forall fun n O _ => by
      rw [succProbability_saltedHibeAdaptBDHGame_singleQuery Nat.one_pos]
      exact inv_mul_prob_triple_le n (p n) ((le_max_right 2 (2 ^ n)).trans
        (Classical.choose_spec (Nat.exists_infinite_primes (max 2 (2 ^ n)))).1)

end Cslib.Crypto.AIROM.SaltedHIBE
