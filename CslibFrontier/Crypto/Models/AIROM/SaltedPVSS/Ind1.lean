/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Ind1Reduction
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` IND1-Secrecy Bounds for Salted PVSS

Lifts the `(P, T)`-`BF-ROM` IND1-secrecy reduction `bfrom_saltedPvssInd1_le` in
`CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Ind1Reduction` through
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` to concrete `(S, T)`-`AI-ROM` bounds, a
single-balanced-budget square-root bound at `saltedPvssInd1BalancedBudget`, a junk-free zero-loss
`S = 0` pure-ROM corollary, and a sharp `Filter.Eventually` `Negligible` reduction step at the
single balanced budget `P*(n)`.

**Scope disclosure (intermediate reduction steps; see #25914):** These theorems fall short of
standalone computational DDH IND1-secrecy. Every `AI-ROM` theorem assumes `hDdh` / `hDdhBound`
directly on the proof-built DDH target games `saltedPvssDDHRealGame` / `saltedPvssDDHRandGame`
against a computationally unbounded `AIROMAdversary`, without an adversary efficiency class or
reduction efficiency certificate (tracked as the open computational-efficiency gap in #25914).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssInd1BalancedBudget`: single balanced bit-fixing budget
  `P* = max 1 (ceil (sqrt ((S + slack) * (T + 1) * |Salt| * q ^ |Party|)))`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssInd1_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssInd1_le_sqrt_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedPVSS.airom_saltedPvssInd1_zero_le_of_ddh_le`: concrete `(S, T)`-
  `AI-ROM`, single-balanced-budget square-root, and junk-free `S = 0` pure-ROM reduction steps.
* `Cslib.Crypto.AIROM.SaltedPVSS.negligible_airom_saltedPvssInd1_of_ddh_le`: sharp
  `Filter.Eventually` `Negligible` reduction step at the single balanced budget `P*(n)`.
-/

namespace Cslib.Crypto.AIROM.SaltedPVSS

open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Concrete `AI-ROM`, Single-Balanced-Budget, and Pure-ROM Bounds -/

section ConcreteBounds

variable {q : ℕ} [Fact q.Prime] {Salt Party G : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
lifts `bfrom_saltedPvssInd1_le` through `airom_to_bfrom_distinguish_of_le` for any `1 <= P` and
`0 < slack`, assuming `hDdh` directly on `saltedPvssDDHRealGame` / `saltedPvssDDHRandGame`. -/
public theorem airom_saltedPvssInd1_le_of_ddh_le {S T P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = shamir.threshold) (g : G) (hg : g ≠ 0)
    (A : SaltedPVSSInd1Adversary q Party G Salt shamir I S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDdh : ∀ (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
      (σ : BitString S),
      (Game.advantage (saltedPvssDDHRealGame shamir I J g O (A.online σ))
        (saltedPvssDDHRandGame shamir I J g O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedPvssInd1RealGame shamir I g A)
      (saltedPvssInd1RandGame shamir I g A) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) + eps_ddh +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedPvssInd1RealExp shamir I g)
    (saltedPvssInd1RandExp shamir I g)
    (fun _ hB => isQueryBounded_saltedPvssInd1RealExp shamir I g hB)
    (fun _ hB => isQueryBounded_saltedPvssInd1RandExp shamir I g hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedPvssInd1_le shamir I J hIJ hJ g hg O (A.online σ)).trans
        (add_le_add le_rfl (hDdh O σ))

/-- Single balanced bit-fixing budget `P*` equating the bit-fixing proof-simulation error
`2 * P / (|Salt| * q ^ |Party|)` with the presampling loss `2 * log 2 * (S + slack) * (T + 1) / P`.
-/
@[expose] public noncomputable def saltedPvssInd1BalancedBudget
    (q : ℕ) (Salt Party : Type) [Fintype Salt] [Fintype Party] (S T : ℕ) (slack : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.sqrt
    (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) *
      ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party))))

private theorem balanced_ind1_pair_le {N Aterm : ℝ} (hN : 0 < N) (hA : 0 < Aterm) :
    let P : ℕ := max 1 (Nat.ceil (Real.sqrt (Aterm * N)))
    1 ≤ P ∧
    2 * (P : ℝ) / N + 2 * Real.log 2 * Aterm / (P : ℝ) ≤
      4 * Real.sqrt (Aterm / N) + 2 / N := by
  intro P
  set sM : ℝ := Real.sqrt (Aterm * N)
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr (mul_pos hA hN)
  have hP1 : 1 ≤ P := le_max_left 1 _
  have hP_ge : sM ≤ (P : ℝ) := (Nat.le_ceil sM).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ sM + 1 := by
    have hPcast : (P : ℝ) = max (1 : ℝ) (Nat.ceil sM : ℝ) := by
      simp [P, sM]
    rw [hPcast]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hsM_pos.le).le
  have hsq1 : sM / N = Real.sqrt (Aterm / N) := by
    dsimp only [sM]
    rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
    field_simp [(Real.sqrt_pos.mpr hN).ne', hN.ne']
    rw [Real.sq_sqrt hN.le]
  have hsq2 : Aterm / sM = Real.sqrt (Aterm / N) := by
    dsimp only [sM]
    rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
    field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hN).ne']
    rw [Real.sq_sqrt hA.le]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have ht1 : 2 * (P : ℝ) / N ≤ 2 * Real.sqrt (Aterm / N) + 2 / N := by
    rw [← hsq1]
    calc 2 * (P : ℝ) / N ≤ 2 * (sM + 1) / N := by gcongr
      _ = 2 * (sM / N) + 2 / N := by ring
  have ht2 : 2 * Real.log 2 * Aterm / (P : ℝ) ≤ 2 * Real.sqrt (Aterm / N) := by
    rw [← hsq2]
    calc 2 * Real.log 2 * Aterm / (P : ℝ)
        ≤ (2 * Aterm) / sM := div_le_div₀ (by positivity) (by nlinarith) hsM_pos hP_ge
      _ = 2 * (Aterm / sM) := by ring
  exact ⟨hP1, by linarith⟩

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
instantiates `airom_saltedPvssInd1_le_of_ddh_le` at the single balanced budget
`P* = saltedPvssInd1BalancedBudget q Salt Party S T slack`. -/
public theorem airom_saltedPvssInd1_le_sqrt_of_ddh_le {S T : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = shamir.threshold) (g : G) (hg : g ≠ 0)
    (A : SaltedPVSSInd1Adversary q Party G Salt shamir I S) (hA : A.IsQueryBounded T)
    {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDdh : ∀ (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q)
        (saltedPvssInd1BalancedBudget q Salt Party S T slack)) (σ : BitString S),
      (Game.advantage (saltedPvssDDHRealGame shamir I J g O (A.online σ))
        (saltedPvssDDHRandGame shamir I J g O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedPvssInd1RealGame shamir I g A)
      (saltedPvssInd1RandGame shamir I g A) : ℝ) ≤
      4 * Real.sqrt (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party)) +
        2 / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) +
        eps_ddh + (2 : ℝ) ^ (-slack) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hN : (0 : ℝ) < (Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party := by positivity
  have hAterm : (0 : ℝ) < ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hP, hpair⟩ := balanced_ind1_pair_le hN hAterm
  have hb := airom_saltedPvssInd1_le_of_ddh_le shamir I J hIJ hJ g hg A hA hP hslack hDdh
  have hassoc : 2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) =
      2 * Real.log 2 * (((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)) := by ring
  rw [hassoc] at hb
  linarith

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
junk-free pure-ROM (`S = 0`) IND1-secrecy corollary with zero presampling or simulation loss,
routed directly through `airomGame_zero_advice_eq_bfromGame`. -/
public theorem airom_saltedPvssInd1_zero_le_of_ddh_le
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = shamir.threshold) (g : G) (hg : g ≠ 0)
    (A : SaltedPVSSInd1Adversary q Party G Salt shamir I 0) {eps_ddh : ℝ}
    (hDdh : (Game.advantage
        (saltedPvssDDHRealGame shamir I J g ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0))
        (saltedPvssDDHRandGame shamir I J g ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤
      eps_ddh) :
    (Game.advantage (saltedPvssInd1RealGame shamir I g A)
      (saltedPvssInd1RandGame shamir I g A) : ℝ) ≤ eps_ddh := by
  rw [saltedPvssInd1RealGame, saltedPvssInd1RandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedPvssInd1_le (P := 0) shamir I J hIJ hJ g hg
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at h
  exact h.trans hDdh

end ConcreteBounds

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lift at Single Balanced Budget `P*` -/

section Asymptotic

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
  {Salt Party G : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
sharp `Filter.Eventually` `Negligible` IND1-secrecy lift evaluated at the single balanced
bit-fixing budget `P*(n) = saltedPvssInd1BalancedBudget (q n) (Salt n) (Party n) (S n) (T n)
(n + 1)` (no `forall d` budget family). Exact positive sufficient hypotheses:
`PolynomiallyBounded T`, `Negligible (S n / (|Salt n| * (q n) ^ |Party n|))`, eventually
`2 ^ n <= |Salt n| * (q n) ^ |Party n|`, `Negligible eps_ddh`, and eventually `hDdhBound` at
`P*(n)`. -/
public theorem negligible_airom_saltedPvssInd1_of_ddh_le {S T : ℕ → ℕ} {eps_ddh : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hDenomS : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ Fintype.card (Party n))))
    (hDenom : ∀ᶠ n in Filter.atTop,
      2 ^ n ≤ Fintype.card (Salt n) * (q n) ^ Fintype.card (Party n))
    (hDdh : Negligible eps_ddh)
    (shamir : ∀ n, Shamir.Params (ZMod (q n)) (Party n))
    (I J : ∀ n, Finset (Party n)) (hIJ : ∀ n, I n ⊆ J n)
    (hJ : ∀ n, (J n).card = (shamir n).threshold)
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, g n ≠ 0)
    (A : ∀ n, SaltedPVSSInd1Adversary (q n) (Party n) (G n) (Salt n) (shamir n) (I n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hDdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPVSSDomain (Salt n) (Party n) (G n) (shamir n).threshold)
          (ZMod (q n))
          (saltedPvssInd1BalancedBudget (q n) (Salt n) (Party n) (S n) (T n) ((n + 1 : ℕ) : ℝ)))
        (σ : BitString (S n)),
        (Game.advantage (saltedPvssDDHRealGame (shamir n) (I n) (J n) (g n) O ((A n).online σ))
          (saltedPvssDDHRandGame (shamir n) (I n) (J n) (g n) O ((A n).online σ)) : ℝ) ≤
          (eps_ddh n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedPvssInd1RealGame (shamir n) (I n) (g n) (A n))
      (saltedPvssInd1RandGame (shamir n) (I n) (g n) (A n))) := by
  let rad : ℕ → ℝ≥0 := fun n =>
    ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ Fintype.card (Party n)) +
      ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) * ((T n + 1 : ℕ) : ℝ≥0)
  have hrad_neg : Negligible rad := by
    have hpoly : PolynomiallyBounded (fun n => T n + 1) := hT.add (.const 1)
    have h2 : Negligible (fun n => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
      have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n ≤
          ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
      negligible using hle
    exact (hDenomS.add h2).mul_polynomiallyBounded hpoly
  have hsqrt_neg : Negligible (fun n => NNReal.sqrt (rad n)) := hrad_neg.sqrt
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedPvssInd1RealGame (shamir n) (I n) (g n) (A n))
        (saltedPvssInd1RandGame (shamir n) (I n) (g n) (A n)) : ℝ) ≤
        4 * (NNReal.sqrt (rad n) : ℝ) + 2 / (2 : ℝ) ^ n +
          (eps_ddh n : ℝ) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hDenom, hg, hA, hDdhBound] with n hDn hgn hAn hDdhn
    have hb := airom_saltedPvssInd1_le_sqrt_of_ddh_le (shamir n) (I n) (J n) (hIJ n) (hJ n)
      (g n) hgn (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hDdhn
    have hD' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ Fintype.card (Party n) := by
      exact_mod_cast hDn
    have hrad_le : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ Fintype.card (Party n)) ≤ (rad n : ℝ) := by
      rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
      simp only [rad, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_pow, NNReal.coe_ofNat]
      gcongr
    have hs1 : Real.sqrt (((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ Fintype.card (Party n))) ≤
        (NNReal.sqrt (rad n) : ℝ) := by
      have hsqrt : ((NNReal.sqrt (rad n) : ℝ≥0) : ℝ) = Real.sqrt (rad n : ℝ) := by
        rw [← Real.sqrt_sq (NNReal.coe_nonneg (NNReal.sqrt (rad n))), ← NNReal.coe_pow,
          NNReal.sq_sqrt]
      rw [hsqrt]
      exact Real.sqrt_le_sqrt hrad_le
    have h2div : 2 / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ Fintype.card (Party n)) ≤
        2 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

/-- Closed `T = 1` concrete `BF-ROM` IND1-secrecy witness on 2-out-of-3 `ZMod 17`
(`I = J = {0}`, `P = 4`, `Salt = BitString 8`, proving `< 1 / 16`). -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (SaltedPVSSDomain (BitString 8) (Fin 3) (ZMod 17) shamir.threshold)
        (ZMod 17) 4 := ⟨∅, by simp, fun _ => 0⟩
    let B : SaltedPVSSInd1Online 17 (Fin 3) (ZMod 17) (BitString 8) shamir I := fun _ => pure false
    (Game.advantage (bfromGame O (saltedPvssInd1RealExp shamir I (1 : ZMod 17)) B)
      (bfromGame O (saltedPvssInd1RandExp shamir I (1 : ZMod 17)) B) : ℝ) < 1 / 16 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir I O B
  have h := bfrom_saltedPvssInd1_le shamir I I (Finset.Subset.refl I) rfl (1 : ZMod 17)
    one_ne_zero O B
  rw [advantage_saltedPvssDDH_const, NNReal.coe_zero, add_zero] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hParty : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hSalt, hParty] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` IND1-secrecy witness on 2-out-of-3 `ZMod 17`
(`I = J = {0}`, `S = 4`, `T = 1`, `slack = 4`, `Salt = BitString 12`, proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A : SaltedPVSSInd1Adversary 17 (Fin 3) (ZMod 17) (BitString 12) shamir I 4 :=
      { preprocess := fun _ _ => false, online := fun _ _ => pure false }
    (Game.advantage (saltedPvssInd1RealGame shamir I (1 : ZMod 17) A)
      (saltedPvssInd1RandGame shamir I (1 : ZMod 17) A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir I A
  have h := airom_saltedPvssInd1_le_sqrt_of_ddh_le (S := 4) (T := 1) (slack := 4) (eps_ddh := 0)
    shamir I I (Finset.Subset.refl I) rfl (1 : ZMod 17) one_ne_zero A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) fun O _ => by
      change (Game.advantage (saltedPvssDDHRealGame shamir I I 1 O fun _ => pure false)
        (saltedPvssDDHRandGame shamir I I 1 O fun _ => pure false) : ℝ) ≤ 0
      rw [advantage_saltedPvssDDH_const, NNReal.coe_zero]
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hParty : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hParty, h2pow] at h
  have hsq : Real.sqrt (((4 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / ((2 ^ 12 : ℕ) * (17 : ℝ) ^ 3)) ≤
      1 / 32 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith

/-- Closed `T = 1` pure-ROM (`S = 0`) IND1-secrecy witness on 2-out-of-3 `ZMod 17`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A : SaltedPVSSInd1Adversary 17 (Fin 3) (ZMod 17) (BitString 8) shamir I 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure false }
    (Game.advantage (saltedPvssInd1RealGame shamir I (1 : ZMod 17) A)
      (saltedPvssInd1RandGame shamir I (1 : ZMod 17) A) : ℝ) ≤ 0 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir I A
  refine airom_saltedPvssInd1_zero_le_of_ddh_le shamir I I (Finset.Subset.refl I) rfl (1 : ZMod 17)
    one_ne_zero A ?_
  change (Game.advantage (saltedPvssDDHRealGame shamir I I 1 _ fun _ => pure false)
    (saltedPvssDDHRandGame shamir I I 1 _ fun _ => pure false) : ℝ) ≤ 0
  rw [advantage_saltedPvssDDH_const, NNReal.coe_zero]

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedPvssInd1_of_ddh_le` on 2-out-of-3 prime-order family `ZMod (p n)`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
    let shamir : ∀ n, Shamir.Params (ZMod (p n)) (Fin 3) := fun n =>
      Shamir.zmodShamirParams (t := 1) (k := 3) (p := p n) (by decide)
        (lt_of_lt_of_le (by decide : 3 < 4)
          ((le_max_left 4 (2 ^ n)).trans
            (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1))
    let I : Finset (Fin 3) := {0}
    let A (n : ℕ) :
        SaltedPVSSInd1Adversary (p n) (Fin 3) (ZMod (p n)) (BitString n) (shamir n) I n :=
      { preprocess := fun _ _ => false, online := fun _ _ => pure false }
    Negligible (fun n => Game.advantage
      (saltedPvssInd1RealGame (shamir n) I (1 : ZMod (p n)) (A n))
      (saltedPvssInd1RandGame (shamir n) I (1 : ZMod (p n)) (A n))) := by
  intro p shamir I A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hp1 (n : ℕ) : 1 ≤ p n ^ Fintype.card (Fin 3) :=
    Nat.one_le_pow _ _ (Fact.out : Nat.Prime (p n)).pos
  have hDenomS : Negligible (fun n => (n : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3))) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3)) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      have hge : (2 : ℝ≥0) ^ n ≤
          (Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3) := by
        have h1 : (1 : ℝ≥0) ≤ (p n : ℝ≥0) ^ Fintype.card (Fin 3) := by exact_mod_cast hp1 n
        calc (2 : ℝ≥0) ^ n = (Fintype.card (BitString n) : ℝ≥0) * 1 := by simp [BitString]
          _ ≤ (Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3) := by gcongr
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hge
    negligible using hle
  refine negligible_airom_saltedPvssInd1_of_ddh_le (eps_ddh := fun _ => 0)
    (PolynomiallyBounded.const 1) hDenomS
    (.of_forall fun n => by
      calc 2 ^ n = Fintype.card (BitString n) * 1 := by simp [BitString]
        _ ≤ Fintype.card (BitString n) * (p n) ^ Fintype.card (Fin 3) :=
          Nat.mul_le_mul_left _ (hp1 n))
    (by negligible) shamir (fun _ => I) (fun _ => I) (fun _ => Finset.Subset.refl I) (fun _ => rfl)
    (fun _ => (1 : ZMod _)) (.of_forall fun n => one_ne_zero) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O _ => by
      change (Game.advantage (saltedPvssDDHRealGame (shamir n) I I 1 O fun _ => pure false)
        (saltedPvssDDHRandGame (shamir n) I I 1 O fun _ => pure false) : ℝ) ≤ 0
      rw [advantage_saltedPvssDDH_const, NNReal.coe_zero])

end Cslib.Crypto.AIROM.SaltedPVSS
