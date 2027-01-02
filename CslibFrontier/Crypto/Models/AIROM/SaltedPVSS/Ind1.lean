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
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` IND1-Secrecy Bounds for Salted PVSS

Lifts the `P`-`BF-ROM` IND1-secrecy reduction `bfrom_saltedPvssInd1_le` in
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
`PolynomiallyBounded T`, `Negligible (S n / (|Salt n| * (q n) ^ |Party n|))`,
`Negligible (1 / (|Salt n| * (q n) ^ |Party n|))`, `Negligible eps_ddh`, and eventually `hIJ`,
`hJ`, `hg`, `hA`, and `hDdhBound` at `P*(n)`. -/
public theorem negligible_airom_saltedPvssInd1_of_ddh_le {S T : ℕ → ℕ} {eps_ddh : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hDenomS : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ Fintype.card (Party n))))
    (hDenomInv : Negligible (fun n => (1 : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ Fintype.card (Party n))))
    (hDdh : Negligible eps_ddh)
    (shamir : ∀ n, Shamir.Params (ZMod (q n)) (Party n))
    (I J : ∀ n, Finset (Party n)) (hIJ : ∀ᶠ n in Filter.atTop, I n ⊆ J n)
    (hJ : ∀ᶠ n in Filter.atTop, (J n).card = (shamir n).threshold)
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
  let invN : ℕ → ℝ≥0 := fun n =>
    (1 : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ Fintype.card (Party n))
  let rad : ℕ → ℝ≥0 := fun n =>
    ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ Fintype.card (Party n)) +
      invN n * ((n + 1 : ℕ) : ℝ≥0)) * ((T n + 1 : ℕ) : ℝ≥0)
  have hinv_neg : Negligible invN := hDenomInv
  have hrad_neg : Negligible rad := by
    have h1 : Negligible (fun n => invN n * ((n + 1 : ℕ) : ℝ≥0)) :=
      hinv_neg.mul_polynomiallyBounded (PolynomiallyBounded.id.add (.const 1))
    exact (hDenomS.add h1).mul_polynomiallyBounded (hT.add (.const 1))
  have hsqrt_neg : Negligible (fun n => NNReal.sqrt (rad n)) := hrad_neg.sqrt
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedPvssInd1RealGame (shamir n) (I n) (g n) (A n))
        (saltedPvssInd1RandGame (shamir n) (I n) (g n) (A n)) : ℝ) ≤
        4 * (NNReal.sqrt (rad n) : ℝ) + 2 * (invN n : ℝ) +
          (eps_ddh n : ℝ) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hIJ, hJ, hg, hA, hDdhBound] with n hIJn hJn hgn hAn hDdhn
    have hb := airom_saltedPvssInd1_le_sqrt_of_ddh_le (shamir n) (I n) (J n) hIJn hJn
      (g n) hgn (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hDdhn
    have hrad_eq : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ Fintype.card (Party n)) = (rad n : ℝ) := by
      simp only [rad, invN, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_natCast, NNReal.coe_pow]
      ring
    have hsqrt : ((NNReal.sqrt (rad n) : ℝ≥0) : ℝ) = Real.sqrt (rad n : ℝ) := by
      rw [← Real.sqrt_sq (NNReal.coe_nonneg (NNReal.sqrt (rad n))), ← NNReal.coe_pow,
        NNReal.sq_sqrt]
    have h2eq : 2 / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ Fintype.card (Party n)) =
        2 * (invN n : ℝ) := by
      simp only [invN, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_pow]
      ring
    rw [hrad_eq, ← hsqrt, h2eq, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    exact hb
  have h2_neg : Negligible (fun n => 2 * invN n) := hinv_neg.const_mul 2
  negligible eventually hle

end Asymptotic

/-! ### Closed 1-Query Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem advantage_saltedPvssDDH_query_false {q P : ℕ} [Fact q.Prime]
    {Salt Party G : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P) :
    let B : SaltedPVSSInd1Online q Party G Salt shamir I := fun ch =>
      ProbOracleComp.query
        (ch.salt, Sum.inl ⟨ch.pk, ch.commit, ch.encShare, ch.proof.commit⟩) >>=
        fun _ => pure false
    (∀ ch, (B ch).IsQueryBounded 1 ∧ ¬ (B ch).IsQueryBounded 0) ∧
      Game.advantage
        (saltedPvssDDHRealGame shamir I J g O B)
        (saltedPvssDDHRandGame shamir I J g O B) = 0 := by
  intro B
  have hbody (h A Z : G) : saltedPvssDDHBody shamir I J g O B h A Z = PMF.pure false := by
    simp [saltedPvssDDHBody, B, ProbOracleComp.run_query, ProbComp.eval_pure, PMF.bind_const]
  refine ⟨fun _ => ⟨(ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0,
      fun h => ?_⟩, ?_⟩
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    simp at h1
  · simp [saltedPvssDDHRealGame, saltedPvssDDHRandGame, hbody, PMF.bind_const]

/-- Closed concrete `P`-`BF-ROM` IND1-secrecy witness on 2-out-of-3 `ZMod 17` (`I = J = {0}`,
`P = 4` with a nonempty fixed set of size `1`, `Salt = BitString 8`, proving `< 1 / 16`). The
witness online adversary makes 1 oracle query (failing `IsQueryBounded 0`);
`bfrom_saltedPvssInd1_le` itself imposes no query bound `T`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (SaltedPVSSDomain (BitString 8) (Fin 3) (ZMod 17) shamir.threshold)
        (ZMod 17) 4 :=
      ⟨{(fun _ => false, Sum.inr ⟨0, 0, 0, (0, 0)⟩)}, by simp, fun _ => 0⟩
    let B : SaltedPVSSInd1Online 17 (Fin 3) (ZMod 17) (BitString 8) shamir I := fun ch =>
      ProbOracleComp.query
        (ch.salt, Sum.inl ⟨ch.pk, ch.commit, ch.encShare, ch.proof.commit⟩) >>=
        fun _ => pure false
    0 < O.fixed.card ∧ O.fixed.card ≤ 4 ∧
      (∀ ch, (B ch).IsQueryBounded 1 ∧ ¬ (B ch).IsQueryBounded 0) ∧
      (Game.advantage (bfromGame O (saltedPvssInd1RealExp shamir I (1 : ZMod 17)) B)
        (bfromGame O (saltedPvssInd1RandExp shamir I (1 : ZMod 17)) B) : ℝ) < 1 / 16 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir I O B
  obtain ⟨hB, hddh⟩ := advantage_saltedPvssDDH_query_false shamir I I (1 : ZMod 17) O
  have h := bfrom_saltedPvssInd1_le shamir I I (Finset.Subset.refl I) rfl (1 : ZMod 17)
    one_ne_zero O B
  rw [hddh, NNReal.coe_zero, add_zero] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hParty : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hSalt, hParty] at h
  exact ⟨by simp [O], O.card_le, hB, by linarith⟩

/-- Closed `T = 1` concrete `AI-ROM` IND1-secrecy witness on 2-out-of-3 `ZMod 17` with proper
coalition `I = ∅ ⊂ J = {0}` (`S = 4`, `T = 1`, `slack = 4`, `Salt = BitString 12`, proving
`< 1 / 4`). The witness adversary executes 1 oracle query (failing `IsQueryBounded 0`). -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := ∅
    let J : Finset (Fin 3) := {0}
    let A : SaltedPVSSInd1Adversary 17 (Fin 3) (ZMod 17) (BitString 12) shamir I 4 :=
      { preprocess := fun _ _ => false
        online := fun _ ch =>
          ProbOracleComp.query
            (ch.salt, Sum.inl ⟨ch.pk, ch.commit, ch.encShare, ch.proof.commit⟩) >>=
            fun _ => pure false }
    I ⊂ J ∧ A.IsQueryBounded 1 ∧ ¬ A.IsQueryBounded 0 ∧
      (Game.advantage (saltedPvssInd1RealGame shamir I (1 : ZMod 17) A)
        (saltedPvssInd1RandGame shamir I (1 : ZMod 17) A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir I J A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ ch =>
    ((advantage_saltedPvssDDH_query_false shamir I J (1 : ZMod 17)
      (⟨∅, le_rfl, fun _ => 0⟩ : BitFixingOracle _ _ 0)).1 ch).1
  have hnot0 : ¬ A.IsQueryBounded 0 := fun h0 => by
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (h0.online_bounded (fun _ => false)
      ⟨fun _ => false, 1, fun _ => 1, fun i => absurd i.property (Finset.notMem_empty _),
        fun _ => 0, fun _ => 0, ⟨fun _ => (0, 0), fun _ => 0⟩, 0⟩)).1
    simp at h1
  have h := airom_saltedPvssInd1_le_sqrt_of_ddh_le (S := 4) (T := 1) (slack := 4) (eps_ddh := 0)
    shamir I J (Finset.empty_subset J) rfl (1 : ZMod 17) one_ne_zero A hA (by norm_num)
    fun O _ => by
      rw [(advantage_saltedPvssDDH_query_false shamir I J (1 : ZMod 17) O).2, NNReal.coe_zero]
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
  exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset J, by decide⟩, hA, hnot0,
    by linarith⟩

/-- Closed pure-ROM (`S = 0`) IND1-secrecy witness on 2-out-of-3 `ZMod 17`. The witness online
adversary executes 1 oracle query (failing `IsQueryBounded 0`);
`airom_saltedPvssInd1_zero_le_of_ddh_le` itself imposes no query bound `T`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A : SaltedPVSSInd1Adversary 17 (Fin 3) (ZMod 17) (BitString 8) shamir I 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ ch =>
          ProbOracleComp.query
            (ch.salt, Sum.inl ⟨ch.pk, ch.commit, ch.encShare, ch.proof.commit⟩) >>=
            fun _ => pure false }
    A.IsQueryBounded 1 ∧ ¬ A.IsQueryBounded 0 ∧
      (Game.advantage (saltedPvssInd1RealGame shamir I (1 : ZMod 17) A)
        (saltedPvssInd1RandGame shamir I (1 : ZMod 17) A) : ℝ) ≤ 0 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir I A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ ch =>
    ((advantage_saltedPvssDDH_query_false shamir I I (1 : ZMod 17)
      (⟨∅, le_rfl, fun _ => 0⟩ : BitFixingOracle _ _ 0)).1 ch).1
  have hnot0 : ¬ A.IsQueryBounded 0 := fun h0 => by
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (h0.online_bounded Fin.elim0
      ⟨fun _ => false, 1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0,
        ⟨fun _ => (0, 0), fun _ => 0⟩, 0⟩)).1
    simp at h1
  refine ⟨hA, hnot0,
    airom_saltedPvssInd1_zero_le_of_ddh_le shamir I I (Finset.Subset.refl I) rfl (1 : ZMod 17)
      one_ne_zero A ?_⟩
  rw [(advantage_saltedPvssDDH_query_false shamir I I (1 : ZMod 17) _).2, NNReal.coe_zero]

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedPvssInd1_of_ddh_le` on 2-out-of-3 prime-order family `ZMod (p n)`. Every
adversary `A n` executes 1 oracle query (and fails `IsQueryBounded 0`). -/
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
      { preprocess := fun _ _ => false
        online := fun _ ch =>
          ProbOracleComp.query
            (ch.salt, Sum.inl ⟨ch.pk, ch.commit, ch.encShare, ch.proof.commit⟩) >>=
            fun _ => pure false }
    (∀ n, (A n).IsQueryBounded 1 ∧ ¬ (A n).IsQueryBounded 0) ∧
      Negligible (fun n => Game.advantage
        (saltedPvssInd1RealGame (shamir n) I (1 : ZMod (p n)) (A n))
        (saltedPvssInd1RandGame (shamir n) I (1 : ZMod (p n)) (A n))) := by
  intro p shamir I A
  have hspec (n : ℕ) := Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))
  have (n : ℕ) : Fact (Nat.Prime (p n)) := ⟨(hspec n).2⟩
  have hge (n : ℕ) : (2 : ℝ≥0) ^ n ≤
      (Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3) := by
    have hp1 : (1 : ℝ≥0) ≤ (p n : ℝ≥0) ^ Fintype.card (Fin 3) := by
      exact_mod_cast Nat.one_le_pow _ _ (hspec n).2.pos
    calc (2 : ℝ≥0) ^ n = (Fintype.card (BitString n) : ℝ≥0) * 1 := by simp [BitString]
      _ ≤ (Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3) := by gcongr
  have hDenomS : Negligible (fun n => (n : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3))) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3)) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n =>
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (hge n)
    negligible using hle
  have hDenomInv : Negligible (fun n => (1 : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3))) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0) ^ Fintype.card (Fin 3)) ≤
        (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n =>
      div_le_div_of_nonneg_left zero_le_one (by positivity) (hge n)
    negligible using hle
  have hA (n : ℕ) : (A n).IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ ch =>
    ((advantage_saltedPvssDDH_query_false (shamir n) I I (1 : ZMod (p n))
      (⟨∅, le_rfl, fun _ => 0⟩ : BitFixingOracle _ _ 0)).1 ch).1
  have hnot0 (n : ℕ) : ¬ (A n).IsQueryBounded 0 := fun h0 => by
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (h0.online_bounded (fun _ => false)
      ⟨fun _ => false, 1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0,
        ⟨fun _ => (0, 0), fun _ => 0⟩, 0⟩)).1
    simp at h1
  exact ⟨fun n => ⟨hA n, hnot0 n⟩,
    negligible_airom_saltedPvssInd1_of_ddh_le (eps_ddh := fun _ => 0)
      (PolynomiallyBounded.const 1) hDenomS hDenomInv (by negligible)
      shamir (fun _ => I) (fun _ => I) (.of_forall fun _ => Finset.Subset.refl I)
      (.of_forall fun _ => rfl) (fun _ => (1 : ZMod _)) (.of_forall fun _ => one_ne_zero) A
      (.of_forall hA) (.of_forall fun n O _ => by
        rw [(advantage_saltedPvssDDH_query_false (shamir n) I I (1 : ZMod (p n)) O).2,
          NNReal.coe_zero])⟩

end Cslib.Crypto.AIROM.SaltedPVSS
