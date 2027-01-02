/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.TargetGame
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.ZeroQuery
import CslibFrontier.Tactic.Negligible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted Blind Schnorr

Lifts the `(P, T)`-`BF-ROM` reduction
(`CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Reduction`) and unconditional `T = 0` bound
(`CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.ZeroQuery`) through bit-fixing presampling
(`AIROM.airom_to_bfrom_search_of_le`, `AIROM.airom_to_bfrom_search_two_of_le`), yielding:

* Unconditional `T = 0` `(S, 0)`-`AI-ROM` and junk-free `S = 0` pure-ROM bounds for all `q`.
* Conditional `#25914` `(S, T)`-`AI-ROM` reduction steps and junk-free `S = 0` pure-ROM corollaries
  against the trapdoor-free One-More Schnorr target game `blindSchnorrOmGame`.
* Sharp `Filter.Eventually` `Negligible` lifts via `AIROM.PolyLift.negligible_of_airom_poly`,
  requiring only `Negligible (S n / |Salt n|)` (no `2 ^ n <= |Salt n|` assumption, and no
  `1 / |Salt n|` penalty at `S n = 0`).
* Closed `T = 1` concrete (`ZMod 257`) and asymptotic (prime-order `ZMod (p n)`) non-vacuity
  witnesses.

**Scope disclosure (intermediate reduction steps):** Except for the unconditional `T = 0` bounds
(`airom_blindSchnorr_zero_ro_le`, `airom_blindSchnorr_zero_ro_le_two`,
`rom_blindSchnorr_zero_ro_le`, and `negligible_airom_blindSchnorr_zero_ro`), all results here are
conditional reduction steps
rather than standalone computational One-More DL / One-More Schnorr security theorems: each assumes
a bound directly on `blindSchnorrOmGame` for every `P`-bit-fixing oracle `O` and advice string
`sigma`, without an adversary efficiency class or reduction efficiency certificate.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_le_of_om_le`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_le_two_of_om_le`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.rom_blindSchnorr_le_of_om_le`: concrete `(S, T)`-`AI-ROM`
  and junk-free `S = 0` pure-ROM conditional bounds.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_zero_ro_le`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.airom_blindSchnorr_zero_ro_le_two`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.rom_blindSchnorr_zero_ro_le`: unconditional `T = 0` bounds.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.negligible_airom_blindSchnorr_of_om_le`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.negligible_airom_blindSchnorr_zero_ro`: sharp
  `Filter.Eventually` `Negligible` lifts via `AIROM.PolyLift`.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSchnorr

open scoped NNReal

/-! ### Concrete `AI-ROM` and Junk-Free Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {F G Salt M State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Conditional reduction step (not a standalone computational security theorem): lifts
`bfrom_blindSchnorr_le` through bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming
`hOm` on `blindSchnorrOmGame`. -/
public theorem airom_blindSchnorr_le_of_om_le {S q T P : ℕ} (g : G)
    (A : BlindSchnorrAdversary G Salt M F State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hOm : ∀ (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P) (σ : BitString S),
      (Game.succProbability (blindSchnorrOmGame F g q O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (blindSchnorrGame g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((2 * q + 1) * T + (q + 1) : ℕ) : ℝ) /
          (P : ℝ)) * ((P : ℝ) / (Fintype.card Salt : ℝ) + eps) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (blindSchnorrExp g q)
    (fun _ hB => isQueryBounded_blindSchnorrExp g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_blindSchnorr_le_of_om_le g O (A.online σ) (hOm O σ)

/-- Conditional reduction step: specializes `airom_blindSchnorr_le_of_om_le` to the regime
`(S + slack) * ((2 * q + 1) * T + (q + 1)) <= P` via `AIROM.airom_to_bfrom_search_two_of_le`. -/
public theorem airom_blindSchnorr_le_two_of_om_le {S q T P : ℕ} (g : G)
    (A : BlindSchnorrAdversary G Salt M F State S) (hA : A.IsQueryBounded T)
    {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((2 * q + 1) * T + (q + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hOm : ∀ (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P) (σ : BitString S),
      (Game.succProbability (blindSchnorrOmGame F g q O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (blindSchnorrGame g q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + eps) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (blindSchnorrExp g q)
    (fun _ hB => isQueryBounded_blindSchnorrExp g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_blindSchnorr_le_of_om_le g O (A.online σ) (hOm O σ)

/-- **Junk-Free Pure-ROM (`S = 0`) Corollary.** Without preprocessing advice, no presampling
budget `P`, query bound `T`, or `slack` appears. -/
public theorem rom_blindSchnorr_le_of_om_le {q : ℕ} (g : G)
    (A : BlindSchnorrAdversary G Salt M F State 0) {eps : ℝ}
    (hOm : (Game.succProbability (blindSchnorrOmGame F g q
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps) :
    (Game.succProbability (blindSchnorrGame g q A) : ℝ) ≤ eps := by
  rw [blindSchnorrGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_blindSchnorr_le_of_om_le (P := 0) g ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) hOm

/-- **Unconditional Zero-RO-Query (`T = 0`) `AI-ROM` Bound for All `q`.** Holds without any
One-More Schnorr premise whenever `g != 0`. -/
public theorem airom_blindSchnorr_zero_ro_le {S q P : ℕ} (g : G) (hg : g ≠ 0)
    (A : BlindSchnorrAdversary G Salt M F State S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (blindSchnorrGame g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (blindSchnorrExp g q)
    (fun _ hB => (isQueryBounded_blindSchnorrExp g hB).mono (by simp))
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_blindSchnorr_zero_le g hg O (hA.online_bounded σ)

/-- Factor-`2` regime form of `airom_blindSchnorr_zero_ro_le` via
`AIROM.airom_to_bfrom_search_two_of_le`. -/
public theorem airom_blindSchnorr_zero_ro_le_two {S q P : ℕ} (g : G) (hg : g ≠ 0)
    (A : BlindSchnorrAdversary G Salt M F State S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (blindSchnorrGame g q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (blindSchnorrExp g q)
    (fun _ hB => (isQueryBounded_blindSchnorrExp g hB).mono (by simp))
    A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_blindSchnorr_zero_le g hg O (hA.online_bounded σ)

/-- **Junk-Free Pure-ROM (`S = 0`) Unconditional Zero-RO-Query (`T = 0`) Corollary.** -/
public theorem rom_blindSchnorr_zero_ro_le {q : ℕ} (g : G) (hg : g ≠ 0)
    (A : BlindSchnorrAdversary G Salt M F State 0) (hA : A.IsQueryBounded 0) :
    (Game.succProbability (blindSchnorrGame g q A) : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by
  rw [blindSchnorrGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_blindSchnorr_zero_le (P := 0) g hg ⟨∅, le_rfl, fun _ => 0⟩ (hA.online_bounded Fin.elim0)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts via `AIROM.PolyLift` -/

section Asymptotic

variable {F G Salt M State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- Conditional asymptotic `Negligible` reduction step via `AIROM.PolyLift.negligible_of_airom_poly`
along the polynomial-factor budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((2 * q n + 1) * T n + (q n + 1))`.
Requires only `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)` (no `2 ^ n <= |Salt n|` assumption), and
`forall d, Negligible (eps d)`.
-/
public theorem negligible_airom_blindSchnorr_of_om_le {S q T : ℕ → ℕ} {eps : ℕ → ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (heps : ∀ d, Negligible (eps d))
    (g : ∀ n, G n)
    (A : ∀ n, BlindSchnorrAdversary (G n) (Salt n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOm : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((2 * q n + 1) * T n + (q n + 1))
      (S n = 0 →
        Game.succProbability (blindSchnorrOmGame (F n) (g n) (q n)
          ⟨∅, Nat.zero_le 0, fun _ => 0⟩ ((A n).online (fun _ => false))) ≤ eps d n) ∧
      (1 ≤ S n →
        ∀ (O : BitFixingOracle (BlindSchnorrDomain (Salt n) (G n) (M n)) (F n) P)
          (σ : BitString (S n)),
          Game.succProbability (blindSchnorrOmGame (F n) (g n) (q n) O ((A n).online σ)) ≤
            eps d n)) :
    Negligible fun n => Game.succProbability (blindSchnorrGame (g n) (q n) (A n)) := by
  let Texp : ℕ → ℕ := fun n => (2 * q n + 1) * T n + (q n + 1)
  have hTexp : PolynomiallyBounded Texp := by fun_prop
  have hT0 (n : ℕ) : 0 < Texp n := by
    dsimp only [Texp]
    omega
  let denom : ℕ → ℝ≥0 := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2
  have hSD : Negligible fun n => (S n : ℝ≥0) / denom n := by
    have hmul : (fun n => (S n : ℝ≥0) / denom n) =
        fun n => (2 : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) := by
      funext n
      dsimp only [denom]
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    rw [hmul]
    exact hSalt.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  refine negligible_of_airom_poly (S := S) (T_exp := Texp) (denom := denom) (ε := eps) (c := 2)
    hTexp hT0 hSD heps ?_ ?_
  · intro d
    filter_upwards [hOm d] with n hOmn hSn0
    have hz : (Game.succProbability (blindSchnorrGame (g n) (q n) (A n)) : ℝ) ≤
        (eps d n : ℝ) := by
      rw [blindSchnorrGame, airomGame,
        show (uniformOracle (BlindSchnorrDomain (Salt n) (G n) (M n)) (F n)).bind
            (fun H => ProbComp.eval ((blindSchnorrExp (g n) (q n)
              ((A n).online ((A n).preprocess H))).run fun x => pure (H x))) =
          bfromGame (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
              BitFixingOracle (BlindSchnorrDomain (Salt n) (G n) (M n)) (F n) 0)
            (blindSchnorrExp (g n) (q n)) ((A n).online fun _ => false) by
          simp only [bfromGame, evalAgainstOracle, BitFixingOracle.toPMF_empty_eq_uniformOracle]
          refine congrArg (PMF.bind _) (funext fun H => ?_)
          have heq : (A n).preprocess H = fun _ => false := by
            funext i
            exact (hSn0 ▸ i).elim0
          rw [heq]]
      simpa only [Nat.cast_zero, zero_div, zero_add] using
        bfrom_blindSchnorr_le_of_om_le (P := 0) (g n) ⟨∅, Nat.zero_le 0, fun _ => 0⟩
          ((A n).online fun _ => false) (NNReal.coe_le_coe.mpr (hOmn.1 hSn0))
    rw [Game.coe_succProbability] at hz
    change ((blindSchnorrGame (g n) (q n) (A n)).succProbability : ℝ) ≤
      ((2 : ℝ≥0) : ℝ) * (eps d n : ℝ)
    rw [Game.coe_succProbability, NNReal.coe_ofNat]
    linarith [NNReal.coe_nonneg (eps d n)]
  · intro d
    filter_upwards [hA, hOm d] with n hAn hOmn hS1
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n
    have hpow : 1 ≤ (n + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) ≤ (P : ℝ) := by
      have hnat : (S n + (n + 1)) * Texp n ≤ P := by
        dsimp only [P]
        calc (S n + (n + 1)) * Texp n
            = 1 * (S n + n + 1) * Texp n := by ring
          _ ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      exact_mod_cast hnat
    have hb := airom_blindSchnorr_le_two_of_om_le (g n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
      fun O σ => NNReal.coe_le_coe.mpr (hOmn.2 hS1 O σ)
    have hdenom : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) = (P : ℝ) / (denom n : ℝ) := by
      dsimp only [denom]
      push_cast
      rw [div_div_eq_mul_div]
      ring
    have hnn : 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg (by norm_num))) (by positivity)) (by positivity)) (by positivity)
    rw [Game.coe_succProbability] at hb
    rw [show ((blindSchnorrGame (g n) (q n) (A n)).succProbability : ℝ) =
      (blindSchnorrGame (g n) (q n) (A n) true).toReal from Game.coe_succProbability _]
    dsimp only
    rw [NNReal.coe_ofNat]
    linarith

/-- Unconditional sharp asymptotic `Negligible` bound for zero-RO-query (`T = 0`) adversaries via
`AIROM.PolyLift.negligible_of_airom_poly`: requires only `PolynomiallyBounded q`,
`Negligible (S n / |Salt n|)`, and `Negligible (1 / |F n|)`. -/
public theorem negligible_airom_blindSchnorr_zero_ro {S q : ℕ → ℕ}
    (hq : PolynomiallyBounded q)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0)
    (A : ∀ n, BlindSchnorrAdversary (G n) (Salt n) (M n) (F n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded 0) :
    Negligible fun n => Game.succProbability (blindSchnorrGame (g n) (q n) (A n)) := by
  let Texp : ℕ → ℕ := fun n => q n + 1
  have hTexp : PolynomiallyBounded Texp := by fun_prop
  have hT0 (n : ℕ) : 0 < Texp n := Nat.succ_pos (q n)
  let denom : ℕ → ℝ≥0 := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2
  have hSD : Negligible fun n => (S n : ℝ≥0) / denom n := by
    have hmul : (fun n => (S n : ℝ≥0) / denom n) =
        fun n => (2 : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) := by
      funext n
      dsimp only [denom]
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    rw [hmul]
    exact hSalt.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  refine negligible_of_airom_poly (S := S) (T_exp := Texp) (denom := denom)
    (ε := fun _ n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) (c := 2)
    hTexp hT0 hSD (fun _ => hF) ?_ ?_
  · intro _
    filter_upwards [hA] with n hAn hSn0
    have hz : (Game.succProbability (blindSchnorrGame (g n) (q n) (A n)) : ℝ) ≤
        1 / (Fintype.card (F n) : ℝ) := by
      rw [blindSchnorrGame, airomGame,
        show (uniformOracle (BlindSchnorrDomain (Salt n) (G n) (M n)) (F n)).bind
            (fun H => ProbComp.eval ((blindSchnorrExp (g n) (q n)
              ((A n).online ((A n).preprocess H))).run fun x => pure (H x))) =
          bfromGame (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
              BitFixingOracle (BlindSchnorrDomain (Salt n) (G n) (M n)) (F n) 0)
            (blindSchnorrExp (g n) (q n)) ((A n).online fun _ => false) by
          simp only [bfromGame, evalAgainstOracle, BitFixingOracle.toPMF_empty_eq_uniformOracle]
          refine congrArg (PMF.bind _) (funext fun H => ?_)
          have heq : (A n).preprocess H = fun _ => false := by
            funext i
            exact (hSn0 ▸ i).elim0
          rw [heq]]
      simpa only [Nat.cast_zero, zero_div, zero_add] using
        bfrom_blindSchnorr_zero_le (P := 0) (g n) (hg n) ⟨∅, Nat.zero_le 0, fun _ => 0⟩
          (hAn.online_bounded fun _ => false)
    rw [Game.coe_succProbability] at hz
    change ((blindSchnorrGame (g n) (q n) (A n)).succProbability : ℝ) ≤
      ((2 : ℝ≥0) : ℝ) * (((1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) : ℝ)
    rw [Game.coe_succProbability, NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_natCast]
    linarith [show (0 : ℝ) ≤ 1 / (Fintype.card (F n) : ℝ) by positivity]
  · intro d
    filter_upwards [hA] with n hAn _
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n
    have hpow : 1 ≤ (n + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) ≤ (P : ℝ) := by
      have hnat : (S n + (n + 1)) * Texp n ≤ P := by
        dsimp only [P]
        calc (S n + (n + 1)) * Texp n
            = 1 * (S n + n + 1) * Texp n := by ring
          _ ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      exact_mod_cast hnat
    have hb := airom_blindSchnorr_zero_ro_le_two (g n) (hg n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg
    have hdenom : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) = (P : ℝ) / (denom n : ℝ) := by
      dsimp only [denom]
      push_cast
      rw [div_div_eq_mul_div]
      ring
    have hnn : 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg (by norm_num))) (by positivity)) (by positivity)) (by positivity)
    dsimp only
    rw [NNReal.coe_ofNat,
      show (((1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0) : ℝ≥0) : ℝ) = 1 / (Fintype.card (F n) : ℝ) by
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]]
    rw [Game.coe_succProbability] at hb
    rw [show ((blindSchnorrGame (g n) (q n) (A n)).succProbability : ℝ) =
      (blindSchnorrGame (g n) (q n) (A n) true).toReal from Game.coe_succProbability _]
    linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem surjective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Surjective fun k : ZMod p => k • (1 : ZMod p) :=
  fun y => ⟨y, by simp [smul_eq_mul]⟩

/-- Closed `q = 1` concrete `BF-ROM` witness on `ZMod 257` (`P = 4`, `Salt = BitString 8`,
proving `< 1 / 32`, requiring no query bound). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BlindSchnorrDomain (BitString 8) (ZMod 257) Unit) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : BlindSchnorrOnline (ZMod 257) (BitString 8) Unit (ZMod 257) Unit :=
      fun _ => pure (.forge [((), ⟨0, 0⟩)])
    (Game.succProbability (bfromGame O (blindSchnorrExp (1 : ZMod 257) 1) B) : ℝ) < 1 / 32 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O B
  have h := bfrom_blindSchnorr_le (P := 4) (q := 1) (1 : ZMod 257) O B
  rw [succProbability_blindSchnorrOmGame_const (ZMod 257) (1 : ZMod 257) one_ne_zero
    (surjective_smul_one_zmod 257) O () 0 0, ZMod.card 257] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hSalt] at h
  linarith

/-- Closed `T = 1`, `q = 1` concrete `AI-ROM` witness on `ZMod 257` (`S = 4`, `P = 40`,
`slack = 4`, `Salt = BitString 16`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : BlindSchnorrAdversary (ZMod 257) (BitString 16) Unit (ZMod 257) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [((), ⟨0, 0⟩)]) }
    (Game.succProbability (blindSchnorrGame (1 : ZMod 257) 1 A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_blindSchnorr_le_two_of_om_le (S := 4) (q := 1) (T := 1) (P := 40)
    (slack := 4) (eps := 1 / 257) (1 : ZMod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
    fun O σ => (succProbability_blindSchnorrOmGame_const (ZMod 257) (1 : ZMod 257) one_ne_zero
      (surjective_smul_one_zmod 257) O () 0 0).le.trans_eq (by
        rw [ZMod.card 257]
        norm_num)
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  linarith

/-- Closed `T = 1`, `q = 0` pure-ROM (`S = 0`) witness on `ZMod 257` (proving `<= 1 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : BlindSchnorrAdversary (ZMod 257) (BitString 8) Unit (ZMod 257) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.forge [((), ⟨0, 0⟩)]) }
    (Game.succProbability (blindSchnorrGame (1 : ZMod 257) 0 A) : ℝ) ≤ 1 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := rom_blindSchnorr_le_of_om_le (q := 0) (eps := 1 / 257) (1 : ZMod 257) A
    ((succProbability_blindSchnorrOmGame_const (ZMod 257) (1 : ZMod 257) one_ne_zero
      (surjective_smul_one_zmod 257) _ () 0 0).le.trans_eq (by
        rw [ZMod.card 257]
        norm_num))
  exact h

/-- Closed `T = 1` asymptotic `Negligible` witness for `negligible_airom_blindSchnorr_of_om_le`
on prime-order `ZMod (p n)` with `2 ^ n <= p n`, `Salt n = BitString n`, `S n = n`, `q n = n`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
    let A (n : ℕ) : BlindSchnorrAdversary (ZMod (p n)) (BitString n) Unit (ZMod (p n)) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [((), ⟨0, 0⟩)]) }
    Negligible (fun n => Game.succProbability (blindSchnorrGame (1 : ZMod (p n)) n (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hSalt : Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have heps : ∀ _ : ℕ, Negligible fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => by negligible
  refine negligible_airom_blindSchnorr_of_om_le (T := fun _ => 1) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hSalt heps (fun _ => (1 : ZMod _)) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    fun _ => .of_forall fun n => ⟨fun _ => NNReal.coe_le_coe.mp ?_, fun _ O _ =>
      NNReal.coe_le_coe.mp ?_⟩
  · refine (succProbability_blindSchnorrOmGame_const (ZMod (p n)) (1 : ZMod (p n)) one_ne_zero
      (surjective_smul_one_zmod (p n)) _ () 0 0).le.trans ?_
    rw [ZMod.card (p n)]
    have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
    push_cast
    gcongr
  · refine (succProbability_blindSchnorrOmGame_const (ZMod (p n)) (1 : ZMod (p n)) one_ne_zero
      (surjective_smul_one_zmod (p n)) O () 0 0).le.trans ?_
    rw [ZMod.card (p n)]
    have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
    push_cast
    gcongr

end Cslib.Crypto.AIROM.SaltedBlindSchnorr
