/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Collision
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Updatable Encryption `IND$-CPA` Security

This module proves concrete and asymptotic adaptive `IND$-CPA` security bounds for the
symmetric-epoch salted random-oracle updatable encryption scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs`, in the bit-fixing random oracle
model (`BF-ROM`), pure random oracle model (`ROM`), and auxiliary-input random oracle model
(`AI-ROM`).

Given a static set of corrupted epochs `corrupt`, revealed update-token edges `tokSet`, and a
challenge epoch `eStar` such that no corrupted epoch is reachable from `eStar` along `tokSet`,
let `U := ueComponent tokSet eStar`. Combining slice decoupling (`Hybrid.ueCpaHybrid_decouple_le`)
with the lazy-table nonce-collision bound (`Collision.ueCpaHybrid_eq_ideal_le`) yields the
unconditional `(P, T)`-`BF-ROM` bound
`|U| * P / (|Salt| * |K|) + |U| * ((q + 1) * T + 2 * q) / |K| + q ^ 2 / |N|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.bfrom_saltedUE_indCpa_le`: unconditional
  `(P, T)`-`BF-ROM` bound for all `P, q, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.rom_saltedUE_indCpa_le`: junk-free pure-`ROM` corollary
  at `P = 0`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indCpa_zero_advice_le`: junk-free `S = 0`
  `AI-ROM` corollary without `P` or `slack`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indCpa_le`: general `(S, T)`-`AI-ROM`
  bound for `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indCpa_sqrt_le`: balanced square-root
  `(S, T)`-`AI-ROM` bound for all `S, q, T : Nat` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.negligible_airom_saltedUE_indCpa`: sharp
  `Filter.Eventually` `Negligible` lift (with no redundant `Salt` lower bound).
-/

namespace Cslib.Crypto.AIROM.SaltedUpdatableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Concrete and Asymptotic `IND$-CPA` Security Theorems -/

section MainBounds

variable {Salt K N State : Type} {E mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype N] [Nonempty N] [DecidableEq N]

/-- **BF-ROM Salted Updatable Encryption `IND$-CPA` Bound.** Against any `P`-bit-fixing oracle `O`,
every `T`-query adaptive adversary making at most `q` encryption or permitted update-token queries
has `IND$-CPA` advantage at most
`|U| * P / (|Salt| * |K|) + |U| * ((q + 1) * T + 2 * q) / |K| + q ^ 2 / |N|`, where
`U = ueComponent tokSet eStar` is disjoint from `corrupt`. -/
public theorem bfrom_saltedUE_indCpa_le {P q T : ℕ}
    (O : BitFixingOracle (UEDomain Salt K N) (BitString mLen) P)
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (B : UECpaOnline Salt K E corrupt N State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (ueCpaRealExp corrupt tokSet q) B)
      (bfromGame O (ueCpaIdealExp corrupt tokSet eStar q) B) : ℝ) ≤
      ((ueComponent tokSet eStar).card : ℝ) * (P : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((ueComponent tokSet eStar).card : ℝ) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          (Fintype.card K : ℝ) +
        ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  have hDisj : Disjoint (ueComponent tokSet eStar) corrupt :=
    (ueComponent_disjoint_corrupt_iff tokSet corrupt eStar).mpr hClean
  have h1 := ueCpaHybrid_decouple_le (q := q) O corrupt tokSet (ueComponent tokSet eStar) hDisj B hB
  have h2 := ueCpaHybrid_eq_ideal_le (q := q) O.toPMF corrupt tokSet eStar B
  have htri := NNReal.coe_le_coe.mpr
    (Game.advantage_triangle (bfromGame O (ueCpaRealExp corrupt tokSet q) B)
      (evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet (ueComponent tokSet eStar) q B))
      (bfromGame O (ueCpaIdealExp corrupt tokSet eStar q) B))
  simp only [bfromGame_eq, NNReal.coe_add] at h1 htri ⊢
  linarith

/-- **Pure-ROM Salted Updatable Encryption `IND$-CPA` Bound.** Junk-free corollary at `P = 0`. -/
public theorem rom_saltedUE_indCpa_le {q T : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (B : UECpaOnline Salt K E corrupt N State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle (uniformOracle (UEDomain Salt K N) (BitString mLen))
        (ueCpaRealExp corrupt tokSet q B))
      (evalAgainstOracle (uniformOracle (UEDomain Salt K N) (BitString mLen))
        (ueCpaIdealExp corrupt tokSet eStar q B)) : ℝ) ≤
      ((ueComponent tokSet eStar).card : ℝ) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          (Fintype.card K : ℝ) +
        ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let O0 : BitFixingOracle (UEDomain Salt K N) (BitString mLen) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  have h0 : O0.toPMF = uniformOracle (UEDomain Salt K N) (BitString mLen) :=
    BitFixingOracle.toPMF_empty_eq_uniformOracle (fun _ => 0)
  have h := bfrom_saltedUE_indCpa_le (q := q) O0 corrupt tokSet eStar hClean B hB
  simp only [bfromGame_eq, h0, Nat.cast_zero, mul_zero, zero_div, zero_add] at h
  exact h

/-- **Zero-Advice (`S = 0`) `AI-ROM` `IND$-CPA` Corollary.** Junk-free bound without `P` or
`slack`. -/
public theorem airom_saltedUE_indCpa_zero_advice_le {q T : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (A : UECpaAdversary Salt K E corrupt N State mLen 0) (hA : A.IsQueryBounded T) :
    (Game.advantage
      (ueCpaRealGame corrupt tokSet q A)
      (ueCpaIdealGame corrupt tokSet eStar q A) : ℝ) ≤
      ((ueComponent tokSet eStar).card : ℝ) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          (Fintype.card K : ℝ) +
        ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  let σ0 : BitString 0 := fun i => i.elim0
  have hconst (exp : UECpaOnline Salt K E corrupt N State mLen →
      ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool) :
      airomGame exp A = evalAgainstOracle (uniformOracle (UEDomain Salt K N) (BitString mLen))
        (exp (A.online σ0)) := by
    refine congrArg ((uniformOracle (UEDomain Salt K N) (BitString mLen)).bind ·) (funext fun H =>
      by rw [show A.preprocess H = σ0 from Subsingleton.elim _ _])
  rw [ueCpaRealGame, ueCpaIdealGame, hconst, hconst]
  exact rom_saltedUE_indCpa_le corrupt tokSet eStar hClean (A.online σ0) (hA.online_bounded σ0)

/-- **`AI-ROM` Salted Updatable Encryption `IND$-CPA` Bound (general `1 <= P`).** -/
public theorem airom_saltedUE_indCpa_le {S q T P : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (A : UECpaAdversary Salt K E corrupt N State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (ueCpaRealGame corrupt tokSet q A)
      (ueCpaIdealGame corrupt tokSet eStar q A) : ℝ) ≤
      ((ueComponent tokSet eStar).card : ℝ) * (P : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((ueComponent tokSet eStar).card : ℝ) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          (Fintype.card K : ℝ) +
        ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  exact airom_to_bfrom_distinguish_exp_of_le
    (ueCpaRealExp corrupt tokSet q) (ueCpaIdealExp corrupt tokSet eStar q)
    (fun _ hB => isQueryBounded_ueCpaRealExp corrupt tokSet hB)
    (fun _ hB => isQueryBounded_ueCpaIdealExp corrupt tokSet eStar hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedUE_indCpa_le O corrupt tokSet eStar hClean (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` `IND$-CPA` Bound.** Optimizes `P` via
`Cslib.Crypto.AIROM.airom_sqrt_of_exp_le` for all `S, q, T : Nat` and `0 < slack`. -/
public theorem airom_saltedUE_indCpa_sqrt_le {S q T : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (A : UECpaAdversary Salt K E corrupt N State mLen S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (ueCpaRealGame corrupt tokSet q A)
      (ueCpaIdealGame corrupt tokSet eStar q A) : ℝ) ≤
      (1 + 2 * Real.log 2) *
          Real.sqrt (((ueComponent tokSet eStar).card : ℝ) * ((S : ℝ) + slack) *
            (((q + 1) * T + 2 * q : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        ((ueComponent tokSet eStar).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((ueComponent tokSet eStar).card : ℝ) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          (Fintype.card K : ℝ) +
        ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have hU_pos : (0 : ℝ) < (ueComponent tokSet eStar).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨eStar, self_mem_ueComponent tokSet eStar⟩
  have hSK_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := Salt)) (Fintype.card_pos (α := K))
  set uC : ℝ := ((ueComponent tokSet eStar).card : ℝ)
  set SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
  set tE : ℝ := (((q + 1) * T + 2 * q : ℕ) : ℝ)
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (ueCpaRealGame corrupt tokSet q A)
      (ueCpaIdealGame corrupt tokSet eStar q A) : ℝ))
    (SK := SK / uC) (num := ((S : ℝ) + slack) * tE)
    (rest := uC * tE / (Fintype.card K : ℝ) + ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ))
    (slack := slack) (div_pos hSK_pos hU_pos) (by positivity) fun P hP => by
      have hp := airom_saltedUE_indCpa_le (q := q) corrupt tokSet eStar hClean A hA hP hslack
      have h1 : uC * (P : ℝ) / SK = (P : ℝ) / (SK / uC) := by field_simp [hU_pos.ne', hSK_pos.ne']
      have h2 : Real.log 2 * ((S : ℝ) + slack) * tE / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * tE) / (P : ℝ) := by ring
      change _ ≤ uC * (P : ℝ) / SK + uC * tE / (Fintype.card K : ℝ) +
          ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ) +
          2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * tE / (P : ℝ)))) +
          (2 : ℝ) ^ (-slack) at hp
      rw [h1, h2] at hp; linarith
  have hrad : ((S : ℝ) + slack) * tE / (SK / uC) = uC * ((S : ℝ) + slack) * tE / SK := by
    field_simp [hU_pos.ne', hSK_pos.ne']
  have hinv : 1 / (SK / uC) = uC / SK := by field_simp [hU_pos.ne', hSK_pos.ne']
  rw [hrad, hinv] at h
  linarith

end MainBounds

private theorem ueCpa_asymp_step {E Ucard S q T Scard Kcard Ncard n : ℕ} {adv : ℝ}
    (hSalt_pos : 0 < Scard) (hUE : Ucard ≤ E) (hKn : 2 ^ n ≤ Kcard) (hNn : 2 ^ n ≤ Ncard)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt ((Ucard : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          (((q + 1) * T + 2 * q : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) +
      (Ucard : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
      (Ucard : ℝ) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (Kcard : ℝ) +
      ((q * q : ℕ) : ℝ) / (Ncard : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((E * ((q + 1) * T + 2 * q) : ℕ) : ℝ) *
        ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
      ((E + E * ((q + 1) * T + 2 * q) + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK' : (2 : ℝ) ^ n ≤ (Kcard : ℝ) := by exact_mod_cast hKn
  have hN' : (2 : ℝ) ^ n ≤ (Ncard : ℝ) := by exact_mod_cast hNn
  have hSK' : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hKn.trans (Nat.le_mul_of_pos_left Kcard hSalt_pos)
  have hUER : (Ucard : ℝ) ≤ (E : ℝ) := by exact_mod_cast hUE
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  set tE : ℝ := (((q + 1) * T + 2 * q : ℕ) : ℝ)
  have hrad : (Ucard : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * tE / ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((E * ((q + 1) * T + 2 * q) : ℕ) : ℝ) *
        ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    have h1 : (Ucard : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * tE / ((Scard : ℝ) * (Kcard : ℝ)) ≤
        (E : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * tE / ((Scard : ℝ) * (Kcard : ℝ)) := by gcongr
    have h2 : (E : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * tE / ((Scard : ℝ) * (Kcard : ℝ)) =
        ((E * ((q + 1) * T + 2 * q) : ℕ) : ℝ) *
          ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
            ((n + 1 : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) := by
      simp only [tE]; push_cast; ring
    exact h1.trans (h2.le.trans (by gcongr))
  have hts : (1 + 2 * Real.log 2) * Real.sqrt ((Ucard : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * tE /
      ((Scard : ℝ) * (Kcard : ℝ))) ≤
      3 * Real.sqrt (((E * ((q + 1) * T + 2 * q) : ℕ) : ℝ) *
        ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :=
    mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : (Ucard : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) ≤ (E : ℝ) / (2 : ℝ) ^ n := by gcongr
  have ht2 : (Ucard : ℝ) * tE / (Kcard : ℝ) ≤ (E : ℝ) * tE / (2 : ℝ) ^ n := by gcongr
  have ht3 : ((q * q : ℕ) : ℝ) / (Ncard : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  have hsum : (E : ℝ) / (2 : ℝ) ^ n + (E : ℝ) * tE / (2 : ℝ) ^ n +
      ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n =
      ((E + E * ((q + 1) * T + 2 * q) + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    simp only [tE]; push_cast; ring
  linarith

/-- **Asymptotic `AI-ROM` Salted Updatable Encryption `IND$-CPA` Security.** For polynomially
bounded `(E, q, T)`, advice `S` with `Negligible (S n / (|Salt n| * |K n|))`, eventually
`2 ^ n <= |K n|`, `2 ^ n <= |N n|`, clean challenge epoch `eStar n`, and eventually
`(A n).IsQueryBounded (T n)`, every adversary family has negligible `IND$-CPA` advantage. -/
public theorem negligible_airom_saltedUE_indCpa
    {Salt K N State : ℕ → Type} {E mLen S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (hE : PolynomiallyBounded E) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (N n))
    (corrupt : ∀ n, Finset (Fin (E n))) (tokSet : ∀ n, Finset (Fin (E n) × Fin (E n)))
    (eStar : ∀ n, Fin (E n))
    (hClean : ∀ᶠ n in Filter.atTop, ∀ e ∈ corrupt n, ¬ ueReachable (tokSet n) (eStar n) e)
    (A : ∀ n, UECpaAdversary (Salt n) (K n) (E n) (corrupt n) (N n) (State n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (ueCpaRealGame (corrupt n) (tokSet n) (q n) (A n))
      (ueCpaIdealGame (corrupt n) (tokSet n) (eStar n) (q n) (A n))) := by
  let tE : ℕ → ℕ := fun n => (q n + 1) * T n + 2 * q n
  have htE : PolynomiallyBounded tE :=
    ((hq.add (PolynomiallyBounded.const 1)).mul hT).add ((PolynomiallyBounded.const 2).mul hq)
  let polyA : ℕ → ℕ := fun n => E n * tE n
  let polyB : ℕ → ℕ := fun n => E n + E n * tE n + q n * q n
  have hpolyA : PolynomiallyBounded polyA := hE.mul htE
  have hpolyB : PolynomiallyBounded polyB := (hE.add (hE.mul htE)).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (ueCpaRealGame (corrupt n) (tokSet n) (q n) (A n))
        (ueCpaIdealGame (corrupt n) (tokSet n) (eStar n) (q n) (A n)) : ℝ) ≤
        3 * Real.sqrt ((polyA n : ℝ) *
            ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
              ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
          (polyB n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hN, hClean, hA] with n hKn hNn hCn hAn
    have hUE : (ueComponent (tokSet n) (eStar n)).card ≤ E n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (ueComponent (tokSet n) (eStar n))
    exact ueCpa_asymp_step Fintype.card_pos hUE hKn hNn
      (airom_saltedUE_indCpa_sqrt_le (corrupt n) (tokSet n) (eStar n) hCn (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedUpdatableEnc
