/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CBCMAC
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete finite-resource bounds, reduction steps, and non-vacuity for CBC-MAC

This module packages the finite collision, MAC-forgery, and length-extension bounds of
`CslibFrontier/Crypto/Computational/CBCMAC.lean` into finite concrete advantage/forgery bounds,
resource-parametric `Game.IndistinguishableWithin` / `Game.SuccWithin` conditional reduction steps,
and concrete non-vacuity separation theorems via the `1`-query `cbcExtensionForger`.

Scope caveat (`#4088`, `#5285`, `#5293`): the `…_of_reduction_within` theorems below are
conditional algebraic reduction steps—not the cited [BonehShoup2023] Theorem 6.2 / 6.3 / 6.8
endpoints—taking an explicit reduction-admissibility hypothesis `hwithin`, with no encoded
TM/Word-RAM running-time or `#5285` description-size certificate. Instantiating `{TargetWithin}` or
`{PRFWithin}` with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `Game.IndistinguishableWithin`/`Game.SuccWithin` (and for `Game.WithinQueries`, any
length-preserving `n`-bit-key PRF already suffers `≥ 1 - 2^(-n)` advantage at `2` queries).
For uniform `IsOraclePPT` PRF and MAC security, see
`CslibFrontier/Crypto/Computational/CBCMAC.lean`.

## Main results

* `Cslib.Crypto.advantage_cbcMac_fixedBlock_le`,
  `Cslib.Crypto.succProbability_macSufCmaGameOn_fixedBlock_le`,
  `Cslib.Crypto.succProbability_eufCmaGame_cbcFixedBlockMAC_le`: finite concrete hybrid/forgery
  inequalities matching `CBCMAC.lean`'s certified reductions (`cbcMacToPrfDistinguisher`,
  `lengthPrependedToPrfDistinguisher`, `cbcFixedBlockMacToPrfDistinguisher`,
  `restrictLengthDistinguisher`).
* `Cslib.Crypto.cbcMac_prefixFree_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within`,
  `Cslib.Crypto.cbcFixedBlockMAC_eufCma_succWithin_of_reduction_within`: resource-parametric
  conditional reduction steps over `{TargetWithin}` and `{PRFWithin}`.
* `Cslib.Crypto.isQueryBounded_cbcExtensionForger`,
  `Cslib.Crypto.succProbability_cbcExtensionForger_eq_one`,
  `Cslib.Crypto.not_succWithin_cbcMacFamily_of_within`,
  `Cslib.Crypto.not_succWithin_cbcMacFamily_queries`: concrete `1`-query length-extension
  non-vacuity separation against unmodified zero-IV CBC-MAC over `lpBlockValid (fun _ => 2)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.3 (Theorem 6.2), Section 6.4 (Theorem 6.3, Section 6.4.3), Section 6.6 (Theorem 6.8).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite concrete fixed-block and length-prepended CBC-MAC inequalities -/

private theorem fixedBlock_sub_cbcBlockValid {ℓ : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (hpos : 0 < ℓ n) (w : List Bool) (hw : w.length = ℓ n * n) :
    cbcBlockValid ℓ n w = true := by
  simp [cbcBlockValid, hw, hn, hpos, Nat.mul_mod_left]

/-- **Finite concrete fixed-block basic CBC-MAC PRF bound** at `n ≥ 1` with `0 < ℓ n`: the
advantage of `adversary` on `ℓ n * n`-bit inputs is at most the length-preserving PRF advantage of
`cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary)` (making
at most `q * ℓ n` queries) plus `q ^ 2 * (ℓ n) ^ 2 / (2 * 2 ^ n)`. -/
theorem advantage_cbcMac_fixedBlock_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) {n q : ℕ}
    (hn : 0 < n) (hpos : 0 < ℓ n) (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family
          (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))
          n))
        (ProbComp.eval (prfIdealGame id id
          (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))
          n)) +
      (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) := by
  have hsub := fixedBlock_sub_cbcBlockValid hn hpos
  rw [← eval_prfRealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m)
      (fun key _ _ => length_cbcMacFamily hlen key _) hsub adversary,
    ← eval_prfIdealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m) hsub adversary]
  exact advantage_cbcMac_le hlen ℓ _
    (isQueryBounded_restrictLengthDistinguisher _ adversary hq)
    (isPrefixFreeOn_restrictLengthDistinguisher _ adversary n)

/-- **Finite concrete `macSufCmaGameOn` forgery bound for fixed-block basic CBC-MAC** at `n ≥ 1`
with `0 < ℓ n`, using `cbcFixedBlockMacToPrfDistinguisher ℓ adversary` (`≤ (q + 1) * ℓ n`
queries). -/
theorem succProbability_macSufCmaGameOn_fixedBlock_le
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (adversary : Forger) {n q : ℕ}
    (hn : 0 < n) (hpos : 0 < ℓ n) (hq : (adversary n []).IsQueryBounded q) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (fun m msg => msg.length == ℓ m * m) (cbcMacFamily family)
            adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cbcFixedBlockMacToPrfDistinguisher ℓ adversary) n))
        (ProbComp.eval (prfIdealGame id id (cbcFixedBlockMacToPrfDistinguisher ℓ adversary) n)) +
      ((q : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n := by
  have hmac := succProbability_macSufCmaGameOn_le
    (valid := fun m q => q.length == ℓ m * m)
    (fun key query _ => length_cbcMacFamily hlen key query) adversary n
  rw [eval_prfRealGameOn_length_eq, eval_prfIdealGameOn_length_eq] at hmac
  have hprf := advantage_cbcMac_fixedBlock_le hlen ℓ
    (macToPrfOnDistinguisher (fun m q => q.length == ℓ m * m) id adversary)
    hn hpos (isQueryBounded_macToPrfOnDistinguisher _ id adversary hq)
  rw [Nat.cast_add, Nat.cast_one] at hprf
  exact hmac.trans (add_le_add hprf le_rfl)

/-- **Finite concrete `EUFCMA` forgery bound for `cbcFixedBlockMAC`**, following from
`succProbability_sufCmaGame_cbcFixedBlockMAC_le` and `succProbability_eufCmaGame_le_sufCmaGame`. -/
theorem succProbability_eufCmaGame_cbcFixedBlockMAC_le (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (adversary : Forger) {n q : ℕ} (hn : 0 < n) (hpos : 0 < ℓ n)
    (hq : (adversary n []).IsQueryBounded q) :
    Game.succProbability
        (ProbComp.eval ((cbcFixedBlockMAC ℓ hℓ family hpoly).eufCmaGame adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cbcFixedBlockMacToPrfDistinguisher ℓ adversary) n))
        (ProbComp.eval (prfIdealGame id id (cbcFixedBlockMacToPrfDistinguisher ℓ adversary) n)) +
      ((q : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n :=
  ((cbcFixedBlockMAC ℓ hℓ family hpoly).succProbability_eufCmaGame_le_sufCmaGame adversary n).trans
    (succProbability_sufCmaGame_cbcFixedBlockMAC_le ℓ hℓ hpoly hlen adversary hn hpos hq)

/-! ### Conditional algebraic reduction steps over `{TargetWithin}` and `{PRFWithin}` -/

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.3
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for prefix-free
basic CBC-MAC, with no encoded TM/Word-RAM running-time or `#5285` description-size certificate
(`#4088`, `#5285`, `#5293`). Instantiating `{TargetWithin}`/`{PRFWithin}` with
unbounded-description computational classes collapses computational security under pointwise
`Game.IndistinguishableWithin`. -/
theorem cbcMac_prefixFree_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hpf : ∀ n r adversary, TargetWithin n r adversary →
      IsPrefixFreeOn (cbcBlockValid ℓ n) n (adversary n []))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r) (cbcMacToPrfDistinguisher ℓ adversary)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGameOn (cbcBlockValid ℓ) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (cbcBlockValid ℓ) id adversary n))
      TargetWithin
      (fun n r => ε_prf n (mapRes n r) + (q n r : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) :=
  fun n r adversary hw =>
    (advantage_cbcMac_le hlen ℓ adversary (hq n r adversary hw) (hpf n r adversary hw)).trans
      (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl)

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.3
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for fixed-block
basic CBC-MAC at `n ≥ 1` with `0 < ℓ n`, with no encoded TM/Word-RAM running-time or `#5285`
description-size certificate (`#4088`, `#5285`, `#5293`). -/
theorem cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 1 ≤ n → 0 < ℓ n)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r)
        (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n))
      TargetWithin
      (fun n r =>
        if n = 0 then 1
        else ε_prf n (mapRes n r) + (q n r : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) := by
  intro n r adversary hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    exact Game.advantage_le_one _ _
  · simp only [hn.ne', ↓reduceIte]
    exact (advantage_cbcMac_fixedBlock_le hlen ℓ adversary hn (hpos n hn)
      (hq n r adversary hw)).trans
      (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl)

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.3 / 6.8
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for
length-prepended CBC-MAC, with no encoded TM/Word-RAM running-time or `#5285` description-size
certificate (`#4088`, `#5285`, `#5293`). -/
theorem lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r) (lengthPrependedToPrfDistinguisher L adversary)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (prfRealGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (lpBlockValid L) id adversary n))
      TargetWithin
      (fun n r =>
        if L n < 2 ^ n then
          ε_prf n (mapRes n r) + (q n r : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n)
        else 1) := by
  intro n r adversary hw
  by_cases hL : L n < 2 ^ n
  · simp only [hL, ↓reduceIte]
    exact (advantage_lengthPrependedCbcMac_le hlen L adversary hL (hq n r adversary hw)).trans
      (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl)
  · simp only [hL, ↓reduceIte]
    exact Game.advantage_le_one _ _

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.2 / 6.3
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for
`cbcFixedBlockMAC.SUFCMA` at `n ≥ 1` with `0 < ℓ n`, with no encoded TM/Word-RAM running-time or
`#5285` description-size certificate (`#4088`, `#5285`, `#5293`). -/
theorem cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within
    (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hpos : ∀ n, 1 ≤ n → 0 < ℓ n)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r) (cbcFixedBlockMacToPrfDistinguisher ℓ adversary)) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval ((cbcFixedBlockMAC ℓ hℓ family hpoly).sufCmaGame adversary n))
      TargetWithin
      (fun n r =>
        if n = 0 then 1
        else ε_prf n (mapRes n r) +
          ((q n r : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) := by
  intro n r adversary hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    exact Game.succProbability_le_one _
  · simp only [hn.ne', ↓reduceIte]
    exact (succProbability_sufCmaGame_cbcFixedBlockMAC_le ℓ hℓ hpoly hlen adversary hn
      (hpos n hn) (hq n r adversary hw)).trans
      (add_le_add (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl) le_rfl)

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.2 / 6.3
endpoint—for `cbcFixedBlockMAC.EUFCMA`, derived directly from
`cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within`. -/
theorem cbcFixedBlockMAC_eufCma_succWithin_of_reduction_within
    (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hpos : ∀ n, 1 ≤ n → 0 < ℓ n)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r) (cbcFixedBlockMacToPrfDistinguisher ℓ adversary)) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval ((cbcFixedBlockMAC ℓ hℓ family hpoly).eufCmaGame adversary n))
      TargetWithin
      (fun n r =>
        if n = 0 then 1
        else ε_prf n (mapRes n r) +
          ((q n r : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) :=
  fun n r adversary hw =>
    ((cbcFixedBlockMAC ℓ hℓ family hpoly).succProbability_eufCmaGame_le_sufCmaGame adversary
      n).trans
      (cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within ℓ hℓ hpos hpoly hlen hprf mapRes q hq
        hwithin n r adversary hw)

/-! ### Concrete `1`-query non-vacuity via the length-extension forger -/

/-- `cbcExtensionForger` makes at most `1` signing query. -/
theorem isQueryBounded_cbcExtensionForger (n : ℕ) : (cbcExtensionForger n []).IsQueryBounded 1 := by
  unfold cbcExtensionForger
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- `cbcExtensionForger` achieves success probability `1` against unmodified zero-IV CBC-MAC at
every positive security parameter `n ≥ 1`. -/
theorem succProbability_cbcExtensionForger_eq_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {n : ℕ} (hn : 0 < n) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family)
            cbcExtensionForger n)) = 1 := by
  rw [eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger hlen hn]
  simp [Game.succProbability]

/-- General concrete non-vacuity: unmodified zero-IV CBC-MAC on `2`-block domains fails
`Game.SuccWithin Within ε` for every admissibility predicate `Within` admitting
`cbcExtensionForger` at some `n ≥ 1` and `r` where `ε n r < 1`. -/
theorem not_succWithin_cbcMacFamily_of_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : ∃ n ≥ 1, ∃ r, Within n r cbcExtensionForger ∧ ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family) adversary n))
      Within ε := by
  intro hsec
  obtain ⟨n, hn, r, hwr, hlt⟩ := hw
  have hle1 := hsec n r cbcExtensionForger hwr
  rw [succProbability_cbcExtensionForger_eq_one hlen hn] at hle1
  exact not_lt_of_ge hle1 hlt

/-- Query-bounded non-vacuity: unmodified zero-IV CBC-MAC fails `Game.SuccWithin Game.WithinQueries`
for every concrete bound `ε` strictly below `1` at `q = 1`. -/
theorem not_succWithin_cbcMacFamily_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0} (hn : ∃ n ≥ 1, ε n 1 < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family) adversary n))
      Game.WithinQueries ε :=
  let ⟨n, hn1, hlt⟩ := hn
  not_succWithin_cbcMacFamily_of_within hlen ⟨n, hn1, 1, isQueryBounded_cbcExtensionForger n, hlt⟩

end Cslib.Crypto
