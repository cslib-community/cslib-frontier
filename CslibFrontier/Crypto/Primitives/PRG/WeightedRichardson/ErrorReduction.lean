/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Basic
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.CayleyTower
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Construction
public import Mathlib.Data.Nat.Log
import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-box Richardson–INW error reduction and algebraic Nisan–Richardson WPRG

This module packages the quantitative parameter choices and error-reduction theorems built on
`WeightedPRG.richardsonINW` (`WeightedRichardson.Construction`) and small-bias `CayleyTower`
expanders (`WeightedRichardson.CayleyTower`):

1. **Black-box Richardson–INW error reduction (`exists_richardsonINW_error_reduction`):**
   Given any base `WeightedPRG (BitString s₀) Bool L` (`L ≥ 1`) with pointwise weight bound
   `2 ^ bW` and width-`w` ROBP fooling error `δ₀` satisfying `4 * L * δ₀ ≤ (2 * (L + 1))⁻¹`,
   setting `k = richardsonOrder L t`, `d = richardsonTowerDepth L t`, and
   `m = richardsonEdgeHalfBits s₀ L w t bW` yields a small-bias `CayleyTower` `τ` satisfying
   `IsRichardsonINWReduction`: `2 ^ (-t)` fooling in both full `[0, L)` row-`ℓ₁` transition-matrix
   norm and acceptance probability, `L₁`-weight at most `(2 * (L + 1)) ^ k * (2 ^ bW) ^ k`, and
   additive seed overhead `O((t + k * bW + log(L w) + log(s₀ + 1)) * log(k + 1))`.
2. **Algebraic/non-uniform Nisan + Richardson–INW WPRG core (`nisanBaseWPRG`,
   `foolsWidth_nisanBaseWPRG`, `exists_nisanRichardson_wprg`):**
   This module formalizes only the algebraic/non-uniform finite-function core (not the full
   logspace-uniform `MultiTapeTM` evaluation theorems of `[CohenDoronRenardSberloTaShma2021]`
   Theorem 2 / Corollaries 15–16; deterministic space-bounded evaluation of the AGHP expander tower
   and WPRG weights is tracked in `#13351`). Instantiating the base generator with `nisanBaseWPRG`
   (truncated `Cslib.Crypto.PRG.Nisan.bitGenerator`) gives error `2 ^ (-t)`, `L₁`-weight at most
   `(2 * (L + 1)) ^ k` (`poly(L, 2 ^ t)`), and seed length
   `O(log L * log(L w) + (t + log(L w)) * log(k + 1))`.

## Main definitions

* `Cslib.Crypto.PRG.richardsonOrder`, `Cslib.Crypto.PRG.richardsonTowerDepth`,
  `Cslib.Crypto.PRG.richardsonEdgeHalfBits`: explicit Richardson order `k`, Cayley tower depth `d`,
  and per-level edge-label half-width `m`.
* `Cslib.Crypto.PRG.IsRichardsonINWReduction`: bundled `Prop`-valued specification of the spectral
  expansion, seed-cardinality, `L₁`-weight, row-`ℓ₁`, and acceptance-fooling guarantees.
* `Cslib.Crypto.PRG.nisanBaseBlockLen`, `Cslib.Crypto.PRG.nisanBaseSeedLen`,
  `Cslib.Crypto.PRG.nisanBaseWPRG`: truncated unit-weight Nisan base WPRG on `BitString s₀`.

## Main results

* `Cslib.Crypto.PRG.exists_richardsonINW_error_reduction`: algebraic/non-uniform black-box
  Richardson–INW WPRG error-reduction step (logspace-uniform evaluation tracked in `#13351`).
* `Cslib.Crypto.PRG.foolsWidth_nisanBaseWPRG`: `(8 * L * (L + 1))⁻¹` width-`w` ROBP fooling bound
  for the truncated unit-weight Nisan base generator `nisanBaseWPRG L w` (`L ≥ 1`).
* `Cslib.Crypto.PRG.exists_nisanRichardson_wprg`: algebraic/non-uniform Nisan + Richardson–INW
  WPRG core (logspace-uniform evaluation tracked in `#13351`).

## Implementation notes

The five parameter formulas (`richardsonOrder`, `richardsonTowerDepth`, `richardsonEdgeHalfBits`,
`nisanBaseBlockLen`, `nisanBaseSeedLen`) are reducible `abbrev`s so theorem statements remain free
of inline `let`-binders while staying definitionally transparent to arithmetic tactics. Bundling
the five error-reduction conclusions into the `Prop`-valued structure `IsRichardsonINWReduction`
gives callers named fields (`spectralExpansion_le`, `card_seed_le`, `l1Weight_le`, `rowL1_le`,
`foolsWidth`) without positional projection chains.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [M. Braverman, G. Cohen, S. Garg, *Pseudorandom Pseudo-Distributions with Near-Optimal Error
  for Read-Once Branching Programs*][BravermanCohenGarg2020]
* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
* [W. M. Hoza, *Recent Progress on Derandomizing Space-Bounded Computation*][Hoza2022]
* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [E. Pyne and S. Vadhan, *Pseudodistributions That Beat All Pseudorandom
  Generators*][PyneVadhan2021]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.RotationMap Finset Matrix
open scoped BigOperators

/-! ### Richardson–INW parameter schedule and reduction specification -/

/-- Richardson truncation order `k = ⌊(t + 1) / ⌊log₂(2(L + 1))⌋⌋ + 1` achieving error
`≤ 2 ^ (-(t + 1))` from base contraction factor `(2 * (L + 1))⁻¹`. -/
abbrev richardsonOrder (L t : ℕ) : ℕ :=
  (t + 1) / Nat.log2 (2 * (L + 1)) + 1

/-- Cayley expander tower depth `d = ⌈log₂ k⌉` needed to supply `2 ^ d ≥ k` block seeds. -/
abbrev richardsonTowerDepth (L t : ℕ) : ℕ :=
  Nat.clog 2 (richardsonOrder L t)

/-- Half the per-level edge-label bit length `m = 2 * M` in the small-bias `CayleyTower` used for
Richardson–INW error reduction from base seed length `s₀` and weight exponent `bW`. -/
abbrev richardsonEdgeHalfBits (s₀ L w t bW : ℕ) : ℕ :=
  2 * (t + richardsonOrder L t * (Nat.clog 2 (L + 1) + bW + 1) + richardsonTowerDepth L t +
    Nat.clog 2 (w + 1) + Nat.clog 2 (s₀ + 4) + 6)

/-- Specification satisfied by a Richardson–INW Cayley expander tower `τ` for a base WPRG:
spectral expansion at every level, total seed-space size, `L₁`-weight bound `weightBound`,
full `[0, L)` row-`ℓ₁` transition-matrix fooling within `2 ^ (-t)`, and acceptance-probability
fooling of all width-`w` length-`L` Boolean ROBPs within `2 ^ (-t)`. -/
structure IsRichardsonINWReduction {s₀ L k m d : ℕ} (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (w t : ℕ) (weightBound : ℝ)
    (τ : CayleyTower (s₀ + 2) m d) : Prop where
  /-- Spectral expansion bound at every level of the Cayley expander tower. -/
  spectralExpansion_le : ∀ r : Fin d,
    (cubeCayley (τ r)).spectralExpansion ≤ ((s₀ + 2 : ℕ) + 2 * (m : ℝ) * d) / 2 ^ m
  /-- Total seed-space cardinality bound. -/
  card_seed_le : Fintype.card (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) ≤
    2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d)
  /-- `L₁`-weight norm bound for the resulting WPRG. -/
  l1Weight_le : (base.richardsonINW hk τ).l1Weight ≤ weightBound
  /-- Full `[0, L)` row-`ℓ₁` transition-matrix fooling for all width-`w` Boolean ROBPs. -/
  rowL1_le : ∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S ≤ w →
    ∀ (P : ReadOnceProgram L S Bool) (s : S),
      ∑ u : S, |(base.richardsonINW hk τ).intervalMatrix P 0 L s u -
        intervalProd (stepMatrix P) 0 L s u| ≤ ((2 : ℝ) ^ t)⁻¹
  /-- Acceptance-probability fooling for all width-`w` length-`L` Boolean ROBPs. -/
  foolsWidth : (base.richardsonINW hk τ).FoolsWidth w ((2 : ℝ) ^ t)⁻¹

/-! ### Quantitative error bounds and black-box error reduction -/

private theorem nat_le_two_pow_clog (n : ℕ) : n ≤ 2 ^ Nat.clog 2 n :=
  Nat.le_pow_clog Nat.one_lt_two n

private theorem card_cutConfig_le_two_pow_clog (L k : ℕ) :
    Fintype.card (CutConfig L k) ≤ 2 ^ (k * Nat.clog 2 (L + 1)) := by
  calc Fintype.card (CutConfig L k)
      ≤ (L + 1) ^ k := card_cutConfig_le_pow L k
    _ ≤ (2 ^ Nat.clog 2 (L + 1)) ^ k := Nat.pow_le_pow_left (nat_le_two_pow_clog (L + 1)) k
    _ = 2 ^ (k * Nat.clog 2 (L + 1)) := by rw [← pow_mul, Nat.mul_comm]

private theorem eight_mul_sq_le_two_pow {n : ℕ} (hn : 11 ≤ n) : 8 * n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn11 : 11 ≤ n
    · have hih := ih hn11
      rw [pow_succ' 2 n]
      nlinarith
    · obtain rfl : n = 10 := by omega
      norm_num

private theorem richardson_truncation_le {L t : ℕ} {δ₀ : ℝ} (hL : 1 ≤ L) (hδ₀ : 0 ≤ δ₀)
    (hsmall : 4 * (L : ℝ) * δ₀ ≤ ((2 * (L + 1) : ℕ) : ℝ)⁻¹) :
    (4 * (L : ℝ) * δ₀) ^ richardsonOrder L t ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := by
  have hlog_pos : 1 ≤ Nat.log2 (2 * (L + 1)) := (Nat.le_log2 (by omega)).mpr (by omega)
  have h2pow_le : 2 ^ Nat.log2 (2 * (L + 1)) ≤ 2 * (L + 1) := Nat.log2_self_le (by omega)
  have hk_mul : t + 1 ≤ richardsonOrder L t * Nat.log2 (2 * (L + 1)) := by
    dsimp only [richardsonOrder]
    rw [Nat.add_mul, one_mul]
    have hdiv := Nat.div_add_mod (t + 1) (Nat.log2 (2 * (L + 1)))
    have hmod := Nat.mod_lt (t + 1) hlog_pos
    rw [Nat.mul_comm] at hdiv
    omega
  have hden : (2 : ℝ) ^ (t + 1) ≤ ((2 * (L + 1) : ℕ) : ℝ) ^ richardsonOrder L t := by
    calc (2 : ℝ) ^ (t + 1)
        ≤ (2 : ℝ) ^ (richardsonOrder L t * Nat.log2 (2 * (L + 1))) :=
          pow_le_pow_right₀ one_le_two hk_mul
      _ = ((2 : ℝ) ^ Nat.log2 (2 * (L + 1))) ^ richardsonOrder L t := by
          rw [Nat.mul_comm, pow_mul]
      _ ≤ ((2 * (L + 1) : ℕ) : ℝ) ^ richardsonOrder L t := by
          gcongr
          exact_mod_cast h2pow_le
  calc (4 * (L : ℝ) * δ₀) ^ richardsonOrder L t
      ≤ (((2 * (L + 1) : ℕ) : ℝ)⁻¹) ^ richardsonOrder L t :=
        pow_le_pow_left₀ (by positivity) hsmall _
    _ = (((2 * (L + 1) : ℕ) : ℝ) ^ richardsonOrder L t)⁻¹ := inv_pow _ _
    _ ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := inv_anti₀ (by positivity) hden

/-- Numerator absorption bound for `cayley_tower_error_le`: `(s₀ + 2) + 2 * (2 * M) * d ≤ 2 ^ M`. -/
private theorem cayley_tower_num_le {s₀ L w t bW k d M : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t)
    (hk1 : 1 ≤ k)
    (hM : M = t + k * (Nat.clog 2 (L + 1) + bW + 1) + d +
      Nat.clog 2 (w + 1) + Nat.clog 2 (s₀ + 4) + 6) :
    (((s₀ + 2 : ℕ) : ℝ) + 2 * ((2 * M : ℕ) : ℝ) * d) ≤ (2 : ℝ) ^ M := by
  have hclL : 1 ≤ Nat.clog 2 (L + 1) := Nat.clog_pos Nat.one_lt_two (by omega)
  have hcls : 2 ≤ Nat.clog 2 (s₀ + 4) :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 1 < s₀ + 4)
  have hkm : 2 ≤ k * (Nat.clog 2 (L + 1) + bW + 1) := by nlinarith
  have hM11 : 11 ≤ M := by omega
  have h2md : 2 * (2 * M) * d ≤ 4 * M ^ 2 := by nlinarith
  have h8 : 8 * M ^ 2 ≤ 2 ^ M := eight_mul_sq_le_two_pow hM11
  have hpow1 : 2 ^ M = 2 ^ (M - 2) * 2 ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hs0_le : s₀ + 2 ≤ 2 ^ (M - 2) :=
    (by omega : s₀ + 2 ≤ s₀ + 4).trans <|
      (nat_le_two_pow_clog (s₀ + 4)).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hnat : s₀ + 2 + 2 * (2 * M) * d ≤ 2 ^ M :=
    (Nat.add_le_add hs0_le h2md).trans (by omega : 2 ^ (M - 2) + 4 * M ^ 2 ≤ 2 ^ M)
  exact_mod_cast hnat

private theorem cayley_tower_error_le {s₀ L w t bW : ℕ} {S : Type} [Fintype S]
    (hL : 1 ≤ L) (ht : 1 ≤ t) (hSw : Fintype.card S ≤ w) :
    (Fintype.card (CutConfig L (richardsonOrder L t)) : ℝ) *
      ((2 : ℝ) ^ richardsonTowerDepth L t - 1) *
      (((s₀ + 2 : ℕ) + 2 * (richardsonEdgeHalfBits s₀ L w t bW : ℝ) *
          richardsonTowerDepth L t) /
        2 ^ richardsonEdgeHalfBits s₀ L w t bW) *
      √(Fintype.card S) * (2 : ℝ) ^ (richardsonOrder L t - 1) *
      ((2 : ℝ) ^ bW) ^ richardsonOrder L t ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := by
  let k := richardsonOrder L t
  let d := richardsonTowerDepth L t
  let M : ℕ := t + k * (Nat.clog 2 (L + 1) + bW + 1) + d +
    Nat.clog 2 (w + 1) + Nat.clog 2 (s₀ + 4) + 6
  -- Step 1: Bound each factor individually by a power of `2`.
  have hnum_small : (((s₀ + 2 : ℕ) : ℝ) + 2 * ((2 * M : ℕ) : ℝ) * d) ≤ (2 : ℝ) ^ M :=
    cayley_tower_num_le hL ht (Nat.succ_pos _) rfl
  have hcut_le : (Fintype.card (CutConfig L k) : ℝ) ≤ (2 : ℝ) ^ (k * Nat.clog 2 (L + 1)) := by
    exact_mod_cast card_cutConfig_le_two_pow_clog L k
  have h2d_le : (2 : ℝ) ^ d - 1 ≤ (2 : ℝ) ^ d := sub_le_self _ zero_le_one
  have hsqrt_le : √(Fintype.card S) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := by
    have hSw' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := by
      exact_mod_cast (hSw.trans (Nat.le_succ w)).trans (nat_le_two_pow_clog (w + 1))
    exact Real.sqrt_le_iff.mpr
      ⟨by positivity, hSw'.trans (le_self_pow₀ (one_le_pow₀ one_le_two) (by decide))⟩
  have h2k_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)
  have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  -- Step 2: Combine all powers of `2` and compare the total exponent against `M`.
  let e : ℕ := k * Nat.clog 2 (L + 1) + d + Nat.clog 2 (w + 1) + k + k * bW
  have he : e + (t + 1) ≤ M := by
    have hdist : k * (Nat.clog 2 (L + 1) + bW + 1) = k * Nat.clog 2 (L + 1) + k * bW + k := by
      ring
    dsimp only [e, M]
    omega
  calc (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) *
        (((s₀ + 2 : ℕ) + 2 * ((2 * M : ℕ) : ℝ) * d) / 2 ^ (2 * M)) * √(Fintype.card S) *
        (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ bW) ^ k
      ≤ (2 : ℝ) ^ (k * Nat.clog 2 (L + 1)) * (2 : ℝ) ^ d *
          ((2 : ℝ) ^ M / (2 : ℝ) ^ (2 * M)) * (2 : ℝ) ^ Nat.clog 2 (w + 1) *
          (2 : ℝ) ^ k * ((2 : ℝ) ^ bW) ^ k := by gcongr
    _ = (2 : ℝ) ^ e / (2 : ℝ) ^ M := by
        have hpow_e : (2 : ℝ) ^ e =
            (2 : ℝ) ^ (k * Nat.clog 2 (L + 1)) * (2 : ℝ) ^ d *
              (2 : ℝ) ^ Nat.clog 2 (w + 1) * (2 : ℝ) ^ k * (2 : ℝ) ^ (k * bW) := by
          simp only [e, pow_add]
        rw [two_mul M, pow_add (2 : ℝ) M M, hpow_e, ← pow_mul, Nat.mul_comm bW k]
        field_simp
    _ ≤ ((2 : ℝ) ^ (t + 1))⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ one_le_two he

/-- Algebraic / non-uniform finite-function step for black-box Richardson–INW WPRG error reduction
(this does not formalize logspace-uniform `MultiTapeTM` evaluation as in
`[CohenDoronRenardSberloTaShma2021]` Theorem 2 / Lemma 13; uniform evaluation is tracked in
`#13351`):
given any base `WeightedPRG (BitString s₀) Bool L` (`L ≥ 1`) with pointwise weight bound
`Winf = 2 ^ bW` (`bW : ℕ`) that fools all width-`w` length-`L` Boolean ROBPs with error `δ₀`
satisfying `4 * L * δ₀ ≤ (2 * (L + 1))⁻¹`, for every target error exponent `t ≥ 1`, choosing
Richardson order `k = richardsonOrder L t`, INW depth `d = richardsonTowerDepth L t`, and
`m = richardsonEdgeHalfBits s₀ L w t bW`, there exists a small-bias `CayleyTower` `τ` satisfying
`IsRichardsonINWReduction` with `L₁`-weight bound `(2 * (L + 1)) ^ k * (2 ^ bW) ^ k`
(`poly(L, 2 ^ t)` for `bW = 0`).

Existence of `τ` uses AGHP powering fields; deterministic space-bounded `MultiTapeTM` evaluation
of `τ` and `W` is tracked in `#13351`. -/
theorem exists_richardsonINW_error_reduction {s₀ L w t bW : ℕ}
    (hL : 1 ≤ L) (ht : 1 ≤ t)
    (base : WeightedPRG (BitString s₀) Bool L) {δ₀ : ℝ}
    (hbaseW : ∀ y, |base.weight y| ≤ (2 : ℝ) ^ bW)
    (hbaseFool : base.FoolsWidth w δ₀)
    (hsmall : 4 * (L : ℝ) * δ₀ ≤ ((2 * (L + 1) : ℕ) : ℝ)⁻¹) :
    ∃ τ : CayleyTower (s₀ + 2) (richardsonEdgeHalfBits s₀ L w t bW) (richardsonTowerDepth L t),
      IsRichardsonINWReduction (Nat.le_pow_clog (by decide : 1 < 2) (richardsonOrder L t))
        base w t (((2 * (L + 1) : ℕ) : ℝ) ^ richardsonOrder L t *
          ((2 : ℝ) ^ bW) ^ richardsonOrder L t) τ := by
  let k := richardsonOrder L t
  let d := richardsonTowerDepth L t
  let m := richardsonEdgeHalfBits s₀ L w t bW
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hkd : k ≤ 2 ^ d := nat_le_two_pow_clog k
  have hm_ne : m ≠ 0 := by
    dsimp only [m, richardsonEdgeHalfBits]
    omega
  obtain ⟨T, hT⟩ := exists_cayleyTower (s₀ + 2) d hm_ne
  let W := base.richardsonINW hkd T
  -- Step 1: Combine Richardson truncation and Cayley-tower mixing bounds to get row-`ℓ₁` error.
  have hrow : ∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S ≤ w →
      ∀ (P : ReadOnceProgram L S Bool) (s : S),
        ∑ u : S, |W.intervalMatrix P 0 L s u - intervalProd (stepMatrix P) 0 L s u| ≤
          ((2 : ℝ) ^ t)⁻¹ := fun S _ _ hSw P s => by
    have hδ₀ : 0 ≤ δ₀ := (abs_nonneg _).trans (hbaseFool S hSw P)
    have hmain := base.sum_abs_intervalMatrix_richardsonINW_sub_le hk1 hkd T
      (one_le_pow₀ one_le_two) hbaseW hT (fun Q => hbaseFool S hSw Q) P s
    have hhalf : ((2 : ℝ) ^ (t + 1))⁻¹ + ((2 : ℝ) ^ (t + 1))⁻¹ = ((2 : ℝ) ^ t)⁻¹ := by
      rw [pow_succ', mul_inv]
      ring
    exact hmain.trans ((add_le_add (richardson_truncation_le hL hδ₀ hsmall)
      (cayley_tower_error_le hL ht hSw)).trans_eq hhalf)
  -- Step 2: Assemble the seed-space cardinality, `L₁`-weight, and acceptance-fooling bounds.
  refine ⟨T, {
    spectralExpansion_le := hT
    card_seed_le := ?_
    l1Weight_le := ?_
    rowL1_le := hrow
    foolsWidth := fun S _ hSw P => by
      classical
      exact W.foolsProgram_of_sum_abs_intervalMatrix_le P (hrow S hSw P P.start)
  }⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc Fintype.card (CutConfig L k) * 2 ^ (s₀ + 2 + 2 * m * d)
        ≤ 2 ^ (k * Nat.clog 2 (L + 1)) * 2 ^ (s₀ + 2 + 2 * m * d) :=
          Nat.mul_le_mul_right _ (card_cutConfig_le_two_pow_clog L k)
      _ = 2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d) := by
          rw [← pow_add]
          congr 1
          omega
  · refine (base.l1Weight_richardsonINW_le hk1 hkd T (one_le_pow₀ one_le_two) hbaseW).trans ?_
    have hcut : (Fintype.card (CutConfig L k) : ℝ) ≤ (L + 1 : ℝ) ^ k := by
      exact_mod_cast card_cutConfig_le_pow L k
    have h2 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)
    calc (Fintype.card (CutConfig L k) : ℝ) * (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ bW) ^ k
        ≤ (L + 1 : ℝ) ^ k * (2 : ℝ) ^ k * ((2 : ℝ) ^ bW) ^ k := by gcongr
      _ = ((2 * (L + 1) : ℕ) : ℝ) ^ k * ((2 : ℝ) ^ bW) ^ k := by
          rw [← mul_pow]
          push_cast
          ring

/-! ### Algebraic Nisan–Richardson WPRG instantiation -/

/-- Block bit-length `n₀ = 2 * (3 * ⌈log₂ L⌉ + ⌈log₂ w⌉ + 4)` of `nisanBaseWPRG L w`. -/
abbrev nisanBaseBlockLen (L w : ℕ) : ℕ :=
  2 * (3 * Nat.clog 2 L + Nat.clog 2 w + 4)

/-- Total bit-length `s₀ = n₀ + ⌈log₂ L⌉ * (3 * n₀ - 1)` of the base seed for `nisanBaseWPRG L w`
(independent of the Richardson error exponent `t`). -/
abbrev nisanBaseSeedLen (L w : ℕ) : ℕ :=
  nisanBaseBlockLen L w + Nat.clog 2 L * (3 * nisanBaseBlockLen L w - 1)

/-- Truncated unit-weight Nisan base WPRG of length `L` targeting width `w`, using block length
`n₀ = nisanBaseBlockLen L w` and `r = Nat.clog 2 L` hash seeds (independent of the Richardson
error exponent `t`), with an explicit computable seed packing from
`BitString (nisanBaseSeedLen L w)` into `Nisan.BitSeed n₀ r`. -/
def nisanBaseWPRG (L w : ℕ) : WeightedPRG (BitString (nisanBaseSeedLen L w)) Bool L :=
  let r := Nat.clog 2 L
  let n₀ := nisanBaseBlockLen L w
  have hLL' : L ≤ 2 ^ r * n₀ :=
    (Nat.le_pow_clog (by decide : 1 < 2) L).trans
      (Nat.le_mul_of_pos_right _ (by
        dsimp only [n₀, nisanBaseBlockLen]
        omega))
  let eSeed : BitString (n₀ + r * (3 * n₀ - 1)) ≃ Nisan.BitSeed n₀ r :=
    (Fin.appendEquiv n₀ (r * (3 * n₀ - 1))).symm.trans <|
      Equiv.prodCongr (Equiv.refl (BitString n₀)) <|
        blocksEquiv.trans <|
          Equiv.arrowCongr (Equiv.refl (Fin r)) <|
            (Equiv.arrowCongr (finCongr (by omega : 3 * n₀ - 1 = (n₀ + n₀ - 1) + n₀))
              (Equiv.refl Bool)).trans (Fin.appendEquiv (n₀ + n₀ - 1) n₀).symm
  (WeightedPRG.ofGenerator fun z i => Nisan.bitGenerator n₀ r z (Fin.castLE hLL' i)).reindex eSeed

/-- The truncated unit-weight Nisan base generator `nisanBaseWPRG L w` (`L ≥ 1`) fools every
width-`w` length-`L` Boolean ROBP with error at most `(8 * L * (L + 1))⁻¹`. -/
theorem foolsWidth_nisanBaseWPRG {L w : ℕ} (hL : 1 ≤ L) :
    (nisanBaseWPRG L w).FoolsWidth w ((8 * L * (L + 1) : ℕ) : ℝ)⁻¹ := by
  let r := Nat.clog 2 L
  let a := Nat.clog 2 w
  let n₀ := nisanBaseBlockLen L w
  have hn₀_pos : 1 ≤ n₀ := by
    dsimp only [n₀, nisanBaseBlockLen]
    omega
  have hLL' : L ≤ 2 ^ r * n₀ :=
    (nat_le_two_pow_clog L).trans (Nat.le_mul_of_pos_right _ hn₀_pos)
  intro S _ hSw P
  change ((WeightedPRG.ofGenerator fun z i =>
      Nisan.bitGenerator n₀ r z (Fin.castLE hLL' i)).reindex _).FoolsProgram P _
  rw [WeightedPRG.foolsProgram_reindex]
  refine foolsProgram_truncate hLL' (Nisan.bitGenerator n₀ r) P ?_
  rw [WeightedPRG.FoolsProgram, WeightedPRG.evalExpect_ofGenerator, Fintype.expect_boole]
  refine (Nisan.abs_dens_eval_bitGenerator_sub_le n₀ r (padProgram (2 ^ r * n₀) P)).trans ?_
  have hsqrt : √((2 : ℝ) ^ n₀) = (2 : ℝ) ^ (3 * r + a + 4) := by
    have hsq : (2 : ℝ) ^ n₀ = ((2 : ℝ) ^ (3 * r + a + 4)) ^ 2 := by
      dsimp only [n₀, nisanBaseBlockLen]
      rw [mul_comm, pow_mul]
    rw [hsq]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have hLr : (L : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast nat_le_two_pow_clog L
  have hL1 : (L + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ r := by
    rw [two_mul]
    exact add_le_add hLr (one_le_pow₀ one_le_two)
  have hSw' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ a := by
    exact_mod_cast hSw.trans (nat_le_two_pow_clog w)
  have h2r_sub : (2 : ℝ) ^ r - 1 ≤ (2 : ℝ) ^ r := sub_le_self _ zero_le_one
  have h2r_nn : (0 : ℝ) ≤ (2 : ℝ) ^ r - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  calc ((2 : ℝ) ^ r - 1) * (Fintype.card S : ℝ) * ((8 * L * (L + 1) : ℕ) : ℝ)
      = ((2 : ℝ) ^ r - 1) * (Fintype.card S : ℝ) * (8 * (L : ℝ) * (L + 1 : ℝ)) := by
        push_cast
        ring
    _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ a * (8 * (2 : ℝ) ^ r * (2 * (2 : ℝ) ^ r)) := by gcongr
    _ = (2 : ℝ) ^ (3 * r + a + 4) := by
        rw [pow_add, pow_add, mul_comm 3 r, pow_mul]
        ring
    _ ≤ 2 * (2 : ℝ) ^ (3 * r + a + 4) := le_mul_of_one_le_left (by positivity) one_le_two

/-- Algebraic / non-uniform finite-function core of the Nisan + Richardson–INW WPRG for Boolean
ROBPs (this does not formalize logspace-uniform `MultiTapeTM` evaluation as in
`[CohenDoronRenardSberloTaShma2021]` Corollaries 15–16; uniform evaluation is tracked in `#13351`):
for every length `L ≥ 1`, width `w`, and error exponent `t ≥ 1`, instantiating
`exists_richardsonINW_error_reduction` with `nisanBaseWPRG L w` yields a small-bias
`CayleyTower` `τ` such that the concrete Richardson–INW generator
`W = (nisanBaseWPRG L w).richardsonINW _ τ` on
`CutConfig L k × BitString (s₀ + 2 + 2 * m * d)` satisfies `IsRichardsonINWReduction`:
`(2 : ℝ) ^ (- (t : ℤ))`-fooling all width-`w` length-`L` Boolean ROBPs (in both acceptance
probability and full `[0, L)` row-`ℓ₁` transition-matrix norm), with:
* `L₁` weight norm `≤ (2 * (L + 1)) ^ k` (`k = richardsonOrder L t`), which is `poly(L, 2 ^ t)`
  (polynomial in `L` for `t = O(log L)`),
* base Nisan seed length `s₀ = nisanBaseSeedLen L w` depending ONLY on `L` and `w` (independent
  of `t`), and
* total seed-space size `≤ 2 ^ (s₀ + k * Nat.clog 2 (L + 1) + 2 + 2 * m * d)`, where
  `d = richardsonTowerDepth L t` and `m = richardsonEdgeHalfBits s₀ L w t 0 =
  O(t + log(L w) + log(s₀ + 1))`.

When `log L ≪ t` and `log t = o(log L)` (for example `t = (log L) ^ c` with `c > 1`, so
`d = ⌈log₂ k⌉ = o(log L)`), the resulting seed length
`O(log L * log(L w) + (t + log(L w)) * log(k + 1))` asymptotically improves on Nisan's
multiplicative `O(log L * t)` error term. (When `t = L ^ Ω(1)`, `d = Ω(log L)` and
`2 * m * d = Ω(t * log L)`; for fixed `t` with growing `L`, the base Nisan seed
`s₀ = Θ(log L * log(L w)) = Ω((log L)²)` already dominates `log L * t`.) Existence of `τ` uses
AGHP powering fields; deterministic space-bounded `MultiTapeTM` evaluation of `τ` and `W` is
tracked in `#13351`. -/
theorem exists_nisanRichardson_wprg {L w t : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t) :
    ∃ τ : CayleyTower (nisanBaseSeedLen L w + 2)
        (richardsonEdgeHalfBits (nisanBaseSeedLen L w) L w t 0)
        (richardsonTowerDepth L t),
      IsRichardsonINWReduction (Nat.le_pow_clog (by decide : 1 < 2) (richardsonOrder L t))
        (nisanBaseWPRG L w) w t (((2 * (L + 1) : ℕ) : ℝ) ^ richardsonOrder L t) τ := by
  have hbaseW : ∀ y, |(nisanBaseWPRG L w).weight y| ≤ (2 : ℝ) ^ 0 := fun y => by
    simp only [nisanBaseWPRG, WeightedPRG.reindex, WeightedPRG.ofGenerator, abs_one, pow_zero,
      le_refl]
  have hsmall :
      4 * (L : ℝ) * ((8 * L * (L + 1) : ℕ) : ℝ)⁻¹ ≤ ((2 * (L + 1) : ℕ) : ℝ)⁻¹ := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hL1pos : (0 : ℝ) < (L + 1 : ℝ) := by positivity
    push_cast
    field_simp
    nlinarith
  obtain ⟨τ, hτ⟩ := exists_richardsonINW_error_reduction (bW := 0) hL ht (nisanBaseWPRG L w)
    hbaseW (foolsWidth_nisanBaseWPRG hL) hsmall
  exact ⟨τ, {
    spectralExpansion_le := hτ.spectralExpansion_le
    card_seed_le := hτ.card_seed_le
    l1Weight_le := by simpa only [pow_zero, one_pow, mul_one] using hτ.l1Weight_le
    rowL1_le := hτ.rowL1_le
    foolsWidth := hτ.foolsWidth
  }⟩

end Cslib.Crypto.PRG
