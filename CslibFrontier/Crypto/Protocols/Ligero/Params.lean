/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Ligero Tableau Layout and Combinatorial-Johnson Crossover Bounds

Formalizes finite Reed-Solomon tableau sizing parameters (`block`, `dblock = 2 * block - 1`,
`blockExt = blockEnc - dblock`, `merkleDepth`), the integer ceiling-square-root threshold
`johnsonThreshold n k = ceil(sqrt((2 * k - 1) * n))` with its Galois equivalence
`johnsonThreshold_le_iff`, and the exact `rateInv ≥ 6` crossover showing that combinatorial Johnson
on quadratic and dot mask words is dominated by the unique-decoding radius on the witness matrix
(`gMax_eq_gLdtFar_of_rate_ge_six`, advancing #643 and #5968).

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.johnsonThreshold`: exact integer `ceil(sqrt((2 * k - 1) * n))`
  for the combinatorial Johnson mask-list bound.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout`: finite Ligero Reed-Solomon tableau parameters.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.WellFormed`: minimal structural constraints on
  `(rateInv, nreq, rRep, blockEnc, block, dblock, blockExt, merkleDepth, fieldCard)`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.udrRadius`, `gLdtFar`, `gLdtNear`, `gJohnson`,
  `gMax`: exact integer decoding and column-survival counts.

## Main results

* `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_le_iff`,
  `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_sq_ge`,
  `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_le_of_le`,
  `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_mono_left`: Galois equivalence and derived
  properties of `johnsonThreshold`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.rateInv_mul_block_le_blockExt`:
  `p.rateInv * p.block ≤ p.blockExt`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.two_mul_udrRadius_add_block_le`:
  `2 * p.udrRadius + p.block ≤ p.blockExt`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.two_mul_block_sub_one_le_blockExt_sub_udrRadius`:
  discharges the RS uniqueness degree bound `2 * k - 1 ≤ n - e` whenever `3 ≤ p.rateInv`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.gJohnson_le_gLdtFar_of_rate_ge_six`,
  `Cslib.Crypto.Protocols.Ligero.LigeroLayout.gMax_eq_gLdtFar_of_rate_ge_six`: exact `R_inv ≥ 6`
  crossover proving `p.gMax = p.gLdtFar` (combinatorial Johnson adds zero column-query overhead
  over unique decoding).

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017 (locator not
  verified).
* [S. M. Johnson, *A New Upper Bound for Error-Correcting Codes*][Johnson1962],
  IRE Trans. Inf. Theory, 1962 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

/-- Exact integer `ceil(sqrt((2 * k - 1) * n))` for the combinatorial Johnson mask-list bound. -/
@[expose] def johnsonThreshold (n k : ℕ) : ℕ :=
  let m := (2 * k - 1) * n
  let s := Nat.sqrt m
  if s * s = m then s else s + 1

/-- Galois equivalence characterizing `johnsonThreshold n k`: `johnsonThreshold n k ≤ a` iff
`(2 * k - 1) * n ≤ a ^ 2`. -/
theorem johnsonThreshold_le_iff {n k a : ℕ} :
    johnsonThreshold n k ≤ a ↔ (2 * k - 1) * n ≤ a ^ 2 := by
  dsimp only [johnsonThreshold]
  set m := (2 * k - 1) * n
  set s := Nat.sqrt m
  rw [sq]
  split_ifs with heq
  · rw [← heq]
    constructor
    · intro h
      exact Nat.mul_le_mul h h
    · intro h
      nlinarith
  · have hlt : s * s < m := lt_of_le_of_ne (Nat.sqrt_le m) heq
    have hlt' : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
    constructor
    · intro h
      exact le_trans hlt'.le (Nat.mul_le_mul h h)
    · intro h
      nlinarith

/-- The threshold `a = johnsonThreshold n k` satisfies `(2 * k - 1) * n ≤ a ^ 2`. -/
theorem johnsonThreshold_sq_ge (n k : ℕ) :
    (2 * k - 1) * n ≤ (johnsonThreshold n k) ^ 2 :=
  johnsonThreshold_le_iff.mp le_rfl

/-- Whenever `2 * k - 1 ≤ n`, `johnsonThreshold n k ≤ n`. -/
theorem johnsonThreshold_le_of_le {n k : ℕ} (h : 2 * k - 1 ≤ n) :
    johnsonThreshold n k ≤ n :=
  johnsonThreshold_le_iff.mpr (by
    rw [sq]
    exact Nat.mul_le_mul_right n h)

/-- Monotonicity of `johnsonThreshold n k` in domain size `n`. -/
theorem johnsonThreshold_mono_left {n₁ n₂ k : ℕ} (h : n₁ ≤ n₂) :
    johnsonThreshold n₁ k ≤ johnsonThreshold n₂ k :=
  johnsonThreshold_le_iff.mpr
    ((Nat.mul_le_mul_left (2 * k - 1) h).trans (johnsonThreshold_sq_ge n₂ k))

/-- Exact finite tableau sizing parameters for a Ligero Reed-Solomon instance. -/
structure LigeroLayout where
  /-- Inverse rate parameter `R_inv` on the extension domain (`blockExt ≥ rateInv * block`). -/
  rateInv : ℕ
  /-- Number of opened extension columns `t`. -/
  nreq : ℕ
  /-- Number of independent affine UDR/LDT challenge repetitions `r_rep`. -/
  rRep : ℕ
  /-- Total encoded Reed-Solomon block length `E`. -/
  blockEnc : ℕ
  /-- Low-degree message length `k = (E + 1) / (2 + R_inv)` (degree `< k`). -/
  block : ℕ
  /-- Product codeword message length `2 * k - 1` (degree `< 2 * k - 1`). -/
  dblock : ℕ
  /-- Queriable extension column count `n = E - dblock` (number of Merkle leaves). -/
  blockExt : ℕ
  /-- Binary Merkle tree depth `d` satisfying `blockExt ≤ 2 ^ d`. -/
  merkleDepth : ℕ
  /-- Finite field cardinality `|K|`. -/
  fieldCard : ℕ
  deriving DecidableEq, Repr

namespace LigeroLayout

/-- Minimal structural well-formedness predicate for a Ligero Reed-Solomon tableau. -/
@[expose] def WellFormed (p : LigeroLayout) : Prop :=
  0 < p.nreq ∧
  0 < p.rRep ∧
  2 * p.nreq ≤ p.block ∧
  p.block = (p.blockEnc + 1) / (2 + p.rateInv) ∧
  p.dblock = 2 * p.block - 1 ∧
  p.dblock < p.blockEnc ∧
  p.blockExt = p.blockEnc - p.dblock ∧
  p.nreq ≤ p.blockExt ∧
  p.blockExt ≤ 2 ^ p.merkleDepth ∧
  p.blockEnc ≤ p.fieldCard

/-- Unique-decoding radius `e = floor((n - k) / 2)` for `RS[n, k]`. -/
@[expose] def udrRadius (p : LigeroLayout) : ℕ :=
  (p.blockExt - p.block) / 2

/-- Maximum passing columns in the far case (`hammingDist > e`). -/
@[expose] def gLdtFar (p : LigeroLayout) : ℕ :=
  p.blockExt - p.udrRadius - 1

/-- Maximum passing columns in the near non-matching LDT case (`e + k - 1`). -/
@[expose] def gLdtNear (p : LigeroLayout) : ℕ :=
  p.udrRadius + p.block - 1

/-- Maximum passing columns on `S` when `u_dot`/`u_quad` misses the Johnson mask list. -/
@[expose] def gJohnson (p : LigeroLayout) : ℕ :=
  johnsonThreshold p.blockExt p.block - 1

/-- Unified worst-case per-query survival count across LDT far, LDT near, and Johnson mask cases. -/
@[expose] def gMax (p : LigeroLayout) : ℕ :=
  max (max p.gLdtFar p.gLdtNear) p.gJohnson

/-- Exact tableau rate guarantee: `p.rateInv * p.block ≤ p.blockExt`. -/
theorem rateInv_mul_block_le_blockExt {p : LigeroLayout} (h : p.WellFormed) :
    p.rateInv * p.block ≤ p.blockExt := by
  rcases h with ⟨hnreq, _, h2n, hdiv, hdblk, hlt, hext, _, _, _⟩
  have hmul : (2 + p.rateInv) * p.block ≤ p.blockEnc + 1 := by
    rw [hdiv]
    exact Nat.mul_div_le (p.blockEnc + 1) (2 + p.rateInv)
  have hmul' : 2 * p.block + p.rateInv * p.block ≤ p.blockEnc + 1 := by
    rwa [Nat.add_mul] at hmul
  omega

/-- The canonical UDR radius satisfies `2 * e + k ≤ n`. -/
theorem two_mul_udrRadius_add_block_le {p : LigeroLayout} (h : p.WellFormed)
    (hRate : 1 ≤ p.rateInv) : 2 * p.udrRadius + p.block ≤ p.blockExt := by
  have hle : p.block ≤ p.blockExt := by
    have h1 := rateInv_mul_block_le_blockExt h
    nlinarith
  dsimp only [udrRadius]
  omega

/-- Whenever `p.WellFormed` and `3 ≤ p.rateInv`, the agreement domain size `n - e` satisfies
`2 * k - 1 ≤ n - e`, discharging the RS uniqueness hypothesis automatically. -/
theorem two_mul_block_sub_one_le_blockExt_sub_udrRadius {p : LigeroLayout} (hwf : p.WellFormed)
    (hrate : 3 ≤ p.rateInv) :
    2 * p.block - 1 ≤ p.blockExt - p.udrRadius := by
  have hmul : 3 * p.block ≤ p.blockExt :=
    (Nat.mul_le_mul_right p.block hrate).trans (rateInv_mul_block_le_blockExt hwf)
  dsimp only [udrRadius]
  omega

/-- **Exact `R_inv ≥ 6` Crossover Theorem**: for any well-formed Ligero tableau with `6 ≤ rateInv`,
the combinatorial Johnson threshold on `u_dot` and `u_quad` satisfies `gJohnson ≤ gLdtFar`, so
combinatorial Johnson adds zero column-query overhead over unique decoding on `U`. -/
theorem gJohnson_le_gLdtFar_of_rate_ge_six {p : LigeroLayout} (h : p.WellFormed)
    (hRate : 6 ≤ p.rateInv) : p.gJohnson ≤ p.gLdtFar := by
  have hnk : 6 * p.block ≤ p.blockExt :=
    (Nat.mul_le_mul_right p.block hRate).trans (rateInv_mul_block_le_blockExt h)
  have hblk : 0 < p.block := by
    rcases h with ⟨hnreq, _, h2n, _⟩
    omega
  set a := p.blockExt - p.udrRadius
  have ha2 : p.blockExt + p.block ≤ 2 * a := by
    dsimp only [a, udrRadius]
    omega
  have hjle : johnsonThreshold p.blockExt p.block ≤ a := by
    refine johnsonThreshold_le_iff.mpr ?_
    have hm : 4 * ((2 * p.block - 1) * p.blockExt) ≤ 8 * p.block * p.blockExt := by
      have hm1 : 2 * p.block - 1 ≤ 2 * p.block := Nat.sub_le _ 1
      calc 4 * ((2 * p.block - 1) * p.blockExt)
          ≤ 4 * (2 * p.block * p.blockExt) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right p.blockExt hm1)
        _ = 8 * p.block * p.blockExt := by linarith
    have h4a : (p.blockExt + p.block) * (p.blockExt + p.block) ≤ 4 * a ^ 2 := by nlinarith [sq a]
    have hgap : 8 * p.block * p.blockExt ≤ (p.blockExt + p.block) * (p.blockExt + p.block) := by
      nlinarith
    omega
  dsimp only [gJohnson, gLdtFar]
  omega

/-- Corollary: for `6 ≤ rateInv`, `gLdtNear ≤ gLdtFar` and `gJohnson ≤ gLdtFar`, so `gMax`
equals `gLdtFar`. -/
theorem gMax_eq_gLdtFar_of_rate_ge_six {p : LigeroLayout} (h : p.WellFormed)
    (hRate : 6 ≤ p.rateInv) : p.gMax = p.gLdtFar := by
  have hnear : p.gLdtNear ≤ p.gLdtFar := by
    have h2 := two_mul_udrRadius_add_block_le h (by omega)
    dsimp only [gLdtNear, gLdtFar]
    omega
  have hjoh : p.gJohnson ≤ p.gLdtFar := gJohnson_le_gLdtFar_of_rate_ge_six h hRate
  dsimp only [gMax]
  rw [max_eq_left hnear, max_eq_left hjoh]

-- Non-vacuous witness: small well-formed `rateInv = 6` layout (`blockExt = 12`).
private example :
    ∃ p : LigeroLayout, p.WellFormed ∧ p.gMax = p.gLdtFar ∧
      2 * p.block - 1 ≤ p.blockExt - p.udrRadius := by
  let p : LigeroLayout :=
    { rateInv := 6, nreq := 1, rRep := 1, blockEnc := 15, block := 2, dblock := 3
      blockExt := 12, merkleDepth := 4, fieldCard := 17 }
  have hwf : p.WellFormed := by
    dsimp only [WellFormed, p]
    omega
  exact ⟨p, hwf, gMax_eq_gLdtFar_of_rate_ge_six hwf le_rfl,
    two_mul_block_sub_one_le_blockExt_sub_udrRadius hwf (by decide)⟩

end LigeroLayout

end Cslib.Crypto.Protocols.Ligero
