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
# Ligero Tableau Layout, Merkle Padding-Leaf Predicate, and Parameter Bounds

Formalizes the finite Reed-Solomon tableau geometry (`block`, `dblock = 2 * block - 1`,
`blockExt = blockEnc - dblock`, `merkleDepth`), the Merkle padding-leaf predicate
`isPaddingLeaf` identifying out-of-domain tree leaves (`p.blockExt ≤ idx.val`) that verifiers
must reject, and the exact `rateInv ≥ 6` crossover showing that combinatorial Johnson on quadratic
and dot mask words is dominated by the unique-decoding radius on the witness matrix (advancing
#643 and #5968).

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.LigeroLayout`: finite Ligero Reed-Solomon tableau and hash/field
  parameters.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.WellFormed`: exact structural constraints on
  `(block, dblock, blockExt, merkleDepth, fieldCard)`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.udrRadius`, `gLdtFar`, `gLdtNear`,
  `johnsonThreshold`, `gJohnson`, `gMax`: exact integer decoding and column-survival counts.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.isPaddingLeaf`: predicate identifying out-of-domain
  padded Merkle tree leaves `p.blockExt ≤ idx.val`.

## Main results

* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.rateInv_mul_block_le_blockExt`:
  `p.rateInv * p.block ≤ p.blockExt`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.two_mul_udrRadius_add_block_le`:
  `2 * p.udrRadius + p.block ≤ p.blockExt`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.two_mul_block_sub_one_le_blockExt_sub_udrRadius`:
  discharges the RS uniqueness degree bound `2 * k - 1 ≤ n - e` whenever `3 ≤ p.rateInv`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.johnsonThreshold_sq_ge`,
  `Cslib.Crypto.Protocols.Ligero.LigeroLayout.johnsonThreshold_le_of_le`: integer ceiling-sqrt
  properties of `johnsonThreshold`.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.gJohnson_le_gLdtFar_of_rate_ge_six`,
  `Cslib.Crypto.Protocols.Ligero.LigeroLayout.gMax_eq_ldt_of_rate_ge_six`: exact `R_inv ≥ 6`
  crossover proving combinatorial Johnson adds zero column-query overhead over unique decoding.
* `Cslib.Crypto.Protocols.Ligero.LigeroLayout.exists_paddingLeaf_of_lt_pow`: existence of a
  padding leaf whenever `blockExt < 2 ^ merkleDepth`.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017.
* [S. M. Johnson, *A New Upper Bound for Error-Correcting Codes*][Johnson1962],
  IRE Trans. Inf. Theory, 1962.
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

/-- Exact finite tableau and cryptographic sizing parameters for a Ligero + Sumcheck instance. -/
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
  /-- Merkle / Fiat-Shamir hash digest bit-length `H`. -/
  hashBits : ℕ
  /-- Per-leaf hiding nonce bit-length `N`. -/
  nonceBits : ℕ
  deriving DecidableEq, Repr

namespace LigeroLayout

/-- Exact structural well-formedness predicate matching the Ligero tableau constructor. -/
@[expose] def WellFormed (p : LigeroLayout) : Prop :=
  0 < p.block ∧
  0 < p.nreq ∧
  0 < p.rRep ∧
  2 * p.nreq ≤ p.block ∧
  p.block = (p.blockEnc + 1) / (2 + p.rateInv) ∧
  p.dblock = 2 * p.block - 1 ∧
  p.dblock < p.blockEnc ∧
  p.blockExt = p.blockEnc - p.dblock ∧
  p.nreq ≤ p.blockExt ∧
  p.blockExt ≤ 2 ^ p.merkleDepth ∧
  p.blockEnc ≤ p.fieldCard ∧
  p.blockExt < p.fieldCard ∧
  2 < p.fieldCard

/-- Exact integer `ceil(sqrt((2 * k - 1) * n))` for the combinatorial Johnson mask-list bound. -/
@[expose] def johnsonThreshold (n k : ℕ) : ℕ :=
  let m := (2 * k - 1) * n
  let s := Nat.sqrt m
  if s * s = m then s else s + 1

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
  rcases h with ⟨hblk, _, _, _, hdiv, hdblk, hlt, hext, _, _, _, _⟩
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

/-- The threshold `a = johnsonThreshold n k` satisfies `(2 * k - 1) * n ≤ a ^ 2`. -/
theorem johnsonThreshold_sq_ge (n k : ℕ) :
    (2 * k - 1) * n ≤ (johnsonThreshold n k) ^ 2 := by
  dsimp only [johnsonThreshold]
  set m := (2 * k - 1) * n
  set s := Nat.sqrt m
  by_cases heq : s * s = m
  · simp only [heq, ↓reduceIte, sq]
    exact le_rfl
  · simp only [heq, ↓reduceIte, sq]
    exact Nat.le_of_lt (Nat.lt_succ_sqrt m)

/-- Whenever `2 * k - 1 ≤ n`, `johnsonThreshold n k ≤ n`. -/
theorem johnsonThreshold_le_of_le {n k : ℕ} (h : 2 * k - 1 ≤ n) :
    johnsonThreshold n k ≤ n := by
  dsimp only [johnsonThreshold]
  set m := (2 * k - 1) * n
  set s := Nat.sqrt m
  have hm_le : m ≤ n * n := Nat.mul_le_mul_right n h
  have hs_sq : s * s ≤ n * n := (Nat.sqrt_le m).trans hm_le
  have hs_le : s ≤ n := by nlinarith
  by_cases heq : s * s = m
  · simp only [heq, ↓reduceIte]
    exact hs_le
  · simp only [heq, ↓reduceIte]
    have hlt : s < n := by
      by_contra hge
      have hsn : s = n := by omega
      have hsq : n * n ≤ m := hsn ▸ Nat.sqrt_le m
      exact heq (by
        rw [hsn]
        exact le_antisymm hsq hm_le)
    omega

/-- **Exact `R_inv ≥ 6` Crossover Theorem**: for any well-formed Ligero tableau with `6 ≤ rateInv`,
the combinatorial Johnson threshold on `u_dot` and `u_quad` satisfies `gJohnson ≤ gLdtFar`, so
combinatorial Johnson adds zero column-query overhead over unique decoding on `U`. -/
theorem gJohnson_le_gLdtFar_of_rate_ge_six {p : LigeroLayout} (h : p.WellFormed)
    (hRate : 6 ≤ p.rateInv) : p.gJohnson ≤ p.gLdtFar := by
  have hnk : 6 * p.block ≤ p.blockExt := by
    have h1 := rateInv_mul_block_le_blockExt h
    have h2 : 6 * p.block ≤ p.rateInv * p.block := Nat.mul_le_mul_right p.block hRate
    exact h2.trans h1
  have hblk : 0 < p.block := h.1
  dsimp only [gJohnson, gLdtFar, udrRadius, johnsonThreshold]
  set m := (2 * p.block - 1) * p.blockExt
  set s := Nat.sqrt m
  set a := p.blockExt - (p.blockExt - p.block) / 2
  have ha2 : p.blockExt + p.block ≤ 2 * a := by omega
  have hm_lt : m < a ^ 2 := by
    have hm1 : 2 * p.block - 1 ≤ 2 * p.block := Nat.sub_le _ 1
    have h4m : 4 * m ≤ 8 * p.block * p.blockExt := by
      calc 4 * m = 4 * ((2 * p.block - 1) * p.blockExt) := rfl
        _ ≤ 4 * (2 * p.block * p.blockExt) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right p.blockExt hm1)
        _ = 8 * p.block * p.blockExt := by linarith
    have h4a : (p.blockExt + p.block) * (p.blockExt + p.block) ≤ 4 * a ^ 2 := by nlinarith [sq a]
    have hgap : 8 * p.block * p.blockExt < (p.blockExt + p.block) * (p.blockExt + p.block) := by
      nlinarith
    omega
  have hs_lt : s < a := Nat.sqrt_lt'.mpr hm_lt
  by_cases heq : s * s = m
  · simp only [heq, ↓reduceIte]
    omega
  · simp only [heq, ↓reduceIte]
    omega

/-- Corollary: for `6 ≤ rateInv`, `gMax` reduces strictly to `max gLdtFar gLdtNear`. -/
theorem gMax_eq_ldt_of_rate_ge_six {p : LigeroLayout} (h : p.WellFormed)
    (hRate : 6 ≤ p.rateInv) : p.gMax = max p.gLdtFar p.gLdtNear := by
  dsimp only [gMax]
  have hle : p.gJohnson ≤ max p.gLdtFar p.gLdtNear :=
    (gJohnson_le_gLdtFar_of_rate_ge_six h hRate).trans (le_max_left _ _)
  exact max_eq_left hle

/-! ### Merkle Padding-Leaf Predicate -/

/-- Predicate identifying a binary Merkle leaf index outside `[0, blockExt)` (padding leaf). -/
@[expose] def isPaddingLeaf (p : LigeroLayout) (idx : Fin (2 ^ p.merkleDepth)) : Prop :=
  p.blockExt ≤ idx.val

/-- Whenever `blockExt` is not a power of two (`blockExt < 2 ^ merkleDepth`), a concrete padding
leaf exists in `Fin (2 ^ merkleDepth)` and must be rejected by the verifier's index check. -/
theorem exists_paddingLeaf_of_lt_pow (p : LigeroLayout) (hlt : p.blockExt < 2 ^ p.merkleDepth) :
    ∃ idx : Fin (2 ^ p.merkleDepth), p.isPaddingLeaf idx :=
  ⟨⟨p.blockExt, hlt⟩, le_rfl⟩

-- Non-vacuous witness: small well-formed `rateInv = 6` layout (`blockExt = 12 < 16`).
private example :
    ∃ p : LigeroLayout, p.WellFormed ∧ p.gMax = max p.gLdtFar p.gLdtNear ∧
      (∃ idx : Fin (2 ^ p.merkleDepth), p.isPaddingLeaf idx) := by
  let p : LigeroLayout :=
    { rateInv := 6, nreq := 1, rRep := 1, blockEnc := 15, block := 2, dblock := 3
      blockExt := 12, merkleDepth := 4, fieldCard := 17, hashBits := 256, nonceBits := 128 }
  have hwf : p.WellFormed := by
    dsimp only [WellFormed, p]
    omega
  exact ⟨p, hwf, gMax_eq_ldt_of_rate_ge_six hwf le_rfl, p.exists_paddingLeaf_of_lt_pow (by decide)⟩

end LigeroLayout

end Cslib.Crypto.Protocols.Ligero
