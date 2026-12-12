/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplier-Free Garner CRT and Radix-`2 ^ b` Fermat Recombination

This module establishes `B₂` `Synthesis` bounds and algebraic correctness for the reconstruction
half of one recursive Schönhage–Strassen stage over `ZMod (2 ^ W + 1)` (`W = 2 ^ k * b`,
`m = 2 * b`):

1. **Multiplier-free Garner CRT (`garner_crt_signed_reconstruct`, `synthesis_b2_garnerStage`):**
   whenever `(2 ^ m + 1) % 2 ^ (k + 2) = 1`, the signed integer negacyclic convolution entry
   `c ∈ (-(2 ^ k - 1) * (2 ^ m + 1), 2 ^ k * (2 ^ m + 1))` is reconstructed from
   `y = (c : ZMod (2 ^ m + 1))` and `z = (c : ZMod (2 ^ (k + 2)))` using only a `(k + 2)`-bit
   subtraction `δ = z - y` and sign-bit magnitude splitting (`garnerPos`, `garnerNeg`), in
   `14 * 2 ^ k * (k + 2)` `B₂` gates.
2. **Radix-`2 ^ b` recombination (`fermatRecombineVal`, `synthesis_b2_fermatRecombine`,
   `fermatRecombine_eq_mul`):** repacks the three `b`-bit limbs of `y` and the signed magnitudes
   `pos, neg < 2 ^ k < 2 ^ b` at zero gate cost and folds them into `ZMod (2 ^ W + 1)` in
   `108 * W + 136` `B₂` gates.
3. **Top-bit `-1` multiplexer (`synthesis_b2_fermatTopMux`)** and zero-gate limb extraction
   (`vecFermatWires_limbs_subset`) handle the exceptional residue `2 ^ W ≡ -1` in `22 * W + 22`
   `B₂` gates.

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatLimbs`: `R` radix-`2 ^ b` limbs sliced from a
  canonical `W`-bit Fermat residue.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.garnerDelta`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.garnerPos`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.garnerNeg`: multiplier-free Garner CRT difference and
  signed-magnitude extraction.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatRecombineVal`: radix-`2 ^ b` recombination of
  Garner CRT outputs into `ZMod (2 ^ W + 1)`.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_garnerStage`: `B₂` `Synthesis` bound
  for per-coordinate Garner CRT signed-magnitude extraction.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatRecombine`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatRecombine_eq_mul`: synthesis and algebraic
  correctness of radix-`2 ^ b` Fermat recombination on strict inputs `< 2 ^ W`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatTopMux`: `B₂` `Synthesis` bound
  for the top-bit `-1` multiplexer extending strict-input multiplication to all of
  `ZMod (2 ^ W + 1)`.

## Implementation notes

Multi-part Garner CRT arithmetic invariants are bundled into documented `Prop`-valued structures
(`GarnerDivSpec`, `GarnerReconstructSpec`) rather than anonymous conjunction tuples, avoiding
positional `.2.1` projection chains and keeping every theorem statement free of `let` bindings.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset

/-! ### 1. Limb slicing and Garner CRT signed-magnitude primitives -/

/-- Radix-`2 ^ b` limb slices of a canonical `W`-bit Fermat word. -/
@[expose] def fermatLimbs (R b W : ℕ) (u : ZMod (2 ^ W + 1)) : Fin R → BitVec b :=
  fun i => (canonicalFermatWord W u >>> (i.val * b)).setWidth b

/-- Garner CRT difference `δ = z - y (mod 2 ^ (k + 2))` from a `(k + 2)`-bit residue `z` and a
canonical Fermat residue `y : ZMod (2 ^ m + 1)`. -/
abbrev garnerDelta {k m : ℕ} (z : BitVec (k + 2)) (y : ZMod (2 ^ m + 1)) : BitVec (k + 2) :=
  z - (canonicalFermatWord m y).setWidth (k + 2)

/-- Nonnegative magnitude extracted from Garner difference `δ` when its sign bit `k + 1` is `0`. -/
@[expose] def garnerPos (k : ℕ) (δ : BitVec (k + 2)) : BitVec (k + 2) :=
  if !δ.getLsbD (k + 1) then δ else 0

/-- Negative magnitude extracted from Garner difference `δ` when its sign bit `k + 1` is `1`. -/
@[expose] def garnerNeg (k : ℕ) (δ : BitVec (k + 2)) : BitVec (k + 2) :=
  if δ.getLsbD (k + 1) then (0 : BitVec (k + 2)) - δ else 0

/-- Garner difference computed directly from an integer `c`'s residues modulo `2 ^ (k + 2)` and
`2 ^ m + 1`. -/
private abbrev garnerIntDelta (k m : ℕ) (c : ℤ) : BitVec (k + 2) :=
  BitVec.ofNat (k + 2) (c : ZMod (2 ^ (k + 2))).val -
    BitVec.ofNat (k + 2) (c : ZMod (2 ^ m + 1)).val

/-- Divisibility, range, and sign-bit invariants for multiplier-free Garner CRT reconstruction of
`c : ℤ` modulo `4 * 2 ^ k * (2 ^ m + 1)`. -/
private structure GarnerDivSpec (k m : ℕ) (c : ℤ) : Prop where
  /-- The lifted integer `y + δ * (2 ^ m + 1)` is congruent to `c` modulo
  `4 * 2 ^ k * (2 ^ m + 1)`. -/
  dvd_prod :
    ((4 * 2 ^ k * (2 ^ m + 1) : ℕ) : ℤ) ∣
      ((((c : ZMod (2 ^ m + 1)).val + (garnerIntDelta k m c).toNat * (2 ^ m + 1) : ℕ) : ℤ) - c)
  /-- The lifted integer lies strictly below `4 * 2 ^ k * (2 ^ m + 1)`. -/
  reconstruct_lt :
    (c : ZMod (2 ^ m + 1)).val + (garnerIntDelta k m c).toNat * (2 ^ m + 1) <
      4 * 2 ^ k * (2 ^ m + 1)
  /-- Bit `k + 1` of `δ` detects the upper half `δ ≥ 2 * 2 ^ k`. -/
  signBit_iff :
    (garnerIntDelta k m c).getLsbD (k + 1) = true ↔ 2 * 2 ^ k ≤ (garnerIntDelta k m c).toNat

/-- Signed-magnitude Garner CRT reconstruction invariants for an integer `c` in the balanced window
`(-(2 ^ k - 1) * (2 ^ m + 1), 2 ^ k * (2 ^ m + 1))`. -/
private structure GarnerReconstructSpec (k m : ℕ) (c : ℤ) : Prop where
  /-- Exact integer identity `c = y + pos * (2 ^ m + 1) - neg * (2 ^ m + 1)`. -/
  val_eq :
    c = ((c : ZMod (2 ^ m + 1)).val : ℤ) +
      ((garnerPos k (garnerIntDelta k m c)).toNat : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) -
      ((garnerNeg k (garnerIntDelta k m c)).toNat : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ)
  /-- Positive magnitude is strictly below `2 ^ k`. -/
  pos_lt : (garnerPos k (garnerIntDelta k m c)).toNat < 2 ^ k
  /-- Negative magnitude is strictly below `2 ^ k`. -/
  neg_lt : (garnerNeg k (garnerIntDelta k m c)).toNat < 2 ^ k

/-! ### 2. Multiplier-free Garner CRT correctness -/

/-- Divisibility and sign-bit characterization for multiplier-free Garner CRT when
`(2 ^ m + 1) % 2 ^ (k + 2) = 1`. -/
private theorem garner_crt_dvd_prod {k m : ℕ} {c : ℤ}
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1) :
    GarnerDivSpec k m c := by
  let R := 2 ^ k
  let d := k + 2
  let M₁ := 2 ^ m + 1
  let y : ℕ := (c : ZMod M₁).val
  let z : ℕ := (c : ZMod (2 ^ d)).val
  let δ : BitVec d := garnerIntDelta k m c
  let w : ℕ := y + δ.toNat * M₁
  have h2d : 2 ^ d = 4 * R := by
    simp only [d, R, pow_succ]
    ring
  have h2k1 : 2 ^ (k + 1) = 2 * R := by
    simp only [R, pow_succ]
    ring
  have hR_pos : 0 < R := Nat.two_pow_pos k
  have hδ_lt : δ.toNat < 4 * R := by
    rw [← h2d]
    exact δ.isLt
  have hcop : Nat.Coprime M₁ (2 ^ d) := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hgarner, Nat.gcd_one_left]
  -- Bound the CRT lift `w = y + δ * M₁ < 4 * R * M₁`.
  have hw_lt : w < 4 * R * M₁ := by
    have hy : y < M₁ := ZMod.val_lt _
    have h1 : δ.toNat * M₁ ≤ (4 * R - 1) * M₁ := Nat.mul_le_mul_right M₁ (by omega)
    have h2 : (4 * R - 1) * M₁ + M₁ = 4 * R * M₁ := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left M₁ (by omega))]
    omega
  -- Verify `w ≡ c` modulo both `M₁` and `2 ^ d`, then combine via coprimality.
  have hδ_mod : ((δ.toNat : ℕ) : ZMod (2 ^ d)) = (c : ZMod (2 ^ d)) - (y : ZMod (2 ^ d)) := by
    have h1 : δ.toNat = (2 ^ d - y % 2 ^ d + z % 2 ^ d) % 2 ^ d := by
      simp only [δ, garnerIntDelta, d, y, z, M₁, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [h1, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt y (Nat.two_pow_pos d)).le,
      ZMod.natCast_self, zero_sub, ZMod.natCast_mod, ZMod.natCast_mod]
    have hz : (z : ZMod (2 ^ d)) = (c : ZMod (2 ^ d)) := by simp only [z, ZMod.natCast_zmod_val]
    rw [hz]
    ring
  have hw_mod_M₁ : (w : ZMod M₁) = (c : ZMod M₁) := by
    simp only [w, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, y,
      ZMod.natCast_zmod_val]
  have hw_mod_M₂ : (w : ZMod (2 ^ d)) = (c : ZMod (2 ^ d)) := by
    have hM₁_one : (M₁ : ZMod (2 ^ d)) = 1 := by
      rw [← ZMod.natCast_mod, hgarner, Nat.cast_one]
    simp only [w, Nat.cast_add, Nat.cast_mul, hM₁_one, mul_one, hδ_mod]
    ring
  have hdvd₁ : (M₁ : ℤ) ∣ ((w : ℤ) - c) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw_mod_M₁, sub_self]
  have hdvd₂ : ((2 ^ d : ℕ) : ℤ) ∣ ((w : ℤ) - c) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw_mod_M₂, sub_self]
  have hdvd_prod : ((4 * R * M₁ : ℕ) : ℤ) ∣ ((w : ℤ) - c) := by
    have hmul := (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hdvd₁ hdvd₂
    have heq : (M₁ : ℤ) * ((2 ^ d : ℕ) : ℤ) = ((4 * R * M₁ : ℕ) : ℤ) := by
      rw [h2d]
      push_cast
      ring
    rwa [heq] at hmul
  refine ⟨hdvd_prod, hw_lt, ?_⟩
  -- Characterize bit `k + 1` of `δ` via the 1-bit quotient `δ / (2 * R)`.
  change δ.getLsbD (k + 1) = true ↔ 2 * R ≤ δ.toNat
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, h2k1]
  set q2 := δ.toNat / (2 * R)
  have hdiv_lt : q2 < 2 := Nat.div_lt_of_lt_mul (by omega : δ.toNat < (2 * R) * 2)
  have hq2_cases : q2 = 0 ∨ q2 = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt)
  constructor
  · intro h
    have h1 : q2 = 1 := by
      rcases hq2_cases with h0 | h1
      · simp [h0] at h
      · exact h1
    have h2 := Nat.div_add_mod δ.toNat (2 * R)
    change 2 * R * q2 + δ.toNat % (2 * R) = δ.toNat at h2
    rw [h1, mul_one] at h2
    omega
  · intro h
    have h1 : 1 ≤ q2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rcases hq2_cases with h0 | h1'
    · omega
    · simp [h1']

/-- Nonnegative case (`0 ≤ c < 2 ^ k * (2 ^ m + 1)`) of multiplier-free Garner CRT signed
reconstruction: `w = c`, sign bit `k + 1` is `false`, and `δ < 2 ^ k`. -/
private theorem garner_crt_signed_reconstruct_nonneg {k m : ℕ} {c : ℤ}
    (hdiv : GarnerDivSpec k m c) (hc : 0 ≤ c)
    (hhi : c < (2 ^ k : ℕ) * ((2 ^ m + 1 : ℕ) : ℤ)) :
    GarnerReconstructSpec k m c := by
  obtain ⟨q, hq⟩ := hdiv.dvd_prod
  let R := 2 ^ k
  let M₁ := 2 ^ m + 1
  let y : ℕ := (c : ZMod M₁).val
  let δ := garnerIntDelta k m c
  let w : ℕ := y + δ.toNat * M₁
  have hwz : (w : ℤ) = (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) := by
    simp only [w]
    push_cast
    rfl
  have hw_ltZ : (w : ℤ) < ((4 * R * M₁ : ℕ) : ℤ) := by exact_mod_cast hdiv.reconstruct_lt
  have hw_nnZ : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  have hM₁Z : (0 : ℤ) < M₁ := by exact_mod_cast Nat.succ_pos (2 ^ m)
  have h4RM₁_eq : ((4 * R * M₁ : ℕ) : ℤ) = 4 * ((R : ℤ) * (M₁ : ℤ)) := by
    push_cast
    ring
  have hhiZ : c < (R : ℤ) * (M₁ : ℤ) := by simpa only [R, M₁] using hhi
  have h4RM₁_nn : (0 : ℤ) ≤ ((4 * R * M₁ : ℕ) : ℤ) := Nat.cast_nonneg _
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul := mul_le_mul_of_nonneg_right (by omega : q ≤ -1) h4RM₁_nn
      linarith only [hq, h4RM₁_eq, hw_nnZ, hhiZ, hmul]
    · have hmul := mul_le_mul_of_nonneg_right (by omega : 1 ≤ q) h4RM₁_nn
      linarith only [hq, h4RM₁_eq, hw_ltZ, hc, hmul]
  have hwc : (w : ℤ) = c := by
    rw [hq0, mul_zero] at hq
    linarith only [hq]
  have hδ_lt_R : δ.toNat < R := by
    have hy : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith only [hwz, hwc, hhiZ, hy] :
        (δ.toNat : ℤ) * (M₁ : ℤ) < (R : ℤ) * (M₁ : ℤ)) hM₁Z.le
  have hflag_iff : δ.getLsbD (k + 1) = true ↔ 2 * R ≤ δ.toNat := hdiv.signBit_iff
  have hnf : δ.getLsbD (k + 1) = false := by
    cases h : δ.getLsbD (k + 1)
    · rfl
    · have := hflag_iff.mp h
      omega
  have hpos_eq : (garnerPos k δ).toNat = δ.toNat := by
    simp only [garnerPos, hnf, Bool.not_false, ↓reduceIte]
  have hneg_eq : (garnerNeg k δ).toNat = 0 := by
    simp only [garnerNeg, hnf, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change c = (y : ℤ) + ((garnerPos k δ).toNat : ℤ) * (M₁ : ℤ) -
      ((garnerNeg k δ).toNat : ℤ) * (M₁ : ℤ)
    rw [hpos_eq, hneg_eq, ← hwc, hwz]
    push_cast
    ring
  · change (garnerPos k δ).toNat < R
    omega
  · change (garnerNeg k δ).toNat < R
    have := Nat.two_pow_pos k
    omega

/-- Negative case (`-(2 ^ k - 1) * (2 ^ m + 1) < c < 0`) of multiplier-free Garner CRT signed
reconstruction: `w = 4 * 2 ^ k * (2 ^ m + 1) + c`, sign bit is `true`, and `δ > 3 * 2 ^ k`. -/
private theorem garner_crt_signed_reconstruct_neg {k m : ℕ} {c : ℤ}
    (hdiv : GarnerDivSpec k m c) (hc : ¬ 0 ≤ c)
    (hlo : -((2 ^ k - 1 : ℕ) : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) < c) :
    GarnerReconstructSpec k m c := by
  obtain ⟨q, hq⟩ := hdiv.dvd_prod
  let R := 2 ^ k
  let M₁ := 2 ^ m + 1
  let y : ℕ := (c : ZMod M₁).val
  let δ := garnerIntDelta k m c
  let w : ℕ := y + δ.toNat * M₁
  have h2d : 2 ^ (k + 2) = 4 * R := by
    simp only [R, pow_succ]
    ring
  have hδ_lt : δ.toNat < 4 * R := h2d ▸ δ.isLt
  have hwz : (w : ℤ) = (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) := by
    simp only [w]
    push_cast
    rfl
  have hw_ltZ : (w : ℤ) < ((4 * R * M₁ : ℕ) : ℤ) := by exact_mod_cast hdiv.reconstruct_lt
  have hw_nnZ : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  have hM₁Z : (0 : ℤ) < M₁ := by exact_mod_cast Nat.succ_pos (2 ^ m)
  have h4RM₁_eq : ((4 * R * M₁ : ℕ) : ℤ) = 4 * ((R : ℤ) * (M₁ : ℤ)) := by
    push_cast
    ring
  have hR_pos : 0 < R := Nat.two_pow_pos k
  have hloZ' : -((R : ℤ) * (M₁ : ℤ)) + (M₁ : ℤ) < c := by
    have hRsub : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
    have hloZ : -((R : ℤ) - 1) * (M₁ : ℤ) < c := by simpa only [R, M₁, hRsub] using hlo
    have hre : -((R : ℤ) - 1) * (M₁ : ℤ) = -((R : ℤ) * (M₁ : ℤ)) + (M₁ : ℤ) := by ring
    linarith only [hre, hloZ]
  have h4RM₁_nn : (0 : ℤ) ≤ ((4 * R * M₁ : ℕ) : ℤ) := Nat.cast_nonneg _
  have hq1 : q = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul := mul_le_mul_of_nonneg_right (by omega : q ≤ 0) h4RM₁_nn
      linarith only [hq, h4RM₁_eq, hw_nnZ, hc, hmul]
    · have hmul := mul_le_mul_of_nonneg_right (by omega : 2 ≤ q) h4RM₁_nn
      linarith only [hq, h4RM₁_eq, hw_ltZ, hloZ', hM₁Z, hmul]
  have hwc : (w : ℤ) = ((4 * R * M₁ : ℕ) : ℤ) + c := by
    rw [hq1, mul_one] at hq
    linarith only [hq]
  have hδ_gt : 3 * R < δ.toNat := by
    have hyZ : (y : ℤ) < (M₁ : ℤ) := by exact_mod_cast ZMod.val_lt (c : ZMod M₁)
    have h3 : ((3 * R : ℕ) : ℤ) * (M₁ : ℤ) = 3 * ((R : ℤ) * (M₁ : ℤ)) := by
      push_cast
      ring
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith only [h4RM₁_eq, h3, hyZ, hloZ', hwc, hwz] :
        ((3 * R : ℕ) : ℤ) * (M₁ : ℤ) < (δ.toNat : ℤ) * (M₁ : ℤ)) hM₁Z.le
  have hflag_iff : δ.getLsbD (k + 1) = true ↔ 2 * R ≤ δ.toNat := hdiv.signBit_iff
  have hnf : δ.getLsbD (k + 1) = true := hflag_iff.mpr (by omega)
  have hpos_eq : (garnerPos k δ).toNat = 0 := by
    simp only [garnerPos, hnf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hneg_eq : (garnerNeg k δ).toNat = 4 * R - δ.toNat := by
    simp only [garnerNeg, hnf, ↓reduceIte, BitVec.toNat_sub]
    rw [h2d]
    exact Nat.mod_eq_of_lt (Nat.sub_lt (by omega) (by omega))
  refine ⟨?_, ?_, ?_⟩
  · change c = (y : ℤ) + ((garnerPos k δ).toNat : ℤ) * (M₁ : ℤ) -
      ((garnerNeg k δ).toNat : ℤ) * (M₁ : ℤ)
    rw [hpos_eq, hneg_eq]
    have hsub : ((4 * R - δ.toNat : ℕ) : ℤ) = 4 * (R : ℤ) - (δ.toNat : ℤ) := by
      rw [Nat.cast_sub hδ_lt.le]
      push_cast
      ring
    have hlin : (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) = 4 * ((R : ℤ) * (M₁ : ℤ)) + c := by
      rw [← hwz, hwc, h4RM₁_eq]
    rw [hsub]
    have halg : (y : ℤ) + ((0 : ℕ) : ℤ) * (M₁ : ℤ) - (4 * (R : ℤ) - (δ.toNat : ℤ)) * (M₁ : ℤ) =
        (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) - 4 * ((R : ℤ) * (M₁ : ℤ)) := by
      push_cast
      ring
    linarith [halg, hlin]
  · change (garnerPos k δ).toNat < R
    omega
  · change (garnerNeg k δ).toNat < R
    omega

/-- Multiplier-free Garner CRT signed reconstruction for an integer `c` with
`-(2 ^ k - 1) * (2 ^ m + 1) < c < 2 ^ k * (2 ^ m + 1)` when `(2 ^ m + 1) % 2 ^ (k + 2) = 1`. -/
private theorem garner_crt_signed_reconstruct {k m : ℕ} {c : ℤ}
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1)
    (hlo : -((2 ^ k - 1 : ℕ) : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) < c)
    (hhi : c < (2 ^ k : ℕ) * ((2 ^ m + 1 : ℕ) : ℤ)) :
    GarnerReconstructSpec k m c := by
  have hdiv := garner_crt_dvd_prod (c := c) hgarner
  by_cases hc : 0 ≤ c
  · exact garner_crt_signed_reconstruct_nonneg hdiv hc hhi
  · exact garner_crt_signed_reconstruct_neg hdiv hc hlo

/-! ### 3. Radix-`2 ^ b` limb evaluation and integer negacyclic range bounds -/

/-- Evaluating integer negacyclic convolution at `2 ^ b` in `ZMod (2 ^ (R * b) + 1)` equals the
product of the two radix-`2 ^ b` evaluations (since `(2 ^ b) ^ R = 2 ^ (R * b) = -1`). -/
private theorem eval_negacyclicMul_mod_fermat {R b : ℕ} (a bv : Fin R → ℕ) :
    ((∑ r : Fin R, (Cslib.negacyclicMul (fun i => (a i : ℤ)) (fun j => (bv j : ℤ)) r) *
        ((2 ^ b : ℕ) : ℤ) ^ r.val : ℤ) : ZMod (2 ^ (R * b) + 1)) =
      (((∑ i : Fin R, a i * 2 ^ (i.val * b) : ℕ) : ZMod (2 ^ (R * b) + 1)) *
       ((∑ j : Fin R, bv j * 2 ^ (j.val * b) : ℕ) : ZMod (2 ^ (R * b) + 1))) := by
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp
  have : NeZero R := ⟨hRpos.ne'⟩
  let t : ZMod (2 ^ (R * b) + 1) := (2 : ZMod (2 ^ (R * b) + 1)) ^ b
  have htR : t ^ R = -1 := by
    simp only [t, ← pow_mul, mul_comm b R, two_pow_eq_neg_one_zmod]
  have hcast_rhs : ∀ i : Fin R,
      ((2 : ZMod (2 ^ (R * b) + 1)) ^ (i.val * b)) = t ^ i.val :=
    fun i => by simp only [t, ← pow_mul, mul_comm b i.val]
  push_cast
  simp_rw [hcast_rhs]
  rw [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Reindex the `r` sum by `r = i + j` in `Fin R` to match the `(i, j)` product term.
  let e : Fin R ≃ Fin R := Equiv.addRight j
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, Equiv.coe_addRight, Matrix.of_apply]
  have hpow_lhs : ((2 : ZMod (2 ^ (R * b) + 1)) ^ b) ^ (i + j : Fin R).val =
      t ^ (i + j : Fin R).val := rfl
  rw [hpow_lhs]
  by_cases hij : i.val + j.val < R
  · have hval : (i + j : Fin R).val = i.val + j.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hij]
    have hle : j.val ≤ (i + j : Fin R).val := by omega
    have hsub : (⟨(i + j : Fin R).val - j.val, by omega⟩ : Fin R) = i := by
      apply Fin.ext
      dsimp only
      rw [hval]
      omega
    simp only [hle, ↓reduceDIte]
    rw [hsub, hval, pow_add]
    simp only [Int.cast_natCast]
    ring
  · have hval : (i + j : Fin R).val = i.val + j.val - R := by
      rw [Fin.val_add, mod_eq_sub_of_le_of_lt (by omega) (by omega)]
    have hlt : ¬ j.val ≤ (i + j : Fin R).val := by omega
    have hsub : (⟨R + (i + j : Fin R).val - j.val, by omega⟩ : Fin R) = i := by
      apply Fin.ext
      dsimp only
      rw [hval]
      omega
    have hpow : t ^ i.val * t ^ j.val = -t ^ (i.val + j.val - R) := by
      have hidx : i.val + j.val = R + (i.val + j.val - R) := by omega
      rw [← pow_add]
      conv_lhs => rw [hidx]
      rw [pow_add, htR, neg_one_mul]
    simp only [hlt, ↓reduceDIte]
    rw [hsub, hval]
    simp only [Int.cast_neg, Int.cast_natCast]
    calc (-(a i : ZMod (2 ^ (R * b) + 1)) * (bv j : ZMod (2 ^ (R * b) + 1))) *
            t ^ (i.val + j.val - R)
        = (a i : ZMod (2 ^ (R * b) + 1)) * (bv j : ZMod (2 ^ (R * b) + 1)) *
            (-t ^ (i.val + j.val - R)) := by ring
      _ = (a i : ZMod (2 ^ (R * b) + 1)) * (bv j : ZMod (2 ^ (R * b) + 1)) *
            (t ^ i.val * t ^ j.val) := by rw [← hpow]
      _ = (a i : ZMod (2 ^ (R * b) + 1)) * t ^ i.val *
            ((bv j : ZMod (2 ^ (R * b) + 1)) * t ^ j.val) := by ring

/-- Radix-`2 ^ b` limb decomposition of a canonical Fermat word `u` with `u.val < 2 ^ W`
(`R * b = W`, `0 < b`). -/
private theorem sum_limbs_eq_val {R b W : ℕ} (hRb : R * b = W) (hb_pos : 0 < b)
    (u : ZMod (2 ^ W + 1)) (hu_strict : u.val < 2 ^ W) :
    ∑ i : Fin R, ((fermatLimbs R b W u i).toNat * 2 ^ (i.val * b)) = u.val := by
  have hpack : packWords (s := b) (fermatLimbs R b W u) =
      ((canonicalFermatWord W u).setWidth W).cast hRb.symm := by
    apply BitVec.eq_of_getLsbD_eq
    intro idx hidx
    have hrem : idx % b < b := Nat.mod_lt idx hb_pos
    have hidxW : idx < W := by omega
    have hdm : idx / b * b + idx % b = idx := by
      have h := Nat.div_add_mod idx b
      rw [mul_comm] at h
      exact h
    rw [getLsbD_packWords hb_pos _ hidx, BitVec.getLsbD_cast, BitVec.getLsbD_setWidth]
    simp [hrem, hidxW, fermatLimbs, hdm]
  have h1 := toNat_packWords (w := b) (s := b) le_rfl hb_pos (fermatLimbs R b W u)
  rw [← h1, hpack, BitVec.toNat_cast, BitVec.toNat_setWidth, toNat_canonicalFermatWord,
    Nat.mod_eq_of_lt hu_strict]

/-- Signed integer range bound for the negacyclic convolution of two `R = 2 ^ k`-vectors (`k ≥ 2`)
of `b`-bit limbs when `m = 2 * b`: `-(R - 1) * (2 ^ m + 1) < c r < R * (2 ^ m + 1)`. -/
private theorem negacyclicMul_int_bounds {k b m : ℕ} (hk : 2 ≤ k) (hm_eq : m = 2 * b)
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    (-((2 ^ k - 1 : ℕ) : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) <
      Cslib.negacyclicMul (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r) ∧
    (Cslib.negacyclicMul (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r <
      (2 ^ k : ℕ) * ((2 ^ m + 1 : ℕ) : ℤ)) := by
  let R := 2 ^ k
  have hr_lt : r.val < R := r.isLt
  have hterm_lt : ∀ i j : Fin R, ((a i).toNat : ℤ) * ((bvec j).toNat : ℤ) <
      ((2 ^ m + 1 : ℕ) : ℤ) := fun i j => by
    have hprod : (a i).toNat * (bvec j).toNat < 2 ^ m :=
      hm_eq ▸ (two_mul b).symm ▸ mul_lt_two_pow_add (a i).isLt (bvec j).isLt
    exact_mod_cast (by omega : (a i).toNat * (bvec j).toNat < 2 ^ m + 1)
  have hterm_nn : ∀ i j : Fin R, (0 : ℤ) ≤ ((a i).toNat : ℤ) * ((bvec j).toNat : ℤ) :=
    fun _ _ => by positivity
  have hc_eq : Cslib.negacyclicMul (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r =
      ∑ j : Fin R,
        (if h : j.val ≤ r.val then ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
         else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ))) := by
    rw [Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply]
    split_ifs <;> ring
  rw [hc_eq]
  constructor
  · by_cases hr_last : r.val + 1 < R
    · have hstrict : ∑ j : Fin R, (if j.val ≤ r.val then (0 : ℤ) else -((2 ^ m + 1 : ℕ) : ℤ)) <
          ∑ j : Fin R, (if h : j.val ≤ r.val then
              ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
            else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ))) :=
        Finset.sum_lt_sum (fun j _ => by
          split_ifs
          · exact hterm_nn _ _
          · linarith [hterm_lt ⟨R + r.val - j.val, by omega⟩ j])
          ⟨⟨r.val + 1, hr_last⟩, Finset.mem_univ _, by
            have hnot : ¬ (r.val + 1 ≤ r.val) := by omega
            simp only [hnot, ↓reduceIte, ↓reduceDIte]
            linarith [hterm_lt ⟨R + r.val - (r.val + 1), by omega⟩ ⟨r.val + 1, hr_last⟩]⟩
      have hcard : (Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val)).card ≤ R - 1 := by
        have hsub : Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val) ⊆
            Finset.univ.erase ⟨0, Nat.two_pow_pos k⟩ := by
          intro j hj
          rw [Finset.mem_erase]
          refine ⟨fun h0' => by simp [h0'] at hj, Finset.mem_univ j⟩
        simpa only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] using Finset.card_le_card hsub
      have hsum_eq : ∑ j : Fin R, (if j.val ≤ r.val then (0 : ℤ) else -((2 ^ m + 1 : ℕ) : ℤ)) =
          -((Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val)).card : ℤ) *
            ((2 ^ m + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_ite]
        simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_neg,
          neg_mul]
      have hcardZ : ((Finset.univ.filter (fun j : Fin R => ¬ j.val ≤ r.val)).card : ℤ) ≤
          ((R - 1 : ℕ) : ℤ) := by exact_mod_cast hcard
      have hmul := mul_le_mul_of_nonneg_right hcardZ (Nat.cast_nonneg (2 ^ m + 1))
      linarith only [hstrict, hsum_eq, hmul]
    · have hnonneg : (0 : ℤ) ≤ ∑ j : Fin R, (if h : j.val ≤ r.val then
          ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
        else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ))) :=
        Finset.sum_nonneg fun j _ => by
          have hj : j.val ≤ r.val := by
            have := j.isLt
            omega
          simp only [hj, ↓reduceDIte]
          exact hterm_nn _ _
      have h4R : 4 ≤ R := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by decide) hk
      have hR1Z : (0 : ℤ) < ((R - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < R - 1)
      have hM1Z : (0 : ℤ) < ((2 ^ m + 1 : ℕ) : ℤ) := by positivity
      linarith only [hnonneg, mul_pos hR1Z hM1Z]
  · have hlt_sum := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.two_pow_pos k⟩⟩)
      (f := fun j : Fin R => if h : j.val ≤ r.val then
          ((a ⟨r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)
        else -(((a ⟨R + r.val - j.val, by omega⟩).toNat : ℤ) * ((bvec j).toNat : ℤ)))
      (g := fun _ : Fin R => ((2 ^ m + 1 : ℕ) : ℤ))
      fun j _ => by
        split_ifs
        · exact hterm_lt _ _
        · have := hterm_nn ⟨R + r.val - j.val, by omega⟩ j
          have : (0 : ℤ) < ((2 ^ m + 1 : ℕ) : ℤ) := by positivity
          linarith
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt_sum

/-! ### 4. Garner CRT synthesis, radix recombination, and top-bit `-1` multiplexer -/

/-- Three-limb radix-`2 ^ b` expansion of `v : ℕ` cast into `ZMod (2 ^ W + 1)`. -/
private theorem natCast_three_limb_split (W b v : ℕ) :
    (v : ZMod (2 ^ W + 1)) =
      ((v % 2 ^ b : ℕ) : ZMod (2 ^ W + 1)) +
      (((v / 2 ^ b) % 2 ^ b : ℕ) : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ b +
      ((v / 2 ^ (2 * b) : ℕ) : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b) := by
  have h1 := (Nat.mod_add_div v (2 ^ b)).symm
  have h2 := (Nat.mod_add_div (v / 2 ^ b) (2 ^ b)).symm
  have h2b : b + b = 2 * b := by omega
  rw [Nat.div_div_eq_div_mul, ← pow_add, h2b] at h2
  have hnat : v = v % 2 ^ b + (v / 2 ^ b) % 2 ^ b * 2 ^ b + (v / 2 ^ (2 * b)) * 2 ^ (2 * b) := by
    calc v = v % 2 ^ b + 2 ^ b * (v / 2 ^ b) := h1
      _ = v % 2 ^ b + 2 ^ b * ((v / 2 ^ b) % 2 ^ b + 2 ^ b * (v / 2 ^ (2 * b))) := by rw [← h2]
      _ = _ := by
          rw [← h2b, pow_add]
          ring
  have hcast := congrArg (Nat.cast (R := ZMod (2 ^ W + 1))) hnat
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast

/-- Radix-`2 ^ b` Fermat recombination of Garner CRT outputs into `ZMod (2 ^ W + 1)`. -/
@[expose] def fermatRecombineVal {k b m W : ℕ} (hRb : 2 ^ k * b = W)
    (y : Fin (2 ^ k) → ZMod (2 ^ m + 1)) (pos neg : Fin (2 ^ k) → BitVec (k + 2)) :
    ZMod (2 ^ W + 1) :=
  let toZ (w : BitVec (2 ^ k * b)) : ZMod (2 ^ W + 1) := ((w.cast hRb).toNat : ZMod (2 ^ W + 1))
  let Y0z := toZ (packWords (s := b) fun r => (canonicalFermatWord m (y r)).setWidth b)
  let Y1z := toZ (packWords (s := b) fun r => ((canonicalFermatWord m (y r)) >>> b).setWidth b)
  let Y2z := toZ (packWords (s := b) fun r =>
    ((canonicalFermatWord m (y r)) >>> (2 * b)).setWidth b)
  let Pz := toZ (packWords (s := b) fun r => (pos r).setWidth b)
  let Qz := toZ (packWords (s := b) fun r => (neg r).setWidth b)
  Y0z + Pz - Qz + Y1z * (2 : ZMod (2 ^ W + 1)) ^ b +
    (Y2z + Pz - Qz) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b)

/-- Correctness of Garner CRT radix-`2 ^ b` recombination in `ZMod (2 ^ W + 1)` on strict inputs
`u.val, v.val < 2 ^ W`. -/
theorem fermatRecombine_eq_mul {k b m W : ℕ} (hk : 2 ≤ k) (hb2 : 2 ≤ b)
    (hRb : 2 ^ k * b = W) (hm_eq : m = 2 * b) (hR_lt_2b : 2 ^ k < 2 ^ b)
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1)
    (u v : ZMod (2 ^ W + 1)) (hu_strict : u.val < 2 ^ W) (hv_strict : v.val < 2 ^ W) :
    fermatRecombineVal hRb
      (Cslib.negacyclicMul
        (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ZMod (2 ^ m + 1)))
        (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ZMod (2 ^ m + 1))))
      (fun r => garnerPos k <| garnerDelta
        (BitVec.ofNat (k + 2)
          (((Cslib.negacyclicMul (R := ℤ)
            (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ℤ))
            (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ℤ)) r : ℤ) :
              ZMod (2 ^ (k + 2)))).val)
        (Cslib.negacyclicMul
          (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ZMod (2 ^ m + 1)))
          (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ZMod (2 ^ m + 1))) r))
      (fun r => garnerNeg k <| garnerDelta
        (BitVec.ofNat (k + 2)
          (((Cslib.negacyclicMul (R := ℤ)
            (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ℤ))
            (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ℤ)) r : ℤ) :
              ZMod (2 ^ (k + 2)))).val)
        (Cslib.negacyclicMul
          (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ZMod (2 ^ m + 1)))
          (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ZMod (2 ^ m + 1))) r)) = u * v := by
  let R := 2 ^ k
  let d := k + 2
  let aLimb : Fin R → BitVec b := fermatLimbs R b W u
  let bLimb : Fin R → BitVec b := fermatLimbs R b W v
  let yVec : Fin R → ZMod (2 ^ m + 1) := Cslib.negacyclicMul
    (fun i => ((aLimb i).toNat : ZMod (2 ^ m + 1)))
    (fun j => ((bLimb j).toNat : ZMod (2 ^ m + 1)))
  let cInt : Fin R → ℤ := Cslib.negacyclicMul (fun i => ((aLimb i).toNat : ℤ))
    (fun j => ((bLimb j).toNat : ℤ))
  let δWord : Fin R → BitVec d := fun r =>
    garnerDelta (BitVec.ofNat d ((cInt r : ZMod (2 ^ d))).val) (yVec r)
  let posWord : Fin R → BitVec d := fun r => garnerPos k (δWord r)
  let negWord : Fin R → BitVec d := fun r => garnerNeg k (δWord r)
  have hb_pos : 0 < b := by omega
  -- Phase 1: relate `yVec r` and `δWord r` to `garnerIntDelta k m (cInt r)`.
  have hy_eq_c : ∀ r : Fin R, yVec r = (cInt r : ZMod (2 ^ m + 1)) := fun r => by
    have h1 := congrFun (Cslib.map_negacyclicMul (Int.castRingHom (ZMod (2 ^ m + 1)))
      (fun i => ((aLimb i).toNat : ℤ)) (fun j => ((bLimb j).toNat : ℤ))) r
    simpa only [Function.comp_def, Int.coe_castRingHom, Int.cast_natCast, yVec, cInt] using h1.symm
  have hδ_eq : ∀ r : Fin R, garnerIntDelta k m (cInt r) = δWord r := fun r => by
    simp only [garnerIntDelta, δWord, garnerDelta, d, ← hy_eq_c r]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_canonicalFermatWord, BitVec.toNat_ofNat]
  have hgarner_r : ∀ r : Fin R, GarnerReconstructSpec k m (cInt r) := fun r =>
    have hbnd := negacyclicMul_int_bounds hk hm_eq aLimb bLimb r
    garner_crt_signed_reconstruct hgarner hbnd.1 hbnd.2
  -- Phase 2: expand `fermatRecombineVal` into the radix-`2 ^ b` sum of `cInt r`.
  let toZ (w : BitVec (R * b)) : ZMod (2 ^ W + 1) := ((w.cast hRb).toNat : ZMod (2 ^ W + 1))
  have hpackZ : ∀ (w : Fin R → BitVec b),
      toZ (packWords (s := b) w) =
        ∑ r : Fin R, ((w r).toNat : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ (r.val * b) := by
    intro w
    simp only [toZ, BitVec.toNat_cast, toNat_packWords le_rfl hb_pos]
    push_cast
    rfl
  have hconv_sum : fermatRecombineVal hRb yVec posWord negWord =
      ((∑ r : Fin R, cInt r * ((2 ^ b : ℕ) : ℤ) ^ r.val : ℤ) : ZMod (2 ^ W + 1)) := by
    unfold fermatRecombineVal
    change toZ _ + toZ _ - toZ _ + toZ _ * _ + (toZ _ + toZ _ - toZ _) * _ = _
    simp only [hpackZ]
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hgr := hgarner_r r
    have hdiv_lt : (yVec r).val / 2 ^ (2 * b) < 2 ^ b := by
      have hdiv_le : (yVec r).val / 2 ^ (2 * b) ≤ 1 := by
        have hy : (yVec r).val < 2 ^ (2 * b) + 1 := hm_eq ▸ (yVec r).val_lt
        rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)]
        have := Nat.two_pow_pos (2 * b)
        omega
      have h2b : 1 < 2 ^ b := lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) hb2)
      omega
    have hy_split := natCast_three_limb_split W b (yVec r).val
    have hcr := congrArg (Int.cast (R := ZMod (2 ^ W + 1))) hgr.val_eq
    rw [← hy_eq_c r, hδ_eq r] at hcr
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, hm_eq] at hcr
    have hpos_lt : (posWord r).toNat < 2 ^ b := by
      have h := hgr.pos_lt
      rw [hδ_eq r] at h
      exact h.trans hR_lt_2b
    have hneg_lt : (negWord r).toNat < 2 ^ b := by
      have h := hgr.neg_lt
      rw [hδ_eq r] at h
      exact h.trans hR_lt_2b
    have hpow_rb : ((2 : ZMod (2 ^ W + 1)) ^ b) ^ r.val =
        (2 : ZMod (2 ^ W + 1)) ^ (r.val * b) := by
      rw [← pow_mul, mul_comm]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_canonicalFermatWord]
    rw [Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hpos_lt, Nat.mod_eq_of_lt hneg_lt,
      hcr, hy_split, hpow_rb]
    push_cast
    ring
  -- Phase 3: evaluate the negacyclic convolution at `2 ^ b` in `ZMod (2 ^ W + 1)`.
  change fermatRecombineVal hRb yVec posWord negWord = u * v
  rw [hconv_sum]
  have heval := eval_negacyclicMul_mod_fermat (b := b) (fun i => (aLimb i).toNat)
    (fun j => (bLimb j).toNat)
  rw [hRb] at heval
  rw [heval, sum_limbs_eq_val hRb hb_pos u hu_strict, sum_limbs_eq_val hRb hb_pos v hv_strict,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

section SynthesisStages

variable {n : ℕ} {s : Set (BooleanFunction n)}

/-- Per-coordinate multiplier-free Garner CRT signed-magnitude wire synthesis
(`14 * 2 ^ k * (k + 2)` gates). -/
theorem synthesis_b2_garnerStage {k m : ℕ}
    (yVec : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (zWord : Fin (2 ^ k) → BitString n → BitVec (k + 2))
    (hy : ∀ r, wordWires (fun x => canonicalFermatWord m (yVec r x)) ⊆ s)
    (hz : ∀ r, wordWires (zWord r) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (⋃ r : Fin (2 ^ k),
        wordWires (fun x => garnerPos k (garnerDelta (zWord r x) (yVec r x))) ∪
        wordWires (fun x => garnerNeg k (garnerDelta (zWord r x) (yVec r x))))
      (14 * 2 ^ k * (k + 2)) := by
  have h := Synthesis.iUnion (I := B2Interp) (s := s)
    (fun r : Fin (2 ^ k) =>
      wordWires (fun x => garnerPos k (garnerDelta (zWord r x) (yVec r x))) ∪
      wordWires (fun x => garnerNeg k (garnerDelta (zWord r x) (yVec r x))))
    (fun _ => 14 * (k + 2)) fun r => by
      let δr : BitString n → BitVec (k + 2) := fun x => garnerDelta (zWord r x) (yVec r x)
      have hδ := synthesis_b2_word_sub (zWord r) _ (hz r) (wordWires_setWidth_subset (hy r) hF) hT
      let sr := s ∪ wordWires δr
      have hδr : wordWires δr ⊆ sr := Set.subset_union_right
      have hflag : (fun x => (δr x).getLsbD (k + 1)) ∈ sr := hδr ⟨⟨k + 1, by omega⟩, rfl⟩
      have hnegδ := synthesis_b2_word_sub (s := sr) (fun _ => (0 : BitVec (k + 2))) δr
        (wordWires_const_subset 0 (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)) hδr
        (Set.mem_union_left _ hT)
      let sr₂ := sr ∪ wordWires fun x => (0 : BitVec (k + 2)) - δr x
      have hPos := synthesis_b2_word_mask (s := sr₂) (fun x => (δr x).getLsbD (k + 1))
        true δr (Set.mem_union_left _ hflag) (hδr.trans Set.subset_union_left)
      have hNeg := synthesis_b2_word_mask (s := sr₂) (fun x => (δr x).getLsbD (k + 1))
        false (fun x => (0 : BitVec (k + 2)) - δr x) (Set.mem_union_left _ hflag)
        Set.subset_union_right
      exact (hδ.trans (hnegδ.trans (hPos.union hNeg))).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf
  omega

/-- Zero-gate radix-`2 ^ b` packing and Fermat recombination of Garner CRT outputs
`yVec, posWord, negWord` into `ZMod (2 ^ W + 1)` (`108 * W + 136` gates). -/
theorem synthesis_b2_fermatRecombine {k b m W : ℕ} (hRb : 2 ^ k * b = W) (hW : 1 ≤ W)
    (yVec : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (posWord negWord : Fin (2 ^ k) → BitString n → BitVec (k + 2))
    (hy : ∀ r, wordWires (fun x => canonicalFermatWord m (yVec r x)) ⊆ s)
    (hpos : ∀ r, wordWires (posWord r) ⊆ s) (hneg : ∀ r, wordWires (negWord r) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x =>
        canonicalFermatWord W (fermatRecombineVal hRb (fun r => yVec r x) (fun r => posWord r x)
          (fun r => negWord r x)))
      (108 * W + 136) := by
  let toZ (f : BitString n → BitVec (2 ^ k * b)) (x : BitString n) : ZMod (2 ^ W + 1) :=
    (((f x).cast hRb).toNat : ZMod (2 ^ W + 1))
  let Y0z := toZ fun x => packWords (s := b) fun r =>
    (canonicalFermatWord m (yVec r x)).setWidth b
  let Y1z := toZ fun x => packWords (s := b) fun r =>
    ((canonicalFermatWord m (yVec r x)) >>> b).setWidth b
  let Y2z := toZ fun x => packWords (s := b) fun r =>
    ((canonicalFermatWord m (yVec r x)) >>> (2 * b)).setWidth b
  let Pz := toZ fun x => packWords (s := b) fun r => (posWord r x).setWidth b
  let Qz := toZ fun x => packWords (s := b) fun r => (negWord r x).setWidth b
  -- Phase 1: repack each `b`-bit slice stream into a canonical `W`-bit Fermat word at zero cost.
  have hcastW : ∀ (f : BitString n → BitVec (2 ^ k * b)), wordWires f ⊆ s →
      wordWires (fun x => canonicalFermatWord W (toZ f x)) ⊆ s := fun f hf => by
    have heq : ∀ x, canonicalFermatWord W (toZ f x) = ((f x).cast hRb).setWidth (W + 1) :=
      fun x => canonicalFermatWord_of_lt _ ((f x).cast hRb).isLt
    simp_rw [heq]
    refine wordWires_setWidth_subset ?_ hF
    rintro _ ⟨i, rfl⟩
    exact hf ⟨i.cast hRb.symm, funext fun x => (BitVec.getLsbD_cast hRb (f x)).symm⟩
  have hY0z : wordWires (fun x => canonicalFermatWord W (Y0z x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _ (fun r => wordWires_setWidth_subset (hy r) hF) hF)
  have hY1z : wordWires (fun x => canonicalFermatWord W (Y1z x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _
      (fun r => wordWires_setWidth_subset (wordWires_ushiftRight_subset (hy r) hF) hF) hF)
  have hY2z : wordWires (fun x => canonicalFermatWord W (Y2z x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _
      (fun r => wordWires_setWidth_subset (wordWires_ushiftRight_subset (hy r) hF) hF) hF)
  have hPz : wordWires (fun x => canonicalFermatWord W (Pz x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _ (fun r => wordWires_setWidth_subset (hpos r) hF) hF)
  have hQz : wordWires (fun x => canonicalFermatWord W (Qz x)) ⊆ s :=
    hcastW _ (wordWires_packWords_subset _ (fun r => wordWires_setWidth_subset (hneg r) hF) hF)
  -- Phase 2: combine `Y0z, Y1z, Y2z, Pz, Qz` via 4 Fermat additions, 2 subtractions, and 2 shifts.
  let T1 : BitString n → ZMod (2 ^ W + 1) := fun x => Y2z x + Pz x
  let T2 : BitString n → ZMod (2 ^ W + 1) := fun x => T1 x - Qz x
  let T3 : BitString n → ZMod (2 ^ W + 1) := fun x => T2 x * (2 : ZMod (2 ^ W + 1)) ^ (2 * b)
  let S1 : BitString n → ZMod (2 ^ W + 1) := fun x => Y1z x * (2 : ZMod (2 ^ W + 1)) ^ b
  let S2 : BitString n → ZMod (2 ^ W + 1) := fun x => Y0z x + Pz x
  let S3 : BitString n → ZMod (2 ^ W + 1) := fun x => S2 x - Qz x
  let S4 : BitString n → ZMod (2 ^ W + 1) := fun x => S3 x + S1 x
  have hC3 := ((synthesis_b2_fermatAdd Y2z Pz hY2z hPz hF hT).trans
    (synthesis_b2_fermatSub T1 Qz Set.subset_union_right (hQz.trans Set.subset_union_left)
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))).trans
    (synthesis_b2_fermatMulPow2 hW (2 * b) T2 Set.subset_union_right
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))
  have hD1 := synthesis_b2_fermatMulPow2 hW b Y1z hY1z hF hT
  have hD3 := (synthesis_b2_fermatAdd Y0z Pz hY0z hPz hF hT).trans
    (synthesis_b2_fermatSub S2 Qz Set.subset_union_right (hQz.trans Set.subset_union_left)
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))
  have hCD := (hC3.union hD1).union hD3
  let s₃ := s ∪ ((wordWires (fun x => canonicalFermatWord W (T3 x)) ∪
      wordWires (fun x => canonicalFermatWord W (S1 x))) ∪
    wordWires (fun x => canonicalFermatWord W (S3 x)))
  have hC4 := synthesis_b2_fermatAdd (s := s₃) S3 S1
    (Set.subset_union_right.trans Set.subset_union_right)
    ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right)
    (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
  have hC5 := (hCD.comp hC4).trans (synthesis_b2_fermatAdd S4 T3
    (Set.subset_union_right.trans Set.subset_union_right)
    (((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left).trans
      Set.subset_union_right)
    (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))
  exact hC5.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Top-bit test `getLsbD W = true ↔ z.val = 2 ^ W` on canonical Fermat residues in
`ZMod (2 ^ W + 1)`. -/
private theorem getLsbD_top_canonicalFermatWord_iff (W : ℕ) (z : ZMod (2 ^ W + 1)) :
    (canonicalFermatWord W z).getLsbD W = true ↔ z.val = 2 ^ W := by
  have hz : z.val ≤ 2 ^ W := Nat.lt_succ_iff.mp z.val_lt
  rw [← BitVec.testBit_toNat, toNat_canonicalFermatWord,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hge : 1 ≤ z.val / 2 ^ W := by
      by_contra h0
      have hz0 : z.val / 2 ^ W = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
      simp [hz0] at h
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos W)).mp hge
    omega
  · intro h
    rw [h, Nat.div_self (Nat.two_pow_pos W)]

/-- Top-bit case mux for Fermat-ring multiplication: if `u = -1` (top bit `W` set), returns
`canonicalFermatWord W (-v)`; else if `v = -1`, returns `canonicalFermatWord W (-u)`; otherwise
both residues lie strictly below `2 ^ W` and agree with `w`. -/
private theorem fermatMul_topMux_eq {W : ℕ} (u v : ZMod (2 ^ W + 1)) (w : BitVec (W + 1))
    (hw : u.val < 2 ^ W → v.val < 2 ^ W → w = canonicalFermatWord W (u * v)) :
    (if (canonicalFermatWord W u).getLsbD W = true then canonicalFermatWord W (-v)
     else if (canonicalFermatWord W v).getLsbD W = true then canonicalFermatWord W (-u)
     else w) = canonicalFermatWord W (u * v) := by
  by_cases huW : (canonicalFermatWord W u).getLsbD W = true
  · have huv := (getLsbD_top_canonicalFermatWord_iff W u).mp huW
    have hu1 : u = -1 := by
      rw [← ZMod.natCast_zmod_val u, huv, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_neg_one_zmod]
    rw [ite_eq_left huW, hu1, neg_one_mul]
  · have hu_strict : u.val < 2 ^ W := by
      have := u.val_lt
      have hne : u.val ≠ 2 ^ W := fun h => huW ((getLsbD_top_canonicalFermatWord_iff W u).mpr h)
      omega
    by_cases hvW : (canonicalFermatWord W v).getLsbD W = true
    · have hvv := (getLsbD_top_canonicalFermatWord_iff W v).mp hvW
      have hv1 : v = -1 := by
        rw [← ZMod.natCast_zmod_val v, hvv, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_neg_one_zmod]
      rw [ite_eq_right huW, ite_eq_left hvW, hv1, mul_neg_one]
    · have hv_strict : v.val < 2 ^ W := by
        have := v.val_lt
        have hne : v.val ≠ 2 ^ W := fun h => hvW ((getLsbD_top_canonicalFermatWord_iff W v).mpr h)
        omega
      rw [ite_eq_right huW, ite_eq_right hvW]
      exact hw hu_strict hv_strict

/-- Combine a strict-input Fermat product wire vector `recomb` with top-bit negation multiplexers to
obtain `canonicalFermatWord W (u x * v x)` on all inputs in `22 * W + 22` `B₂` gates. -/
theorem synthesis_b2_fermatTopMux {W : ℕ}
    (u v : BitString n → ZMod (2 ^ W + 1)) (recomb : BitString n → BitVec (W + 1))
    (hu : wordWires (fun x => canonicalFermatWord W (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord W (v x)) ⊆ s)
    (hrec : wordWires recomb ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s)
    (hstrict : ∀ x, (u x).val < 2 ^ W → (v x).val < 2 ^ W →
      recomb x = canonicalFermatWord W (u x * v x)) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord W (u x * v x)) (22 * W + 22) := by
  have hNegs := (synthesis_b2_fermatNeg u hu hF hT).union (synthesis_b2_fermatNeg v hv hF hT)
  let s₁ := s ∪ (wordWires (fun x => canonicalFermatWord W (-u x)) ∪
    wordWires (fun x => canonicalFermatWord W (-v x)))
  let uTop : BooleanFunction n := fun x => (canonicalFermatWord W (u x)).getLsbD W
  let vTop : BooleanFunction n := fun x => (canonicalFermatWord W (v x)).getLsbD W
  have hMux1 := synthesis_b2_word_mux (s := s₁) vTop
    (fun x => canonicalFermatWord W (-u x)) recomb
    (Set.mem_union_left _ (hv ⟨⟨W, by omega⟩, rfl⟩))
    (Set.subset_union_left.trans Set.subset_union_right)
    (hrec.trans Set.subset_union_left)
  have hMux2 := synthesis_b2_word_mux
    (s := s₁ ∪ wordWires fun x => if vTop x then canonicalFermatWord W (-u x) else recomb x)
    uTop (fun x => canonicalFermatWord W (-v x))
    (fun x => if vTop x then canonicalFermatWord W (-u x) else recomb x)
    (Set.mem_union_left _ (Set.mem_union_left _ (hu ⟨⟨W, by omega⟩, rfl⟩)))
    ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_left)
    Set.subset_union_right
  refine (hNegs.trans (hMux1.trans hMux2)).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => congrArg (fun w : BitVec (W + 1) => w.getLsbD i.val)
    (fermatMul_topMux_eq (u x) (v x) (recomb x) (hstrict x))⟩

/-- Zero-gate limb extraction: `b`-bit slices `fermatLimbs R b W (u x)` of a `W`-bit canonical
Fermat word, lifted into `ZMod (2 ^ m + 1)` when `b ≤ m`, already live in `s`. -/
theorem vecFermatWires_limbs_subset {R b m W : ℕ} (hbm : b ≤ m)
    (u : BitString n → ZMod (2 ^ W + 1))
    (hu : wordWires (fun x => canonicalFermatWord W (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) :
    (∀ i : Fin R, wordWires (fun x => fermatLimbs R b W (u x) i) ⊆ s) ∧
      vecFermatWires (fun i : Fin R => fun x =>
        ((fermatLimbs R b W (u x) i).toNat : ZMod (2 ^ m + 1))) ⊆ s := by
  have huLimb : ∀ i : Fin R, wordWires (fun x => fermatLimbs R b W (u x) i) ⊆ s := fun i =>
    wordWires_setWidth_subset (wordWires_ushiftRight_subset hu hF) hF
  refine ⟨huLimb, Set.iUnion_subset fun i => ?_⟩
  have hcanon : ∀ x, canonicalFermatWord m ((fermatLimbs R b W (u x) i).toNat : ZMod (2 ^ m + 1)) =
      (fermatLimbs R b W (u x) i).setWidth (m + 1) := fun x =>
    canonicalFermatWord_of_lt _
      (lt_of_lt_of_le (fermatLimbs R b W (u x) i).isLt (Nat.pow_le_pow_right (by decide) hbm))
  simp_rw [hcanon]
  exact wordWires_setWidth_subset (huLimb i) hF

end SynthesisStages

end Cslib.Circuits.Boolean.FermatNegacyclicB2
