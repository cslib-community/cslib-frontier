/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis

/-!
# Stage Parameters, Canonical Fermat Encodings, and `B₂` Word Primitives

This module lays the foundation for the `Synthesis`-based `B₂` Schönhage–Strassen
Fermat-negacyclic multiplication circuit-size bounds in
`CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2`:

1. Dyadic stage parameters (`FermatStageParams`, `FermatStageParams.ofExp`) and the sharp
   multiplier-free Garner CRT congruence `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all `N ≥ 2`.
2. The `m`-bit pigeonhole obstruction (`not_injective_mBitFermat`) and canonical `(m + 1)`-bit
   Fermat residue encodings (`fermatWordMod`, `canonicalFermatBits`, `canonicalFermatWord`,
   `fermatAddBits`, `fermatSubBits`, `fermatMulPow2Bits`).
3. Core word-level synthesis primitives over `B2Interp = fullInterpretation (k := 2)`: De Morgan
   1-for-1 simulation, Karatsuba word multiplication, bitwise complement/mask/mux, ripple-carry
   addition/subtraction with unsigned comparison `ult`, and zero testing.

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.B2Interp`: canonical full binary basis interpretation.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.ofExp`: dyadic stage parameters.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatWordMod`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatWord`: canonical `(m + 1)`-bit Fermat
  residue encoding.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatAddBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatSubBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatMulPow2Bits`: canonical Fermat-ring operations.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.garner_fermat_mod_pow_two_eq_one`:
  `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all `N ≥ 2`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.not_injective_mBitFermat`: `m`-bit pigeonhole
  obstruction for `ZMod (2 ^ m + 1)`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatWordMod_canonicalFermatBits`: left-inverse
  property of `(m + 1)`-bit Fermat residue decoding.

## Implementation notes

* Every residue in `ZMod (2 ^ m + 1)` is represented in `[0, 2 ^ m]` as an `(m + 1)`-bit `BitVec`
  (`canonicalFermatWord m z`) so that `2 ^ m ≡ -1 (mod 2 ^ m + 1)` has a unique bit pattern with
  top bit `m` set and all lower `m` bits clear.
* Word-synthesis lemmas operate in `Synthesis B2Interp s`, taking explicit availability hypotheses
  for `false` and `true` so downstream compound circuits pay the 2-gate constant cost once via
  `synthesis_b2_with_consts`.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.BitListSynthesis

/-- Canonical full binary basis interpretation `fullInterpretation (k := 2)`. -/
abbrev B2Interp : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

/-- Structured parameters for one Schönhage–Strassen dyadic Fermat-negacyclic stage at
`W = 2 ^ expN`. -/
structure FermatStageParams where
  /-- Dyadic exponent `N` with `W = 2 ^ N`. -/
  expN : ℕ
  /-- Transform log-length `k = (expN + 1) / 2` (`R = 2 ^ k`). -/
  fftLogLen : ℕ := (expN + 1) / 2
  /-- Limb log-width `β = expN / 2` (`b = 2 ^ β`, `R * b = 2 ^ expN`). -/
  limbLogWidth : ℕ := expN / 2
  /-- Recursive Fermat log-width `μ = β + 1` (`m = 2 ^ μ = 2 * b`). -/
  subFermatExp : ℕ := expN / 2 + 1

namespace FermatStageParams

/-- Canonical stage parameters at dyadic exponent `N`. -/
@[expose] def ofExp (N : ℕ) : FermatStageParams :=
  { expN := N }

@[simp] theorem fftLogLen_ofExp (N : ℕ) : (ofExp N).fftLogLen = (N + 1) / 2 := rfl

@[simp] theorem limbLogWidth_ofExp (N : ℕ) : (ofExp N).limbLogWidth = N / 2 := rfl

@[simp] theorem subFermatExp_ofExp (N : ℕ) : (ofExp N).subFermatExp = N / 2 + 1 := rfl

/-- Product of transform length `2 ^ k` and limb width `2 ^ β` equals `2 ^ N`. -/
theorem transformLen_mul_limbWidth (N : ℕ) :
    2 ^ (ofExp N).fftLogLen * 2 ^ (ofExp N).limbLogWidth = 2 ^ N := by
  simp only [fftLogLen_ofExp, limbLogWidth_ofExp, ← pow_add]
  congr 1
  omega

/-- Product of transform length `2 ^ k` and recursive Fermat width `2 ^ μ` equals `2 * 2 ^ N`. -/
theorem transformLen_mul_subFermatWidth (N : ℕ) :
    2 ^ (ofExp N).fftLogLen * 2 ^ (ofExp N).subFermatExp = 2 * 2 ^ N := by
  simp only [fftLogLen_ofExp, subFermatExp_ofExp, ← pow_add, ← pow_succ']
  congr 1
  omega

/-- Exact shifted-halving identity `subFermatExp - 2 = (N - 2) / 2` for all `N ≥ 2`. -/
theorem subFermatExp_sub_two (N : ℕ) (hN : 2 ≤ N) :
    (ofExp N).subFermatExp - 2 = (N - 2) / 2 := by
  simp only [subFermatExp_ofExp]
  omega

/-- Strict recursion decrease `subFermatExp < N` for all `N ≥ 4`. -/
theorem subFermatExp_lt {N : ℕ} (hN : 4 ≤ N) : (ofExp N).subFermatExp < N := by
  simp only [subFermatExp_ofExp]
  omega

/-- Lower bound `3 ≤ subFermatExp` for all `N ≥ 4`. -/
theorem three_le_subFermatExp {N : ℕ} (hN : 4 ≤ N) : 3 ≤ (ofExp N).subFermatExp := by
  simp only [subFermatExp_ofExp]
  omega

/-- Lower bound `2 ≤ fftLogLen` for all `N ≥ 4`. -/
theorem two_le_fftLogLen {N : ℕ} (hN : 4 ≤ N) : 2 ≤ (ofExp N).fftLogLen := by
  simp only [fftLogLen_ofExp]
  omega

/-- Lower bound `2 ≤ limbLogWidth` for all `N ≥ 4`. -/
theorem two_le_limbLogWidth {N : ℕ} (hN : 4 ≤ N) : 2 ≤ (ofExp N).limbLogWidth := by
  simp only [limbLogWidth_ofExp]
  omega

/-- Monotonicity `fftLogLen ≤ subFermatExp` for all `N : ℕ`. -/
theorem fftLogLen_le_subFermatExp (N : ℕ) : (ofExp N).fftLogLen ≤ (ofExp N).subFermatExp := by
  simp only [fftLogLen_ofExp, subFermatExp_ofExp]
  omega

private theorem add_three_le_two_pow_succ {d : ℕ} (hd : 2 ≤ d) : d + 3 ≤ 2 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d _ ih =>
    rw [pow_succ 2 (d + 1)]
    omega

private theorem add_two_le_two_pow {t : ℕ} (ht : 2 ≤ t) : t + 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih =>
    rw [pow_succ]
    omega

/-- Sharp Garner exponent inequality `k + 2 ≤ 2 ^ (β + 1)` for all `N ≥ 2` (failing at `N = 1`). -/
theorem modPowBits_le_subFermatWidth {N : ℕ} (hN : 2 ≤ N) :
    (ofExp N).fftLogLen + 2 ≤ 2 ^ (ofExp N).subFermatExp := by
  simp only [fftLogLen_ofExp, subFermatExp_ofExp]
  rcases (by omega : N = 2 ∨ N = 3 ∨ 4 ≤ N) with rfl | rfl | hN4
  · decide
  · decide
  · have hpow := add_three_le_two_pow_succ (d := N / 2) (by omega)
    omega

/-- Transform length `R = 2 ^ k` is strictly smaller than `2 ^ b` for `N ≥ 4`. -/
theorem transformLen_lt_two_pow_limbWidth {N : ℕ} (hN : 4 ≤ N) :
    2 ^ (ofExp N).fftLogLen < 2 ^ (2 ^ (ofExp N).limbLogWidth) := by
  simp only [fftLogLen_ofExp, limbLogWidth_ofExp]
  have hpow := add_two_le_two_pow (t := N / 2) (by omega)
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- **Multiplier-free Garner CRT inverse identity:** `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all
`N ≥ 2`. -/
theorem garner_fermat_mod_pow_two_eq_one {N : ℕ} (hN : 2 ≤ N) :
    (2 ^ (2 ^ (ofExp N).subFermatExp) + 1) % 2 ^ ((ofExp N).fftLogLen + 2) = 1 := by
  have hdvd : 2 ^ ((ofExp N).fftLogLen + 2) ∣ 2 ^ (2 ^ (ofExp N).subFermatExp) :=
    Nat.pow_dvd_pow 2 (modPowBits_le_subFermatWidth hN)
  have hgt : 1 < 2 ^ ((ofExp N).fftLogLen + 2) :=
    Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add, Nat.mod_eq_of_lt hgt,
    Nat.mod_eq_of_lt hgt]

end FermatStageParams

/-! ### 1. Pigeonhole obstruction, arithmetic helpers, and canonical `(m + 1)`-bit residues -/

/-- `2 ^ m + 1 ≤ 2 ^ (m + 1)` for all `m : ℕ`. -/
theorem two_pow_add_one_le_two_pow_succ (m : ℕ) : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := m)
  omega

/-- Product of two numbers strictly below `2 ^ w` is strictly below `2 ^ (w + w)`. -/
theorem mul_lt_two_pow_add {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    a * b < 2 ^ (w + w) :=
  pow_add 2 w w ▸ Nat.mul_lt_mul'' ha hb

/-- Ceiling-power bound `2 ^ Nat.clog 2 y ≤ 2 * y` for every positive `y`. -/
theorem two_pow_clog_le_two_mul {y : ℕ} (hy : 1 ≤ y) : 2 ^ Nat.clog 2 y ≤ 2 * y := by
  rcases Nat.lt_or_ge y 2 with hy2 | hy2
  · have hy1 : y = 1 := by omega
    subst hy1
    decide
  · have hlt := Nat.pow_pred_clog_lt_self 2 hy2
    rw [Nat.pred_eq_sub_one] at hlt
    have hpos : 0 < Nat.clog 2 y := Nat.clog_pos (by decide) hy2
    have hpow : 2 ^ Nat.clog 2 y = 2 * 2 ^ (Nat.clog 2 y - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega

/-- Wrapping subtraction-addition helper: `(M - y + x) % M = x - y` when `y ≤ x < M`. -/
theorem sub_add_mod_self {M x y : ℕ} (hyx : y ≤ x) (hxM : x < M) :
    (M - y + x) % M = x - y := by
  have hrew : M - y + x = (x - y) + M := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Modular reduction in the single-wrap range `[M, 2 * M)`: `x % M = x - M`. -/
theorem mod_eq_sub_of_le_of_lt {M x : ℕ} (hle : M ≤ x) (hlt : x < 2 * M) :
    x % M = x - M := by
  have hrew : x = (x - M) + M := by omega
  conv_lhs => rw [hrew]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `2 ^ m = -1` in `ZMod (2 ^ m + 1)`. -/
theorem two_pow_eq_neg_one_zmod (m : ℕ) :
    ((2 : ZMod (2 ^ m + 1)) ^ m) = -1 := by
  have h : ((2 ^ m + 1 : ℕ) : ZMod (2 ^ m + 1)) = 0 := ZMod.natCast_self (2 ^ m + 1)
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

/-- `2 ^ (2 * m) = 1` in `ZMod (2 ^ m + 1)`. -/
theorem two_pow_two_mul_eq_one_zmod (m : ℕ) :
    ((2 : ZMod (2 ^ m + 1)) ^ (2 * m)) = 1 := by
  rw [mul_comm, pow_mul, two_pow_eq_neg_one_zmod, neg_one_sq]

/-- Exponents of `2` in `ZMod (2 ^ m + 1)` reduce modulo `2 * m`. -/
theorem two_pow_mod_two_mul_zmod (m t : ℕ) :
    (2 : ZMod (2 ^ m + 1)) ^ t = (2 : ZMod (2 ^ m + 1)) ^ (t % (2 * m)) := by
  conv_lhs => rw [← Nat.mod_add_div t (2 * m)]
  rw [pow_add, pow_mul, two_pow_two_mul_eq_one_zmod, one_pow, mul_one]

/-- No `m`-bit encoding can injectively represent `ZMod (2 ^ m + 1)` (`2 ^ m < 2 ^ m + 1`). -/
theorem not_injective_mBitFermat (m : ℕ) (enc : ZMod (2 ^ m + 1) → BitString m) :
    ¬ Function.Injective enc := by
  intro hinj
  have hcard := Fintype.card_le_of_injective enc hinj
  rw [ZMod.card, BitString.card] at hcard
  omega

/-- Unsigned integer value of an `(m + 1)`-bit wire vector reduced modulo `2 ^ m + 1`. -/
@[expose] def fermatWordMod (m : ℕ) (u : BitString (m + 1)) : ZMod (2 ^ m + 1) :=
  ((BitString.equivFin (m + 1) u).val : ZMod (2 ^ m + 1))

/-- Canonical `(m + 1)`-bit representative in `[0, 2 ^ m]` of a residue in `ZMod (2 ^ m + 1)`. -/
@[expose] def canonicalFermatBits (m : ℕ) (z : ZMod (2 ^ m + 1)) : BitString (m + 1) :=
  fun i => z.val.testBit i.val

/-- Canonical `(m + 1)`-bit `BitVec` representative of a residue in `ZMod (2 ^ m + 1)`. -/
@[expose] def canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) : BitVec (m + 1) :=
  BitVec.ofNat (m + 1) z.val

/-- Canonical `(m + 1)`-bit addition on `[0, 2 ^ m]` modulo `2 ^ m + 1`. -/
@[expose] def fermatAddBits (m : ℕ) (uv : BitString ((m + 1) + (m + 1))) : BitString (m + 1) :=
  let u := (BitString.equivFin (m + 1) (BitString.fstBits uv)).val
  let v := (BitString.equivFin (m + 1) (BitString.sndBits uv)).val
  canonicalFermatBits m (((u + v) % (2 ^ m + 1) : ℕ) : ZMod (2 ^ m + 1))

/-- Canonical `(m + 1)`-bit subtraction on `[0, 2 ^ m]` modulo `2 ^ m + 1`. -/
@[expose] def fermatSubBits (m : ℕ) (uv : BitString ((m + 1) + (m + 1))) : BitString (m + 1) :=
  let u := (BitString.equivFin (m + 1) (BitString.fstBits uv)).val
  let v := (BitString.equivFin (m + 1) (BitString.sndBits uv)).val
  canonicalFermatBits m ((u : ZMod (2 ^ m + 1)) - (v : ZMod (2 ^ m + 1)))

/-- Canonical `(m + 1)`-bit power-of-2 twiddle scaling `(u * 2 ^ s) mod (2 ^ m + 1)`. -/
@[expose] def fermatMulPow2Bits (m s : ℕ) (u : BitString (m + 1)) : BitString (m + 1) :=
  let uVal := (BitString.equivFin (m + 1) u).val
  canonicalFermatBits m ((uVal : ZMod (2 ^ m + 1)) * (2 : ZMod (2 ^ m + 1)) ^ s)

/-- The canonical `(m + 1)`-bit word has unsigned value `z.val ≤ 2 ^ m`. -/
theorem toNat_canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) :
    (canonicalFermatWord m z).toNat = z.val := by
  simp only [canonicalFermatWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le z.val_lt (two_pow_add_one_le_two_pow_succ m))

/-- Bit `i` of `canonicalFermatWord m z` agrees with `canonicalFermatBits m z i`. -/
theorem getLsbD_canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) (i : Fin (m + 1)) :
    (canonicalFermatWord m z).getLsbD i.val = canonicalFermatBits m z i := by
  simp only [canonicalFermatWord, canonicalFermatBits, BitVec.getLsbD_ofNat, i.isLt,
    decide_true, Bool.true_and]

/-- `fermatWordMod m` is a left inverse to `canonicalFermatBits m`, witnessing injectivity of
`(m + 1)`-bit Fermat encodings. -/
theorem fermatWordMod_canonicalFermatBits (m : ℕ) (z : ZMod (2 ^ m + 1)) :
    fermatWordMod m (canonicalFermatBits m z) = z := by
  unfold fermatWordMod
  have hbits : canonicalFermatBits m z =
      fun i : Fin (m + 1) => (canonicalFermatWord m z).getLsbD i.val :=
    funext fun i => (getLsbD_canonicalFermatWord m z i).symm
  rw [hbits, ← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD,
    toNat_canonicalFermatWord, ZMod.natCast_zmod_val]

/-- Every `u : BitString (m + 1)` whose unsigned value is at most `2 ^ m` is already
`canonicalFermatWord m (fermatWordMod m u)`. -/
theorem canonicalFermatWord_fermatWordMod {m : ℕ} {u : BitString (m + 1)}
    (hu : (BitString.equivFin (m + 1) u).val ≤ 2 ^ m) :
    canonicalFermatWord m (fermatWordMod m u) = BitString.equivBitVec u := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, BitString.toNat_equivBitVec_eq_equivFin]
  unfold fermatWordMod
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Any `(m + 1)`-bit word with unsigned value `≤ 2 ^ m` is its own canonical Fermat word. -/
theorem canonicalFermatWord_natCast_of_le {m : ℕ} {q : BitVec (m + 1)} (hle : q.toNat ≤ 2 ^ m) :
    canonicalFermatWord m (q.toNat : ZMod (2 ^ m + 1)) = q := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)]

/-- Zero-extending a word with `w.toNat < 2 ^ m` gives `canonicalFermatWord m (w.toNat)`. -/
theorem canonicalFermatWord_of_lt {k m : ℕ} (w : BitVec k) (hlt : w.toNat < 2 ^ m) :
    canonicalFermatWord m (w.toNat : ZMod (2 ^ m + 1)) = w.setWidth (m + 1) := by
  have hpow := two_pow_add_one_le_two_pow_succ m
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, BitVec.toNat_setWidth, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ m + 1),
    Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ (m + 1))]

/-! ### 2. Core `B₂` word-synthesis primitives -/

section WordPrimitives

variable {n w : ℕ} {s : Set (BooleanFunction n)}

/-- Adjoining both Boolean constants `false` and `true` to `inputs n` costs `2` `B₂` gates. -/
theorem synthesis_b2_with_consts {T : Set (BooleanFunction n)} {g : ℕ}
    (hbody : ∀ {s₀ : Set (BooleanFunction n)},
      inputs n ⊆ s₀ → (fun _ => false) ∈ s₀ → (fun _ => true) ∈ s₀ →
      Synthesis B2Interp s₀ T g) :
    Synthesis B2Interp (inputs n) T (2 + g) := by
  have hFT : Synthesis B2Interp (inputs n) ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.full_const false).union (Synthesis.full_const true)
  exact hFT.trans (hbody Set.subset_union_left
    (Set.mem_union_right _ (Set.mem_union_left _ rfl))
    (Set.mem_union_right _ (Set.mem_union_right _ rfl)))

/-- Wires of an input word `BitString.equivBitVec` are available whenever `inputs w ⊆ s`. -/
theorem wordWires_equivBitVec_subset {s : Set (BooleanFunction w)} (hin : inputs w ⊆ s) :
    wordWires (fun u : BitString w => BitString.equivBitVec u) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  refine hin ⟨i, funext fun u => ?_⟩
  simp only [BitString.getLsbD_equivBitVec]

/-- Wires of the first half `BitString.fstBits` are available whenever `inputs (w + w) ⊆ s`. -/
theorem wordWires_fstBits_subset (w : ℕ) {s : Set (BooleanFunction (w + w))}
    (hin : inputs (w + w) ⊆ s) :
    wordWires (fun uv : BitString (w + w) => BitString.equivBitVec (BitString.fstBits uv)) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  refine hin ⟨Fin.castAdd w i, funext fun uv => ?_⟩
  simp only [BitString.getLsbD_equivBitVec, BitString.fstBits_apply]

/-- Wires of the second half `BitString.sndBits` are available whenever `inputs (w + w) ⊆ s`. -/
theorem wordWires_sndBits_subset (w : ℕ) {s : Set (BooleanFunction (w + w))}
    (hin : inputs (w + w) ⊆ s) :
    wordWires (fun uv : BitString (w + w) => BitString.equivBitVec (BitString.sndBits uv)) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  refine hin ⟨Fin.natAdd w i, funext fun uv => ?_⟩
  simp only [BitString.getLsbD_equivBitVec, BitString.sndBits_apply]

/-- Constant word wires are already available whenever `false` and `true` are in `s`. -/
theorem wordWires_const_subset (v : BitVec w)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    wordWires (fun _ : BitString n => v) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  cases h : v.getLsbD i.val
  · simpa only [h] using hF
  · simpa only [h] using hT

/-- `B2Interp` simulates the De Morgan basis `Boolean.interpretation` with `1` gate per gate. -/
private theorem b2_simulates_deMorgan :
    B2Interp.SimulatesWithCost Boolean.interpretation (fun _ => 1) := by
  refine fullInterpretation_simulatesWithCost Boolean.interpretation fun op => ?_
  cases op <;> simp

/-- Any `B₂` circuit computing `f` can be plugged into a `Synthesis` context whose wires supply
its inputs, paying `c.size` gates. -/
private theorem synthesis_of_b2_circuit {m r : ℕ}
    {c : Circuit (fullSignature 2 Bool) m r} {f : BitString m → BitString r}
    (hc : c.Computes B2Interp f) {args : Fin m → BooleanFunction n} (hargs : ∀ i, args i ∈ s) :
    Synthesis B2Interp s (Set.range fun j : Fin r => fun x => f (fun i => args i x) j) c.size := by
  intro g₁ p₁ hp₁
  choose feed hfeed using fun i => mem_available.mp (hp₁ (hargs i))
  refine ⟨g₁ + c.size, p₁.append feed c.program, le_rfl, ?_, ?_⟩
  · intro h hh
    obtain ⟨w, hw⟩ := mem_available.mp hh
    exact mem_available.mpr
      ⟨w.castAdd c.size, fun x => (Program.trace_append_castAdd p₁ feed B2Interp x _ w).trans
        (hw x)⟩
  · rintro _ ⟨j, rfl⟩
    refine mem_available.mpr ⟨Program.appendedWire feed (c.outputs j), fun x => ?_⟩
    rw [Program.trace_append_appendedWire]
    have hev := congrFun (hc (fun i => args i x)) j
    have hin : (fun i => p₁.trace B2Interp x (feed i)) = fun i => args i x :=
      funext fun i => hfeed i x
    rw [hin]
    exact hev

/-- Reusing `Karatsuba.complexity_mulBits_le` inside `B₂` via 1-for-1 De Morgan simulation:
multiplying two available `w`-bit words into `2w` bits costs at most `Karatsuba.gates w + 1`
`B₂` gates. -/
theorem synthesis_b2_word_mul_karatsuba
    (a b : BitString n → BitVec w) (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis B2Interp s
      (wordWires fun x => (a x).setWidth (w + w) * (b x).setWidth (w + w))
      (Karatsuba.gates w + 1) := by
  -- Simulate the De Morgan Karatsuba multiplier in `B₂` at 1-for-1 gate cost.
  obtain ⟨cDM, hcDM, hszDM⟩ := complexity_le_iff.mp (complexity_mulBits_le w)
  obtain ⟨cB2, hcB2, hszB2⟩ := cDM.exists_simulation_le b2_simulates_deMorgan
  have hcomp : cB2.Computes B2Interp (mulBits w) := fun x =>
    (congrFun hcB2 x).trans (hcDM x)
  let args : Fin (w + w) → BooleanFunction n :=
    Fin.append (fun i x => (a x).getLsbD i.val) (fun i x => (b x).getLsbD i.val)
  have hargs : ∀ i, args i ∈ s := fun i => by
    induction i using Fin.addCases with
    | left i => simpa only [args, Fin.append_left] using ha ⟨i, rfl⟩
    | right i => simpa only [args, Fin.append_right] using hb ⟨i, rfl⟩
  refine (synthesis_of_b2_circuit hcomp hargs).mono Set.Subset.rfl ?_ (by omega)
  -- Identify the output bit-string of `mulBits w` with wide `BitVec` multiplication.
  rintro _ ⟨j, rfl⟩
  refine ⟨j, funext fun x => ?_⟩
  have hfst : BitString.fstBits (fun i => args i x) = fun i => (a x).getLsbD i.val := by
    funext i
    simp only [BitString.fstBits_apply, args, Fin.append_left]
  have hsnd : BitString.sndBits (fun i => args i x) = fun i => (b x).getLsbD i.val := by
    funext i
    simp only [BitString.sndBits_apply, args, Fin.append_right]
  have hmul : ((a x).setWidth (w + w) * (b x).setWidth (w + w)).toNat =
      (a x).toNat * (b x).toNat := by
    have hab : (a x).toNat * (b x).toNat < 2 ^ (w + w) :=
      mul_lt_two_pow_add (a x).isLt (b x).isLt
    have hw : 2 ^ w ≤ 2 ^ (w + w) := Nat.pow_le_pow_right (by decide) (by omega)
    have haLt := (a x).isLt
    have hbLt := (b x).isLt
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : (a x).toNat < 2 ^ (w + w)),
      Nat.mod_eq_of_lt (by omega : (b x).toNat < 2 ^ (w + w)), Nat.mod_eq_of_lt hab]
  simp only [mulBits, hfst, hsnd]
  rw [← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD,
    ← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD,
    ← hmul, BitVec.testBit_toNat]

/-- Bitwise complement of an available `w`-bit word uses `w` `B₂` gates. -/
private theorem synthesis_b2_word_not (a : BitString n → BitVec w) (ha : wordWires a ⊆ s) :
    Synthesis B2Interp s (wordWires fun x => ~~~a x) w := by
  have h := Synthesis.family (I := B2Interp) (s := s)
    (fun i : Fin w => fun x => !(a x).getLsbD i.val) (fun _ => 1) fun i =>
      full_bin_mem (ha ⟨i, rfl⟩) (ha ⟨i, rfl⟩) (fun u _ => !u)
  refine h.mono Set.Subset.rfl ?_ (by simp)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  simp only [BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]

/-- Masking an available `w`-bit word by a flag bit uses `w` `B₂` gates. -/
theorem synthesis_b2_word_mask (flag : BooleanFunction n) (negateFlag : Bool)
    (a : BitString n → BitVec w) (hf : flag ∈ s) (ha : wordWires a ⊆ s) :
    Synthesis B2Interp s
      (wordWires fun x => if (if negateFlag then !flag x else flag x) then a x else 0) w := by
  let op : Bool → Bool → Bool := fun fl bit => (if negateFlag then !fl else fl) && bit
  have h := Synthesis.family (I := B2Interp) (s := s)
    (fun i : Fin w => fun x => op (flag x) ((a x).getLsbD i.val)) (fun _ => 1) fun i =>
      full_bin_mem hf (ha ⟨i, rfl⟩) op
  refine h.mono Set.Subset.rfl ?_ (by simp)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  simp only [op]
  cases negateFlag <;> cases flag x <;> simp

/-- Multiplexing two available `w`-bit words by an available flag uses `3 * w` `B₂` gates. -/
theorem synthesis_b2_word_mux (flag : BooleanFunction n) (a b : BitString n → BitVec w)
    (hf : flag ∈ s) (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis B2Interp s (wordWires fun x => if flag x then a x else b x) (3 * w) := by
  have h := Synthesis.family (I := B2Interp) (s := s)
    (fun i : Fin w => fun x => if flag x then (a x).getLsbD i.val else (b x).getLsbD i.val)
    (fun _ => 3) fun i => synthesis_mux hf (hb ⟨i, rfl⟩) (ha ⟨i, rfl⟩)
  refine h.mono Set.Subset.rfl ?_ (by simp [Nat.mul_comm])
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => ?_⟩
  dsimp only
  cases flag x <;> rfl

private theorem faCarry_eq_or (a b c : Bool) :
    faCarry a b c = ((a && b) || ((a ^^ b) && c)) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem carry_succ_eq_faCarry (a b : BitVec w) (c : Bool) (t : ℕ) :
    BitVec.carry (t + 1) a b c = faCarry (a.getLsbD t) (b.getLsbD t) (BitVec.carry t a b c) := by
  rw [BitVec.carry_succ, faCarry_eq_or]
  cases a.getLsbD t <;> cases b.getLsbD t <;> cases BitVec.carry t a b c <;> decide

private theorem bitvec_setWidth_ofBool_false (w : ℕ) :
    BitVec.setWidth w (BitVec.ofBool false) = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- Prefix ripple-carry adder in `B₂`: computes the low `k` sum bits and carry bit `k` in `5 * k`
`B₂` gates. -/
private theorem synthesis_b2_word_addCarry_prefix (a b : BitString n → BitVec w) (c : Bool) :
    ∀ (k : ℕ), k ≤ w → ∀ {s : Set (BooleanFunction n)},
      wordWires a ⊆ s → wordWires b ⊆ s → (fun _ => c) ∈ s →
      Synthesis B2Interp s
        ((Set.range fun i : Fin k =>
            fun x => (a x + b x + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i.val) ∪
          {fun x => BitVec.carry k (a x) (b x) c})
        (5 * k)
  | 0, _, _, _, _, hc => by
    refine Synthesis.of_subset ?_
    rintro _ (⟨i, _⟩ | rfl)
    · exact i.elim0
    · simpa only [BitVec.carry_zero] using hc
  | k + 1, hk, s, ha, hb, hc => by
    have hprev := synthesis_b2_word_addCarry_prefix a b c k (by omega) ha hb hc
    have hfa := synthesis_fullAdder
      (s := s ∪ ((Set.range fun i : Fin k =>
          fun x => (a x + b x + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i.val) ∪
        {fun x => BitVec.carry k (a x) (b x) c}))
      (a := fun x => (a x).getLsbD k) (b := fun x => (b x).getLsbD k)
      (c := fun x => BitVec.carry k (a x) (b x) c)
      (Set.mem_union_left _ (ha ⟨⟨k, by omega⟩, rfl⟩))
      (Set.mem_union_left _ (hb ⟨⟨k, by omega⟩, rfl⟩))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    refine (hprev.comp hfa).mono Set.Subset.rfl ?_ (by omega)
    rintro f (⟨i, rfl⟩ | rfl)
    · by_cases hi : i.val < k
      · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨i.val, hi⟩, rfl⟩)
      · have hik : i.val = k := by omega
        refine Set.mem_union_right _ (Set.mem_union_left _ ?_)
        rw [Set.mem_singleton_iff]
        funext x
        dsimp only
        rw [hik, BitVec.getLsbD_add_add_bool (by omega : k < w)]
        exact (Bool.xor_assoc ..).symm
    · refine Set.mem_union_right _ (Set.mem_union_right _ ?_)
      rw [Set.mem_singleton_iff]
      funext x
      exact carry_succ_eq_faCarry (a x) (b x) c k

/-- Full `w`-bit ripple-carry addition with initial carry `c` and carry-out bit in `5 * w`
`B₂` gates. -/
private theorem synthesis_b2_word_addCarry (a b : BitString n → BitVec w) (c : Bool)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hc : (fun _ => c) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x + b x + BitVec.setWidth w (BitVec.ofBool c)) ∪
        {fun x => BitVec.carry w (a x) (b x) c})
      (5 * w) :=
  synthesis_b2_word_addCarry_prefix a b c w le_rfl ha hb hc

/-- `a + b` modulo `2 ^ w` in `5 * w` `B₂` gates. -/
theorem synthesis_b2_word_add (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hF : (fun _ => false) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => a x + b x) (5 * w) := by
  refine (synthesis_b2_word_addCarry a b false ha hb hF).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  refine Set.mem_union_left _ ⟨i, funext fun x => ?_⟩
  dsimp only
  rw [bitvec_setWidth_ofBool_false, BitVec.add_zero]

private theorem bitvec_carry_setWidth (a b : BitVec w) (c : Bool) :
    ∀ t ≤ w, BitVec.carry t (a.setWidth (w + 1)) (b.setWidth (w + 1)) c = BitVec.carry t a b c
  | 0, _ => by simp only [BitVec.carry_zero]
  | t + 1, ht => by
    rw [BitVec.carry_succ, BitVec.carry_succ, bitvec_carry_setWidth a b c t (by omega)]
    simp only [BitVec.getLsbD_setWidth, show t < w + 1 by omega, decide_true, Bool.true_and]

/-- Full `w`-bit ripple-carry addition without overflow: computes
`a.setWidth (w + 1) + b.setWidth (w + 1)` in `5 * w` `B₂` gates. -/
theorem synthesis_b2_word_add_ext (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hF : (fun _ => false) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => (a x).setWidth (w + 1) + (b x).setWidth (w + 1))
      (5 * w) := by
  refine (synthesis_b2_word_addCarry a b false ha hb hF).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val < w
  · refine Set.mem_union_left _ ⟨⟨i.val, hi⟩, funext fun x => ?_⟩
    dsimp only
    rw [bitvec_setWidth_ofBool_false, BitVec.add_zero,
      BitVec.getLsbD_add (by omega : i.val < w),
      BitVec.getLsbD_add (by omega : i.val < w + 1),
      bitvec_carry_setWidth (a x) (b x) false i.val (by omega)]
    simp only [BitVec.getLsbD_setWidth, show i.val < w + 1 by omega, decide_true, Bool.true_and]
  · have hiw : i.val = w := by omega
    refine Set.mem_union_right _ ?_
    rw [Set.mem_singleton_iff]
    funext x
    dsimp only
    rw [hiw, BitVec.getLsbD_add (by omega : w < w + 1),
      bitvec_carry_setWidth (a x) (b x) false w le_rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp

private theorem bitvec_sub_eq_add_not_add_one (a b : BitVec w) :
    a - b = a + ~~~b + BitVec.setWidth w (BitVec.ofBool true) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  exact congrArg _ (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth]))

/-- Subtraction `a - b` modulo `2 ^ w` in `6 * w` `B₂` gates. -/
theorem synthesis_b2_word_sub (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => a x - b x) (6 * w) := by
  have h1 := synthesis_b2_word_not b hb
  have h2 := synthesis_b2_word_addCarry (s := s ∪ wordWires fun x => ~~~b x)
    a (fun x => ~~~b x) true (ha.trans Set.subset_union_left) Set.subset_union_right
    (Set.mem_union_left _ hT)
  refine (h1.trans h2).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  refine Set.mem_union_left _ ⟨i, funext fun x => ?_⟩
  dsimp only
  rw [bitvec_sub_eq_add_not_add_one]

/-- Subtraction `a - b` together with unsigned comparison `a.ult b` in `6 * w + 1` `B₂` gates. -/
theorem synthesis_b2_word_sub_ult (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x - b x) ∪ {fun x => (a x).ult (b x)})
      (6 * w + 1) := by
  have h1 := synthesis_b2_word_not b hb
  have h2 := synthesis_b2_word_addCarry (s := s ∪ wordWires fun x => ~~~b x)
    a (fun x => ~~~b x) true (ha.trans Set.subset_union_left) Set.subset_union_right
    (Set.mem_union_left _ hT)
  have h12 := h1.trans h2
  have h3 := full_bin_mem (s := s ∪ (wordWires (fun x =>
      a x + ~~~b x + BitVec.setWidth w (BitVec.ofBool true)) ∪
      {fun x => BitVec.carry w (a x) (~~~b x) true}))
    (f := fun x => BitVec.carry w (a x) (~~~b x) true)
    (g := fun x => BitVec.carry w (a x) (~~~b x) true)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (fun u _ => !u)
  refine (h12.comp h3).mono Set.Subset.rfl ?_ (by omega)
  rintro _ (⟨i, rfl⟩ | rfl)
  · refine Set.mem_union_left _ (Set.mem_union_left _ ⟨i, funext fun x => ?_⟩)
    dsimp only
    rw [bitvec_sub_eq_add_not_add_one]
  · refine Set.mem_union_right _ ?_
    rw [Set.mem_singleton_iff]
    funext x
    exact BitVec.ult_eq_not_carry (x := a x) (y := b x)

/-- Subtraction by a compile-time constant `v` together with `a.ult v` in `5 * w + 1` `B₂` gates
(since `~~~v` is a constant). -/
theorem synthesis_b2_word_sub_const_ult (a : BitString n → BitVec w) (v : BitVec w)
    (ha : wordWires a ⊆ s) (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x - v) ∪ {fun x => (a x).ult v})
      (5 * w + 1) := by
  have h1 := synthesis_b2_word_addCarry a (fun _ => ~~~v) true ha
    (wordWires_const_subset (~~~v) hF hT) hT
  have h2 := full_bin_mem (s := s ∪ (wordWires (fun x =>
      a x + ~~~v + BitVec.setWidth w (BitVec.ofBool true)) ∪
      {fun x => BitVec.carry w (a x) (~~~v) true}))
    (f := fun x => BitVec.carry w (a x) (~~~v) true)
    (g := fun x => BitVec.carry w (a x) (~~~v) true)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (fun u _ => !u)
  refine (h1.comp h2).mono Set.Subset.rfl ?_ (by omega)
  rintro _ (⟨i, rfl⟩ | rfl)
  · refine Set.mem_union_left _ (Set.mem_union_left _ ⟨i, funext fun x => ?_⟩)
    dsimp only
    rw [bitvec_sub_eq_add_not_add_one]
  · refine Set.mem_union_right _ ?_
    rw [Set.mem_singleton_iff]
    funext x
    exact BitVec.ult_eq_not_carry (x := a x) (y := v)

/-- Little-endian `bitsListVal` of the `k` bits of `f x : BitVec k` equals `(f x).toNat`. -/
private theorem bitsListVal_ofFn_getLsbD :
    ∀ (k : ℕ) (f : BitString n → BitVec k) (x : BitString n),
      bitsListVal (List.ofFn fun i : Fin k => fun y => (f y).getLsbD i.val) x = (f x).toNat
  | 0, f, x => by
    simp only [List.ofFn_zero, bitsListVal]
    have := (f x).isLt
    omega
  | k + 1, f, x => by
    rw [List.ofFn_succ, bitsListVal]
    have htail : (fun i : Fin k => fun y => (f y).getLsbD i.succ.val) =
        (fun i : Fin k => fun y => ((f y >>> 1).setWidth k).getLsbD i.val) := by
      funext i y
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Fin.val_succ, Nat.add_comm 1 i.val]
      simp [i.isLt]
    have hdiv : ((f x >>> 1).setWidth k).toNat = (f x).toNat / 2 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        pow_one]
      have hv := (f x).isLt
      rw [pow_succ'] at hv
      exact Nat.mod_eq_of_lt (by omega)
    have hbit : (f x).getLsbD 0 = decide ((f x).toNat % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one (f x).toNat with h | h <;>
        simp [BitVec.getLsbD, Nat.testBit_zero, h]
    rw [htail, bitsListVal_ofFn_getLsbD k (fun y => (f y >>> 1).setWidth k) x, hdiv, Fin.val_zero,
      hbit]
    rcases Nat.mod_two_eq_zero_or_one (f x).toNat with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, b2n, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [h1, decide_true, b2n, ↓reduceIte]
      omega

/-- `w`-bit equality-to-zero test `decide (a x = 0)` in `w` `B₂` gates via `synthesis_cmpEq`. -/
theorem synthesis_b2_word_isZero (a : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s {fun x => decide (a x = 0)} w := by
  let bits : List (BooleanFunction n) := List.ofFn fun i : Fin w => fun x => (a x).getLsbD i.val
  have hbits : listSet bits ⊆ s := by
    intro f hf
    rw [listSet, Set.mem_ofPred_eq, List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    exact ha ⟨i, rfl⟩
  have hlen : bits.length = w := List.length_ofFn
  have hpos : 0 < 2 ^ bits.length := by
    rw [hlen]
    exact Nat.two_pow_pos w
  refine (synthesis_cmpEq bits 0 hT hbits hpos).mono Set.Subset.rfl ?_ (by omega)
  rintro _ rfl
  rw [Set.mem_singleton_iff]
  funext x
  rw [bitsListVal_ofFn_getLsbD w a x, decide_eq_decide]
  exact ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩

end WordPrimitives

end Cslib.Circuits.Boolean.FermatNegacyclicB2
