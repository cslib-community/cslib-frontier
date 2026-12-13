/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Basic
import Mathlib.Tactic.Ring

/-!
# Non-Uniform `B₂` Arithmetic `Synthesis` Bounds in `ZMod (2 ^ m + 1)`

This module establishes linear-size `Synthesis` and existential circuit-size bounds over `B₂`
for canonical `(m + 1)`-bit Fermat-ring arithmetic in `ZMod (2 ^ m + 1)`:

* Addition (`synthesis_b2_fermatAdd`, `exists_b2Circuit_fermatAdd_on_canonical`) in `13 * m + 19`
  (resp. `13 * m + 21`) gates.
* Negation (`synthesis_b2_fermatNeg`) in `8 * m + 8` gates.
* Subtraction (`synthesis_b2_fermatSub`, `exists_b2Circuit_fermatSub_on_canonical`) in `14 * m + 15`
  (resp. `14 * m + 17`) gates.
* Zero-multiplier power-of-2 twiddle scaling (`synthesis_b2_fermatMulPow2`,
  `exists_b2Circuit_fermatMulPow2_on_canonical`) in `14 * m + 15` (resp. `14 * m + 17`) gates.
* Canonical reduction of arbitrary `(W + 1)`-bit words (`synthesis_b2_fermatCanonRed`) in
  `8 * W + 9` gates.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatAdd_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatSub_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMulPow2_on_canonical`:
  standalone linear-size existential `B₂` circuit-size bounds on canonical `[0, 2 ^ m]` inputs.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatAdd`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatNeg`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatSub`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatMulPow2`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatCanonRed`: composable `Synthesis`
  gadgets consumed by the negacyclic FFT and Garner CRT stages.

## Implementation notes

Each Fermat operation is first expressed as a pure `BitVec` formula (`fermatAddWord`,
`fermatNegWord`, `fermatSubWord`, `fermatMulPow2Word`) on arbitrary `(m + 1)`-bit words. Proving
wire synthesis once at the `BitVec` level lets both the composable `Synthesis` theorems (for
`canonicalFermatWord`-encoded inputs) and the standalone `ComputesOn` circuit theorems share the
same synthesis proof without duplicating gate plumbing.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Compile-time `k`-bit modulus word `2 ^ m + 1`. -/
private abbrev fermatModWord (k m : ℕ) : BitVec k :=
  BitVec.ofNat k (2 ^ m + 1)

/-- Bit-vector formula for canonical Fermat addition on `[0, 2 ^ m]`. -/
private def fermatAddWord (m : ℕ) (U V : BitVec (m + 1)) : BitVec (m + 1) :=
  let S : BitVec (m + 2) := U.setWidth (m + 2) + V.setWidth (m + 2)
  let M : BitVec (m + 2) := fermatModWord (m + 2) m
  if S.ult M then S.setWidth (m + 1) else (S - M).setWidth (m + 1)

/-- Bit-vector formula for canonical Fermat negation on `[0, 2 ^ m]`. -/
private def fermatNegWord (m : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  if !decide (U = 0) then fermatModWord (m + 1) m - U else 0

/-- Bit-vector formula for canonical Fermat subtraction on `[0, 2 ^ m]`. -/
private def fermatSubWord (m : ℕ) (U V : BitVec (m + 1)) : BitVec (m + 1) :=
  if U.ult V then (U - V) + fermatModWord (m + 1) m else U - V

/-- Low `(m - r)` bits of `U` shifted left by `r`, used in power-of-2 Fermat twiddle scaling. -/
private def twiddleLowShift (m r : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  ((U.setWidth (m - r)).setWidth (m + 1)) <<< r

/-- High bits `U >>> (m - r)`, used in power-of-2 Fermat twiddle scaling. -/
private def twiddleHighPart (m r : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  U >>> (m - r)

/-- Bit-vector formula for power-of-2 twiddle scaling `(U * 2 ^ t) mod (2 ^ m + 1)`. -/
private def fermatMulPow2Word (m t : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  let t' := t % (2 * m)
  let q := t' / m
  let r := t' % m
  if r = 0 then
    if q = 0 then U else fermatNegWord m U
  else if q = 0 then
    fermatSubWord m (twiddleLowShift m r U) (twiddleHighPart m r U)
  else
    fermatSubWord m (twiddleHighPart m r U) (twiddleLowShift m r U)

/-- Arithmetic specification of splitting `u * 2 ^ r` (`0 < r < m`) into a pure-wire difference
`twiddleLowShift m r U - twiddleHighPart m r U` in `ZMod (2 ^ m + 1)`. -/
private structure TwiddleSplitSpec (m r : ℕ) (u : ZMod (2 ^ m + 1)) : Prop where
  /-- Ring identity `u * 2 ^ r = Lshift - Hpart` in `ZMod (2 ^ m + 1)`. -/
  mul_eq :
    u * (2 : ZMod (2 ^ m + 1)) ^ r =
      ((twiddleLowShift m r (canonicalFermatWord m u)).toNat : ZMod (2 ^ m + 1)) -
        ((twiddleHighPart m r (canonicalFermatWord m u)).toNat : ZMod (2 ^ m + 1))
  /-- Canonical bound on the low-shift term. -/
  low_le : (twiddleLowShift m r (canonicalFermatWord m u)).toNat ≤ 2 ^ m
  /-- Canonical bound on the high-part term. -/
  high_le : (twiddleHighPart m r (canonicalFermatWord m u)).toNat ≤ 2 ^ m

/-! ### 1. Exact `BitVec` formulas on canonical Fermat words -/

private theorem canonicalFermatWord_add_eq (m : ℕ) (u v : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (u + v) =
      fermatAddWord m (canonicalFermatWord m u) (canonicalFermatWord m v) := by
  dsimp only [fermatAddWord, fermatModWord]
  set S : BitVec (m + 2) :=
    (canonicalFermatWord m u).setWidth (m + 2) + (canonicalFermatWord m v).setWidth (m + 2)
  set M : BitVec (m + 2) := BitVec.ofNat (m + 2) (2 ^ m + 1)
  change canonicalFermatWord m (u + v) =
    if S.ult M then S.setWidth (m + 1) else (S - M).setWidth (m + 1)
  have hu : u.val ≤ 2 ^ m := Nat.lt_succ_iff.mp u.val_lt
  have hv : v.val ≤ 2 ^ m := Nat.lt_succ_iff.mp v.val_lt
  have hpow1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := two_pow_add_one_le_two_pow_succ m
  have hpow2 : 2 ^ (m + 1) < 2 ^ (m + 2) := by
    rw [pow_succ (2 : ℕ) (m + 1)]
    have := Nat.two_pow_pos (m + 1)
    omega
  have h2m : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hS : S.toNat = u.val + v.val := by
    simp only [S, BitVec.toNat_add, BitVec.toNat_setWidth, toNat_canonicalFermatWord]
    rw [Nat.mod_eq_of_lt (by omega : u.val < 2 ^ (m + 2)),
      Nat.mod_eq_of_lt (by omega : v.val < 2 ^ (m + 2)),
      Nat.mod_eq_of_lt (by omega : u.val + v.val < 2 ^ (m + 2))]
  have hM : M.toNat = 2 ^ m + 1 := by
    simp only [M, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, ZMod.val_add]
  by_cases hlt : u.val + v.val < 2 ^ m + 1
  · have hult : S.ult M = true := by
      rw [BitVec.ult, hS, hM]
      exact decide_eq_true hlt
    simp only [hult, ↓reduceIte, BitVec.toNat_setWidth, hS, Nat.mod_eq_of_lt hlt]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hult : S.ult M = false := by
      rw [BitVec.ult, hS, hM]
      exact decide_eq_false hlt
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_sub, hS,
      hM]
    rw [mod_eq_sub_of_le_of_lt (by omega) (by omega),
      sub_add_mod_self (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]

private theorem canonicalFermatWord_neg_eq (m : ℕ) (u : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (-u) = fermatNegWord m (canonicalFermatWord m u) := by
  dsimp only [fermatNegWord, fermatModWord]
  set U := canonicalFermatWord m u
  set M : BitVec (m + 1) := BitVec.ofNat (m + 1) (2 ^ m + 1)
  have hu : u.val < 2 ^ m + 1 := u.val_lt
  have hU : U.toNat = u.val := toNat_canonicalFermatWord m u
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord]
  by_cases h0 : u = 0
  · subst h0
    have hU0 : U = 0 := BitVec.eq_of_toNat_eq (by simp [hU])
    simp [hU0]
  · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun hz => h0 ((ZMod.val_eq_zero u).mp hz)
    have hUne : U ≠ 0 := fun h => by
      have : U.toNat = 0 := by simp [h]
      omega
    simp only [hUne, decide_false, Bool.not_false, ↓reduceIte, BitVec.toNat_sub, hU]
    rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h h0)]
    by_cases hm : m = 0
    · subst hm
      have : u.val = 1 := by omega
      simp [M, this]
    · have hMlt : 2 ^ m + 1 < 2 ^ (m + 1) := by
        rw [pow_succ]
        have : 2 ≤ 2 ^ m := Nat.le_self_pow hm 2
        omega
      have hM : M.toNat = 2 ^ m + 1 := by
        simp only [M, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMlt]
      rw [hM, sub_add_mod_self (by omega) hMlt]

private theorem canonicalFermatWord_sub_eq (m : ℕ) (u v : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (u - v) =
      fermatSubWord m (canonicalFermatWord m u) (canonicalFermatWord m v) := by
  dsimp only [fermatSubWord, fermatModWord]
  set U := canonicalFermatWord m u
  set V := canonicalFermatWord m v
  set M : BitVec (m + 1) := BitVec.ofNat (m + 1) (2 ^ m + 1)
  have hu : u.val < 2 ^ m + 1 := u.val_lt
  have hv : v.val < 2 ^ m + 1 := v.val_lt
  have hpow1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := two_pow_add_one_le_two_pow_succ m
  have hU : U.toNat = u.val := toNat_canonicalFermatWord m u
  have hV : V.toNat = v.val := toNat_canonicalFermatWord m v
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord]
  by_cases hlt : u.val < v.val
  · have hult : U.ult V = true := by
      rw [BitVec.ult, hU, hV]
      exact decide_eq_true hlt
    have hsub_eq : u - v = ((2 ^ m + 1 + u.val - v.val : ℕ) : ZMod (2 ^ m + 1)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hsub_val : (u - v).val = 2 ^ m + 1 + u.val - v.val := by
      rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hrew : 2 ^ (m + 1) - v.val + u.val + (2 ^ m + 1) =
        (2 ^ m + 1 + u.val - v.val) + 2 ^ (m + 1) := by omega
    simp only [hult, ↓reduceIte, M]
    rw [hsub_val, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hU, hV,
      Nat.add_mod_mod, Nat.mod_add_mod, hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hult : U.ult V = false := by
      rw [BitVec.ult, hU, hV]
      exact decide_eq_false hlt
    have hsub_eq : u - v = ((u.val - v.val : ℕ) : ZMod (2 ^ m + 1)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hsub_val : (u - v).val = u.val - v.val := by
      rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub, hU, hV]
    rw [hsub_val, sub_add_mod_self (by omega) (by omega)]

/-- Zero-multiplier power-of-2 twiddle identity in `ZMod (2 ^ m + 1)` (`m ≥ 1`, `0 < r < m`):
splitting `u = L + 2 ^ (m - r) * H` gives `u * 2 ^ r = L * 2 ^ r - H` with both terms pure wire
shifts of `canonicalFermatWord m u` bounded by `2 ^ m`. -/
private theorem fermat_mul_two_pow_eq_sub {m r : ℕ} (hr : 0 < r) (hrm : r < m)
    (u : ZMod (2 ^ m + 1)) : TwiddleSplitSpec m r u := by
  have hU : (canonicalFermatWord m u).toNat = u.val := toNat_canonicalFermatWord m u
  have hu : u.val ≤ 2 ^ m := Nat.lt_succ_iff.mp u.val_lt
  have hpow1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := two_pow_add_one_le_two_pow_succ m
  have hpow_mr : 2 ^ (m - r) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul_pow : 2 ^ (m - r) * 2 ^ r = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hrm.le]
  have hrem_mul_lt : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ m := by
    have hlt1 : u.val % 2 ^ (m - r) < 2 ^ (m - r) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h1 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.two_pow_pos r)
    rwa [hmul_pow] at h1
  have hLval : (twiddleLowShift m r (canonicalFermatWord m u)).toNat =
      (u.val % 2 ^ (m - r)) * 2 ^ r := by
    simp only [twiddleLowShift, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hU, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : u.val % 2 ^ (m - r) < 2 ^ (m + 1)),
      Nat.mod_eq_of_lt (by omega : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ (m + 1))]
  have hHval : (twiddleHighPart m r (canonicalFermatWord m u)).toNat = u.val / 2 ^ (m - r) := by
    simp only [twiddleHighPart, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hU]
  have hHle : u.val / 2 ^ (m - r) ≤ 2 ^ r := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _), hmul_pow]
    omega
  refine ⟨?_, by omega, ?_⟩
  · -- Rewrite `u` using Euclidean division by `2 ^ (m - r)` and fold `2 ^ m = -1`.
    rw [hLval, hHval]
    have hsplit : u.val = u.val % 2 ^ (m - r) + 2 ^ (m - r) * (u.val / 2 ^ (m - r)) :=
      (Nat.mod_add_div u.val (2 ^ (m - r))).symm
    have hcast : u = ((u.val % 2 ^ (m - r) : ℕ) : ZMod (2 ^ m + 1)) +
        (2 : ZMod (2 ^ m + 1)) ^ (m - r) * ((u.val / 2 ^ (m - r) : ℕ) : ZMod (2 ^ m + 1)) := by
      have := congrArg (Nat.cast (R := ZMod (2 ^ m + 1))) hsplit
      simpa only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat] using this
    conv_lhs => rw [hcast]
    rw [add_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hrm.le,
      two_pow_eq_neg_one_zmod]
    push_cast
    ring
  · rw [hHval]
    exact hHle.trans (Nat.pow_le_pow_right (by decide) hrm.le)

/-- `fermatMulPow2Word m t` agrees with multiplication by `2 ^ t` on canonical Fermat words. -/
private theorem canonicalFermatWord_mul_two_pow_eq {m : ℕ} (hm : 1 ≤ m) (t : ℕ)
    (u : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (u * (2 : ZMod (2 ^ m + 1)) ^ t) =
      fermatMulPow2Word m t (canonicalFermatWord m u) := by
  dsimp only [fermatMulPow2Word]
  set t' := t % (2 * m)
  set q := t' / m
  set r := t' % m
  have hper : (2 : ZMod (2 ^ m + 1)) ^ t = (2 : ZMod (2 ^ m + 1)) ^ t' :=
    two_pow_mod_two_mul_zmod m t
  have ht' : t' < 2 * m := Nat.mod_lt t (by omega)
  have hqr : t' = q * m + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod t' m).symm
  have hq_lt : q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht'
  have hq : q = 0 ∨ q = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq_lt)
  have hrm : r < m := Nat.mod_lt t' (by omega)
  rw [hper]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    rcases hq with hq0 | hq1
    · have ht0 : t' = 0 := by
        rw [hq0, zero_mul, hr0] at hqr
        exact hqr
      simp only [hq0, ↓reduceIte, ht0, pow_zero, mul_one]
    · have htm : t' = m := by
        rw [hq1, one_mul, hr0, add_zero] at hqr
        exact hqr
      have hqne : q ≠ 0 := by omega
      simp only [hqne, ↓reduceIte, htm, two_pow_eq_neg_one_zmod, mul_neg_one]
      exact canonicalFermatWord_neg_eq m u
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hspec := fermat_mul_two_pow_eq_sub hrpos hrm u
    have hLcanon := canonicalFermatWord_natCast_of_le hspec.low_le
    have hHcanon := canonicalFermatWord_natCast_of_le hspec.high_le
    simp only [hr0, ↓reduceIte]
    rcases hq with hq0 | hq1
    · have htr : t' = r := by
        rw [hq0, zero_mul, zero_add] at hqr
        exact hqr
      simp only [hq0, ↓reduceIte, htr]
      rw [hspec.mul_eq, canonicalFermatWord_sub_eq, hLcanon, hHcanon]
    · have htr : t' = m + r := by
        rw [hq1, one_mul] at hqr
        exact hqr
      have hqne : q ≠ 0 := by omega
      have hmul_neg : u * (2 : ZMod (2 ^ m + 1)) ^ (m + r) =
          ((twiddleHighPart m r (canonicalFermatWord m u)).toNat : ZMod (2 ^ m + 1)) -
            ((twiddleLowShift m r (canonicalFermatWord m u)).toNat : ZMod (2 ^ m + 1)) := by
        calc u * (2 : ZMod (2 ^ m + 1)) ^ (m + r)
            = u * ((2 : ZMod (2 ^ m + 1)) ^ m * (2 : ZMod (2 ^ m + 1)) ^ r) := by rw [pow_add]
          _ = -(u * (2 : ZMod (2 ^ m + 1)) ^ r) := by
                rw [two_pow_eq_neg_one_zmod]
                ring
          _ = _ := by rw [hspec.mul_eq, neg_sub]
      simp only [hqne, ↓reduceIte, htr]
      rw [hmul_neg, canonicalFermatWord_sub_eq, hHcanon, hLcanon]

/-! ### 2. Composable `B₂` Fermat-ring synthesis gadgets -/

section SynthesisGadgets

variable {n m : ℕ} {s : Set (BooleanFunction n)}

private theorem synthesis_b2_fermatAdd_words
    (U V : BitString n → BitVec (m + 1)) (hU : wordWires U ⊆ s) (hV : wordWires V ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatAddWord m (U x) (V x)) (13 * m + 19) := by
  let S : BitString n → BitVec (m + 2) := fun x => (U x).setWidth (m + 2) + (V x).setWidth (m + 2)
  let M : BitVec (m + 2) := fermatModWord (m + 2) m
  have h1 : Synthesis B2Interp s (wordWires S) (5 * (m + 1)) :=
    synthesis_b2_word_add_ext U V hU hV hF
  have h2 : Synthesis B2Interp (s ∪ wordWires S)
      (wordWires (fun x => S x - M) ∪ {fun x => (S x).ult M}) (5 * (m + 2) + 1) :=
    synthesis_b2_word_sub_const_ult S M Set.subset_union_right
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
  let s₂ := s ∪ (wordWires S ∪ (wordWires (fun x => S x - M) ∪ {fun x => (S x).ult M}))
  have hF₂ : (fun _ => false) ∈ s₂ := Set.mem_union_left _ hF
  have hS₂ : wordWires S ⊆ s₂ := Set.subset_union_left.trans Set.subset_union_right
  have hD₂ : wordWires (fun x => S x - M) ⊆ s₂ :=
    (Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right
  have hult₂ : (fun x => (S x).ult M) ∈ s₂ :=
    Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _ rfl))
  have h3 := synthesis_b2_word_mux (s := s₂) (fun x => (S x).ult M)
    (fun x => (S x).setWidth (m + 1)) (fun x => (S x - M).setWidth (m + 1))
    hult₂ (wordWires_setWidth_subset hS₂ hF₂) (wordWires_setWidth_subset hD₂ hF₂)
  exact ((h1.comp h2).trans h3).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Canonical `(m + 1)`-bit Fermat addition in `13 * m + 19` `B₂` gates. -/
theorem synthesis_b2_fermatAdd (u v : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x + v x)) (13 * m + 19) := by
  refine (synthesis_b2_fermatAdd_words _ _ hu hv hF hT).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => congrArg (fun w => w.getLsbD i.val)
    (canonicalFermatWord_add_eq m (u x) (v x)).symm⟩

private theorem synthesis_b2_fermatNeg_words
    (U : BitString n → BitVec (m + 1)) (hU : wordWires U ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatNegWord m (U x)) (8 * m + 8) := by
  let M : BitVec (m + 1) := fermatModWord (m + 1) m
  have hsub := synthesis_b2_word_sub (fun _ => M) U (wordWires_const_subset M hF hT) hU hT
  have hzero := synthesis_b2_word_isZero (s := s ∪ wordWires fun x => M - U x) U
    (hU.trans Set.subset_union_left) (Set.mem_union_left _ hT)
  have hmask := synthesis_b2_word_mask
    (s := s ∪ (wordWires (fun x => M - U x) ∪ {fun x => decide (U x = 0)}))
    (fun x => decide (U x = 0)) true (fun x => M - U x)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (Set.subset_union_left.trans Set.subset_union_right)
  exact ((hsub.comp hzero).trans hmask).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Canonical `(m + 1)`-bit Fermat negation in `8 * m + 8` `B₂` gates. -/
theorem synthesis_b2_fermatNeg (u : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (-u x)) (8 * m + 8) := by
  refine (synthesis_b2_fermatNeg_words _ hu hF hT).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => congrArg (fun w => w.getLsbD i.val)
    (canonicalFermatWord_neg_eq m (u x)).symm⟩

/-- Synthesize conditional Fermat subtraction `fermatSubWord m (A x) (B x)` on two `(m + 1)`-bit
words in `14 * m + 15` `B₂` gates. -/
private theorem synthesis_b2_fermatSub_words
    (A B : BitString n → BitVec (m + 1)) (hA : wordWires A ⊆ s) (hB : wordWires B ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatSubWord m (A x) (B x)) (14 * m + 15) := by
  let M : BitVec (m + 1) := fermatModWord (m + 1) m
  have h1 := synthesis_b2_word_sub_ult A B hA hB hT
  have h2 := synthesis_b2_word_add
    (s := s ∪ (wordWires (fun x => A x - B x) ∪ {fun x => (A x).ult (B x)}))
    (fun x => A x - B x) (fun _ => M)
    (Set.subset_union_left.trans Set.subset_union_right)
    ((wordWires_const_subset M hF hT).trans Set.subset_union_left)
    (Set.mem_union_left _ hF)
  let s₂ := s ∪ ((wordWires (fun x => A x - B x) ∪ {fun x => (A x).ult (B x)}) ∪
    wordWires (fun x => (A x - B x) + M))
  have h3 := synthesis_b2_word_mux (s := s₂) (fun x => (A x).ult (B x))
    (fun x => (A x - B x) + M) (fun x => A x - B x)
    (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    (Set.subset_union_right.trans Set.subset_union_right)
    ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_right)
  exact ((h1.comp h2).trans h3).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Canonical `(m + 1)`-bit Fermat subtraction in `14 * m + 15` `B₂` gates. -/
theorem synthesis_b2_fermatSub (u v : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x - v x)) (14 * m + 15) := by
  refine (synthesis_b2_fermatSub_words _ _ hu hv hF hT).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => congrArg (fun w => w.getLsbD i.val)
    (canonicalFermatWord_sub_eq m (u x) (v x)).symm⟩

/-- Word-level power-of-2 twiddle synthesis `fermatMulPow2Word m t (U x)` in `14 * m + 15` `B₂`
gates (pure wire shifts plus at most one Fermat subtraction or negation). -/
private theorem synthesis_b2_fermatMulPow2_words (t : ℕ)
    (U : BitString n → BitVec (m + 1)) (hU : wordWires U ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatMulPow2Word m t (U x)) (14 * m + 15) := by
  dsimp only [fermatMulPow2Word]
  set r := (t % (2 * m)) % m
  set q := (t % (2 * m)) / m
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte]
      exact (Synthesis.of_subset hU).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    · simp only [hq0, ↓reduceIte]
      exact (synthesis_b2_fermatNeg_words U hU hF hT).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  · simp only [hr0, ↓reduceIte]
    have hL : wordWires (fun x => twiddleLowShift m r (U x)) ⊆ s :=
      wordWires_shiftLeft_subset (wordWires_setWidth_subset (wordWires_setWidth_subset hU hF) hF) hF
    have hH : wordWires (fun x => twiddleHighPart m r (U x)) ⊆ s :=
      wordWires_ushiftRight_subset hU hF
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte]
      exact synthesis_b2_fermatSub_words _ _ hL hH hF hT
    · simp only [hq0, ↓reduceIte]
      exact synthesis_b2_fermatSub_words _ _ hH hL hF hT

/-- Zero-multiplier power-of-2 twiddle scaling `(u * 2 ^ t) mod (2 ^ m + 1)` for `m ≥ 1` in at most
`14 * m + 15` `B₂` gates (pure wire shifts plus at most one Fermat subtraction or negation). -/
theorem synthesis_b2_fermatMulPow2 (hm : 1 ≤ m) (t : ℕ)
    (u : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x * (2 : ZMod (2 ^ m + 1)) ^ t))
      (14 * m + 15) := by
  refine (synthesis_b2_fermatMulPow2_words t _ hu hF hT).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => congrArg (fun w => w.getLsbD i.val)
    (canonicalFermatWord_mul_two_pow_eq hm t (u x)).symm⟩

/-- Canonicalize an arbitrary `(W + 1)`-bit wire vector (`1 ≤ W`) into `canonicalFermatWord W`
modulo `2 ^ W + 1` in `8 * W + 9` `B₂` gates. -/
theorem synthesis_b2_fermatCanonRed {W : ℕ} (hW : 1 ≤ W)
    (z : BitString n → BitString (W + 1))
    (hz : wordWires (fun x => BitString.equivBitVec (z x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord W (fermatWordMod W (z x))) (8 * W + 9) := by
  let U : BitString n → BitVec (W + 1) := fun x => BitString.equivBitVec (z x)
  let M : BitVec (W + 1) := fermatModWord (W + 1) W
  have hsub := synthesis_b2_word_sub_const_ult U M hz hF hT
  have hmux := synthesis_b2_word_mux
    (s := s ∪ (wordWires (fun x => U x - M) ∪ {fun x => (U x).ult M}))
    (fun x => (U x).ult M) U (fun x => U x - M)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (hz.trans Set.subset_union_left) (Set.subset_union_left.trans Set.subset_union_right)
  refine (hsub.trans hmux).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => congrArg (fun w : BitVec (W + 1) => w.getLsbD i.val) ?_⟩
  have hMlt : 2 ^ W + 1 < 2 ^ (W + 1) := by
    rw [pow_succ]
    have h2W : 2 ≤ 2 ^ W := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hW
      simpa only [pow_one] using this
    omega
  have hM : M.toNat = 2 ^ W + 1 := by
    simp only [M, fermatModWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMlt]
  have hz_lt : (U x).toNat < 2 ^ (W + 1) := (U x).isLt
  have hpow : 2 ^ (W + 1) = 2 ^ W + 2 ^ W := by
    rw [pow_succ]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord]
  unfold fermatWordMod
  rw [ZMod.val_natCast, ← BitString.toNat_equivBitVec_eq_equivFin (z x)]
  change _ = (U x).toNat % (2 ^ W + 1)
  by_cases hlt : (U x).toNat < 2 ^ W + 1
  · have hult : (U x).ult M = true := by
      rw [BitVec.ult, hM]
      exact decide_eq_true hlt
    simp only [hult, ↓reduceIte]
    exact (Nat.mod_eq_of_lt hlt).symm
  · have hult : (U x).ult M = false := by
      rw [BitVec.ult, hM]
      exact decide_eq_false hlt
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub, hM]
    rw [sub_add_mod_self (by omega) hz_lt, mod_eq_sub_of_le_of_lt (by omega) (by omega)]

end SynthesisGadgets

/-! ### 3. Standalone `B₂` circuit-size bounds on canonical `[0, 2 ^ m]` inputs -/

/-- Non-uniform existential `B₂` circuit-size bound (via `Synthesis`) for computing
`fermatAddBits m` on canonical `[0, 2 ^ m]` inputs in at most `13 * m + 21` gates. -/
theorem exists_b2Circuit_fermatAdd_on_canonical (m : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((m + 1) + (m + 1)) (m + 1),
      c.ComputesOn B2Interp
        {uv | (BitString.equivFin (m + 1) (BitString.fstBits uv)).val ≤ 2 ^ m ∧
              (BitString.equivFin (m + 1) (BitString.sndBits uv)).val ≤ 2 ^ m}
        (fermatAddBits m) ∧
      c.size ≤ 13 * m + 21 := by
  have hsyn : Synthesis B2Interp (inputs ((m + 1) + (m + 1)))
      (wordWires fun uv : BitString ((m + 1) + (m + 1)) =>
        fermatAddWord m (BitString.equivBitVec (BitString.fstBits uv))
          (BitString.equivBitVec (BitString.sndBits uv)))
      (13 * m + 21) :=
    (synthesis_b2_with_consts fun hin hF hT =>
      synthesis_b2_fermatAdd_words _ _ (wordWires_fstBits_subset (m + 1) hin)
        (wordWires_sndBits_subset (m + 1) hin) hF hT).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  obtain ⟨c, hc, hsz⟩ := hsyn.exists_circuit_outputs (m := m + 1)
  refine ⟨c, ?_, hsz⟩
  intro uv huv
  rw [hc uv]
  funext i
  change (fermatAddWord m (BitString.equivBitVec (BitString.fstBits uv))
    (BitString.equivBitVec (BitString.sndBits uv))).getLsbD i.val = fermatAddBits m uv i
  rw [← canonicalFermatWord_fermatWordMod huv.1, ← canonicalFermatWord_fermatWordMod huv.2,
    ← canonicalFermatWord_add_eq, getLsbD_canonicalFermatWord]
  unfold fermatAddBits fermatWordMod
  congr 1
  rw [ZMod.natCast_mod, Nat.cast_add]

/-- Non-uniform existential `B₂` circuit-size bound (via `Synthesis`) for computing
`fermatSubBits m` on canonical `[0, 2 ^ m]` inputs in at most `14 * m + 17` gates. -/
theorem exists_b2Circuit_fermatSub_on_canonical (m : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((m + 1) + (m + 1)) (m + 1),
      c.ComputesOn B2Interp
        {uv | (BitString.equivFin (m + 1) (BitString.fstBits uv)).val ≤ 2 ^ m ∧
              (BitString.equivFin (m + 1) (BitString.sndBits uv)).val ≤ 2 ^ m}
        (fermatSubBits m) ∧
      c.size ≤ 14 * m + 17 := by
  have hsyn : Synthesis B2Interp (inputs ((m + 1) + (m + 1)))
      (wordWires fun uv : BitString ((m + 1) + (m + 1)) =>
        fermatSubWord m (BitString.equivBitVec (BitString.fstBits uv))
          (BitString.equivBitVec (BitString.sndBits uv)))
      (14 * m + 17) :=
    (synthesis_b2_with_consts fun hin hF hT =>
      synthesis_b2_fermatSub_words _ _ (wordWires_fstBits_subset (m + 1) hin)
        (wordWires_sndBits_subset (m + 1) hin) hF hT).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  obtain ⟨c, hc, hsz⟩ := hsyn.exists_circuit_outputs (m := m + 1)
  refine ⟨c, ?_, hsz⟩
  intro uv huv
  rw [hc uv]
  funext i
  change (fermatSubWord m (BitString.equivBitVec (BitString.fstBits uv))
    (BitString.equivBitVec (BitString.sndBits uv))).getLsbD i.val = fermatSubBits m uv i
  rw [← canonicalFermatWord_fermatWordMod huv.1, ← canonicalFermatWord_fermatWordMod huv.2,
    ← canonicalFermatWord_sub_eq, getLsbD_canonicalFermatWord]
  rfl

/-- Non-uniform existential `B₂` circuit-size bound (via `Synthesis`) for computing
`fermatMulPow2Bits m t` on canonical `[0, 2 ^ m]` inputs (`m ≥ 1`) in at most
`14 * m + 17` gates. -/
theorem exists_b2Circuit_fermatMulPow2_on_canonical {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) (m + 1) (m + 1),
      c.ComputesOn B2Interp
        {u | (BitString.equivFin (m + 1) u).val ≤ 2 ^ m}
        (fermatMulPow2Bits m t) ∧
      c.size ≤ 14 * m + 17 := by
  have hsyn : Synthesis B2Interp (inputs (m + 1))
      (wordWires fun u : BitString (m + 1) => fermatMulPow2Word m t (BitString.equivBitVec u))
      (14 * m + 17) :=
    (synthesis_b2_with_consts fun hin hF hT =>
      synthesis_b2_fermatMulPow2_words t _ (wordWires_equivBitVec_subset hin) hF hT).mono
        Set.Subset.rfl Set.Subset.rfl (by omega)
  obtain ⟨c, hc, hsz⟩ := hsyn.exists_circuit_outputs (m := m + 1)
  refine ⟨c, ?_, hsz⟩
  intro u hu
  rw [hc u]
  funext i
  change (fermatMulPow2Word m t (BitString.equivBitVec u)).getLsbD i.val = fermatMulPow2Bits m t u i
  rw [← canonicalFermatWord_fermatWordMod hu, ← canonicalFermatWord_mul_two_pow_eq hm t,
    getLsbD_canonicalFermatWord]
  rfl

end Cslib.Circuits.Boolean.FermatNegacyclicB2
