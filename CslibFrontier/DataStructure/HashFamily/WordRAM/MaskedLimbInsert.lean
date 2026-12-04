/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Probability.KWiseIndependent.ReducedLimbs
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Native Masked-Limb Insertion on the Word RAM

Shared pure word operation and frontier-bounded (`RealizesBounded .exact`, `¬ReadsWidth`, zero
memory cost) Word-RAM `Memory.Prog` primitive inserting a `c`-bit limb into an output accumulator
at bit offset `sh` when `rem` output bits remain. Supports full `w`-bit outputs (`sh + rem ≤ w`)
when `c ≤ w` by selecting between zero remaining bits, a strictly partial limb (`0 < rem < c`),
and a full limb (`c ≤ rem`).

## Main definitions

* `Cslib.DataStructure.HashFamily.WordRAM.MaskedLimbInsert.insertMaskedLimb`: pure masked-limb
  insertion word operation.
* `Cslib.DataStructure.HashFamily.WordRAM.MaskedLimbInsert.MaskedLimbInput`,
  `encMaskedLimbInput`, `MaskedLimbPre`: 6-word runtime input record, `word_enc_structure`
  encoding, and fit precondition allowing full `w`-bit outputs (`sh + rem ≤ w`).
* `Cslib.DataStructure.HashFamily.WordRAM.MaskedLimbInsert.insertMaskedLimbProg`: read-free
  Word-RAM `Memory.Prog` computing `insertMaskedLimb`.

## Main results

* `insertMaskedLimb_eq_xor_reducedOut`, `insertMaskedLimb_packLimbs_and_mask`: value laws relating
  `insertMaskedLimb` to `reducedOutMask`, `reducedOutShift`, and `packLimbs_and_mask_succ`.
* `clientState_insertMaskedLimbProg`, `clientResult_insertMaskedLimbProg`,
  `validHistory_insertMaskedLimbProg`, `memoryCost_insertMaskedLimbProg`: state-preservation,
  exact-value, admissibility, and zero-cost specifications of `insertMaskedLimbProg`.
* `realizesBounded_insertMaskedLimb`: uniform width-free `RealizesBounded .exact` certificate
  (yielding `Realizes .exact` via `RealizesBounded.toRealizes`).
-/

public section

namespace Cslib.DataStructure.HashFamily.WordRAM.MaskedLimbInsert

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.Probability

/-- Pure masked-limb insertion into `acc` at bit offset `sh` when `rem` output bits remain:
leaves `acc` unchanged when `rem = 0`, masks `limb` to `rem` bits when `0 < rem < c`, and masks
with `maskC` (`= 2 ^ c - 1`) when `c ≤ rem`. -/
def insertMaskedLimb (c maskC rem sh acc limb : ℕ) : ℕ :=
  if 0 < rem then
    if rem < c then
      acc ^^^ ((limb &&& ((1 <<< rem) - 1)) <<< sh)
    else
      acc ^^^ ((limb &&& maskC) <<< sh)
  else
    acc

/-- Expresses `insertMaskedLimb` at `maskC = 2 ^ c - 1` and `rem = b' - m * c` in terms of
`reducedOutMask` and `reducedOutShift` whenever `0 < b' - m * c → sh = m * c`. -/
theorem insertMaskedLimb_eq_xor_reducedOut {c b' m sh acc limb : ℕ}
    (hsh : 0 < b' - m * c → sh = m * c) :
    insertMaskedLimb c (2 ^ c - 1) (b' - m * c) sh acc limb =
      acc ^^^ ((limb &&& reducedOutMask c b' m) <<< reducedOutShift c b' m) := by
  unfold insertMaskedLimb reducedOutMask reducedOutShift
  by_cases hrem : 0 < b' - m * c
  · have hmc : m * c < b' := by omega
    simp only [hrem, hmc, hsh hrem, ↓reduceIte]
    by_cases hlt : b' - m * c < c
    · simp only [hlt, ↓reduceIte, Nat.min_eq_right hlt.le, Nat.one_shiftLeft]
    · simp only [hlt, ↓reduceIte, Nat.min_eq_left (Nat.le_of_not_lt hlt)]
  · have hzero : b' - m * c = 0 := by omega
    rw [ite_eq_right hrem]
    simp only [hzero, Nat.min_zero, pow_zero, Nat.sub_self, Nat.and_zero, Nat.zero_shiftLeft,
      Nat.xor_zero]

/-- Advancing `packLimbs c m f &&& (2 ^ b' - 1)` by limb `f m` via `insertMaskedLimb` yields
`packLimbs c (m + 1) f &&& (2 ^ b' - 1)` whenever `0 < b' - m * c → sh = m * c`. -/
theorem insertMaskedLimb_packLimbs_and_mask {c b' m sh : ℕ} {f : ℕ → ℕ}
    (hsh : 0 < b' - m * c → sh = m * c) :
    insertMaskedLimb c (2 ^ c - 1) (b' - m * c) sh
      (packLimbs c m f &&& (2 ^ b' - 1)) (f m) =
      packLimbs c (m + 1) f &&& (2 ^ b' - 1) := by
  rw [insertMaskedLimb_eq_xor_reducedOut hsh, ← packLimbs_and_mask_succ]

/-- Runtime input record for `insertMaskedLimbProg`. -/
structure MaskedLimbInput where
  /-- Limb bit width `c`. -/
  limbBits : ℕ
  /-- Precomputed `c`-bit mask `2 ^ c - 1`. -/
  limbMask : ℕ
  /-- Remaining output bit count `rem`. -/
  remBits : ℕ
  /-- Bit shift `sh` at which to insert the masked limb. -/
  shift : ℕ
  /-- Current output accumulator word `acc`. -/
  acc : ℕ
  /-- Raw limb word `limb` to mask and insert. -/
  limb : ℕ

/-- Faithful 6-word register encoding of `MaskedLimbInput`:
* word `0`: `limbBits` (limb width `c`),
* word `1`: `limbMask` (precomputed mask `2 ^ c - 1`),
* word `2`: `remBits` (remaining output bits `rem`),
* word `3`: `shift` (bit offset `sh`),
* word `4`: `acc` (current output accumulator),
* word `5`: `limb` (raw limb word). -/
word_enc_structure encMaskedLimbInput : MaskedLimbInput where
  limbBits : wordWords,
  limbMask : wordWords,
  remBits : wordWords,
  shift : wordWords,
  acc : wordWords,
  limb : wordWords

/-- Word-fit precondition for `insertMaskedLimbProg` on a `w`-bit Word RAM, permitting full
`w`-bit outputs (`d.shift + d.remBits = w`) whenever `d.limbBits ≤ w`. -/
structure MaskedLimbPre (w : ℕ) (d : MaskedLimbInput) (_s : Memory.State) : Prop where
  /-- `d.limbMask` equals the `d.limbBits`-bit mask `2 ^ d.limbBits - 1`. -/
  maskEq : d.limbMask = 2 ^ d.limbBits - 1
  /-- Limb bit width does not exceed the machine word width `w`. -/
  limbBitsLe : d.limbBits ≤ w
  /-- Whenever output bits remain, the shifted slice fits within `w` bits. -/
  remFit : 0 < d.remBits → d.shift + d.remBits ≤ w

/-- Pure read-free Word-RAM `Memory.Prog` computing `insertMaskedLimb`. -/
def insertMaskedLimbProg (d : MaskedLimbInput) : Memory.Prog ℕ := do
  if 0 < d.remBits then
    if d.remBits < d.limbBits then
      let oneV ← pure 1
      let twoRem ← pure (oneV <<< d.remBits)
      let mask ← pure (twoRem - oneV)
      let masked ← pure (d.limb &&& mask)
      let shifted ← pure (masked <<< d.shift)
      pure (d.acc ^^^ shifted)
    else
      let masked ← pure (d.limb &&& d.limbMask)
      let shifted ← pure (masked <<< d.shift)
      pure (d.acc ^^^ shifted)
  else
    pure d.acc

/-- `insertMaskedLimbProg` touches no memory and leaves any state `s` unchanged. -/
theorem clientState_insertMaskedLimbProg (d : MaskedLimbInput) (s : Memory.State) :
    (Memory.spec 0).clientState s (insertMaskedLimbProg d) = s := by
  unfold insertMaskedLimbProg
  split_ifs <;> rfl

/-- `insertMaskedLimbProg` returns `insertMaskedLimb` on any state `s`. -/
theorem clientResult_insertMaskedLimbProg (d : MaskedLimbInput) (s : Memory.State) :
    (Memory.spec 0).clientResult s (insertMaskedLimbProg d) =
      insertMaskedLimb d.limbBits d.limbMask d.remBits d.shift d.acc d.limb := by
  unfold insertMaskedLimbProg insertMaskedLimb
  split_ifs <;> rfl

/-- `insertMaskedLimbProg` issues no memory operations and therefore always has an admissible
memory history. -/
theorem validHistory_insertMaskedLimbProg (w : ℕ) (d : MaskedLimbInput) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (insertMaskedLimbProg d)) := by
  unfold insertMaskedLimbProg
  split_ifs <;> trivial

/-- `insertMaskedLimbProg` has zero memory cost on every input and state. -/
theorem memoryCost_insertMaskedLimbProg (d : MaskedLimbInput) (s : Memory.State) :
    memoryCost (insertMaskedLimbProg d) s = 0 := by
  unfold insertMaskedLimbProg
  split_ifs <;> simp only [pure_bind, memoryCost_pure]

private theorem and_two_pow_sub_one_shiftLeft_lt {w a k sh : ℕ} (hle : sh + k ≤ w) :
    (a &&& (2 ^ k - 1)) <<< sh < 2 ^ w := by
  rw [Nat.shiftLeft_eq]
  calc (a &&& (2 ^ k - 1)) * 2 ^ sh
      < 2 ^ k * 2 ^ sh :=
        Nat.mul_lt_mul_of_pos_right (Nat.and_two_pow_sub_one_lt a k) (Nat.two_pow_pos sh)
    _ = 2 ^ (k + sh) := (pow_add 2 k sh).symm
    _ ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (by omega)

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `RealizesBounded .exact`
certificate for `insertMaskedLimbProg` under `MaskedLimbPre`. -/
theorem realizesBounded_insertMaskedLimb :
    RealizesBounded .exact insertMaskedLimbProg
      encMaskedLimbInput (WordEncoding.encode (α := ℕ))
      MaskedLimbPre (fun _ _ => 0) := by
  unfold insertMaskedLimbProg
  realize
  all_goals
    rcases d with ⟨c, maskC, rem, sh, acc, limb⟩
    obtain ⟨hmask, hcLe, hremFit⟩ := h
    have haccFit : acc < 2 ^ w := by
      simpa [Fits] using hwords ⟨4, by decide⟩
    simp only [Nat.one_shiftLeft] at *
    first
    | exact Nat.one_lt_two_pow (by omega)
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact Nat.one_le_two_pow
    | exact and_two_pow_sub_one_shiftLeft_lt (by omega)
    | exact Nat.xor_lt_two_pow haccFit (and_two_pow_sub_one_shiftLeft_lt (by omega))
    | exact hmask ▸ and_two_pow_sub_one_shiftLeft_lt (by omega)
    | exact Nat.xor_lt_two_pow haccFit (hmask ▸ and_two_pow_sub_one_shiftLeft_lt (by omega))

end Cslib.DataStructure.HashFamily.WordRAM.MaskedLimbInsert

end
