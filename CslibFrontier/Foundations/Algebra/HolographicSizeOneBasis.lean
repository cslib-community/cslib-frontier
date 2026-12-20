/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Size-one matchgate bases for `=₂` and `OR₃`

In the Journal of Computer and System Sciences 77 (2011) 41–61 text of [CaiLu2011], Theorem 5.1
gives a polynomial-time algorithm for `#_{2^k-1}Pl-Rtw-Mon-kCNF` and states that any modulus
admitting a size-one basis for the generator `[1, 0, 1]` and the recognizer `[0, 1, …, 1]`
(`k` ones) divides `2^k - 1`. For `k = 3` the recognizer is `OR₃ = [0, 1, 1, 1]` and that divisor
is `7`. Section 5.1, p. 51, exhibits the size-one basis `!![5, 1; 4, 1]` over `ZMod 7`.

The theorem proved here is that modulus restriction, over an arbitrary commutative ring: if `B`
is a size-one basis for this signature pair, then `7 = 0`. Over `ZMod m` this is `m ∣ 7`.
The counting algorithm of [CaiLu2011, Theorem 5.1] is not proved here; it is tracked in #13912.

A size-one basis is a `2 × 2` matrix `B` with `IsUnit B.det`. `B.det ≠ 0` is not enough: over
`ZMod 4`, `!![0, 1; 2, 0]` has determinant `2 ≠ 0`, and `2` is a zero-divisor. The standard
signatures are those of [CaiLu2011, Section 5.1]:

* the generator `=₂ [1, 0, 1]` has standard signature `B^{⊗2}` applied to `e₀⊗e₀ + e₁⊗e₁`, whose
  value at `(i, j)` is `B i 0 * B j 0 + B i 1 * B j 1`;
* the recognizer `OR₃ [0, 1, 1, 1]` has standard signature `(B⁻ᵀ)^{⊗3}` applied to
  `(e₀ + e₁)^{⊗3} - e₀^{⊗3}`. The predicate uses `det(B)^3 •` that signature, namely `A^{⊗3}`
  applied to the same tensor, where `A = (Bᵀ).adjugate`, so `Bᵀ * A = det(B) • 1`. Vanishing is
  unaffected by the unit scalar `det(B)^3`.

For arity `2` and `3`, Cai–Lu use the parity constraint alone (even support or odd support).
`IsEq2Or3SizeOneMatchgateBasis` is those two parity conditions together with `IsUnit B.det`.
The predicate and the four parity conditions are specific to this signature pair, so they are
declared in `Cslib.Holographic.EqOr3` rather than as generic names in `Cslib.Holographic`.

## Main results

* `EqOr3.seven_eq_zero_of_isEq2Or3SizeOneMatchgateBasis`: such a basis over a commutative ring
  forces `7 = 0`.
* `EqOr3.dvd_seven_of_isEq2Or3SizeOneMatchgateBasis_zmod`: over `ZMod m`, such a basis exists only
  when `m ∣ 7`.
* `EqOr3.isEq2Or3SizeOneMatchgateBasis_zmod_seven`: `!![5, 1; 4, 1]` over `ZMod 7` is such a basis.

## References

* [CaiLu2011], Theorem 5.1 and Section 5.1, p. 51, of J. Comput. System Sci. 77 (2011) 41–61.
-/

public section

namespace Cslib.Holographic.EqOr3

open scoped Matrix

variable {F : Type*}

section CommRing

variable [CommRing F]

/-- Standard signature of the equality generator `=₂ [1, 0, 1]` on the size-one basis `B`. -/
@[expose] def equalityGenStd (B : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) : F :=
  B i 0 * B j 0 + B i 1 * B j 1

/-- `det(B)^3` times the standard signature of the recognizer `OR₃ [0, 1, 1, 1]` on `B`.

The cofactor matrix is `(Bᵀ).adjugate`. -/
@[expose] def orRecognizerClear (B : Matrix (Fin 2) (Fin 2) F) (i j k : Fin 2) : F :=
  let A := (Bᵀ).adjugate
  let s (x : Fin 2) := A x 0 + A x 1
  s i * s j * s k - A i 0 * A j 0 * A k 0

/-- Even support: the odd-weight entries vanish. -/
@[expose] def EvenGenParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  equalityGenStd B 0 1 = 0 ∧ equalityGenStd B 1 0 = 0

/-- Odd support: the even-weight entries vanish. -/
@[expose] def OddGenParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  equalityGenStd B 0 0 = 0 ∧ equalityGenStd B 1 1 = 0

/-- Even support on three bits. -/
@[expose] def EvenRecParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  orRecognizerClear B 0 0 1 = 0 ∧ orRecognizerClear B 0 1 0 = 0 ∧
    orRecognizerClear B 1 0 0 = 0 ∧ orRecognizerClear B 1 1 1 = 0

/-- Odd support on three bits. -/
@[expose] def OddRecParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  orRecognizerClear B 0 0 0 = 0 ∧ orRecognizerClear B 0 1 1 = 0 ∧
    orRecognizerClear B 1 0 1 = 0 ∧ orRecognizerClear B 1 1 0 = 0

/-- `B` is a size-one matchgate basis for the generator `=₂ [1, 0, 1]` and the recognizer
`OR₃ [0, 1, 1, 1]`.

`IsUnit B.det` is the invertibility hypothesis of [CaiLu2011, Section 5.1]. The two disjunctions
are the arity-`2` and arity-`3` parity constraints. -/
@[expose] def IsEq2Or3SizeOneMatchgateBasis (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  IsUnit B.det ∧ (EvenGenParity B ∨ OddGenParity B) ∧ (EvenRecParity B ∨ OddRecParity B)

private lemma genCross_eq {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 0 1 = B 0 0 * B 1 0 + B 0 1 * B 1 1 := rfl

private lemma genSymm {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 1 0 = equalityGenStd B 0 1 := by
  simp only [equalityGenStd, mul_comm]

private lemma orClear_111 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 1 1 1 = (B 0 0 - B 0 1) ^ 3 + B 0 1 ^ 3 := by
  simp [orRecognizerClear, Matrix.adjugate_fin_two, Matrix.transpose_apply]
  ring

private lemma orClear_001 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 0 1 =
      (B 1 1 - B 1 0) ^ 2 * (B 0 0 - B 0 1) + B 0 1 * B 1 1 ^ 2 := by
  simp [orRecognizerClear, Matrix.adjugate_fin_two, Matrix.transpose_apply]
  ring

/-- The recognizer polynomial is symmetric in its three bit positions. -/
private lemma orRecognizerClear_swap01 (B : Matrix (Fin 2) (Fin 2) F) (i j k : Fin 2) :
    orRecognizerClear B i j k = orRecognizerClear B j i k := by
  simp only [orRecognizerClear]
  ring

private lemma orRecognizerClear_swap12 (B : Matrix (Fin 2) (Fin 2) F) (i j k : Fin 2) :
    orRecognizerClear B i j k = orRecognizerClear B i k j := by
  simp only [orRecognizerClear]
  ring

private lemma orClear_000 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 0 0 = (B 1 1 - B 1 0) ^ 3 - B 1 1 ^ 3 := by
  simp [orRecognizerClear, Matrix.adjugate_fin_two, Matrix.transpose_apply]
  ring

private lemma orClear_011 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 1 1 =
      (B 1 1 - B 1 0) * (B 0 0 - B 0 1) ^ 2 - B 1 1 * B 0 1 ^ 2 := by
  simp [orRecognizerClear, Matrix.adjugate_fin_two, Matrix.transpose_apply]
  ring

private lemma gen00_eq {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 0 0 = B 0 0 ^ 2 + B 0 1 ^ 2 := by
  simp only [equalityGenStd]
  ring

private lemma gen11_eq {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 1 1 = B 1 0 ^ 2 + B 1 1 ^ 2 := by
  simp only [equalityGenStd]
  ring

/-- Even generator and even recognizer: `7 det³ = 0`, so a unit determinant forces `7 = 0`. -/
private lemma seven_eq_zero_even {a b c d : F}
    (hg : a * c + b * d = 0) (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : IsUnit (a * d - b * c)) :
    (7 : F) = 0 := by
  have h7 : 7 * (a * d - b * c) ^ 3 = 0 := by
    linear_combination
      (2 * (9 * a ^ 2 * c ^ 2 - 26 * a ^ 2 * c * d + 18 * a ^ 2 * d ^ 2
        - 7 * a * b * c ^ 2 + 34 * a * b * c * d - 18 * a * b * d ^ 2 - 7 * b ^ 2 * c ^ 2)) * hg +
      (3 * c ^ 3 + 15 * c ^ 2 * d - 25 * c * d ^ 2 + 12 * d ^ 3) * hr3 +
      (-21 * a ^ 2 * c - 5 * a ^ 2 * d + 2 * a * b * c + 7 * b ^ 2 * c) * hr1
  exact (hdet.pow 3).mul_right_eq_zero.mp (by simpa [mul_comm] using h7)

/-- Odd generator and even recognizer: `det³ = 0`, which a unit determinant turns into `7 = 0`. -/
private lemma seven_eq_zero_of_sq_even {a b c d : F}
    (hs0 : a ^ 2 + b ^ 2 = 0) (hs1 : c ^ 2 + d ^ 2 = 0)
    (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : IsUnit (a * d - b * c)) :
    (7 : F) = 0 := by
  have hcert : (a * d - b * c) ^ 3 = 0 := by
    linear_combination
      (4 * a * c ^ 3 - 5 * a * c ^ 2 * d - 6 * a * d ^ 3 - 4 * b * c ^ 3 - 3 * b * c * d ^ 2) * hs0
        + (-4 * a ^ 3 * c + 7 * a ^ 3 * d + 6 * a ^ 2 * b * d + 3 * b ^ 3 * c) * hs1 +
        (2 * d ^ 3) * hr3 + (-2 * a * (a * d - 2 * b * c)) * hr1
  exact (hdet.pow 3).mul_right_eq_zero.mp (by simp [hcert])

/-- A size-one matchgate basis for `=₂ [1, 0, 1]` and `OR₃ [0, 1, 1, 1]` forces `7 = 0` in any
commutative ring.

Each parity branch is an ideal membership `7 det³ = 0` or `det³ = 0`. A unit determinant cancels
the power of `det`. The odd recognizer branches reduce to the even ones by swapping the rows of
`B`. This is the equational step of [CaiLu2011, Section 5.1]. -/
theorem seven_eq_zero_of_isEq2Or3SizeOneMatchgateBasis {B : Matrix (Fin 2) (Fin 2) F}
    (hB : IsEq2Or3SizeOneMatchgateBasis B) : (7 : F) = 0 := by
  rcases hB with ⟨hdet, hgen, hrec⟩
  have hdet' : IsUnit (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    simpa [Matrix.det_fin_two] using hdet
  -- The odd recognizer parity is the even one for `B` with its rows swapped, whose determinant is
  -- `-det B`.
  have hswap : IsUnit (B 1 0 * B 0 1 - B 1 1 * B 0 0) := by
    convert hdet'.neg using 1
    ring
  have hodd (hro : OddRecParity B) :
      (B 1 0 - B 1 1) ^ 3 + B 1 1 ^ 3 = 0 ∧
        (B 0 1 - B 0 0) ^ 2 * (B 1 0 - B 1 1) + B 1 1 * B 0 1 ^ 2 = 0 := by
    have h000 := hro.1
    have h011 := hro.2.1
    rw [orClear_000] at h000
    rw [orClear_011] at h011
    exact ⟨by linear_combination -h000, by linear_combination -h011⟩
  rcases hgen with hge | hgo
  · have hg : B 0 0 * B 1 0 + B 0 1 * B 1 1 = 0 := by
      simpa [genCross_eq] using hge.1
    rcases hrec with hre | hro
    · exact seven_eq_zero_even hg (by simpa [orClear_111] using hre.2.2.2)
        (by simpa [orClear_001] using hre.1) hdet'
    · exact seven_eq_zero_even (by linear_combination hg) (hodd hro).1 (hodd hro).2 hswap
  · have hs0 : B 0 0 ^ 2 + B 0 1 ^ 2 = 0 := by simpa [gen00_eq] using hgo.1
    have hs1 : B 1 0 ^ 2 + B 1 1 ^ 2 = 0 := by simpa [gen11_eq] using hgo.2
    rcases hrec with hre | hro
    · exact seven_eq_zero_of_sq_even hs0 hs1 (by simpa [orClear_111] using hre.2.2.2)
        (by simpa [orClear_001] using hre.1) hdet'
    · exact seven_eq_zero_of_sq_even hs1 hs0 (hodd hro).1 (hodd hro).2 hswap

/-- The basis `[[5, 1], [4, 1]]` over `ZMod 7` from [CaiLu2011, Section 5.1, p. 51].

Its determinant is `1`. The generator `=₂ [1, 0, 1]` has even parity and the recognizer
`OR₃ [0, 1, 1, 1]` has odd parity. -/
theorem isEq2Or3SizeOneMatchgateBasis_zmod_seven :
    IsEq2Or3SizeOneMatchgateBasis
      (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  refine ⟨?_, Or.inl ⟨?_, ?_⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
  · have hdet : Matrix.det (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
      rw [Matrix.det_fin_two]
      decide
    exact hdet ▸ isUnit_one
  · rw [genCross_eq]
    decide
  · rw [genSymm, genCross_eq]
    decide
  · rw [orClear_000]
    decide
  · rw [orClear_011]
    decide
  · rw [orRecognizerClear_swap01, orClear_011]
    decide
  · rw [← orRecognizerClear_swap12 (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 1,
      orRecognizerClear_swap01, orClear_011]
    decide

end CommRing

/-- Over `ZMod m`, a size-one basis for `=₂ [1, 0, 1]` and `OR₃ [0, 1, 1, 1]` exists only when
`m ∣ 7`.

This is the modulus restriction in [CaiLu2011, Theorem 5.1] for `k = 3` (`2^3 - 1 = 7`). The
counting algorithm of that theorem is not proved here; it is tracked in #13912. -/
theorem dvd_seven_of_isEq2Or3SizeOneMatchgateBasis_zmod {m : ℕ}
    {B : Matrix (Fin 2) (Fin 2) (ZMod m)} (hB : IsEq2Or3SizeOneMatchgateBasis B) : m ∣ 7 := by
  have h7 : (7 : ZMod m) = 0 := seven_eq_zero_of_isEq2Or3SizeOneMatchgateBasis hB
  exact (ZMod.natCast_eq_zero_iff 7 m).mp h7

/-- The identity over `ZMod 7` has a unit determinant and even generator parity, but neither
recognizer parity, so it is not a size-one basis for `=₂` and `OR₃`. -/
private example :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)).det ≠ 0 ∧
      EvenGenParity (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∧
      ¬ (EvenRecParity (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∨
        OddRecParity (1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∧
      ¬ IsEq2Or3SizeOneMatchgateBasis (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  have hrec : ¬ (EvenRecParity (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∨
      OddRecParity (1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) := by
    rintro (hre | hro)
    · have h111 := hre.2.2.2
      rw [orClear_111] at h111
      revert h111
      decide
    · have h011 := hro.2.1
      rw [orClear_011] at h011
      revert h011
      decide
  refine ⟨by rw [Matrix.det_one]; decide, ⟨?_, ?_⟩, hrec, fun h => hrec h.2.2⟩
  · rw [genCross_eq]
    decide
  · rw [genSymm, genCross_eq]
    decide

/-- `!![0, 1; 2, 0]` over `ZMod 4` has nonzero determinant `2` and both even parities, but `2` is
not a unit, so it is not a size-one basis: `det ≠ 0` cannot replace `IsUnit det`. -/
private example :
    (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)).det ≠ 0 ∧
      EvenGenParity (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∧
      EvenRecParity (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∧
      ¬ IsEq2Or3SizeOneMatchgateBasis (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
  have hdet : (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)).det = 2 := by
    rw [Matrix.det_fin_two]
    decide
  refine ⟨by rw [hdet]; decide, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [genCross_eq]
    decide
  · rw [genSymm, genCross_eq]
    decide
  · rw [orClear_001]
    decide
  · rw [orRecognizerClear_swap12, orClear_001]
    decide
  · rw [orRecognizerClear_swap01, orRecognizerClear_swap12, orClear_001]
    decide
  · rw [orClear_111]
    decide
  · rintro ⟨hu, -, -⟩
    rw [hdet] at hu
    obtain ⟨u, hu⟩ := hu
    fin_cases u <;> revert hu <;> decide

end Cslib.Holographic.EqOr3
