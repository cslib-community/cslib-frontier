/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

/-!
# Word-RAM Binary-Polynomial Irreducible Modulus Search

Standalone deterministic Word-RAM subroutine (`findModulusCode`) used by
`Cslib.Algorithms.WordRAM.FreivaldsSmallBias` to compute the least-code monic irreducible binary
polynomial `leastIrreducible ℓ` of degree `ℓ ≥ 1` in `[2 ^ ℓ, 2 ^ (ℓ + 1))` without any advice
table, in worst-case `2 ^ ℓ * (64 * 2 ^ ℓ + 32) + 10 = O((2 ^ ℓ)²)` instructions.

Also provides the shared 28-register layout `Reg` (compatible with
`Cslib.Algorithms.WordRAM.Freivalds.mulVecCode`) and binary-polynomial code arithmetic lemmas
used by both the modulus search and the AGHP powering vector generator.

## Main definitions

* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.Reg`: shared 28-register layout.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.findModulusCode`: deterministic Word-RAM subroutine
  searching `[2 ^ ℓ, 2 ^ (ℓ + 1))` for `leastIrreducible ℓ`.

## Main results

* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.findModulusCode_spec`: worst-case `O((2 ^ ℓ)²)`
  correctness and frame-preservation specification of `findModulusCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.FreivaldsSmallBias

open scoped Polynomial
open Cslib Cslib.BitString Cslib.WordRAM

/-! ### Binary-polynomial code arithmetic lemmas -/

private theorem two_mul_add_one_le_two_pow_succ : ∀ k : ℕ, 2 * k + 1 ≤ 2 ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
    have ih := two_mul_add_one_le_two_pow_succ k
    have hpow : 2 ≤ 2 ^ (k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    rw [pow_succ']
    omega

private theorem le_two_pow_sub_half (ℓ : ℕ) : ℓ ≤ 2 ^ (ℓ - ℓ / 2) := by
  rcases Nat.even_or_odd ℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsub : k + k - (k + k) / 2 = k := by omega
    rw [hsub]
    induction k with
    | zero => decide
    | succ m ih =>
      rcases lt_or_ge m 1 with hm | hm
      · interval_cases m; decide
      · have hpow : 2 ≤ 2 ^ m := by
          have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
          simpa using this
        rw [pow_succ']
        omega
  · have hsub : 2 * k + 1 - (2 * k + 1) / 2 = k + 1 := by omega
    rw [hsub]
    exact two_mul_add_one_le_two_pow_succ k

private theorem two_pow_half_mul_le (ℓ : ℕ) : 2 ^ (ℓ / 2) * ℓ ≤ 2 ^ ℓ := by
  calc 2 ^ (ℓ / 2) * ℓ ≤ 2 ^ (ℓ / 2) * 2 ^ (ℓ - ℓ / 2) :=
        Nat.mul_le_mul_left _ (le_two_pow_sub_half ℓ)
    _ = 2 ^ (ℓ / 2 + (ℓ - ℓ / 2)) := (pow_add 2 _ _).symm
    _ = 2 ^ ℓ := by rw [Nat.add_sub_of_le (Nat.div_le_self ℓ 2)]

private theorem polyOfCode_two_pow (k : ℕ) : polyOfCode (2 ^ k) = Polynomial.X ^ k := by
  simpa [Nat.shiftLeft_eq, polyOfCode_one] using polyOfCode_shiftLeft 1 k

private theorem lt_two_pow_of_forall_testBit_false {a k : ℕ}
    (h : ∀ i, k ≤ i → a.testBit i = false) : a < 2 ^ k := by
  have hmod : a % 2 ^ k = a := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp [hi]
    · simp [hi, h i (Nat.le_of_not_lt hi)]
  exact hmod ▸ Nat.mod_lt a (Nat.two_pow_pos k)

private theorem testBit_eq_true_of_pow_le_lt {a k : ℕ}
    (ha1 : 2 ^ k ≤ a) (ha2 : a < 2 ^ (k + 1)) : a.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 1 ≤ a / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (by simpa using ha1)
  have h2 : a / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2
    (by simpa [pow_succ'] using ha2)
  have hdiv : a / 2 ^ k = 1 := by omega
  simp [hdiv]

/-- XORing two codes in `[2 ^ k, 2 ^ (k + 1))` cancels the leading bit `2 ^ k`. -/
theorem xor_lt_two_pow_of_ge {a b k : ℕ}
    (ha1 : 2 ^ k ≤ a) (ha2 : a < 2 ^ (k + 1)) (hb1 : 2 ^ k ≤ b) (hb2 : b < 2 ^ (k + 1)) :
    a ^^^ b < 2 ^ k := by
  refine lt_two_pow_of_forall_testBit_false fun i hi => ?_
  rw [Nat.testBit_xor]
  rcases eq_or_lt_of_le hi with rfl | hgt
  · simp [testBit_eq_true_of_pow_le_lt ha1 ha2, testBit_eq_true_of_pow_le_lt hb1 hb2]
  · have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha2 hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb2 hpow)]
    rfl

private theorem and_two_pow_eq_zero_iff {a k : ℕ} (ha : a < 2 ^ (k + 1)) :
    a &&& 2 ^ k = 0 ↔ a < 2 ^ k := by
  have hiff : a &&& 2 ^ k = 0 ↔ a.testBit k = false := by
    constructor
    · intro h
      have htb := congrArg (fun n => Nat.testBit n k) h
      simpa [Nat.testBit_and, Nat.testBit_two_pow] using htb
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hik : k = i
      · subst hik; simp [h]
      · simp [hik]
  rw [hiff]
  constructor
  · intro htb
    refine lt_two_pow_of_forall_testBit_false fun i hi => ?_
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact htb
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hgt))
  · intro hlt
    exact Nat.testBit_lt_two_pow hlt

private theorem irreducible_polyOfCode_of_nodiv {ℓ c : ℕ} (hℓ : ℓ ≠ 0)
    (hc1 : 2 ^ ℓ ≤ c) (hc2 : c < 2 ^ (ℓ + 1))
    (hnodiv : ∀ d : ℕ, 2 ≤ d → d < 2 ^ (ℓ / 2 + 1) → ¬ (polyOfCode d ∣ polyOfCode c)) :
    Irreducible (polyOfCode c) := by
  have hc0 : c ≠ 0 := by have := Nat.two_pow_pos ℓ; omega
  have hcdeg : (polyOfCode c).natDegree = ℓ := by
    rw [natDegree_polyOfCode hc0]
    exact Nat.log_eq_of_pow_le_of_lt_pow hc1 hc2
  have hcne : polyOfCode c ≠ 0 := (polyOfCode_ne_zero_and_natDegree hc0).1
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab => ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hna, hnb⟩ := hnot
  have ha0 : a ≠ 0 := fun h => hcne (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h => hcne (by simp [hab, h])
  have hdeg_pos : ∀ {p : (ZMod 2)[X]}, p ≠ 0 → ¬IsUnit p → 1 ≤ p.natDegree := fun {p} hp0 hnu => by
    by_contra h0
    have hpeq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hcoeff : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hpeq, h, map_zero])
    exact hnu (hpeq ▸ Polynomial.isUnit_C.2 hcoeff.isUnit)
  have ha1 := hdeg_pos ha0 hna
  have hb1 := hdeg_pos hb0 hnb
  have hsum : a.natDegree + b.natDegree = ℓ := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hcdeg]
  have hmin : ∃ p : (ZMod 2)[X], p ∣ polyOfCode c ∧ 1 ≤ p.natDegree ∧ p.natDegree ≤ ℓ / 2 := by
    by_cases hle : a.natDegree ≤ ℓ / 2
    · exact ⟨a, ⟨b, hab⟩, ha1, hle⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hb1, by omega⟩
  obtain ⟨p, hp_dvd, hp1, hp2⟩ := hmin
  obtain ⟨d, rfl⟩ := polyOfCode_surjective p
  have hd0 : d ≠ 0 := fun h => by simp [h] at hp1
  have hlog := (natDegree_polyOfCode hd0).symm
  have hd1 : 2 ≤ d :=
    le_trans (show 2 ^ 1 ≤ 2 ^ Nat.log 2 d from Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_log_le_self 2 hd0)
  have hd2 : d < 2 ^ (ℓ / 2 + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) d)
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact hnodiv d hd1 hd2 hp_dvd

private theorem irreducible_polyOfCode_iff {ℓ c : ℕ} (hℓ : ℓ ≠ 0)
    (hc1 : 2 ^ ℓ ≤ c) (hc2 : c < 2 ^ (ℓ + 1)) :
    Irreducible (polyOfCode c) ↔
      ∀ d : ℕ, 2 ≤ d → d < 2 ^ (ℓ / 2 + 1) → ¬ (polyOfCode d ∣ polyOfCode c) := by
  have hc0 : c ≠ 0 := by have := Nat.two_pow_pos ℓ; omega
  have hcdeg : (polyOfCode c).natDegree = ℓ := by
    rw [natDegree_polyOfCode hc0]
    exact Nat.log_eq_of_pow_le_of_lt_pow hc1 hc2
  have hcne : polyOfCode c ≠ 0 := (polyOfCode_ne_zero_and_natDegree hc0).1
  refine ⟨fun hirr d hd1 hd2 hdvd => ?_, irreducible_polyOfCode_of_nodiv hℓ hc1 hc2⟩
  have hd0 : d ≠ 0 := by omega
  have hlog : Nat.log 2 d ≤ ℓ / 2 := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hd0 hd2)
  have hlog1 : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) (by simpa using hd1)
  have hddeg : (polyOfCode d).natDegree = Nat.log 2 d := natDegree_polyOfCode hd0
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h => hcne (by simp [hq, h])
  have hdeg_sum := Polynomial.natDegree_mul (polyOfCode_ne_zero_and_natDegree hd0).1 hq0
  rw [← hq, hcdeg, hddeg] at hdeg_sum
  rcases hirr.isUnit_or_isUnit hq with hu | hu <;>
    have := Polynomial.natDegree_eq_zero_of_isUnit hu <;> omega

/-- Adding `2 ^ j` to a value below `2 ^ j` sets bit `j` without disturbing other bits. -/
theorem add_two_pow_testBit {v j t : ℕ} (hv : v < 2 ^ j) :
    (v + 2 ^ j).testBit t = (v.testBit t || decide (t = j)) := by
  rcases lt_trichotomy t j with hlt | rfl | hgt
  · have hne : t ≠ j := Nat.ne_of_lt hlt
    simp only [decide_eq_false hne, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ j = 2 ^ (j - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have hdiv : (v + 2 ^ j) / 2 ^ t = v / 2 ^ t + 2 ^ (j - t) := by
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
    have heven : 2 ^ (j - t) % 2 = 0 := by
      rw [show j - t = (j - t - 1) + 1 by omega, pow_succ]; omega
    rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
  · simp only [decide_true, Bool.or_true]
    exact testBit_eq_true_of_pow_le_lt (Nat.le_add_left _ _) (by rw [pow_succ']; omega)
  · have hne : t ≠ j := Nat.ne_of_gt hgt
    have hpow : 2 ^ (j + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hgt
    have hlt1 : v + 2 ^ j < 2 ^ t := lt_of_lt_of_le (by rw [pow_succ']; omega) hpow
    have hlt2 : v < 2 ^ t := lt_trans (by omega) hlt1
    simp [hne, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem add_two_pow_eq_xor {v j : ℕ} (hv : v < 2 ^ j) :
    v + 2 ^ j = v ^^^ 2 ^ j := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [add_two_pow_testBit hv, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : t = j
  · subst h
    simp [Nat.testBit_lt_two_pow hv]
  · have h' : j ≠ t := Ne.symm h
    simp [h, h']

/-- Extending a bit-code prefix `r % 2 ^ j` by one bit adds `X ^ j` when bit `j` is `1`. -/
theorem polyOfCode_mod_two_pow_succ (r j : ℕ) :
    polyOfCode (r % 2 ^ (j + 1)) =
      polyOfCode (r % 2 ^ j) +
        if (r / 2 ^ j) % 2 = 1 then Polynomial.X ^ j else 0 := by
  have hmod : r % 2 ^ (j + 1) = r % 2 ^ j + ((r / 2 ^ j) % 2) * 2 ^ j := by
    have h1 := Nat.div_add_mod r (2 ^ j)
    have h2 := Nat.div_add_mod (r / 2 ^ j) 2
    have hm1 : r % 2 ^ j < 2 ^ j := Nat.mod_lt r (Nat.two_pow_pos j)
    have hlt : r % 2 ^ j + (r / 2 ^ j) % 2 * 2 ^ j < 2 ^ (j + 1) := by
      rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ j) with h0 | h1' <;>
        [simp [h0, pow_succ']; simp [h1', pow_succ']] <;> omega
    have hdecomp : r = (r / 2 ^ j / 2) * 2 ^ (j + 1) + (r % 2 ^ j + (r / 2 ^ j) % 2 * 2 ^ j) := by
      calc r = 2 ^ j * (r / 2 ^ j) + r % 2 ^ j := h1.symm
        _ = 2 ^ j * (2 * (r / 2 ^ j / 2) + (r / 2 ^ j) % 2) + r % 2 ^ j := by rw [h2]
        _ = (r / 2 ^ j / 2) * (2 * 2 ^ j) + (r % 2 ^ j + (r / 2 ^ j) % 2 * 2 ^ j) := by ring
        _ = (r / 2 ^ j / 2) * 2 ^ (j + 1) + (r % 2 ^ j + (r / 2 ^ j) % 2 * 2 ^ j) := by
          rw [pow_succ']
    conv_lhs => rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ j) with h0 | h1
  · simp [h0]
  · simp only [h1, one_mul, ↓reduceIte]
    have hlt : r % 2 ^ j < 2 ^ j := Nat.mod_lt r (Nat.two_pow_pos j)
    rw [add_two_pow_eq_xor hlt, polyOfCode_xor, polyOfCode_two_pow]

/-! ### Shared 28-register layout -/

namespace Reg

/-- Constant `0` (shared with `Freivalds.mulVecCode`). -/
abbrev zero : Fin 28 := 0
/-- Constant `1` (shared with `Freivalds.mulVecCode`). -/
abbrev one : Fin 28 := 1
/-- Modulus `2` (shared with `Freivalds.mulVecCode`). -/
abbrev qReg : Fin 28 := 2
/-- Matrix dimension `n`. -/
abbrev nReg : Fin 28 := 3
/-- Binary-field degree `ℓ = degree n`. -/
abbrev lDegReg : Fin 28 := 4
/-- Power of two `2 ^ ℓ`. -/
abbrev twoPowL : Fin 28 := 5
/-- Binary polynomial code of `leastIrreducible ℓ`. -/
abbrev modReg : Fin 28 := 6
/-- Base memory address of matrix `A`. -/
abbrev aBase : Fin 28 := 7
/-- Base memory address of matrix `B`. -/
abbrev bBase : Fin 28 := 8
/-- Base memory address of matrix `C`. -/
abbrev cBase : Fin 28 := 9
/-- Base memory address of probe vector `x`. -/
abbrev xBase : Fin 28 := 10
/-- Base memory address of scratch vector `y = B *ᵥ x`. -/
abbrev yBase : Fin 28 := 11
/-- Base memory address of scratch vector `z = A *ᵥ y`. -/
abbrev zBase : Fin 28 := 12
/-- Base memory address of scratch vector `w = C *ᵥ x`. -/
abbrev wBase : Fin 28 := 13
/-- Base memory address of the `2 * ℓ` sampled seed bits. -/
abbrev seedBase : Fin 28 := 14
/-- Output acceptance register (`1` accept, `0` reject). -/
abbrev allOk : Fin 28 := 15
/-- Scratch register `s0` (matches `Freivalds.Reg.matPtr`). -/
abbrev s0 : Fin 28 := 16
/-- Scratch register `s1` (matches `Freivalds.Reg.vecPtr`). -/
abbrev s1 : Fin 28 := 17
/-- Scratch register `s2` (matches `Freivalds.Reg.outPtr`). -/
abbrev s2 : Fin 28 := 18
/-- Scratch register `s3` (matches `Freivalds.Reg.rowsReg`). -/
abbrev s3 : Fin 28 := 19
/-- Scratch register `s4` (matches `Freivalds.Reg.colsReg`). -/
abbrev s4 : Fin 28 := 20
/-- Scratch register `s5`. -/
abbrev s5 : Fin 28 := 21
/-- Scratch register `s6`. -/
abbrev s6 : Fin 28 := 22
/-- Scratch register `s7`. -/
abbrev s7 : Fin 28 := 23
/-- Scratch register `s8`. -/
abbrev s8 : Fin 28 := 24
private abbrev s9 : Fin 28 := 25
private abbrev s10 : Fin 28 := 26
private abbrev s11 : Fin 28 := 27

end Reg

open Reg

/-- Inequality on `Fin 28` register indices from a strict inequality of their values. -/
lemma ne_of_val_lt {i j : Fin 28} (h : i.val < j.val) : i ≠ j :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

/-! ### Phase 2 code: exhaustive search for `leastIrreducible ℓ` -/

private def polyRemBody : Code .standard 28 := ram[
  s11 ← s8 &&& s10;
  if s11 = zero then [ s8 ← s8 ] else [ s8 ← s8 ^^^ s9 ];
  s9 ← s9 >>> one;
  s10 ← s10 >>> one ]

private def polyRemLoop : Code .standard 28 := .loop (.lt s7 s10) polyRemBody

private def divTestBody : Code .standard 28 := ram[
  s8 ← twoPowL + s0;
  s11 ← lDegReg - s4;
  s9 ← s5 <<< s11;
  s10 ← twoPowL;
  ⟪polyRemLoop⟫;
  if s8 = zero then [ s2 ← zero ] else [ s2 ← s2 ];
  s5 ← s5 + one ]

private def divTestLoop : Code .standard 28 := .loop (.lt s5 s6) divTestBody

private def degTestBody : Code .standard 28 := ram[
  s5 ← one <<< s4;
  s6 ← s5 + s5;
  s7 ← s5 >>> one;
  ⟪divTestLoop⟫;
  s4 ← s4 + one ]

private def degTestLoop : Code .standard 28 := .loop (.lt s4 s3) degTestBody

private def candBody : Code .standard 28 := ram[
  s2 ← one;
  s4 ← one;
  ⟪degTestLoop⟫;
  if s1 = zero then
    [ if s2 = one then [ modReg ← twoPowL + s0; s1 ← one ] else [ s1 ← s1 ] ]
  else
    [ s1 ← s1 ];
  s0 ← s0 + one ]

/-- Deterministic Word-RAM routine finding the code of `leastIrreducible ℓ` in `modReg`,
given `zero = 0`, `one = 1`, `lDegReg = ℓ ≥ 1`, and `twoPowL = 2 ^ ℓ`. -/
def findModulusCode : Code .standard 28 := ram[
  s0 ← zero;
  s1 ← zero;
  s3 ← lDegReg >>> one;
  s3 ← s3 + one;
  ⟪.loop (.lt s0 twoPowL) candBody⟫ ]

/-! ### Phase 2 correctness and `O((2 ^ ℓ)²)` runtime proofs -/

private theorem polyRemBody_step {w ℓ degD c d j : ℕ} (hd1 : 1 ≤ degD) (hd2 : degD ≤ ℓ)
    (hj : j < ℓ - degD + 1) (hd_lo : 2 ^ degD ≤ d) (hd_hi : d < 2 ^ (degD + 1))
    (hw : Fits w (2 ^ (ℓ + 1))) (y : Data 28)
    (hz : y.regs zero = 0) (ho : y.regs one = 1)
    (hrem_lt : y.regs s8 < 2 ^ (ℓ + 1 - j))
    (hrem_mod : polyOfCode (y.regs s8) %ₘ polyOfCode d = polyOfCode c %ₘ polyOfCode d)
    (hdShift : y.regs s9 = d <<< (ℓ - degD - j))
    (htop : y.regs s10 = 2 ^ (ℓ - j)) :
    ∃ z, ExecWithin w polyRemBody y z 6 ∧
      z.mem = y.mem ∧
      z.regs s10 = 2 ^ (ℓ - (j + 1)) ∧
      (j + 1 < ℓ - degD + 1 → z.regs s9 = d <<< (ℓ - degD - (j + 1))) ∧
      z.regs s8 < 2 ^ (ℓ + 1 - (j + 1)) ∧
      polyOfCode (z.regs s8) %ₘ polyOfCode d = polyOfCode c %ₘ polyOfCode d ∧
      ∀ i : Fin 28, i.val < 24 → z.regs i = y.regs i := by
  have hd0 : d ≠ 0 := by have := Nat.two_pow_pos degD; omega
  have hmonic : (polyOfCode d).Monic := monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hd0).1
  set k := ℓ - j
  have hk_ge : degD ≤ k := by omega
  have hk_succ : ℓ + 1 - j = k + 1 := by omega
  have hk_next : ℓ + 1 - (j + 1) = k := by omega
  have htop_shr : 2 ^ k >>> 1 = 2 ^ (ℓ - (j + 1)) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one, show k = (ℓ - (j + 1)) + 1 by omega, pow_succ,
      Nat.mul_div_cancel _ (by decide)]
  have hshift_shr : j + 1 < ℓ - degD + 1 → (d <<< (ℓ - degD - j)) >>> 1 =
      d <<< (ℓ - degD - (j + 1)) := fun hj1 => by
    rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      show ℓ - degD - j = (ℓ - degD - (j + 1)) + 1 by omega, pow_succ, ← mul_assoc,
      Nat.mul_div_cancel _ (by decide)]
  have hdShift_lo : 2 ^ k ≤ d <<< (ℓ - degD - j) := by
    rw [Nat.shiftLeft_eq, show k = degD + (ℓ - degD - j) by omega, pow_add]
    exact Nat.mul_le_mul_right _ hd_lo
  have hdShift_hi : d <<< (ℓ - degD - j) < 2 ^ (k + 1) := by
    rw [Nat.shiftLeft_eq, show k + 1 = (degD + 1) + (ℓ - degD - j) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hd_hi (Nat.two_pow_pos _)
  have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hrem_lt' : y.regs s8 < 2 ^ (k + 1) := hk_succ ▸ hrem_lt
  have hand_le : y.regs s8 &&& 2 ^ k ≤ 2 ^ k := Nat.and_le_right
  by_cases hbit : y.regs s8 &&& 2 ^ k = 0
  · wram_exec * [polyRemBody, hz, ho, hdShift, htop, hbit]
    refine ⟨rfl, by wram_simp [htop_shr], fun hj1 => by wram_simp [hshift_shr hj1],
      by wram_simp [hk_next]; exact (and_two_pow_eq_zero_iff hrem_lt').1 hbit,
      by wram_simp [hrem_mod], fun i hi => by
        fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  · have hrem_ge : 2 ^ k ≤ y.regs s8 := by
      by_contra hlt
      exact hbit ((and_two_pow_eq_zero_iff hrem_lt').2 (Nat.lt_of_not_ge hlt))
    have hxor_lt : y.regs s8 ^^^ (d <<< (ℓ - degD - j)) < 2 ^ k :=
      xor_lt_two_pow_of_ge hrem_ge hrem_lt' hdShift_lo hdShift_hi
    have hxor_fit : Fits w (y.regs s8 ^^^ (d <<< (ℓ - degD - j))) :=
      hw.of_le (le_trans hxor_lt.le (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl))
    wram_exec * [polyRemBody, hz, ho, hdShift, htop, hbit, hxor_fit]
    refine ⟨rfl, by wram_simp [htop_shr], fun hj1 => by wram_simp [hshift_shr hj1],
      by wram_simp [hk_next]; exact hxor_lt, ?_, fun i hi => by
        fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
    wram_simp
    rw [polyOfCode_xor, polyOfCode_shiftLeft, Polynomial.add_modByMonic,
      Polynomial.modByMonic_eq_zero_iff_dvd hmonic |>.2 (dvd_mul_left _ _), add_zero, hrem_mod]

private theorem polyRemLoop_spec {w ℓ degD c d : ℕ} (hd1 : 1 ≤ degD) (hd2 : degD ≤ ℓ)
    (hc : c < 2 ^ (ℓ + 1)) (hd_lo : 2 ^ degD ≤ d) (hd_hi : d < 2 ^ (degD + 1))
    (hw : Fits w (2 ^ (ℓ + 1))) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hdHalf : x.regs s7 = 2 ^ (degD - 1)) (hrem : x.regs s8 = c)
    (hdShift : x.regs s9 = d <<< (ℓ - degD)) (htop : x.regs s10 = 2 ^ ℓ) :
    ∃ y, ExecWithin w polyRemLoop x y (8 * (ℓ - degD + 1) + 2) ∧
      y.mem = x.mem ∧
      y.regs s8 < 2 ^ degD ∧
      polyOfCode (y.regs s8) = polyOfCode c %ₘ polyOfCode d ∧
      ∀ i : Fin 28, i.val < 24 → y.regs i = x.regs i := by
  have hd0 : d ≠ 0 := by have := Nat.two_pow_pos degD; omega
  have hmonic : (polyOfCode d).Monic := monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hd0).1
  have hdegD : (polyOfCode d).natDegree = degD := by
    rw [natDegree_polyOfCode hd0]
    exact Nat.log_eq_of_pow_le_of_lt_pow hd_lo hd_hi
  let steps := ℓ - degD + 1
  let I (y : Data 28) : Prop :=
    ∃ j ≤ steps,
      y.mem = x.mem ∧
      y.regs s10 = 2 ^ (ℓ - j) ∧
      (j < steps → y.regs s9 = d <<< (ℓ - degD - j)) ∧
      y.regs s8 < 2 ^ (ℓ + 1 - j) ∧
      polyOfCode (y.regs s8) %ₘ polyOfCode d = polyOfCode c %ₘ polyOfCode d ∧
      ∀ i : Fin 28, i.val < 24 → y.regs i = x.regs i
  let dec (y : Data 28) : ℕ := Nat.log 2 (y.regs s10) + 1 - degD
  have hinv := ExecWithin.loop_invariant (w := w) (cond := .lt s7 s10) (body := polyRemBody)
    (T := 6) I dec (fun y ⟨j, hjle, hym, hy10, hy9, hy8, hymod, hyr⟩ hcond => by
      have hjlt : j < steps := by
        simp only [Cond.holds_lt, hyr s7 (by decide), hdHalf, hy10] at hcond
        have hlt : degD - 1 < ℓ - j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hcond
        omega
      obtain ⟨z, hz_exec, hzm, hz10, hz9, hz8, hzmod, hzr⟩ :=
        polyRemBody_step hd1 hd2 hjlt hd_lo hd_hi hw y
          ((hyr zero (by decide)).trans hz) ((hyr one (by decide)).trans ho)
          hy8 hymod (hy9 hjlt) hy10
      refine ⟨z, hz_exec, ⟨j + 1, by omega, hzm.trans hym, hz10, hz9, hz8, hzmod,
        fun i hi => (hzr i hi).trans (hyr i hi)⟩, ?_⟩
      simp only [dec, hy10, hz10, Nat.log_pow (by decide : 1 < 2)]
      omega)
    ⟨0, Nat.zero_le _, rfl, by simpa using htop, fun _ => by simpa using hdShift,
      by simpa [hrem] using hc, by rw [hrem], fun _ _ => rfl⟩
  obtain ⟨y, hy_exec, ⟨j, hjle, hym, hy10, _, hy8, hymod, hyr⟩, hnot⟩ := hinv
  have hj_eq : j = steps := by
    simp only [Cond.holds_lt, hyr s7 (by decide), hdHalf, hy10, not_lt] at hnot
    have hle : ℓ - j ≤ degD - 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hnot
    omega
  have hy8_lt : y.regs s8 < 2 ^ degD := by
    have : ℓ + 1 - j = degD := by omega
    rwa [this] at hy8
  have hdec0 : dec x = steps := by
    simp only [dec, htop, Nat.log_pow (by decide : 1 < 2), steps]
    omega
  refine ⟨y, hy_exec.mono (by rw [hdec0]; omega), hym, hy8_lt, ?_, hyr⟩
  have hdeg_lt : (polyOfCode (y.regs s8)).degree < (polyOfCode d).degree := by
    rw [Polynomial.degree_eq_natDegree (polyOfCode_ne_zero_and_natDegree hd0).1, hdegD]
    exact degree_polyOfCode_lt hy8_lt
  rw [← (Polynomial.modByMonic_eq_self_iff hmonic).2 hdeg_lt, hymod]

private theorem divTestBody_step {w ℓ degD cIdx d : ℕ} (hd1 : 1 ≤ degD) (hd2 : degD ≤ ℓ)
    (hcIdx : cIdx < 2 ^ ℓ) (hd_lo : 2 ^ degD ≤ d) (hd_hi : d < 2 ^ (degD + 1))
    (hw : Fits w (2 ^ (ℓ + 1))) (y : Data 28)
    (hz : y.regs zero = 0) (ho : y.regs one = 1) (hl : y.regs lDegReg = ℓ)
    (htwo : y.regs twoPowL = 2 ^ ℓ) (hcReg : y.regs s0 = cIdx) (hdegReg : y.regs s4 = degD)
    (hdReg : y.regs s5 = d) (hdHalf : y.regs s7 = 2 ^ (degD - 1)) (hok_le : y.regs s2 ≤ 1) :
    ∃ z, ExecWithin w divTestBody y z (8 * ℓ + 14) ∧
      z.mem = y.mem ∧
      z.regs s5 = d + 1 ∧
      z.regs s2 ≤ 1 ∧
      (z.regs s2 = 1 ↔ y.regs s2 = 1 ∧ ¬ (polyOfCode d ∣ polyOfCode (2 ^ ℓ + cIdx))) ∧
      ∀ i : Fin 28, i.val < 24 → i ≠ s2 → i ≠ s5 → z.regs i = y.regs i := by
  let c := 2 ^ ℓ + cIdx
  have hc_lt : c < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
  have hdShift_lt : d <<< (ℓ - degD) < 2 ^ (ℓ + 1) := by
    rw [Nat.shiftLeft_eq, show ℓ + 1 = (degD + 1) + (ℓ - degD) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hd_hi (Nat.two_pow_pos _)
  have hsub_fit : Fits w (ℓ - degD) := hw.of_le (le_trans (Nat.sub_le _ _)
    (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) (by omega))))
  have hd_succ_fit : Fits w (d + 1) := hw.of_le (le_trans hd_hi
    (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold divTestBody
  wram_exec * [htwo, hcReg, hl, hdegReg, hdReg, hsub_fit, hw.of_le hc_lt.le, hw.of_le hdShift_lt.le]
  wram_call (polyRemLoop_spec hd1 hd2 hc_lt hd_lo hd_hi hw _
      (by wram_simp [hz]) (by wram_simp [ho]) (by wram_simp [hdHalf])
      (by wram_simp; rfl) (by wram_simp) (by wram_simp))
    with y₁ ⟨hy₁_mem, _, hy₁_rem, hy₁_regs⟩
  have hd0 : d ≠ 0 := by have := Nat.two_pow_pos degD; omega
  have hmonic : (polyOfCode d).Monic := monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hd0).1
  have hrem_zero_iff : y₁.regs s8 = 0 ↔ polyOfCode d ∣ polyOfCode c := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonic, ← hy₁_rem]
    exact ⟨fun h => by simp [h], fun h => polyOfCode_injective (h.trans polyOfCode_zero.symm)⟩
  have hy₁_0 : y₁.regs zero = 0 := by rw [hy₁_regs zero (by decide)]; wram_simp [hz]
  have hy₁_1 : y₁.regs one = 1 := by rw [hy₁_regs one (by decide)]; wram_simp [ho]
  have hy₁_2 : y₁.regs s2 = y.regs s2 := by rw [hy₁_regs s2 (by decide)]; wram_simp
  have hy₁_5 : y₁.regs s5 = d := by rw [hy₁_regs s5 (by decide)]; wram_simp [hdReg]
  have hpres : ∀ i : Fin 28, i.val < 24 → y₁.regs i = y.regs i := fun i hi => by
    rw [hy₁_regs i hi]
    have hne8 : i ≠ s8 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne9 : i ≠ s9 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne10 : i ≠ s10 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne11 : i ≠ s11 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    simp only [Data.set_regs, Function.update_of_ne hne10, Function.update_of_ne hne9,
      Function.update_of_ne hne11, Function.update_of_ne hne8]
  by_cases hrem0 : y₁.regs s8 = 0
  · wram_exec * [hy₁_0, hy₁_1, hy₁_5, hrem0, hd_succ_fit]
    refine ⟨by simpa using hy₁_mem, by wram_simp, by wram_simp, ?_, fun i hi hne2 hne5 => by
      simp only [Data.set_regs, Function.update_of_ne hne5, Function.update_of_ne hne2, hpres i hi]⟩
    wram_simp
    exact ⟨False.elim, fun ⟨_, hnd⟩ => hnd (hrem_zero_iff.1 hrem0)⟩
  · wram_exec * [hy₁_0, hy₁_1, hy₁_2, hy₁_5, hrem0, hd_succ_fit]
    refine ⟨by simpa using hy₁_mem, by wram_simp, by wram_simp [hok_le], ?_,
      fun i hi hne2 hne5 => by
        simp only [Data.set_regs, Function.update_of_ne hne5, Function.update_of_ne hne2,
          hpres i hi]⟩
    wram_simp
    exact ⟨fun h => ⟨h, fun hdvd => hrem0 (hrem_zero_iff.2 hdvd)⟩, fun h => h.1⟩

private theorem divTestLoop_spec {w ℓ degD cIdx : ℕ} (hd1 : 1 ≤ degD) (hd2 : degD ≤ ℓ)
    (hcIdx : cIdx < 2 ^ ℓ) (hw : Fits w (2 ^ (ℓ + 1))) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hl : x.regs lDegReg = ℓ) (htwo : x.regs twoPowL = 2 ^ ℓ)
    (hcReg : x.regs s0 = cIdx) (hdegReg : x.regs s4 = degD)
    (hdStart : x.regs s5 = 2 ^ degD) (hdHigh : x.regs s6 = 2 ^ (degD + 1))
    (hdHalf : x.regs s7 = 2 ^ (degD - 1)) (hok_le : x.regs s2 ≤ 1) :
    ∃ y, ExecWithin w divTestLoop x y (2 ^ degD * (8 * ℓ + 16) + 2) ∧
      y.mem = x.mem ∧
      y.regs s2 ≤ 1 ∧
      (y.regs s2 = 1 ↔ x.regs s2 = 1 ∧
        ∀ d, 2 ^ degD ≤ d → d < 2 ^ (degD + 1) → ¬ (polyOfCode d ∣ polyOfCode (2 ^ ℓ + cIdx))) ∧
      ∀ i : Fin 28, i.val < 21 → i ≠ s2 → y.regs i = x.regs i := by
  let P (t : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs s5 = 2 ^ degD + t ∧ y.regs s2 ≤ 1 ∧
    (y.regs s2 = 1 ↔ x.regs s2 = 1 ∧
      ∀ d, 2 ^ degD ≤ d → d < 2 ^ degD + t → ¬ (polyOfCode d ∣ polyOfCode (2 ^ ℓ + cIdx))) ∧
    ∀ i : Fin 28, i.val < 24 → i ≠ s2 → i ≠ s5 → y.regs i = x.regs i
  let dec (y : Data 28) : ℕ := 2 ^ (degD + 1) - y.regs s5
  have hinv := ExecWithin.loop_invariant (w := w) (cond := .lt s5 s6) (body := divTestBody)
    (T := 8 * ℓ + 14) (fun y => ∃ t ≤ 2 ^ degD, P t y) dec
    (fun y ⟨t, htle, hym, hy5, hy2_le, hy2_iff, hyr⟩ hcond => by
      have hy6 : y.regs s6 = 2 ^ (degD + 1) :=
        (hyr s6 (by decide) (by decide) (by decide)).trans hdHigh
      have htlt : t < 2 ^ degD := by
        simp only [Cond.holds_lt, hy5, hy6, pow_succ'] at hcond; omega
      obtain ⟨z, hz_exec, hzm, hz5, hz2_le, hz2_iff, hzr⟩ :=
        divTestBody_step hd1 hd2 hcIdx (Nat.le_add_right _ _) (by rw [pow_succ']; omega) hw y
          ((hyr zero (by decide) (by decide) (by decide)).trans hz)
          ((hyr one (by decide) (by decide) (by decide)).trans ho)
          ((hyr lDegReg (by decide) (by decide) (by decide)).trans hl)
          ((hyr twoPowL (by decide) (by decide) (by decide)).trans htwo)
          ((hyr s0 (by decide) (by decide) (by decide)).trans hcReg)
          ((hyr s4 (by decide) (by decide) (by decide)).trans hdegReg)
          hy5 ((hyr s7 (by decide) (by decide) (by decide)).trans hdHalf) hy2_le
      refine ⟨z, hz_exec, ⟨t + 1, by omega, hzm.trans hym, by omega, hz2_le, ?_,
        fun i hi hne2 hne5 => (hzr i hi hne2 hne5).trans (hyr i hi hne2 hne5)⟩,
        by simp only [dec, hy5, hz5]; omega⟩
      rw [hz2_iff, hy2_iff]
      refine ⟨fun ⟨⟨hx2, hall⟩, hnd⟩ => ⟨hx2, fun d' hd'1 hd'2 => ?_⟩,
        fun ⟨hx2, hall⟩ => ⟨⟨hx2, fun d' hd'1 hd'2 => hall d' hd'1 (by omega)⟩,
          hall _ (Nat.le_add_right _ _) (by omega)⟩⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hd'2) with rfl | hlt'
      · exact hnd
      · exact hall d' hd'1 hlt')
    ⟨0, Nat.zero_le _, rfl, by simpa using hdStart, hok_le,
      ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩, fun _ _ _ _ => rfl⟩
  obtain ⟨y, hy_exec, ⟨t, htle, hym, hy5, hy2_le, hy2_iff, hyr⟩, hnot⟩ := hinv
  have hy6 : y.regs s6 = 2 ^ (degD + 1) := (hyr s6 (by decide) (by decide) (by decide)).trans hdHigh
  have ht_eq : t = 2 ^ degD := by
    simp only [Cond.holds_lt, hy5, hy6, pow_succ', not_lt] at hnot; omega
  have hdec0 : dec x = 2 ^ degD := by simp only [dec, hdStart, pow_succ']; omega
  refine ⟨y, hy_exec.mono (by rw [hdec0]), hym, hy2_le, ?_,
    fun i hi hne => hyr i (by omega) hne (ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide)))⟩
  simpa only [ht_eq, ← two_mul, ← pow_succ'] using hy2_iff

private theorem degTestBody_step {w ℓ cIdx degD : ℕ} (hcIdx : cIdx < 2 ^ ℓ)
    (hdeg1 : 1 ≤ degD) (hdeg_lt : degD < ℓ / 2 + 1) (hw : Fits w (2 ^ (ℓ + 1))) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hl : x.regs lDegReg = ℓ)
    (htwo : x.regs twoPowL = 2 ^ ℓ) (hcReg : x.regs s0 = cIdx)
    (hdeg_eq : x.regs s4 = degD) (hok : x.regs s2 ≤ 1) :
    ∃ z, ExecWithin w degTestBody x z (2 ^ degD * (8 * ℓ + 16) + 10) ∧
      z.mem = x.mem ∧ z.regs s4 = degD + 1 ∧ z.regs s2 ≤ 1 ∧
      (z.regs s2 = 1 ↔ x.regs s2 = 1 ∧
        ∀ d, 2 ^ degD ≤ d → d < 2 ^ (degD + 1) → ¬ (polyOfCode d ∣ polyOfCode (2 ^ ℓ + cIdx))) ∧
      ∀ i : Fin 28, i.val < 20 → i ≠ s2 → z.regs i = x.regs i := by
  have hdeg_le : degD ≤ ℓ := by omega
  have hshl : 1 <<< degD = 2 ^ degD := by simp [Nat.shiftLeft_eq]
  have hshr : 2 ^ degD >>> 1 = 2 ^ (degD - 1) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one, show degD = (degD - 1) + 1 by omega, pow_succ,
      Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel]
  have hpow1_le : 2 ^ (degD + 1) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_le : 2 ^ degD ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowm_le : 2 ^ (degD - 1) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdeg_succ_fit : Fits w (degD + 1) :=
    hw.of_le (le_trans (by omega : degD + 1 ≤ ℓ + 1) Nat.lt_two_pow_self.le)
  unfold degTestBody
  wram_exec * [ho, hdeg_eq, hshl, hshr, hw.of_le hpow_le, hw.of_le hpow1_le, hw.of_le hpowm_le]
  wram_call (divTestLoop_spec hdeg1 hdeg_le hcIdx hw _ (by wram_simp [hz]) (by wram_simp [ho])
      (by wram_simp [hl]) (by wram_simp [htwo]) (by wram_simp [hcReg])
      (by wram_simp [hdeg_eq]) (by wram_simp) (by wram_simp [pow_succ']; omega)
      (by wram_simp) (by wram_simp [hok]))
    with y₁ ⟨hy₁_mem, hy₁_s2_le, hy₁_s2_iff, hy₁_regs⟩
  have hy₁_1 : y₁.regs one = 1 := by rw [hy₁_regs one (by decide) (by decide)]; wram_simp [ho]
  have hy₁_4 : y₁.regs s4 = degD := by rw [hy₁_regs s4 (by decide) (by decide)]; wram_simp [hdeg_eq]
  wram_exec * [hy₁_1, hy₁_4, hdeg_succ_fit]
  refine ⟨by simpa using hy₁_mem, by wram_simp, by wram_simp [hy₁_s2_le],
    by wram_simp [hy₁_s2_iff], fun i hi hne => ?_⟩
  have hne4 : i ≠ s4 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  have hne5 : i ≠ s5 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  have hne6 : i ≠ s6 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  have hne7 : i ≠ s7 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  simp only [Data.set_regs, Function.update_of_ne hne4]
  rw [hy₁_regs i (by omega) hne]
  simp only [Data.set_regs, Function.update_of_ne hne7, Function.update_of_ne hne6,
    Function.update_of_ne hne5]

private theorem degTestLoop_spec_aux {w ℓ cIdx : ℕ} (hcIdx : cIdx < 2 ^ ℓ)
    (hw : Fits w (2 ^ (ℓ + 1))) :
    ∀ (rem : ℕ) (x : Data 28),
      x.regs zero = 0 → x.regs one = 1 → x.regs lDegReg = ℓ → x.regs twoPowL = 2 ^ ℓ →
      x.regs s0 = cIdx → x.regs s3 = ℓ / 2 + 1 → x.regs s4 + rem = ℓ / 2 + 1 →
      1 ≤ x.regs s4 → x.regs s2 ≤ 1 →
      ∃ y, ExecWithin w degTestLoop x y
          ((2 ^ (ℓ / 2 + 1) - 2 ^ x.regs s4) * (8 * ℓ + 16) + 12 * rem + 2) ∧
        y.mem = x.mem ∧
        y.regs s2 ≤ 1 ∧
        (y.regs s2 = 1 ↔ x.regs s2 = 1 ∧
          ∀ d, 2 ^ x.regs s4 ≤ d → d < 2 ^ (ℓ / 2 + 1) →
            ¬ (polyOfCode d ∣ polyOfCode (2 ^ ℓ + cIdx))) ∧
        ∀ i : Fin 28, i.val < 20 → i ≠ s2 → y.regs i = x.regs i
  | 0, x, _, _, _, _, _, hs3, hrem, _, hok => by
    have hdeg_eq : x.regs s4 = ℓ / 2 + 1 := by omega
    have hcond : ¬(Cond.lt s4 s3).Holds x := by simp [Cond.holds_lt, hs3, hdeg_eq]
    exact ⟨x, (ExecWithin.loop_exit hcond).mono (by omega), rfl, hok,
      ⟨fun h => ⟨h, fun _ h1 h2 => by rw [hdeg_eq] at h1; omega⟩, fun h => h.1⟩, fun _ _ _ => rfl⟩
  | rem + 1, x, hz, ho, hl, htwo, hcReg, hs3, hrem, hdeg1, hok => by
    set degD := x.regs s4 with hdeg_eq
    have hcond : (Cond.lt s4 s3).Holds x := by simp [Cond.holds_lt, hs3, ← hdeg_eq]; omega
    obtain ⟨z, hz_exec, hzm, hzs4, hzs2_le, hzs2_iff, hzr⟩ :=
      degTestBody_step hcIdx hdeg1 (by omega) hw x hz ho hl htwo hcReg hdeg_eq.symm hok
    obtain ⟨y, hy_exec, hym, hys2_le, hys2_iff, hyr⟩ :=
      degTestLoop_spec_aux hcIdx hw rem z
        ((hzr zero (by decide) (by decide)).trans hz)
        ((hzr one (by decide) (by decide)).trans ho)
        ((hzr lDegReg (by decide) (by decide)).trans hl)
        ((hzr twoPowL (by decide) (by decide)).trans htwo)
        ((hzr s0 (by decide) (by decide)).trans hcReg)
        ((hzr s3 (by decide) (by decide)).trans hs3)
        (by rw [hzs4]; omega) (by rw [hzs4]; omega) hzs2_le
    have hpow_le2 : 2 ^ (degD + 1) ≤ 2 ^ (ℓ / 2 + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_step : 2 ^ degD + (2 ^ (ℓ / 2 + 1) - 2 ^ (degD + 1)) =
        2 ^ (ℓ / 2 + 1) - 2 ^ degD := by
      have h2 : 2 ^ (degD + 1) = 2 ^ degD + 2 ^ degD := by rw [pow_succ']; omega
      have hle' : 2 ^ degD ≤ 2 ^ (ℓ / 2 + 1) :=
        le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hpow_le2
      omega
    refine ⟨y, (ExecWithin.loop_iter hcond hz_exec hy_exec).mono ?_, hym.trans hzm, hys2_le, ?_,
      fun i hi hne => (hyr i hi hne).trans (hzr i hi hne)⟩
    · rw [hzs4]
      have hmul : 2 ^ degD * (8 * ℓ + 16) + (2 ^ (ℓ / 2 + 1) - 2 ^ (degD + 1)) * (8 * ℓ + 16) =
          (2 ^ (ℓ / 2 + 1) - 2 ^ degD) * (8 * ℓ + 16) := by
        rw [← add_mul, hpow_step]
      linarith
    · rw [hys2_iff, hzs4, hzs2_iff]
      refine ⟨fun ⟨⟨hx2, h1⟩, h2⟩ => ⟨hx2, fun d hd1 hd2 => ?_⟩,
        fun ⟨hx2, hall⟩ => ⟨⟨hx2, fun d hd1 hd2 => hall d hd1 (lt_of_lt_of_le hd2 hpow_le2)⟩,
          fun d hd1 hd2 => hall d (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hd1)
            hd2⟩⟩
      by_cases hlt : d < 2 ^ (degD + 1)
      · exact h1 d hd1 hlt
      · exact h2 d (Nat.le_of_not_lt hlt) hd2

private theorem degTestLoop_cost_le (ℓ : ℕ) :
    2 ^ (ℓ / 2 + 1) * (8 * ℓ + 16) + 12 * (ℓ / 2) + 2 ≤ 64 * 2 ^ ℓ + 2 := by
  have h1 : 2 ^ (ℓ / 2) * ℓ ≤ 2 ^ ℓ := two_pow_half_mul_le ℓ
  have h2 : 2 ^ (ℓ / 2) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Nat.div_le_self ℓ 2)
  have h3 : ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
  have h4 : ℓ / 2 ≤ ℓ := Nat.div_le_self ℓ 2
  rw [pow_succ']
  nlinarith

private def IsIrredCode (ℓ m : ℕ) : Prop :=
  Irreducible (polyOfCode m) ∧ (polyOfCode m).natDegree = ℓ

private def FindModState (ℓ k : ℕ) (y : Data 28) : Prop :=
  (y.regs s1 = 0 ∧ ∀ m < 2 ^ ℓ + k, ¬IsIrredCode ℓ m) ∨
    (y.regs s1 = 1 ∧ 2 ^ ℓ ≤ y.regs modReg ∧ y.regs modReg < 2 ^ ℓ + k ∧
      IsIrredCode ℓ (y.regs modReg) ∧ ∀ m' < y.regs modReg, ¬IsIrredCode ℓ m')

private theorem candBody_tail_step {w ℓ k : ℕ} (hk : k < 2 ^ ℓ)
    (hw : Fits w (2 ^ (ℓ + 1))) (y y₁ : Data 28)
    (hz : y.regs zero = 0) (ho : y.regs one = 1) (htwo : y.regs twoPowL = 2 ^ ℓ)
    (hs0 : y.regs s0 = k) (hs3 : y.regs s3 = ℓ / 2 + 1)
    (hstate : FindModState ℓ k y) (hy₁_mem : y₁.mem = y.mem)
    (hirr_iff : y₁.regs s2 = 1 ↔ IsIrredCode ℓ (2 ^ ℓ + k))
    (hpres : ∀ i : Fin 28, i.val < 20 → i ≠ s2 → y₁.regs i = y.regs i) :
    ∃ z, ExecWithin w
        ram[if s1 = zero then [if s2 = one then [modReg ← twoPowL + s0; s1 ← one]
              else [s1 ← s1]] else [s1 ← s1]; s0 ← s0 + one]
        y₁ z 10 ∧
      z.mem = y.mem ∧ z.regs s0 = k + 1 ∧ z.regs s3 = ℓ / 2 + 1 ∧
      FindModState ℓ (k + 1) z ∧
      ∀ i : Fin 28, i.val < 16 → i ≠ modReg → z.regs i = y.regs i := by
  have hc_lt : 2 ^ ℓ + k < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
  have hy₁_0 := (hpres zero (by decide) (by decide)).trans hz
  have hy₁_1 := (hpres one (by decide) (by decide)).trans ho
  have hy₁_2p := (hpres twoPowL (by decide) (by decide)).trans htwo
  have hy₁_s0 := (hpres s0 (by decide) (by decide)).trans hs0
  have hy₁_s1 := hpres s1 (by decide) (by decide)
  have hy₁_s3 := (hpres s3 (by decide) (by decide)).trans hs3
  have hy₁_mod := hpres modReg (by decide) (by decide)
  have hpres_low : ∀ i : Fin 28, i.val < 16 → i ≠ s0 ∧ i ≠ s1 ∧ y₁.regs i = y.regs i :=
    fun i hi =>
      let hne2 : i ≠ s2 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
      ⟨ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide)),
       ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide)), hpres i (by omega) hne2⟩
  rcases hstate with ⟨hs1_0, hnone⟩ | ⟨hs1_1, hmlo, hmhi, hmirr, hmmin⟩
  · by_cases hok : y₁.regs s2 = 1
    · wram_exec * [hy₁_0, hy₁_1, hy₁_2p, hy₁_s0, hy₁_s1, hs1_0, hok, hw.of_le hc_lt.le]
      refine ⟨by simpa using hy₁_mem, by wram_simp, by wram_simp [hy₁_s3],
        Or.inr ⟨by wram_simp, ?_, ?_, ?_, ?_⟩, fun i hi hne => ?_⟩
      · wram_simp
        exact Nat.le_add_right _ _
      · rw [Data.set_regs, Function.update_of_ne (by decide), Data.set_regs,
          Function.update_of_ne (by decide), Data.set_regs, Function.update_self]
        omega
      · wram_simp
        exact hirr_iff.1 hok
      · intro m' hm'
        wram_simp at hm'
        exact hnone m' hm'
      · obtain ⟨hne0, hne1, heq⟩ := hpres_low i hi
        simp only [Data.set_regs, Function.update_of_ne hne0, Function.update_of_ne hne1,
          Function.update_of_ne hne, heq]
    · wram_exec * [hy₁_0, hy₁_1, hy₁_s0, hy₁_s1, hs1_0, hok, hw.of_le hc_lt.le]
      refine ⟨by simpa using hy₁_mem, by wram_simp, by wram_simp [hy₁_s3],
        Or.inl ⟨by wram_simp, fun m hm => ?_⟩, fun i hi _ => ?_⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
        · exact fun hi => hok (hirr_iff.2 hi)
        · exact hnone m hlt
      · obtain ⟨hne0, hne1, heq⟩ := hpres_low i hi
        simp only [Data.set_regs, Function.update_of_ne hne0, Function.update_of_ne hne1, heq]
  · wram_exec * [hy₁_0, hy₁_1, hy₁_s0, hy₁_s1, hs1_1, hw.of_le hc_lt.le]
    refine ⟨by simpa using hy₁_mem, by wram_simp, by wram_simp [hy₁_s3],
      Or.inr ⟨by wram_simp, ?_, ?_, ?_, ?_⟩, fun i hi _ => ?_⟩
    · wram_simp [hy₁_mod]
      exact hmlo
    · wram_simp [hy₁_mod]
      omega
    · wram_simp [hy₁_mod]
      exact hmirr
    · intro m' hm'
      wram_simp [hy₁_mod] at hm'
      exact hmmin m' hm'
    · obtain ⟨hne0, hne1, heq⟩ := hpres_low i hi
      simp only [Data.set_regs, Function.update_of_ne hne0, Function.update_of_ne hne1, heq]

private theorem candBody_step {w ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hk : k < 2 ^ ℓ)
    (hw : Fits w (2 ^ (ℓ + 1))) (y : Data 28)
    (hz : y.regs zero = 0) (ho : y.regs one = 1) (hl : y.regs lDegReg = ℓ)
    (htwo : y.regs twoPowL = 2 ^ ℓ) (hs0 : y.regs s0 = k) (hs3 : y.regs s3 = ℓ / 2 + 1)
    (hstate : FindModState ℓ k y) :
    ∃ z, ExecWithin w candBody y z (64 * 2 ^ ℓ + 30) ∧
      z.mem = y.mem ∧ z.regs s0 = k + 1 ∧ z.regs s3 = ℓ / 2 + 1 ∧
      FindModState ℓ (k + 1) z ∧
      ∀ i : Fin 28, i.val < 16 → i ≠ modReg → z.regs i = y.regs i := by
  have hc_lt : 2 ^ ℓ + k < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
  have hdeg_c : (polyOfCode (2 ^ ℓ + k)).natDegree = ℓ := by
    have hc0 : 2 ^ ℓ + k ≠ 0 := by have := Nat.two_pow_pos ℓ; omega
    rw [natDegree_polyOfCode hc0]
    exact Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) hc_lt
  unfold candBody
  wram_exec * [ho]
  wram_call (degTestLoop_spec_aux hk hw (ℓ / 2) _
      (by wram_simp [hz]) (by wram_simp [ho]) (by wram_simp [hl]) (by wram_simp [htwo])
      (by wram_simp [hs0]) (by wram_simp [hs3]) (by wram_simp; omega)
      (by wram_simp) (by wram_simp))
    with y₁ ⟨hy₁_mem, _, hy₁_s2_iff, hy₁_regs⟩
  have hy₁_cost : (2 ^ (ℓ / 2 + 1) - 2 ^ 1) * (8 * ℓ + 16) + 12 * (ℓ / 2) + 2 ≤
      64 * 2 ^ ℓ + 2 := le_trans (by gcongr; exact Nat.sub_le _ _) (degTestLoop_cost_le ℓ)
  have hirr_iff : y₁.regs s2 = 1 ↔ IsIrredCode ℓ (2 ^ ℓ + k) := by
    rw [hy₁_s2_iff]
    simp only [Data.set_regs, Function.update_of_ne (by decide : s2 ≠ s4), Function.update_self,
      true_and, IsIrredCode, hdeg_c, and_true, pow_one]
    exact (irreducible_polyOfCode_iff hℓ (Nat.le_add_right _ _) hc_lt).symm
  have hpres : ∀ i : Fin 28, i.val < 20 → i ≠ s2 → y₁.regs i = y.regs i := fun i hi hne => by
    rw [hy₁_regs i hi hne]
    have hne4 : i ≠ s4 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    simp only [Data.set_regs, Function.update_of_ne hne4, Function.update_of_ne hne]
  wram_call (candBody_tail_step hk hw y y₁ hz ho htwo hs0 hs3 hstate hy₁_mem hirr_iff hpres)
    with z ⟨hz_mem, hz_s0, hz_s3, hz_state, hz_regs⟩
  refine ⟨?_, hz_mem, hz_s0, hz_s3, hz_state, hz_regs⟩
  wram_simp
  omega

/-- Specification of `findModulusCode`: given `zero = 0`, `one = 1`, `lDegReg = ℓ ≥ 1`, and
`twoPowL = 2 ^ ℓ` at word width `Fits w (2 ^ (ℓ + 1))`, `findModulusCode` halts within
`2 ^ ℓ * (64 * 2 ^ ℓ + 32) + 10` instructions with `modReg` holding the binary code of
`leastIrreducible ℓ` in `[2 ^ ℓ, 2 ^ (ℓ + 1))`, preserving memory and all registers `< 16` other
than `modReg`. -/
theorem findModulusCode_spec {w ℓ : ℕ} (hℓ : ℓ ≠ 0) (hw : Fits w (2 ^ (ℓ + 1))) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hl : x.regs lDegReg = ℓ)
    (htwo : x.regs twoPowL = 2 ^ ℓ) :
    ∃ y, ExecWithin w findModulusCode x y (2 ^ ℓ * (64 * 2 ^ ℓ + 32) + 10) ∧
      y.mem = x.mem ∧
      2 ^ ℓ ≤ y.regs modReg ∧
      y.regs modReg < 2 ^ (ℓ + 1) ∧
      polyOfCode (y.regs modReg) = leastIrreducible ℓ ∧
      ∀ i : Fin 28, i.val < 16 → i ≠ modReg → y.regs i = x.regs i := by
  have hhalf_fit : Fits w (ℓ / 2 + 1) :=
    hw.of_le (le_trans (by omega : ℓ / 2 + 1 ≤ ℓ + 1) Nat.lt_two_pow_self.le)
  have hnone0 : ∀ m < 2 ^ ℓ, ¬IsIrredCode ℓ m := by
    intro m hm ⟨hirr, hdeg⟩
    have hm0 : m ≠ 0 := fun h => hirr.ne_zero (by simp [h])
    have hge : 2 ^ ℓ ≤ m := by
      rw [← hdeg, natDegree_polyOfCode hm0]; exact Nat.pow_log_le_self 2 hm0
    omega
  let Q (k : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs s3 = ℓ / 2 + 1 ∧ FindModState ℓ k y ∧
      ∀ i : Fin 28, i.val < 16 → i ≠ modReg → y.regs i = x.regs i
  unfold findModulusCode
  wram_exec * [hz, ho, hl, hhalf_fit]
  wram_loop_count Q limit (2 ^ ℓ) cost (64 * 2 ^ ℓ + 30)
    [htwo, Nat.shiftRight_eq_div_pow, hnone0, Nat.zero_le, FindModState]
  · refine ⟨Or.inl hnone0, fun i hi _ => ?_⟩
    have hne0 : i ≠ s0 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne1 : i ≠ s1 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne3 : i ≠ s3 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    simp only [Data.set_regs, Function.update_of_ne hne3, Function.update_of_ne hne1,
      Function.update_of_ne hne0]
  · intro k hk v_r m_r hk_eq ⟨hym, hstate, hpres⟩
    have hstate' : FindModState ℓ k
        (Data.havoc candBody ((((x.set s0 0).set s1 0).set s3 (ℓ / 2 ^ 1)).set s3 (ℓ / 2 ^ 1 + 1))
          v_r m_r) := by
      wram_simp [FindModState]
      exact hstate
    wram_call (candBody_step hℓ hk hw _)
      [hz, ho, hl, htwo, hk_eq, Nat.shiftRight_eq_div_pow, hstate']
      with z ⟨hzm, hzs0, hzs3, hzstate, hzpres⟩
    exact ⟨le_rfl, hzs0, by wram_simp [hzm, hym], hzs3, hzstate, fun i hi hne =>
      (hzpres i hi hne).trans (hpres i hi hne)⟩
  · intro v_r m_r _ ⟨hym, hstate, hpres⟩
    obtain ⟨mStar, hmStar_lo, hmStar_hi, hmStar_eq, hmStar_min⟩ := exists_code_leastIrreducible hℓ
    have hmStar_irred : IsIrredCode ℓ mStar :=
      ⟨hmStar_eq ▸ irreducible_leastIrreducible ℓ, hmStar_eq ▸ natDegree_leastIrreducible hℓ⟩
    rcases hstate with ⟨_, hnone⟩ | ⟨_, hmlo, hmhi, hmirr, hmmin⟩
    · exact (hnone mStar (by rw [pow_succ'] at hmStar_hi; omega) hmStar_irred).elim
    · have hmod_eq_mStar : v_r modReg = mStar := by
        rcases lt_trichotomy (v_r modReg) mStar with hlt | heq | hgt
        · exact (hmStar_min _ hlt hmirr).elim
        · exact heq
        · exact (hmmin _ hgt hmStar_irred).elim
      refine ⟨by ring_nf; omega, hym, hmlo, by rw [pow_succ']; omega,
        by rw [hmod_eq_mStar]; exact hmStar_eq.symm, hpres⟩

end Cslib.Algorithms.WordRAM.FreivaldsSmallBias
