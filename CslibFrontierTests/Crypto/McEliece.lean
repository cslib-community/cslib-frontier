/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.McEliece
public import Mathlib.Data.ZMod.Basic

/-!
# McEliece and Niederreiter Algebraic Core Tests

Executable and boundary tests for `CslibFrontier.Crypto.Protocols.McEliece` instantiated on the
systematic `[7, 4, 3]` binary Hamming code over `ZMod 2` (`t = 1`), covering completeness,
one-way McEliece-to-Niederreiter reduction, beyond-radius coset mis-decryption, and singular
scrambler collisions.
-/

public section

namespace CslibFrontierTests.Crypto.McEliece

open Cslib.Code Cslib.Crypto.Protocols.McEliece Matrix

/-- Systematic `[7, 4, 3]` Hamming generator matrix over `ZMod 2`. -/
def G7 : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1]
  ]

/-- Dual `[7, 4, 3]` Hamming parity-check matrix over `ZMod 2`. -/
def H7 : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 1, 1, 0, 0],
    ![1, 0, 1, 1, 0, 1, 0],
    ![1, 1, 0, 1, 0, 0, 1]
  ]

/-- Canonical right inverse of the systematic generator `G7`. -/
def R0 : Matrix (Fin 7) (Fin 4) (ZMod 2) :=
  fun j i => if j.val = i.val then 1 else 0

/-- Weight-`≤ 1` syndrome decoder for `H7`. -/
def hamming7SynDecode (s : Fin 3 → ZMod 2) : Option (Fin 7 → ZMod 2) :=
  if s 0 == 0 && s 1 == 0 && s 2 == 0 then some 0
  else
    ((List.finRange 7).find? fun j : Fin 7 =>
      H7 0 j == s 0 && H7 1 j == s 1 && H7 2 j == s 2).map (Pi.single · 1)

/-- Bounded-distance decoder for the systematic generator `G7` up to weight `1`. -/
def hamming7Decode (r : Fin 7 → ZMod 2) : Option (Fin 4 → ZMod 2) :=
  (hamming7SynDecode (Cslib.Code.syndrome H7 r)).map (fun e i => (r - e) (i.castAdd 3))

/-- Invertible `4 × 4` scrambling matrix over `ZMod 2`. -/
def S7 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 1, 0, 0],
    ![0, 1, 1, 0],
    ![0, 0, 1, 1],
    ![0, 0, 0, 1]
  ]

/-- Invertible `3 × 3` syndrome scrambling matrix over `ZMod 2`. -/
def M7 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 1],
    ![0, 1, 1],
    ![1, 1, 1]
  ]

/-- Nontrivial coordinate permutation mixing information and parity positions. -/
def P7 : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 6

/-- Singular `4 × 4` scrambler over `ZMod 2` (`det = 0`) for collision boundary testing. -/
def S7Sing : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 1, 0, 0],
    ![1, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]
  ]

theorem G7_mul_H7_transpose : G7 * H7ᵀ = 0 := by
  decide

theorem G7_mul_R0 : G7 * R0 = 1 := by
  decide

theorem isUnit_S7_det : IsUnit S7.det := by
  have hdet : S7.det = 1 := by decide
  rw [hdet]
  exact isUnit_one

theorem isUnit_M7_det : IsUnit M7.det := by
  have hdet : M7.det = 1 := by decide
  rw [hdet]
  exact isUnit_one

private theorem vecMul_G7_castAdd (m : Fin 4 → ZMod 2) (i : Fin 4) :
    (m ᵥ* G7) (i.castAdd 3) = m i := by
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_four, G7]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem hamming7SynDecode_spec : IsSyndromeDecoder H7 1 hamming7SynDecode := by
  intro e he
  by_cases he0 : e = 0
  · subst he0
    simp [Cslib.Code.syndrome_eq, hamming7SynDecode]
  · have hpos : 0 < (Finset.univ.filter fun j : Fin 7 => e j ≠ 0).card := by
      rw [Finset.card_pos]
      have hne : ∃ j, e j ≠ 0 := Function.ne_iff.mp he0
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hcard : (Finset.univ.filter fun j : Fin 7 => e j ≠ 0).card = 1 :=
      Nat.le_antisymm he hpos
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
    have he_eq : e = Pi.single j₀ 1 := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        have hmem : j ∈ Finset.univ.filter (fun x : Fin 7 => e x ≠ 0) := by
          rw [hj₀]
          exact Finset.mem_singleton_self j
        have hne : e j ≠ 0 := (Finset.mem_filter.mp hmem).right
        rcases zmod2_eq_zero_or_one (e j) with h0 | h1
        · exact absurd h0 hne
        · simpa using h1
      · have hnot : j ∉ Finset.univ.filter (fun x : Fin 7 => e x ≠ 0) := by
          rw [hj₀]
          simp [hj]
        have hzero : e j = 0 := by
          simpa using hnot
        simp [hzero, hj]
    subst he_eq
    rw [Cslib.Code.syndrome_eq]
    fin_cases j₀ <;> decide

theorem hamming7Decode_spec : IsBoundedDecoder G7 1 hamming7Decode := by
  intro m e he
  have hcw : H7 *ᵥ (m ᵥ* G7) = 0 := by
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, G7_mul_H7_transpose, Matrix.vecMul_zero]
  have hsyn : Cslib.Code.syndrome H7 (m ᵥ* G7 + e) = Cslib.Code.syndrome H7 e := by
    rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq, Matrix.mulVec_add, hcw, zero_add]
  rw [hamming7Decode, hsyn, hamming7SynDecode_spec e he, Option.map_some]
  congr 1
  ext i
  simp [vecMul_G7_castAdd]

theorem vecMul_G7_inj : Function.Injective (fun v : Fin 4 → ZMod 2 => v ᵥ* G7) := by
  intro v₁ v₂ hv
  have h1 := congrArg (· ᵥ* R0) hv
  simpa only [Matrix.vecMul_vecMul, G7_mul_R0, Matrix.vecMul_one] using h1

private def unitErr3 : Fin 7 → ZMod 2 := Pi.single 3 1

example :
    hamming7SynDecode (H7 *ᵥ unitErr3) = some unitErr3 ∧
      ((hamming7SynDecode (H7 *ᵥ mcElieceEncrypt G7 ![1, 0, 1, 1] unitErr3)).map
          (fun e i => (mcElieceEncrypt G7 ![1, 0, 1, 1] unitErr3 - e) (i.castAdd 3))) =
        some ![1, 0, 1, 1] := by
  decide

example : mcEliecePubKey S7 G7 P7 * (niederreiterPubKey M7 H7 P7)ᵀ = 0 := by
  decide

example :
    mcElieceDecrypt S7 P7 hamming7Decode
        (mcElieceEncrypt (mcEliecePubKey S7 G7 P7) ![1, 0, 1, 1] unitErr3) =
      some ![1, 0, 1, 1] := by
  refine mcElieceDecrypt_encrypt isUnit_S7_det hamming7Decode_spec ?_
  decide

example :
    niederreiterDecrypt M7 P7 hamming7SynDecode
        (niederreiterEncrypt (niederreiterPubKey M7 H7 P7) unitErr3) =
      some unitErr3 := by
  have hwt : hammingNorm unitErr3 ≤ 1 := by decide
  exact niederreiterDecrypt_isSyndromeDecoder (P := P7) isUnit_M7_det hamming7SynDecode_spec
    unitErr3 hwt

-- Negative boundary 1: a weight-2 (`t + 1`) error collides into another plaintext's coset
-- and silently mis-decrypts to a wrong plaintext.
theorem coset_collision_witness :
    hammingNorm (![1, 1, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) = 2 ∧
      mcElieceEncrypt (mcEliecePubKey S7 G7 P7) 0 ![1, 1, 0, 0, 0, 0, 0] =
        mcElieceEncrypt (mcEliecePubKey S7 G7 P7) ![0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 1] := by
  decide

example :
    mcElieceDecrypt S7 P7 hamming7Decode
        (mcElieceEncrypt (mcEliecePubKey S7 G7 P7) 0 ![1, 1, 0, 0, 0, 0, 0]) =
      some ![0, 0, 1, 1] ∧ some (![0, 0, 1, 1] : Fin 4 → ZMod 2) ≠ some 0 := by
  have hdec := coset_collision_witness.right ▸
    mcElieceDecrypt_encrypt isUnit_S7_det hamming7Decode_spec
      (by decide : hammingNorm (![0, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) ≤ 1)
  exact ⟨hdec, by decide⟩

-- Negative boundary 2: singular scrambler (`S7Sing.det = 0`) causes distinct plaintexts
-- to produce identical McEliece ciphertexts.
example : S7Sing.det = 0 ∧
    (![1, 1, 0, 0] : Fin 4 → ZMod 2) ≠ 0 ∧
    mcElieceEncrypt (mcEliecePubKey S7Sing G7 P7) ![1, 1, 0, 0] 0 =
      mcElieceEncrypt (mcEliecePubKey S7Sing G7 P7) 0 0 := by
  decide

end CslibFrontierTests.Crypto.McEliece
