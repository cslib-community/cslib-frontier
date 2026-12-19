/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.McEliece
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence
import CslibFrontier.Tactic.RealizePPT

/-!
# McEliece and Niederreiter Algebraic Core and OW-CPA Security Tests

Executable and boundary tests for `CslibFrontier.Crypto.Protocols.McEliece` (algebraic core,
`FiniteOW`, and `WordEquivalence`) instantiated on:

* the systematic `[7, 4, 3]` binary Hamming code over `ZMod 2` (`t = 1`), covering masked
  orthogonality, completeness, beyond-radius coset collision/mis-decryption, singular-scrambler
  collisions, `hamming7Code` / `hamming7WordParams`,
  constant-parameter OW-CPA falsification (`not_wordMcElieceOWCPA_hamming7`,
  `not_wordNiederreiterOWCPA_hamming7`), and weight-`> t` sampler-support exclusion;
* a genuinely multi-code secret-sampler family `twoCode8WordParams` (`k = 4, r = 4, n = 8, t = 1`)
  drawing uniformly between two non-permutation-equivalent linear codes — the `[8, 4, 4]` extended
  Hamming code (`trapdoor = [true]`) and the `[8, 4, 3]` zero-padded Hamming code
  (`trapdoor = [false]`) — witnessing non-trivial multi-code support, non-equivalence of the
  sampled codes, distinct trapdoor decoding behavior, and constant-dimension OW-CPA falsification
  (`not_wordMcElieceOWCPA_twoCode8`, `not_wordNiederreiterOWCPA_twoCode8`).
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
  have hsyn : Cslib.Code.syndrome H7 (m ᵥ* G7 + e) = Cslib.Code.syndrome H7 e :=
    syndrome_mcElieceEncrypt G7_mul_H7_transpose m e
  rw [hamming7Decode, hsyn, hamming7SynDecode_spec e he, Option.map_some]
  congr 1
  ext i
  simp [vecMul_G7_castAdd]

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
        (Cslib.Code.syndrome (niederreiterPubKey M7 H7 P7) unitErr3) =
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

/-! ### FiniteCode, WordCodeParams, and OW-CPA falsification witnesses -/

section OWCPAWitnesses

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString.LinearHash Turing.MultiTapeTM
open scoped ENNReal NNReal

private def R7 : Matrix (Fin 7) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]
  ]

private def Q7 : Matrix (Fin 7) (Fin 3) (ZMod 2) :=
  Matrix.of ![
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1]
  ]

private theorem rank_eq_of_right_inv {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin n) (Fin r) (ZMod 2)) (hAB : A * B = 1) : A.rank = r := by
  refine le_antisymm (A.rank_le_card_height.trans (by simp)) ?_
  simpa [hAB, Matrix.rank_one] using Matrix.rank_mul_le_left A B

/-- Packaged `[7, 4, 3]` Hamming code instance for `FiniteOW`. -/
private def hamming7Code : FiniteCode 4 3 7 where
  G := G7
  H := H7
  t := 1
  decode := hamming7Decode
  synDecode := hamming7SynDecode
  orth := G7_mul_H7_transpose
  rankH := rank_eq_of_right_inv H7 Q7 (by decide)
  dim_add := rfl
  hdec := hamming7Decode_spec
  hsyn := hamming7SynDecode_spec

private def hamming7SynTable : List (List Bool × List Bool) :=
  [ ([false, false, false], [false, false, false, false, false, false, false]),
    ([false, true, true],   [true, false, false, false, false, false, false]),
    ([true, false, true],   [false, true, false, false, false, false, false]),
    ([true, true, false],   [false, false, true, false, false, false, false]),
    ([true, true, true],    [false, false, false, true, false, false, false]),
    ([true, false, false],  [false, false, false, false, true, false, false]),
    ([false, true, false],  [false, false, false, false, false, true, false]),
    ([false, false, true],  [false, false, false, false, false, false, true]) ]

private theorem hamming7SynTable_spec (s : Fin 3 → ZMod 2) :
    (hamming7SynTable.lookup (Cslib.BitString.zmodToBits s)).map
      (Cslib.BitString.bitsToZMod 7) = hamming7SynDecode s := by
  decide +revert

private theorem hamming7SynTable_len (s : Fin 3 → ZMod 2) :
    ∃ ebits, hamming7SynTable.lookup (Cslib.BitString.zmodToBits s) = some ebits ∧
      ebits.length = 7 := by
  fin_cases s <;> decide

private def hamming7SynDecodeWord (_ : ℕ) (_ sbits : List Bool) : Option (List Bool) :=
  hamming7SynTable.lookup sbits

private def hamming7DecodeWord (_ : ℕ) (_ ybits : List Bool) : Option (List Bool) :=
  (hamming7SynTable.lookup (wordHash 3 (matToBits H7) ybits)).map fun ebits =>
    vecMatBits 7 4 (matToBits R7) (vecXorBits ybits ebits)

private theorem hamming7SynDecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, s⟩ => hamming7SynDecodeWord κ td s)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  (ComputableInPolyTime.listLookup encBits encBits).comp
    (((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd encUnary (encProd encBits encBits))).prod
      (ComputableInPolyTime.const hamming7SynTable))

private theorem hamming7DecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, y⟩ => hamming7DecodeWord κ td y)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have hy : ComputableInPolyTime (fun ⟨_, _, y⟩ => y) (encKeyedInput encBits) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hs : ComputableInPolyTime (fun ⟨_, _, y⟩ => wordHash 3 (matToBits H7) y)
      (encKeyedInput encBits) encBits :=
    computableInPolyTime_wordHash (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const (matToBits H7)) hy
  have hsyn : ComputableInPolyTime
      (fun ⟨_, _, y⟩ => hamming7SynTable.lookup (wordHash 3 (matToBits H7) y))
      (encKeyedInput encBits) (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp
      (hs.prod (ComputableInPolyTime.const hamming7SynTable))
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        let ⟨⟨_, _, y⟩, ebits⟩ := p
        vecMatBits 7 4 (matToBits R7) (vecXorBits y ebits))
      (encProd (encKeyedInput encBits) encBits) encBits := by
    refine computableInPolyTime_vecMatBits (ComputableInPolyTime.const 7)
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.const (matToBits R7)) ?_
    exact computableInPolyTime_vecXorBits (hy.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.optionMapWithInput hsyn hmap

private theorem hamming7DecodeWord_spec (y : Fin 7 → ZMod 2) :
    (hamming7DecodeWord 0 [] (Cslib.BitString.zmodToBits y)).map (Cslib.BitString.bitsToZMod 4) =
      hamming7Decode y := by
  dsimp only [hamming7DecodeWord, hamming7Decode]
  have hs : wordHash 3 (matToBits H7) (Cslib.BitString.zmodToBits y) =
      Cslib.BitString.zmodToBits (Cslib.Code.syndrome H7 y) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := 3) (length_wordHash 3 _ _),
      wordHash_eq (Cslib.BitString.length_zmodToBits y), Cslib.BitString.bitsToZMod_zmodToBits,
      matFromBits_matToBits, Cslib.BitString.bitsToZMod_zmodToBits, Cslib.Code.syndrome_eq]
  obtain ⟨ebits, hfind, he_len⟩ := hamming7SynTable_len (Cslib.Code.syndrome H7 y)
  have htab := hamming7SynTable_spec (Cslib.Code.syndrome H7 y)
  rw [hfind, Option.map_some] at htab
  rw [hs, hfind]
  simp only [Option.map_some]
  have hy_len : (vecXorBits (Cslib.BitString.zmodToBits y) ebits).length = 7 := by
    simp [length_vecXorBits, he_len]
  have hR7 : ∀ v : Fin 7 → ZMod 2, Matrix.vecMul v R7 = fun i : Fin 4 => v (i.castAdd 3) := by
    intro v; ext i; fin_cases i <;> simp [Matrix.vecMul, R7, dotProduct, Fin.sum_univ_succ]
  have hsub : ∀ a b : Fin 7 → ZMod 2, a + b = a - b := fun a b => by
    ext i
    have h : ∀ x y : ZMod 2, x + y = x - y := by decide
    exact h (a i) (b i)
  rw [vecMatBits_eq hy_len, Cslib.BitString.bitsToZMod_zmodToBits, matFromBits_matToBits,
    bitsToZMod_vecXorBits (Cslib.BitString.length_zmodToBits y) he_len,
    Cslib.BitString.bitsToZMod_zmodToBits, hsub, hR7, ← htab, Option.map_some]

/-- Constant-dimension `[7, 4, 3]` Hamming `WordCodeParams` instantiation. -/
private def hamming7WordParams : WordCodeParams where
  dim _ := 4
  codim _ := 3
  blockLen _ := 7
  weight _ := 1
  sampleCode _ := pure ⟨matToBits G7, matToBits H7, []⟩
  decodeWord := hamming7DecodeWord
  synDecodeWord := hamming7SynDecodeWord
  weight_le_blockLen _ := by decide
  dim_poly := ComputableInPolyTime.const 4
  blockLen_poly := ComputableInPolyTime.const 7
  weight_poly := ComputableInPolyTime.const 1
  sampleCode_ppt :=
    (ComputableInPolyTime.const (⟨matToBits G7, matToBits H7, []⟩ : SampledWordCode)).isPPTOn
  decodeWord_poly := hamming7DecodeWord_poly
  synDecodeWord_poly := hamming7SynDecodeWord_poly
  sampleCode_valid _ sc hsc := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsc
    subst hsc
    exact ⟨hamming7Code, le_rfl, rfl, rfl, hamming7DecodeWord_spec, hamming7SynTable_spec⟩

/-- Constant finite dimension `k = 4` yields non-negligible guessing advantage `2⁻⁴`, falsifying
`WordMcElieceOWCPA`. -/
private theorem not_wordMcElieceOWCPA_hamming7 : ¬ WordMcElieceOWCPA hamming7WordParams := by
  intro hM
  exact not_negligible_const (by positivity : (2⁻¹ : ℝ≥0) ^ 4 ≠ 0)
    (negligible_inv_two_pow_dim_of_wordMcElieceOWCPA hamming7WordParams hM)

/-- By `wordMcElieceOWCPA_iff_wordNiederreiterOWCPA`, `WordNiederreiterOWCPA` also fails at
constant dimension `k = 4`. -/
private theorem not_wordNiederreiterOWCPA_hamming7 :
    ¬ WordNiederreiterOWCPA hamming7WordParams := by
  intro hN
  exact not_wordMcElieceOWCPA_hamming7
    ((wordMcElieceOWCPA_iff_wordNiederreiterOWCPA hamming7WordParams).mpr hN)

-- Negative boundary 3: weight-2 (`> t = 1`) errors lie outside the weight-1 uniform sampler
-- support.
example :
    (uniformWeightVecPMF 7 1 (by decide : 1 ≤ 7)) ![1, 1, 0, 0, 0, 0, 0] = 0 := by
  by_contra h0
  have hwt := hammingNorm_eq_of_mem_uniformWeightVecPMF (by decide : 1 ≤ 7)
    ((PMF.mem_support_iff _ _).mpr h0)
  exact (by decide : hammingNorm (![1, 1, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) ≠ 1) hwt

/-! ### Multi-code secret-sampler witness (`[8, 4, 4]` extended vs `[8, 4, 3]` padded Hamming) -/

/-- Systematic `[8, 4, 4]` extended binary Hamming generator matrix over `ZMod 2`. -/
private def G8Ext : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 1, 1, 1],
    ![0, 1, 0, 0, 1, 0, 1, 1],
    ![0, 0, 1, 0, 1, 1, 0, 1],
    ![0, 0, 0, 1, 1, 1, 1, 0]
  ]

/-- Dual `[8, 4, 4]` extended binary Hamming parity-check matrix over `ZMod 2`. -/
private def H8Ext : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 1, 1, 0, 0, 0],
    ![1, 0, 1, 1, 0, 1, 0, 0],
    ![1, 1, 0, 1, 0, 0, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1]
  ]

/-- Systematic `[8, 4, 3]` zero-padded binary Hamming generator matrix over `ZMod 2`. -/
private def G8Pad : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0],
    ![0, 0, 1, 0, 1, 1, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0]
  ]

/-- Dual `[8, 4, 3]` zero-padded binary Hamming parity-check matrix over `ZMod 2` (correcting
weight-`1` errors in all `8` coordinates, including coordinate `7`). -/
private def H8Pad : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 1, 1, 0, 0, 0],
    ![1, 0, 1, 1, 0, 1, 0, 0],
    ![1, 1, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]
  ]

private def R8 : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]
  ]

private def Q8Ext : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![1, 1, 1, 1]
  ]

private def Q8Pad : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]
  ]

private def ext8SynTable : List (List Bool × List Bool) :=
  [ ([false, false, false, false], [false, false, false, false, false, false, false, false]),
    ([false, true,  true,  true],  [true,  false, false, false, false, false, false, false]),
    ([true,  false, true,  true],  [false, true,  false, false, false, false, false, false]),
    ([true,  true,  false, true],  [false, false, true,  false, false, false, false, false]),
    ([true,  true,  true,  true],  [false, false, false, true,  false, false, false, false]),
    ([true,  false, false, true],  [false, false, false, false, true,  false, false, false]),
    ([false, true,  false, true],  [false, false, false, false, false, true,  false, false]),
    ([false, false, true,  true],  [false, false, false, false, false, false, true,  false]),
    ([false, false, false, true],  [false, false, false, false, false, false, false, true]) ]

private def pad8SynTable : List (List Bool × List Bool) :=
  [ ([false, false, false, false], [false, false, false, false, false, false, false, false]),
    ([false, true,  true,  false], [true,  false, false, false, false, false, false, false]),
    ([true,  false, true,  false], [false, true,  false, false, false, false, false, false]),
    ([true,  true,  false, false], [false, false, true,  false, false, false, false, false]),
    ([true,  true,  true,  false], [false, false, false, true,  false, false, false, false]),
    ([true,  false, false, false], [false, false, false, false, true,  false, false, false]),
    ([false, true,  false, false], [false, false, false, false, false, true,  false, false]),
    ([false, false, true,  false], [false, false, false, false, false, false, true,  false]),
    ([false, false, false, true],  [false, false, false, false, false, false, false, true]) ]

private def ext8SynDecode (s : Fin 4 → ZMod 2) : Option (Fin 8 → ZMod 2) :=
  (ext8SynTable.lookup (Cslib.BitString.zmodToBits s)).map (Cslib.BitString.bitsToZMod 8)

private def pad8SynDecode (s : Fin 4 → ZMod 2) : Option (Fin 8 → ZMod 2) :=
  (pad8SynTable.lookup (Cslib.BitString.zmodToBits s)).map (Cslib.BitString.bitsToZMod 8)

private def ext8Decode (y : Fin 8 → ZMod 2) : Option (Fin 4 → ZMod 2) :=
  (ext8SynDecode (Cslib.Code.syndrome H8Ext y)).map fun e => Matrix.vecMul (y - e) R8

private def pad8Decode (y : Fin 8 → ZMod 2) : Option (Fin 4 → ZMod 2) :=
  (pad8SynDecode (Cslib.Code.syndrome H8Pad y)).map fun e => Matrix.vecMul (y - e) R8

private theorem hammingNorm_le_one_cases {n : ℕ} {e : Fin n → ZMod 2} (he : hammingNorm e ≤ 1) :
    e = 0 ∨ ∃ j₀ : Fin n, e = Pi.single j₀ 1 := by
  by_cases he0 : e = 0
  · exact Or.inl he0
  · right
    have hpos : 0 < (Finset.univ.filter fun j : Fin n => e j ≠ 0).card := by
      rw [Finset.card_pos]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp he0
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (Nat.le_antisymm he hpos)
    refine ⟨j₀, ?_⟩
    ext j
    by_cases hj : j = j₀
    · subst hj
      have hmem : j ∈ Finset.univ.filter (fun x : Fin n => e x ≠ 0) := by
        rw [hj₀]
        exact Finset.mem_singleton_self j
      have hne : e j ≠ 0 := (Finset.mem_filter.mp hmem).2
      rcases zmod2_eq_zero_or_one (e j) with h0 | h1
      · exact absurd h0 hne
      · simpa using h1
    · have hnot : j ∉ Finset.univ.filter (fun x : Fin n => e x ≠ 0) := by rw [hj₀]; simp [hj]
      have hzero : e j = 0 := by simpa using hnot
      simp [hzero, hj]

private theorem ext8SynDecode_spec : IsSyndromeDecoder H8Ext 1 ext8SynDecode := by
  intro e he
  rcases hammingNorm_le_one_cases he with rfl | ⟨j₀, rfl⟩
  · rw [Cslib.Code.syndrome_eq]; decide
  · rw [Cslib.Code.syndrome_eq]; fin_cases j₀ <;> decide

private theorem pad8SynDecode_spec : IsSyndromeDecoder H8Pad 1 pad8SynDecode := by
  intro e he
  rcases hammingNorm_le_one_cases he with rfl | ⟨j₀, rfl⟩
  · rw [Cslib.Code.syndrome_eq]; decide
  · rw [Cslib.Code.syndrome_eq]; fin_cases j₀ <;> decide

private theorem ext8Decode_spec : IsBoundedDecoder G8Ext 1 ext8Decode := by
  intro m e he
  have hsyn : Cslib.Code.syndrome H8Ext (m ᵥ* G8Ext + e) = Cslib.Code.syndrome H8Ext e :=
    syndrome_mcElieceEncrypt (by decide : G8Ext * H8Extᵀ = 0) m e
  rw [ext8Decode, hsyn, ext8SynDecode_spec e he, Option.map_some]
  have hGR : G8Ext * R8 = 1 := by decide
  simp only [add_sub_cancel_right, Matrix.vecMul_vecMul, hGR, Matrix.vecMul_one]

private theorem pad8Decode_spec : IsBoundedDecoder G8Pad 1 pad8Decode := by
  intro m e he
  have hsyn : Cslib.Code.syndrome H8Pad (m ᵥ* G8Pad + e) = Cslib.Code.syndrome H8Pad e :=
    syndrome_mcElieceEncrypt (by decide : G8Pad * H8Padᵀ = 0) m e
  rw [pad8Decode, hsyn, pad8SynDecode_spec e he, Option.map_some]
  have hGR : G8Pad * R8 = 1 := by decide
  simp only [add_sub_cancel_right, Matrix.vecMul_vecMul, hGR, Matrix.vecMul_one]

/-- Packaged `[8, 4, 4]` extended Hamming `FiniteCode`. -/
private def ext8Code : FiniteCode 4 4 8 where
  G := G8Ext
  H := H8Ext
  t := 1
  decode := ext8Decode
  synDecode := ext8SynDecode
  orth := by decide
  rankH := rank_eq_of_right_inv H8Ext Q8Ext (by decide)
  dim_add := rfl
  hdec := ext8Decode_spec
  hsyn := ext8SynDecode_spec

/-- Packaged `[8, 4, 3]` zero-padded Hamming `FiniteCode`. -/
private def pad8Code : FiniteCode 4 4 8 where
  G := G8Pad
  H := H8Pad
  t := 1
  decode := pad8Decode
  synDecode := pad8SynDecode
  orth := by decide
  rankH := rank_eq_of_right_inv H8Pad Q8Pad (by decide)
  dim_add := rfl
  hdec := pad8Decode_spec
  hsyn := pad8SynDecode_spec

private def ext8SampledCode : SampledWordCode := ⟨matToBits G8Ext, matToBits H8Ext, [true]⟩
private def pad8SampledCode : SampledWordCode := ⟨matToBits G8Pad, matToBits H8Pad, [false]⟩

private noncomputable def twoCode8SampleCode (_ : ℕ) : ProbComp SampledWordCode := do
  let coin ← Cslib.BitString.sampleList 1
  return ⟨if coin.getD 0 false then matToBits G8Ext else matToBits G8Pad,
    if coin.getD 0 false then matToBits H8Ext else matToBits H8Pad,
    if coin.getD 0 false then [true] else [false]⟩

private def twoCode8SynDecodeWord (_ : ℕ) (td sbits : List Bool) : Option (List Bool) :=
  if td.getD 0 false then ext8SynTable.lookup sbits else pad8SynTable.lookup sbits

private def twoCode8DecodeWord (_ : ℕ) (td ybits : List Bool) : Option (List Bool) :=
  if td.getD 0 false then
    (ext8SynTable.lookup (wordHash 4 (matToBits H8Ext) ybits)).map fun ebits =>
      vecMatBits 8 4 (matToBits R8) (vecXorBits ybits ebits)
  else
    (pad8SynTable.lookup (wordHash 4 (matToBits H8Pad) ybits)).map fun ebits =>
      vecMatBits 8 4 (matToBits R8) (vecXorBits ybits ebits)

private theorem twoCode8SampleCode_ppt :
    IsPPTOn encUnary encSampledWordCode twoCode8SampleCode := by
  unfold twoCode8SampleCode
  ppt

private theorem twoCode8SynDecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, s⟩ => twoCode8SynDecodeWord κ td s)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold twoCode8SynDecodeWord
  have hcond : ComputableInPolyTime
      (fun ⟨_, td, _⟩ => td.getD 0 false) (encKeyedInput encBits) encBool := by
    realize_ppt
  have h1 : ComputableInPolyTime
      (fun ⟨_, _, s⟩ => ext8SynTable.lookup s) (encKeyedInput encBits)
      (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.const ext8SynTable))
  have h2 : ComputableInPolyTime
      (fun ⟨_, _, s⟩ => pad8SynTable.lookup s) (encKeyedInput encBits)
      (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.const pad8SynTable))
  exact ComputableInPolyTime.ite hcond h1 h2

private theorem tableDecodeWord_poly (H : Matrix (Fin 4) (Fin 8) (ZMod 2))
    (tab : List (List Bool × List Bool)) :
    ComputableInPolyTime
      (fun ⟨_, _, y⟩ => (tab.lookup (wordHash 4 (matToBits H) y)).map fun ebits =>
        vecMatBits 8 4 (matToBits R8) (vecXorBits y ebits))
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have hy : ComputableInPolyTime (fun ⟨_, _, y⟩ => y) (encKeyedInput encBits) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hs : ComputableInPolyTime (fun ⟨_, _, y⟩ => wordHash 4 (matToBits H) y)
      (encKeyedInput encBits) encBits :=
    computableInPolyTime_wordHash (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.const (matToBits H)) hy
  have hsyn : ComputableInPolyTime
      (fun ⟨_, _, y⟩ => tab.lookup (wordHash 4 (matToBits H) y))
      (encKeyedInput encBits) (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp
      (hs.prod (ComputableInPolyTime.const tab))
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        let ⟨⟨_, _, y⟩, ebits⟩ := p
        vecMatBits 8 4 (matToBits R8) (vecXorBits y ebits))
      (encProd (encKeyedInput encBits) encBits) encBits := by
    refine computableInPolyTime_vecMatBits (ComputableInPolyTime.const 8)
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.const (matToBits R8)) ?_
    exact computableInPolyTime_vecXorBits (hy.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.optionMapWithInput hsyn hmap

private theorem twoCode8DecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, y⟩ => twoCode8DecodeWord κ td y)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold twoCode8DecodeWord
  have hcond : ComputableInPolyTime
      (fun ⟨_, td, _⟩ => td.getD 0 false) (encKeyedInput encBits) encBool := by
    realize_ppt
  exact ComputableInPolyTime.ite hcond
    (tableDecodeWord_poly H8Ext ext8SynTable)
    (tableDecodeWord_poly H8Pad pad8SynTable)

private theorem tableDecodeWord_spec (H : Matrix (Fin 4) (Fin 8) (ZMod 2))
    (tab : List (List Bool × List Bool))
    (hlen : ∀ s : Fin 4 → ZMod 2, ∀ ebits,
      tab.lookup (Cslib.BitString.zmodToBits s) = some ebits → ebits.length = 8)
    (y : Fin 8 → ZMod 2) :
    ((tab.lookup (wordHash 4 (matToBits H) (Cslib.BitString.zmodToBits y))).map fun ebits =>
        vecMatBits 8 4 (matToBits R8) (vecXorBits (Cslib.BitString.zmodToBits y) ebits)).map
        (Cslib.BitString.bitsToZMod 4) =
      ((tab.lookup (Cslib.BitString.zmodToBits (Cslib.Code.syndrome H y))).map
        (Cslib.BitString.bitsToZMod 8)).map fun e => Matrix.vecMul (y - e) R8 := by
  have hs : wordHash 4 (matToBits H) (Cslib.BitString.zmodToBits y) =
      Cslib.BitString.zmodToBits (Cslib.Code.syndrome H y) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := 4) (length_wordHash 4 _ _),
      wordHash_eq (Cslib.BitString.length_zmodToBits y), Cslib.BitString.bitsToZMod_zmodToBits,
      matFromBits_matToBits, Cslib.BitString.bitsToZMod_zmodToBits, Cslib.Code.syndrome_eq]
  rw [hs]
  cases hfind : tab.lookup (Cslib.BitString.zmodToBits (Cslib.Code.syndrome H y)) with
  | none => rfl
  | some ebits =>
    have he_len : ebits.length = 8 := hlen (Cslib.Code.syndrome H y) ebits hfind
    have hy_len : (vecXorBits (Cslib.BitString.zmodToBits y) ebits).length = 8 := by
      simp [length_vecXorBits, he_len]
    have hsub : ∀ a b : Fin 8 → ZMod 2, a + b = a - b := fun a b => by
      ext i
      have h : ∀ x y : ZMod 2, x + y = x - y := by decide
      exact h (a i) (b i)
    simp only [Option.map_some]
    rw [vecMatBits_eq hy_len, Cslib.BitString.bitsToZMod_zmodToBits, matFromBits_matToBits,
      bitsToZMod_vecXorBits (Cslib.BitString.length_zmodToBits y) he_len,
      Cslib.BitString.bitsToZMod_zmodToBits, hsub]

/-- Genuine multi-code secret-sampler `WordCodeParams` instantiation (`k = 4, r = 4, n = 8, t = 1`)
sampling uniformly between the non-equivalent `[8, 4, 4]` extended Hamming code (`td = [true]`)
and `[8, 4, 3]` zero-padded Hamming code (`td = [false]`). -/
private noncomputable def twoCode8WordParams : WordCodeParams where
  dim _ := 4
  codim _ := 4
  blockLen _ := 8
  weight _ := 1
  sampleCode := twoCode8SampleCode
  decodeWord := twoCode8DecodeWord
  synDecodeWord := twoCode8SynDecodeWord
  weight_le_blockLen _ := by decide
  dim_poly := ComputableInPolyTime.const 4
  blockLen_poly := ComputableInPolyTime.const 8
  weight_poly := ComputableInPolyTime.const 1
  sampleCode_ppt := twoCode8SampleCode_ppt
  decodeWord_poly := twoCode8DecodeWord_poly
  synDecodeWord_poly := twoCode8SynDecodeWord_poly
  sampleCode_valid κ sc hsc := by
    dsimp only [twoCode8SampleCode] at hsc
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsc
    rcases hsc with ⟨coin, _, hpure⟩
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
    subst hpure
    by_cases hb : coin.getD 0 false = true
    · simp only [hb, ↓reduceIte]
      refine ⟨ext8Code, le_rfl, rfl, rfl, fun y => ?_, fun s => by
        simp [twoCode8SynDecodeWord, ext8Code, ext8SynDecode]⟩
      simpa [twoCode8DecodeWord, ext8Code, ext8Decode, ext8SynDecode] using
        tableDecodeWord_spec H8Ext ext8SynTable (by decide) y
    · simp only [hb]
      refine ⟨pad8Code, le_rfl, rfl, rfl, fun y => ?_, fun s => by
        simp [twoCode8SynDecodeWord, pad8Code, pad8SynDecode]⟩
      simpa [twoCode8DecodeWord, pad8Code, pad8Decode, pad8SynDecode] using
        tableDecodeWord_spec H8Pad pad8SynTable (by decide) y

/-- Both distinct secret codes (`ext8SampledCode` and `pad8SampledCode`, with distinct trapdoors)
lie in the support of `twoCode8WordParams.sampleCode κ`. -/
private theorem twoCode8_sampleCode_support_both (κ : ℕ) :
    ext8SampledCode ∈ (ProbComp.eval (twoCode8WordParams.sampleCode κ)).support ∧
      pad8SampledCode ∈ (ProbComp.eval (twoCode8WordParams.sampleCode κ)).support := by
  have hmem : ∀ b : Bool, [b] ∈ (ProbComp.eval (Cslib.BitString.sampleList 1)).support := by
    intro b
    rw [Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList, PMF.mem_support_map_iff]
    exact ⟨fun _ => b, by simp [PMF.uniformOfFintype_apply], rfl⟩
  constructor
  · dsimp only [twoCode8WordParams, twoCode8SampleCode]
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨[true], hmem true, by simp [ext8SampledCode]⟩
  · dsimp only [twoCode8WordParams, twoCode8SampleCode]
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨[false], hmem false, by simp [pad8SampledCode]⟩

/-- The two sampled codes are genuinely non-permutation-equivalent: every codeword of `G8Ext` has
Hamming weight `≠ 3`, while `G8Pad` has a weight-`3` codeword, so no `(S, P)` masking of `G8Ext`
can equal `G8Pad`. -/
private theorem twoCode8_codes_not_perm_equiv :
    (∀ S : Matrix (Fin 4) (Fin 4) (ZMod 2), ∀ P : Equiv.Perm (Fin 8),
      mcEliecePubKey S G8Ext P ≠ G8Pad) ∧
    ext8SampledCode.trapdoor ≠ pad8SampledCode.trapdoor ∧
    twoCode8WordParams.synDecodeWord 0 ext8SampledCode.trapdoor [false, true, true, true] ≠
      twoCode8WordParams.synDecodeWord 0 pad8SampledCode.trapdoor [false, true, true, true] := by
  refine ⟨fun S P hEq => ?_, by decide, ?_⟩
  · have hwt3 : hammingNorm ((![1, 0, 0, 0] : Fin 4 → ZMod 2) ᵥ* G8Pad) = 3 := by
      have hv : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ᵥ* G8Pad = ![1, 0, 0, 0, 0, 1, 1, 0] := by decide
      rw [hv]
      decide
    have hno3 : ∀ m : Fin 4 → ZMod 2, hammingNorm (m ᵥ* G8Ext) ≠ 3 := by
      intro m h3
      have hsum : ∑ j : Fin 8, (m ᵥ* G8Ext) j = 0 := by
        have horth : G8Ext * H8Extᵀ = 0 := by decide
        have hmem := vecMul_mem_parityCheckCode horth m
        rw [Cslib.Code.mem_parityCheckCode] at hmem
        have hrow3 := congrFun hmem 3
        have hH3 : ∀ j : Fin 8, H8Ext 3 j = 1 := by decide
        rw [Matrix.mulVec, dotProduct] at hrow3
        simp only [hH3, one_mul] at hrow3
        exact hrow3
      have hcast : (hammingNorm (m ᵥ* G8Ext) : ZMod 2) = ∑ j : Fin 8, (m ᵥ* G8Ext) j := by
        rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases zmod2_eq_zero_or_one ((m ᵥ* G8Ext) j) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [h3, hsum] at hcast
      exact (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) hcast
    rw [← hEq, mcEliecePubKey, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at hwt3
    have hcomp : hammingNorm (((![1, 0, 0, 0] ᵥ* S) ᵥ* G8Ext) ᵥ* P.permMatrix (ZMod 2)) =
        hammingNorm ((![1, 0, 0, 0] ᵥ* S) ᵥ* G8Ext) := by
      have hvec : ((![1, 0, 0, 0] ᵥ* S) ᵥ* G8Ext) ᵥ* P.permMatrix (ZMod 2) =
          ((![1, 0, 0, 0] ᵥ* S) ᵥ* G8Ext) ∘ P.symm := by
        ext i
        simp [Matrix.vecMul_permMatrix]
      rw [hvec, hammingNorm_comp_perm]
    exact hno3 (![1, 0, 0, 0] ᵥ* S) (hcomp.symm.trans hwt3)
  · change twoCode8SynDecodeWord 0 [true] [false, true, true, true] ≠
      twoCode8SynDecodeWord 0 [false] [false, true, true, true]
    decide

private theorem not_wordMcElieceOWCPA_twoCode8 : ¬ WordMcElieceOWCPA twoCode8WordParams := by
  intro hM
  exact not_negligible_const (by positivity : (2⁻¹ : ℝ≥0) ^ 4 ≠ 0)
    (negligible_inv_two_pow_dim_of_wordMcElieceOWCPA twoCode8WordParams hM)

private theorem not_wordNiederreiterOWCPA_twoCode8 :
    ¬ WordNiederreiterOWCPA twoCode8WordParams := by
  intro hN
  exact not_wordMcElieceOWCPA_twoCode8
    ((wordMcElieceOWCPA_iff_wordNiederreiterOWCPA twoCode8WordParams).mpr hN)

end OWCPAWitnesses

end CslibFrontierTests.Crypto.McEliece
