/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
public import CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# McEliece and Niederreiter OW-CPA Security Reduction Tests

Concrete end-to-end tests for `CslibFrontier.Crypto.Protocols.McEliece.FiniteOW` and
`CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence` instantiated on the systematic
`[7, 4, 3]` binary Hamming code (`k = 4`, `r = 3`, `n = 7`, `t = 1`), covering:

* Exact `FiniteCode 4 3 7` and `WordCodeParams` instantiation (`hamming7Code`,
  `hamming7WordParams`), including completeness (`finiteMcEliecePKE_correct`,
  `finiteNiederreiterPKE_correct`, `mcElieceWordPKE_correct`, `niederreiterWordPKE_correct`)
  and PPT/polytime certificates.
* All bidirectional finite and word-level concrete OW-CPA reduction bounds
  (`owAdvantage_finiteNiederreiter_le_mcElieceToNiederreiter`,
  `owAdvantage_finiteMcEliece_le_niederreiter`, `owAdvantage_finiteNiederreiter_eq_mcEliece`,
  `owAdvantage_finiteMcEliece_le_of_niederreiter_reduction`,
  `owAdvantage_finiteNiederreiter_le_mcEliece`,
  `owAdvantage_niederreiter_le_mcElieceWord`, `owAdvantage_mcEliece_le_niederreiterWord`,
  `owAdvantage_mcElieceWord_le`, `owAdvantage_niederreiterWord_le`).
* Asymptotic `wordMcElieceOWCPA_iff_wordNiederreiterOWCPA` and a negative constant-parameter
  non-OW-CPA boundary (`negligible_inv_two_pow_dim_of_wordMcElieceOWCPA`, showing neither
  `WordMcElieceOWCPA` nor `WordNiederreiterOWCPA` holds at fixed dimension `k = 4`).
* Weight-`> t` sampler-support exclusion and singular-scrambler collisions.
-/

public section

namespace CslibFrontierTests.Crypto.McElieceSecurity

open Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols.McEliece Cslib.Probability
open Cslib.BitString.LinearHash Turing.MultiTapeTM Matrix
open scoped ENNReal NNReal

/-- Systematic `[7, 4, 3]` Hamming generator matrix over `ZMod 2`. -/
def G7 : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1]
  ]

/-- Parity-check matrix of the systematic `[7, 4, 3]` Hamming code. -/
def H7 : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 1, 1, 0, 0],
    ![1, 0, 1, 1, 0, 1, 0],
    ![1, 1, 0, 1, 0, 0, 1]
  ]

/-- Right inverse `R7 : F₂^{7 × 4}` of the systematic generator `G7`. -/
def R7 : Matrix (Fin 7) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]
  ]

/-- Right inverse `Q7 : F₂^{7 × 3}` of the parity-check matrix `H7`. -/
def Q7 : Matrix (Fin 7) (Fin 3) (ZMod 2) :=
  Matrix.of ![
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1]
  ]

private def S7Sing : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 1, 0, 0],
    ![1, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]
  ]

/-- Weight-`≤ 1` syndrome decoder for `H7`. -/
def hamming7SynDecode (s : Fin 3 → ZMod 2) : Option (Fin 7 → ZMod 2) :=
  if s 0 == 0 && s 1 == 0 && s 2 == 0 then some 0
  else
    ((List.finRange 7).find? fun j : Fin 7 =>
      H7 0 j == s 0 && H7 1 j == s 1 && H7 2 j == s 2).map (Pi.single · 1)

/-- Bounded-distance decoder for `G7` up to weight `1`. -/
def hamming7Decode (r : Fin 7 → ZMod 2) : Option (Fin 4 → ZMod 2) :=
  (hamming7SynDecode (Cslib.Code.syndrome H7 r)).map (fun e i => (r - e) (i.castAdd 3))

theorem G7_mul_H7_transpose : G7 * H7ᵀ = 0 := by decide

theorem G7_mul_R7 : G7 * R7 = 1 := by decide

theorem H7_mul_Q7 : H7 * Q7 = 1 := by decide

private theorem rank_eq_of_right_inv {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin n) (Fin r) (ZMod 2)) (hAB : A * B = 1) : A.rank = r := by
  refine le_antisymm (A.rank_le_card_height.trans (by simp)) ?_
  have hle := Matrix.rank_mul_le_left A B
  simpa [hAB, Matrix.rank_one] using hle

theorem rank_G7 : G7.rank = 4 := rank_eq_of_right_inv G7 R7 G7_mul_R7

theorem rank_H7 : H7.rank = 3 := rank_eq_of_right_inv H7 Q7 H7_mul_Q7

private theorem vecMul_G7_castAdd (m : Fin 4 → ZMod 2) (i : Fin 4) :
    (m ᵥ* G7) (i.castAdd 3) = m i := by
  fin_cases i <;> simp [Matrix.vecMul, G7, dotProduct, Fin.sum_univ_succ]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hamming7SynDecode_spec : IsSyndromeDecoder H7 1 hamming7SynDecode := by
  intro e he
  have hcard : (Finset.univ.filter (fun i : Fin 7 => e i ≠ 0)).card ≤ 1 := by
    simpa [hammingNorm] using he
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have he0 : e = 0 := by
      ext i
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin 7 => e j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.notMem_empty i hmem
    subst he0
    rw [Cslib.Code.syndrome_eq, Matrix.mulVec_zero]
    simp [hamming7SynDecode]
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
    have he_eq : e = Pi.single j₀ 1 := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        have hmem : j ∈ Finset.univ.filter (fun x : Fin 7 => e x ≠ 0) := by
          rw [hj₀]; exact Finset.mem_singleton_self j
        have hne : e j ≠ 0 := (Finset.mem_filter.mp hmem).right
        rcases zmod2_eq_zero_or_one (e j) with hz | ho
        · exact absurd hz hne
        · simpa using ho
      · have hnot : j ∉ Finset.univ.filter (fun x : Fin 7 => e x ≠ 0) := by
          rw [hj₀]; simp [hj]
        have hzero : e j = 0 := by simpa using hnot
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

/-- Packaged `[7, 4, 3]` Hamming code instance for `FiniteOW`. -/
def hamming7Code : FiniteCode 4 3 7 where
  G := G7
  H := H7
  R := R7
  t := 1
  decode := hamming7Decode
  synDecode := hamming7SynDecode
  orth := G7_mul_H7_transpose
  rightInv := G7_mul_R7
  rankG := rank_G7
  rankH := rank_H7
  dim_add := rfl
  hdec := hamming7Decode_spec
  hsyn := hamming7SynDecode_spec

/-- Explicit 8-entry syndrome-to-error lookup table for `[7, 4, 3]` Hamming decoding. -/
def hamming7SynTable : List (List Bool × List Bool) :=
  [ ([false, false, false], [false, false, false, false, false, false, false]),
    ([false, true, true],   [true, false, false, false, false, false, false]),
    ([true, false, true],   [false, true, false, false, false, false, false]),
    ([true, true, false],   [false, false, true, false, false, false, false]),
    ([true, true, true],    [false, false, false, true, false, false, false]),
    ([true, false, false],  [false, false, false, false, true, false, false]),
    ([false, true, false],  [false, false, false, false, false, true, false]),
    ([false, false, true],  [false, false, false, false, false, false, true]) ]

theorem hamming7SynTable_spec (s : Fin 3 → ZMod 2) :
    (hamming7SynTable.lookup (vecToBits s)).map (vecFromBits 7) = hamming7SynDecode s := by
  decide +revert

private theorem hamming7SynTable_len (s : Fin 3 → ZMod 2) :
    ∃ ebits, hamming7SynTable.lookup (vecToBits s) = some ebits ∧ ebits.length = 7 := by
  fin_cases s <;> decide

/-- Word-level syndrome decoder for `H7`. -/
def hamming7SynDecodeWord (_ : ℕ) (sbits : List Bool) : Option (List Bool) :=
  hamming7SynTable.lookup sbits

/-- Word-level bounded-distance decoder for `G7`. -/
def hamming7DecodeWord (_ : ℕ) (ybits : List Bool) : Option (List Bool) :=
  (hamming7SynTable.lookup (wordHash 3 (matToBits H7) ybits)).map fun ebits =>
    vecMatBits 7 4 (matToBits R7) (vecXorBits ybits ebits)

theorem hamming7SynDecodeWord_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool => hamming7SynDecodeWord p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encBits) :=
  (ComputableInPolyTime.listLookup encBits encBits).comp
    ((ComputableInPolyTime.snd encUnary encBits).prod
      (ComputableInPolyTime.const hamming7SynTable))

theorem hamming7DecodeWord_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool => hamming7DecodeWord p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encBits) := by
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool => wordHash 3 (matToBits H7) p.2)
      (encProd encUnary encBits) encBits :=
    computableInPolyTime_wordHash (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const (matToBits H7)) (ComputableInPolyTime.snd encUnary encBits)
  have hsyn : ComputableInPolyTime
      (fun p : ℕ × List Bool => hamming7SynTable.lookup (wordHash 3 (matToBits H7) p.2))
      (encProd encUnary encBits) (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp
      (hs.prod (ComputableInPolyTime.const hamming7SynTable))
  have hmap : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        vecMatBits 7 4 (matToBits R7) (vecXorBits q.1.2 q.2))
      (encProd (encProd encUnary encBits) encBits) encBits := by
    refine computableInPolyTime_vecMatBits (ComputableInPolyTime.const 7)
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.const (matToBits R7)) ?_
    exact computableInPolyTime_vecXorBits
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.optionMapWithInput hsyn hmap

private theorem vecMul_R7_eq (v : Fin 7 → ZMod 2) :
    Matrix.vecMul v R7 = fun i : Fin 4 => v (i.castAdd 3) := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, R7, dotProduct, Fin.sum_univ_succ]

private theorem zmod2_add_eq_sub_fin7 (a b : Fin 7 → ZMod 2) : a + b = a - b := by
  ext i
  have h : ∀ x y : ZMod 2, x + y = x - y := by decide
  exact h (a i) (b i)

theorem hamming7DecodeWord_spec (y : Fin 7 → ZMod 2) :
    (hamming7DecodeWord 0 (vecToBits y)).map (vecFromBits 4) = hamming7Decode y := by
  dsimp only [hamming7DecodeWord, hamming7Decode]
  have hs : wordHash 3 (matToBits H7) (vecToBits y) = vecToBits (Cslib.Code.syndrome H7 y) := by
    rw [← vecToBits_vecFromBits (n := 3) (length_wordHash 3 _ _),
      wordHash_eq (length_vecToBits y), vecFromBits_vecToBits, matFromBits_matToBits,
      vecFromBits_vecToBits, Cslib.Code.syndrome_eq]
  obtain ⟨ebits, hfind, he_len⟩ := hamming7SynTable_len (Cslib.Code.syndrome H7 y)
  have htab := hamming7SynTable_spec (Cslib.Code.syndrome H7 y)
  rw [hfind, Option.map_some] at htab
  rw [hs, hfind]
  simp only [Option.map_some]
  have hy_len : (vecXorBits (vecToBits y) ebits).length = 7 := by
    simp [length_vecXorBits, he_len]
  rw [vecMatBits_eq hy_len, vecFromBits_vecToBits, matFromBits_matToBits,
    vecFromBits_vecXorBits (length_vecToBits y) he_len, vecFromBits_vecToBits,
    zmod2_add_eq_sub_fin7, vecMul_R7_eq, ← htab, Option.map_some]

/-- Constant-dimension `[7, 4, 3]` Hamming `WordCodeParams` instantiation. -/
def hamming7WordParams : WordCodeParams where
  dim _ := 4
  codim _ := 3
  blockLen _ := 7
  weight _ := 1
  code _ := hamming7Code
  weight_le _ := le_rfl
  weight_le_blockLen _ := by decide
  genMatWord _ := matToBits G7
  parityMatWord _ := matToBits H7
  decodeWord := hamming7DecodeWord
  synDecodeWord := hamming7SynDecodeWord
  dim_poly := ComputableInPolyTime.const 4
  codim_poly := ComputableInPolyTime.const 3
  blockLen_poly := ComputableInPolyTime.const 7
  weight_poly := ComputableInPolyTime.const 1
  genMatWord_poly := ComputableInPolyTime.const (matToBits G7)
  parityMatWord_poly := ComputableInPolyTime.const (matToBits H7)
  decodeWord_poly := hamming7DecodeWord_poly
  synDecodeWord_poly := hamming7SynDecodeWord_poly
  genMatWord_eq _ := rfl
  parityMatWord_eq _ := rfl
  decodeWord_eq _ y := hamming7DecodeWord_spec y
  synDecodeWord_eq _ s := hamming7SynTable_spec s

private def hammingUnitErr : Fin 7 → ZMod 2 := Pi.single 0 1

-- Finite-type completeness and zero-loss OW-CPA reduction sanity checks
example : (finiteMcEliecePKE hamming7Code (pure hammingUnitErr)).Correct :=
  finiteMcEliecePKE_correct hamming7Code (pure hammingUnitErr) fun e he => by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at he
    subst he
    decide

example (keys : Matrix (Fin 3) (Fin 7) (ZMod 2) × (GL (Fin 3) (ZMod 2) × Equiv.Perm (Fin 7)))
    (hkey : keys ∈ (ProbComp.eval (finiteNiederreiterPKE hamming7Code).keyGen).support) :
    (finiteNiederreiterPKE hamming7Code).decrypt keys.2
        (Cslib.Code.syndrome keys.1 hammingUnitErr) =
      some hammingUnitErr :=
  finiteNiederreiterPKE_correct hamming7Code hkey (by decide : hammingNorm hammingUnitErr ≤ 1)

example (A_N : Matrix (Fin 3) (Fin 7) (ZMod 2) → (Fin 3 → ZMod 2) → ProbComp (Fin 7 → ZMod 2)) :
    PKE.owAdvantage (finiteNiederreiterPKE hamming7Code) (pure hammingUnitErr) A_N ≤
      PKE.owAdvantage (finiteMcEliecePKE hamming7Code (pure hammingUnitErr))
        (ProbComp.uniform (Fin 4 → ZMod 2)) (finiteMcElieceToNiederreiter hamming7Code A_N) :=
  owAdvantage_finiteNiederreiter_le_mcElieceToNiederreiter hamming7Code (pure hammingUnitErr) A_N

example (A_N : Matrix (Fin 3) (Fin 7) (ZMod 2) → (Fin 3 → ZMod 2) → ProbComp (Fin 7 → ZMod 2)) :
    PKE.owAdvantage (finiteMcEliecePKE hamming7Code (pure hammingUnitErr))
        (ProbComp.uniform (Fin 4 → ZMod 2)) (finiteMcElieceToNiederreiter hamming7Code A_N) ≤
      PKE.owAdvantage (finiteNiederreiterPKE hamming7Code) (pure hammingUnitErr) A_N +
        (2⁻¹ : ℝ≥0) ^ 4 :=
  owAdvantage_finiteMcEliece_le_niederreiter hamming7Code (pure hammingUnitErr) A_N

example (A_M : Matrix (Fin 4) (Fin 7) (ZMod 2) → (Fin 7 → ZMod 2) → ProbComp (Fin 4 → ZMod 2)) :
    PKE.owAdvantage (finiteNiederreiterPKE hamming7Code) (pure hammingUnitErr)
        (finiteNiederreiterToMcEliece hamming7Code A_M) =
      PKE.owAdvantage (finiteMcEliecePKE hamming7Code (pure hammingUnitErr))
        (ProbComp.uniform (Fin 4 → ZMod 2)) A_M :=
  owAdvantage_finiteNiederreiter_eq_mcEliece hamming7Code (pure hammingUnitErr) A_M

example (A_M : Matrix (Fin 4) (Fin 7) (ZMod 2) → (Fin 7 → ZMod 2) → ProbComp (Fin 4 → ZMod 2)) :
    PKE.owAdvantage (finiteMcEliecePKE hamming7Code (pure hammingUnitErr))
        (ProbComp.uniform (Fin 4 → ZMod 2)) A_M ≤
      PKE.owAdvantage (finiteNiederreiterPKE hamming7Code) (pure hammingUnitErr)
        (finiteNiederreiterToMcEliece hamming7Code A_M) :=
  owAdvantage_finiteMcEliece_le_of_niederreiter_reduction hamming7Code (pure hammingUnitErr) A_M

example (A_M : Matrix (Fin 4) (Fin 7) (ZMod 2) → (Fin 7 → ZMod 2) → ProbComp (Fin 4 → ZMod 2)) :
    PKE.owAdvantage (finiteNiederreiterPKE hamming7Code) (pure hammingUnitErr)
        (finiteNiederreiterToMcEliece hamming7Code A_M) ≤
      PKE.owAdvantage (finiteMcEliecePKE hamming7Code (pure hammingUnitErr))
        (ProbComp.uniform (Fin 4 → ZMod 2)) A_M :=
  owAdvantage_finiteNiederreiter_le_mcEliece hamming7Code (pure hammingUnitErr) A_M

-- Word-level completeness and PPT / polytime certificates
example (κ : ℕ) {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (mcElieceWordPKE hamming7WordParams κ).keyGen).support)
    {m c : List Bool} (hm : m.length = 4)
    (hc : c ∈ (ProbComp.eval ((mcElieceWordPKE hamming7WordParams κ).encrypt keys.1 m)).support) :
    (mcElieceWordPKE hamming7WordParams κ).decrypt keys.2 c = some m :=
  mcElieceWordPKE_correct hamming7WordParams κ hkey hm hc

example (κ : ℕ) {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (niederreiterWordPKE hamming7WordParams κ).keyGen).support)
    {ebits : List Bool} (helen : ebits.length = 7)
    (hewt : hammingNorm (vecFromBits 7 ebits) ≤ 1) :
    (niederreiterWordPKE hamming7WordParams κ).decrypt keys.2
        (wordHash 3 keys.1 ebits) = some ebits :=
  niederreiterWordPKE_correct hamming7WordParams κ hkey helen hewt

example :
    IsPPTOn encUnary (encProd encBits encBits) (mcElieceWordKeyGen hamming7WordParams) :=
  isPPTOn_mcElieceWordKeyGen hamming7WordParams

example :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, m⟩ => mcElieceWordEncrypt hamming7WordParams κ pk m) :=
  isPPTOn_mcElieceWordEncrypt hamming7WordParams

example :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        mcElieceWordDecrypt hamming7WordParams p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_mcElieceWordDecrypt hamming7WordParams

example :
    IsPPTOn encUnary (encProd encBits encBits) (niederreiterWordKeyGen hamming7WordParams) :=
  isPPTOn_niederreiterWordKeyGen hamming7WordParams

example :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, e⟩ => niederreiterWordEncrypt hamming7WordParams κ pk e) :=
  isPPTOn_niederreiterWordEncrypt hamming7WordParams

example :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        niederreiterWordDecrypt hamming7WordParams p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_niederreiterWordDecrypt hamming7WordParams

-- Word-level bidirectional concrete bounds & PPT reductions
example (κ : ℕ) (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    niederreiterWordOWAdvantage hamming7WordParams κ A_N ≤
      mcElieceWordOWAdvantage hamming7WordParams κ
          (mcElieceToNiederreiterWord hamming7WordParams A_N) +
        7 * (2⁻¹ : ℝ≥0) ^ κ :=
  owAdvantage_niederreiter_le_mcElieceWord hamming7WordParams κ A_N

example (κ : ℕ) (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    mcElieceWordOWAdvantage hamming7WordParams κ A_M ≤
      niederreiterWordOWAdvantage hamming7WordParams κ
          (niederreiterToMcElieceWord hamming7WordParams A_M) +
        7 * (2⁻¹ : ℝ≥0) ^ κ :=
  owAdvantage_mcEliece_le_niederreiterWord hamming7WordParams κ A_M

example (κ : ℕ) (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    mcElieceWordOWAdvantage hamming7WordParams κ
        (mcElieceToNiederreiterWord hamming7WordParams A_N) ≤
      niederreiterWordOWAdvantage hamming7WordParams κ A_N + (2⁻¹ : ℝ≥0) ^ 4 +
        7 * (2⁻¹ : ℝ≥0) ^ κ :=
  owAdvantage_mcElieceWord_le hamming7WordParams κ A_N

example (κ : ℕ) (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    niederreiterWordOWAdvantage hamming7WordParams κ
        (niederreiterToMcElieceWord hamming7WordParams A_M) ≤
      mcElieceWordOWAdvantage hamming7WordParams κ A_M + (2⁻¹ : ℝ≥0) ^ 4 +
        7 * (2⁻¹ : ℝ≥0) ^ κ :=
  owAdvantage_niederreiterWord_le hamming7WordParams κ A_M

example : WordMcElieceOWCPA hamming7WordParams ↔ WordNiederreiterOWCPA hamming7WordParams :=
  wordMcElieceOWCPA_iff_wordNiederreiterOWCPA hamming7WordParams

-- Negative / boundary witnesses:
-- 1. Constant finite dimension k = 4 yields non-negligible guessing advantage 2⁻⁴, falsifying
--    both WordMcElieceOWCPA and WordNiederreiterOWCPA at fixed parameters.
theorem not_wordMcElieceOWCPA_hamming7 : ¬ WordMcElieceOWCPA hamming7WordParams := by
  intro hM
  exact not_negligible_const (by positivity : (2⁻¹ : ℝ≥0) ^ 4 ≠ 0)
    (negligible_inv_two_pow_dim_of_wordMcElieceOWCPA hamming7WordParams hM)

theorem not_wordNiederreiterOWCPA_hamming7 : ¬ WordNiederreiterOWCPA hamming7WordParams := by
  intro hN
  exact not_wordMcElieceOWCPA_hamming7
    ((wordMcElieceOWCPA_iff_wordNiederreiterOWCPA hamming7WordParams).mpr hN)

-- 2. Weight-2 (> t = 1) errors lie outside the weight-1 uniform sampler support, and singular
--    scramblers collapse distinct plaintexts to equal ciphertexts.
example :
    (uniformWeightVecPMF 7 1 (by decide : 1 ≤ 7)) ![1, 1, 0, 0, 0, 0, 0] = 0 := by
  by_contra h0
  have hwt := hammingNorm_eq_of_mem_uniformWeightVecPMF (by decide : 1 ≤ 7)
    ((PMF.mem_support_iff _ _).mpr h0)
  exact (by decide : hammingNorm (![1, 1, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) ≠ 1) hwt

example :
    ∃ m₁ m₂ : Fin 4 → ZMod 2, m₁ ≠ m₂ ∧
      mcElieceEncrypt (mcEliecePubKey S7Sing G7 (1 : Equiv.Perm (Fin 7))) m₁ 0 =
        mcElieceEncrypt (mcEliecePubKey S7Sing G7 (1 : Equiv.Perm (Fin 7))) m₂ 0 := by
  have hS : S7Sing.det = 0 := by decide
  exact mcEliece_collision_of_det_eq_zero G7 (1 : Equiv.Perm (Fin 7)) 0 hS

end CslibFrontierTests.Crypto.McElieceSecurity
