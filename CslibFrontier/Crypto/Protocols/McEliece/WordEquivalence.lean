/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
public import CslibFrontier.Crypto.Protocols.McEliece.Samplers
public import CslibFrontier.Crypto.Computational.Encryption.OneWay
public import CslibFrontier.Crypto.Computational.Encryption.PolyTime
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Negligible.Dyadic
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Word-level McEliece and Niederreiter OW-CPA equivalence

This module bridges the finite algebraic Li–Deng–Wang (1994) OW-CPA equivalence in
`CslibFrontier.Crypto.Protocols.McEliece.FiniteOW` to the native uniform strict-PPT word-level
model over `List Bool` ciphertexts and keys.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.WordCodeParams`: asymptotic polynomial-time decodable family
  of orthogonal GF(2) generator/parity-check code parameters.
* `Cslib.Crypto.Protocols.McEliece.mcElieceWordPKE`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterWordPKE`: strict-PPT word-level McEliece and
  Niederreiter PKEs using the certified samplers from `Samplers.lean` and
  `Cslib.Probability.sampleSubsetProgram`.
* `Cslib.Crypto.Protocols.McEliece.WordMcElieceOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.WordNiederreiterOWCPA`: asymptotic uniform strict-PPT OW-CPA
  security predicates (`mcElieceWordOWAdvantage`, `niederreiterWordOWAdvantage`).
* `Cslib.Crypto.Protocols.McEliece.mcElieceToNiederreiterWord`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterToMcElieceWord`: certified strict-PPT word-level
  OW-CPA reductions in both directions.

## Main results

* `Cslib.Crypto.Protocols.McEliece.mcElieceWordPKE_correct`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterWordPKE_correct`: word-level decryption
  completeness theorems.
* `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceWordKeyGen`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceWordEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_mcElieceWordDecrypt`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterWordKeyGen`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterWordEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_niederreiterWordDecrypt`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceToNiederreiterWord`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterToMcElieceWord`: uniform strict-PPT and
  polynomial-time certificates.
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_niederreiter_le_mcElieceWord`,
  `Cslib.Crypto.Protocols.McEliece.owAdvantage_mcEliece_le_niederreiterWord`,
  `Cslib.Crypto.Protocols.McEliece.owAdvantage_mcElieceWord_le`,
  `Cslib.Crypto.Protocols.McEliece.owAdvantage_niederreiterWord_le`: concrete TV-distance +
  guessing-floor advantage bounds via `CloseTo`.
* `Cslib.Crypto.Protocols.McEliece.wordNiederreiterOWCPA_of_wordMcElieceOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_of_wordNiederreiterOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_iff_wordNiederreiterOWCPA`: asymptotic
  word-level OW-CPA equivalence (`WordMcElieceOWCPA params ↔ WordNiederreiterOWCPA params`).

## Security scope

Only OW-CPA (one-wayness under chosen-plaintext attack) for a given code family `params` is
claimed or proved; IND-CPA, CCA2 (e.g., Fujisaki–Okamoto), and pseudorandomness/key
indistinguishability of structured Goppa matrices are outside scope.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Cslib.BitString Cslib.BitString.LinearHash
open scoped ENNReal NNReal

/-! ### 1. Word-level code parameters and polytime projections -/

section Params

/-- Asymptotic family of polynomial-time decodable GF(2) code parameters `(k, r, n, t)` for
word-level McEliece and Niederreiter schemes. -/
structure WordCodeParams where
  /-- Code message dimension `k(κ)`. -/
  dim : ℕ → ℕ
  /-- Code co-dimension `r(κ) = n(κ) - k(κ)`. -/
  codim : ℕ → ℕ
  /-- Block length `n(κ)`. -/
  blockLen : ℕ → ℕ
  /-- Error Hamming weight `t(κ)`. -/
  weight : ℕ → ℕ
  /-- Exact algebraic `[n(κ), k(κ), ≥ 2t(κ)+1]` code package at security parameter `κ`. -/
  code : ∀ κ, FiniteCode (dim κ) (codim κ) (blockLen κ)
  weight_le : ∀ κ, weight κ ≤ (code κ).t
  weight_le_blockLen : ∀ κ, weight κ ≤ blockLen κ
  /-- Encoded generator matrix `matToBits (code κ).G`. -/
  genMatWord : ℕ → List Bool
  /-- Encoded parity-check matrix `matToBits (code κ).H`. -/
  parityMatWord : ℕ → List Bool
  /-- Polynomial-time bounded-distance word decoder matching `(code κ).decode`. -/
  decodeWord : ℕ → List Bool → Option (List Bool)
  /-- Polynomial-time bounded-weight syndrome decoder matching `(code κ).synDecode`. -/
  synDecodeWord : ℕ → List Bool → Option (List Bool)
  dim_poly : ComputableInPolyTime dim encUnary encUnary
  codim_poly : ComputableInPolyTime codim encUnary encUnary
  blockLen_poly : ComputableInPolyTime blockLen encUnary encUnary
  weight_poly : ComputableInPolyTime weight encUnary encUnary
  genMatWord_poly : ComputableInPolyTime genMatWord encUnary encBits
  parityMatWord_poly : ComputableInPolyTime parityMatWord encUnary encBits
  decodeWord_poly : ComputableInPolyTime (fun p : ℕ × List Bool => decodeWord p.1 p.2)
    (encProd encUnary encBits) (encSilentOption encBits)
  synDecodeWord_poly : ComputableInPolyTime (fun p : ℕ × List Bool => synDecodeWord p.1 p.2)
    (encProd encUnary encBits) (encSilentOption encBits)
  genMatWord_eq : ∀ κ, genMatWord κ = matToBits (code κ).G
  parityMatWord_eq : ∀ κ, parityMatWord κ = matToBits (code κ).H
  decodeWord_eq : ∀ (κ : ℕ) (y : Fin (blockLen κ) → ZMod 2),
    (decodeWord κ (vecToBits y)).map (vecFromBits (dim κ)) = (code κ).decode y
  synDecodeWord_eq : ∀ (κ : ℕ) (s : Fin (codim κ) → ZMod 2),
    (synDecodeWord κ (vecToBits s)).map (vecFromBits (blockLen κ)) = (code κ).synDecode s

section PolyProps

variable {α : Type} {input : α ↪ List Bool} (params : WordCodeParams)

@[fun_prop]
private theorem computableInPolyTime_wordDim {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.dim (f a)) input encUnary :=
  params.dim_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordCodim {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.codim (f a)) input encUnary :=
  params.codim_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordBlockLen {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.blockLen (f a)) input encUnary :=
  params.blockLen_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordWeight {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.weight (f a)) input encUnary :=
  params.weight_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordGenMat {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.genMatWord (f a)) input encBits :=
  params.genMatWord_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordParityMat {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.parityMatWord (f a)) input encBits :=
  params.parityMatWord_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordDecode {f : α → ℕ} {w : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => params.decodeWord (f a) (w a)) input (encSilentOption encBits) :=
  params.decodeWord_poly.comp (hf.prod hw)

@[fun_prop]
private theorem computableInPolyTime_wordSynDecode {f : α → ℕ} {w : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => params.synDecodeWord (f a) (w a)) input
      (encSilentOption encBits) :=
  params.synDecodeWord_poly.comp (hf.prod hw)

@[fun_prop]
private theorem computableInPolyTime_wordReplicateFalse {len : α → ℕ}
    (hlen : ComputableInPolyTime len input encUnary) :
    ComputableInPolyTime (fun a => List.replicate (len a) false) input encBits :=
  (ComputableInPolyTime.bitsReplicate false).comp hlen

end PolyProps

end Params

/-! ### 2. Bitstring / GF(2) helper lemmas -/

section Helpers

private theorem vecFromBits_wordHash {r c : ℕ} {Mbits vbits : List Bool}
    (hv : vbits.length = c) :
    vecFromBits r (wordHash r Mbits vbits) =
      Matrix.mulVec (matFromBits r c Mbits) (vecFromBits c vbits) := by
  rw [wordHash_eq hv, vecFromBits_vecToBits]

private theorem vecFromBits_vecMatBits {r c : ℕ} {Gbits mbits : List Bool}
    (hm : mbits.length = r) :
    vecFromBits c (vecMatBits r c Gbits mbits) =
      Matrix.vecMul (vecFromBits r mbits) (matFromBits r c Gbits) := by
  rw [vecMatBits_eq hm, vecFromBits_vecToBits]

private theorem vecFromBits_listRow_zero (m : ℕ) (w : List Bool) :
    vecFromBits m (listRow m 0 w) = vecFromBits m w := by
  ext i
  dsimp only [vecFromBits]
  rw [getD_listRow (width := m) (row := 0) (word := w) i.isLt, zero_mul, zero_add]

private theorem vecFromBits_injective {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n)
    (h : vecFromBits n u = vecFromBits n v) : u = v := by
  rw [← vecToBits_vecFromBits hu, ← vecToBits_vecFromBits hv, h]

private theorem vecToBits_injective {n : ℕ} : Function.Injective (@vecToBits n) := by
  intro u v huv
  have h := congrArg (vecFromBits n) huv
  simpa only [vecFromBits_vecToBits] using h

private theorem vecToBits_zero (k : ℕ) :
    vecToBits (0 : Fin k → ZMod 2) = List.replicate k false := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [vecToBits, List.length_ofFn] at hi
  simp only [vecToBits, Pi.zero_apply]
  rw [List.getElem_ofFn, List.getElem_replicate]
  rfl

private theorem zmod2_add_eq_sub {n : ℕ} (x y : Fin n → ZMod 2) : x + y = x - y := by
  ext i
  have h : ∀ a b : ZMod 2, a + b = a - b := by decide
  exact h (x i) (y i)

private theorem matFromBits_rightInverseBits_eq_inv {m : ℕ} {Mbits : List Bool}
    (hunit : IsUnit (matFromBits m m Mbits).det) :
    matFromBits m m (rightInverseBits m m Mbits) = (matFromBits m m Mbits)⁻¹ := by
  have hM_mul : matFromBits m m Mbits * (matFromBits m m Mbits)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hrank : (matFromBits m m Mbits).rank = m := by
    refine le_antisymm ((matFromBits m m Mbits).rank_le_card_height.trans (by simp)) ?_
    have hle := Matrix.rank_mul_le_left (matFromBits m m Mbits) (matFromBits m m Mbits)⁻¹
    simpa [hM_mul, Matrix.rank_one] using hle
  have hR := rightInverseBits_spec hrank
  calc matFromBits m m (rightInverseBits m m Mbits)
      = 1 * matFromBits m m (rightInverseBits m m Mbits) := (Matrix.one_mul _).symm
    _ = ((matFromBits m m Mbits)⁻¹ * matFromBits m m Mbits) *
          matFromBits m m (rightInverseBits m m Mbits) := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (matFromBits m m Mbits)⁻¹ := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]

private theorem matMulBits_reindex_eq {r m n : ℕ} (h : m = r) (Mbits Hbits : List Bool) :
    matFromBits r n (matMulBits r m n Mbits Hbits) =
      matFromBits r r Mbits *
        Matrix.reindex (finCongr h) (Equiv.refl (Fin n)) (matFromBits m n Hbits) := by
  subst h
  simp [matFromBits_matMulBits]

private theorem permMatBits_permOfEquiv {n : ℕ} (P : Equiv.Perm (Fin n)) :
    permMatBits n (permOfEquiv P) = matToBits (P.permMatrix (ZMod 2)) := by
  rw [← matFromBits_permMatBits P, matToBits_matFromBits (length_permMatBits n (permOfEquiv P))]

private theorem listRow_zero_append {m : ℕ} {a b : List Bool} (ha : a.length = m) :
    listRow m 0 (a ++ b) = a := by
  refine List.ext_getElem (by rw [length_listRow, ha]) fun i hi₁ hi₂ => ?_
  have h : (listRow m 0 (a ++ b)).getD i false = a.getD i false := by
    rw [getD_listRow (width := m) (row := 0) (word := a ++ b) (by omega), zero_mul, zero_add]
    simp [List.getD, List.getElem?_append_left hi₂]
  dsimp only [List.getD] at h
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    Option.getD_some, Option.getD_some] at h
  exact h

private theorem sliceBits_append {m p : ℕ} {a b : List Bool} (ha : a.length = m)
    (hb : b.length = p) :
    (List.range p).map (fun i => (a ++ b).getD (m + i) false) = b := by
  apply List.ext_getElem
  · simp [hb]
  · intro i _ hi2
    simp only [List.getElem_map, List.getElem_range, List.getD]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem vecFromBits_wordHash_perm {n : ℕ} {c : List Bool} (hc : c.length = n)
    (P : Equiv.Perm (Fin n)) :
    vecFromBits n (wordHash n (permMatBits n (permOfEquiv P)) c) = vecFromBits n c ∘ P := by
  rw [vecFromBits_wordHash hc, matFromBits_permMatBits, Matrix.permMatrix_mulVec]

private theorem eval_sampleList_eq_uniform_vecToBits (k : ℕ) :
    ProbComp.eval (Cslib.BitString.sampleList k) =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).map vecToBits := by
  rw [Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList]
  let e : (Fin k → ZMod 2) ≃ Cslib.BitString k := Equiv.piCongrRight fun _ => bitEquiv
  have hunif : PMF.uniformOfFintype (Cslib.BitString k) =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).map e := by
    ext b
    rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single (e.symm b)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    · intro x hx
      rw [ite_eq_right]
      intro h
      exact absurd (e.eq_symm_apply.mpr h.symm) hx
  rw [hunif, PMF.map_comp]
  rfl

private theorem eval_sampleList_bind {α : Type*} (k : ℕ) (f : List Bool → PMF α) :
    (ProbComp.eval (Cslib.BitString.sampleList k)).bind f =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).bind (fun x => f (vecToBits x)) := by
  rw [eval_sampleList_eq_uniform_vecToBits, PMF.bind_map]
  rfl

private theorem computableInPolyTime_bitsSlice {α : Type} {input : α ↪ List Bool}
    {off len : α → ℕ} {w : α → List Bool}
    (hoff : ComputableInPolyTime off input encUnary)
    (hlen : ComputableInPolyTime len input encUnary)
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime
      (fun a => (List.range (len a)).map fun i => (w a).getD (off a + i) false) input encBits := by
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hlen) ?_
  have hw' := hw.comp (ComputableInPolyTime.fst input encUnary)
  have hidx : ComputableInPolyTime (fun p : α × ℕ => off p.1 + p.2)
      (encProd input encUnary) encUnary := by fun_prop
  exact ComputableInPolyTime.bitsGetDWithInput hw' hidx false

private theorem uniformOfFintype_vec_zero {k : ℕ} :
    (PMF.uniformOfFintype (Fin k → ZMod 2)).toOuterMeasure {0} = (2⁻¹ : ℝ≥0∞) ^ k := by
  rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

end Helpers

/-! ### 3. Word-level McEliece and Niederreiter PKEs -/

section WordSchemes

/-- Word-level McEliece key generation: sample `S ← GL_k(𝔽₂)` (`4κ` trials) and permutation
`P ← Sₙ` (`κ` batches), output masked public generator `S * G * P_mat` and packed inverse secret
`(S⁻¹, P_mat)`. -/
@[expose] noncomputable def mcElieceWordKeyGen (params : WordCodeParams) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let k := params.dim κ
  let n := params.blockLen κ
  let Sbits ← sampleGLBits k (4 * κ)
  let Plist ← samplePermList n κ
  let PmatBits := permMatBits n Plist
  let pk := matMulBits k k n Sbits (matMulBits k n n (params.genMatWord κ) PmatBits)
  let sk := rightInverseBits k k Sbits ++ PmatBits
  return (pk, sk)

/-- Word-level McEliece encryption: sample fixed-weight error `e` of Hamming weight `t` via
`sampleSubsetProgram n t (n + κ)` and return `m ᵥ* G' + e`. -/
@[expose] noncomputable def mcElieceWordEncrypt (params : WordCodeParams) (κ : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) := do
  let k := params.dim κ
  let n := params.blockLen κ
  let t := params.weight κ
  let e ← sampleSubsetProgram n t (n + κ)
  return vecXorBits (vecMatBits k n pk m) e

/-- Word-level McEliece decryption: unpack `(S⁻¹, P_mat)` from `sk`, unpermute `c ∘ P = P_mat *ᵥ c`,
decode `G`, normalize to length `k`, and multiply by `S⁻¹`. -/
@[expose] def mcElieceWordDecrypt (params : WordCodeParams) (κ : ℕ) (sk c : List Bool) :
    Option (List Bool) :=
  let k := params.dim κ
  let n := params.blockLen κ
  let SinvBits := listRow (k * k) 0 sk
  let PmatBits := (List.range (n * n)).map fun i => sk.getD (k * k + i) false
  (params.decodeWord κ (wordHash n PmatBits c)).map fun u =>
    vecMatBits k k SinvBits (listRow k 0 u)

/-- Word-level McEliece PKE scheme at security parameter `κ`. -/
@[expose] noncomputable def mcElieceWordPKE (params : WordCodeParams) (κ : ℕ) :
    PKE (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := mcElieceWordKeyGen params κ
  encrypt := mcElieceWordEncrypt params κ
  decrypt := mcElieceWordDecrypt params κ

/-- Word-level Niederreiter key generation: sample `M ← GL_r(𝔽₂)` (`4κ` trials) and permutation
`P ← Sₙ` (`κ` batches), output masked parity-check matrix `M * H * P_mat` and packed secret
`(M⁻¹, P_mat)`. -/
@[expose] noncomputable def niederreiterWordKeyGen (params : WordCodeParams) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let r := params.codim κ
  let n := params.blockLen κ
  let Mbits ← sampleGLBits r (4 * κ)
  let Plist ← samplePermList n κ
  let PmatBits := permMatBits n Plist
  let pk := matMulBits r r n Mbits (matMulBits r n n (params.parityMatWord κ) PmatBits)
  let sk := rightInverseBits r r Mbits ++ PmatBits
  return (pk, sk)

/-- Word-level Niederreiter encryption: syndrome `H' *ᵥ e`. -/
@[expose] def niederreiterWordEncrypt (params : WordCodeParams) (κ : ℕ) (pk e : List Bool) :
    ProbComp (List Bool) :=
  pure (wordHash (params.codim κ) pk e)

/-- Word-level Niederreiter decryption: unpack `(M⁻¹, P_mat)` from `sk`, syndrome-decode `M⁻¹ *ᵥ s`,
normalize to length `n`, and unpermute via `e = u ᵥ* P_mat = u ∘ P.symm`. -/
@[expose] def niederreiterWordDecrypt (params : WordCodeParams) (κ : ℕ) (sk s : List Bool) :
    Option (List Bool) :=
  let r := params.codim κ
  let n := params.blockLen κ
  let MinvBits := listRow (r * r) 0 sk
  let PmatBits := (List.range (n * n)).map fun i => sk.getD (r * r + i) false
  (params.synDecodeWord κ (wordHash r MinvBits s)).map fun u =>
    vecMatBits n n PmatBits (listRow n 0 u)

/-- Word-level Niederreiter PKE scheme at security parameter `κ`. -/
@[expose] noncomputable def niederreiterWordPKE (params : WordCodeParams) (κ : ℕ) :
    PKE (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := niederreiterWordKeyGen params κ
  encrypt := niederreiterWordEncrypt params κ
  decrypt := niederreiterWordDecrypt params κ

private theorem mem_support_wordKeyGen {d n : ℕ} (κ : ℕ)
    (mat : Matrix (Fin d) (Fin n) (ZMod 2)) (matWord : List Bool)
    (hmat : matWord = matToBits mat) {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (do
      let Sbits ← sampleGLBits d (4 * κ)
      let Plist ← samplePermList n κ
      let Pmat := permMatBits n Plist
      let pk := matMulBits d d n Sbits (matMulBits d n n matWord Pmat)
      let sk := rightInverseBits d d Sbits ++ Pmat
      return (pk, sk))).support) :
    ∃ (A : GL (Fin d) (ZMod 2)) (P : Equiv.Perm (Fin n)),
      keys.1 = matToBits (A.val * mat * P.permMatrix (ZMod 2)) ∧
      keys.2 = rightInverseBits d d (matToBits A.val) ++ permMatBits n (permOfEquiv P) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
  rcases hkey with ⟨Sbits, hS, Plist, hP, hkey⟩
  rcases mem_support_sampleGLBits hS with ⟨hSlen, _, hunit⟩
  rcases mem_support_samplePermList hP with ⟨P, rfl⟩
  have hS_unit : IsUnit (matFromBits d d Sbits) := (Matrix.isUnit_iff_isUnit_det _).mpr hunit
  let S : GL (Fin d) (ZMod 2) := hS_unit.unit
  have hS_eq : Sbits = matToBits S.val := (matToBits_matFromBits hSlen).symm
  refine ⟨S, P, ?_, ?_⟩
  · rw [Prod.ext_iff] at hkey
    rw [hkey.1, hS_eq, hmat, permMatBits_permOfEquiv,
      ← matToBits_matFromBits (length_matMulBits ..)]
    simp only [matFromBits_matMulBits, matFromBits_matToBits, Matrix.mul_assoc]
  · rw [Prod.ext_iff] at hkey
    rw [hkey.2, hS_eq]

private theorem mem_support_mcElieceWordKeyGen {params : WordCodeParams} {κ : ℕ}
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (mcElieceWordKeyGen params κ)).support) :
    ∃ (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ))),
      keys.1 = matToBits (mcEliecePubKey S.val (params.code κ).G P) ∧
      keys.2 = rightInverseBits (params.dim κ) (params.dim κ) (matToBits S.val) ++
        permMatBits (params.blockLen κ) (permOfEquiv P) := by
  simpa only [mcEliecePubKey] using mem_support_wordKeyGen κ (params.code κ).G
    (params.genMatWord κ) (params.genMatWord_eq κ) hkey

private theorem mem_support_niederreiterWordKeyGen {params : WordCodeParams} {κ : ℕ}
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (niederreiterWordKeyGen params κ)).support) :
    ∃ (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ))),
      keys.1 = matToBits (niederreiterPubKey M.val (params.code κ).H P) ∧
      keys.2 = rightInverseBits (params.codim κ) (params.codim κ) (matToBits M.val) ++
        permMatBits (params.blockLen κ) (permOfEquiv P) := by
  simpa only [niederreiterPubKey] using mem_support_wordKeyGen κ (params.code κ).H
    (params.parityMatWord κ) (params.parityMatWord_eq κ) hkey

/-- Word-level McEliece decryption correctness for every message bitstring of length `dim κ`. -/
theorem mcElieceWordPKE_correct (params : WordCodeParams) (κ : ℕ)
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (mcElieceWordPKE params κ).keyGen).support)
    {m c : List Bool} (hm : m.length = params.dim κ)
    (hc : c ∈ (ProbComp.eval ((mcElieceWordPKE params κ).encrypt keys.1 m)).support) :
    (mcElieceWordPKE params κ).decrypt keys.2 c = some m := by
  rcases mem_support_mcElieceWordKeyGen hkey with ⟨S, P, hpk, hsk⟩
  simp only [mcElieceWordPKE, mcElieceWordEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hc
  rcases hc with ⟨ebits, he, rfl⟩
  obtain ⟨hen, _, hew⟩ := mem_support_sampleSubsetProgram_bits (params.weight_le_blockLen κ) he
  let mv := vecFromBits (params.dim κ) m
  let ev := vecFromBits (params.blockLen κ) ebits
  have hSdet : IsUnit S.val.det := (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
  have hc_len :
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits).length =
        params.blockLen κ := by
    simp [length_vecXorBits, length_vecMatBits, hen]
  have hc_vec : vecFromBits (params.blockLen κ)
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits) =
      mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) mv ev := by
    rw [hpk, vecFromBits_vecXorBits (length_vecMatBits _ _ _ m) hen,
      vecFromBits_vecMatBits hm, matFromBits_matToBits, mcElieceEncrypt]
  have hSinv : matFromBits (params.dim κ) (params.dim κ)
      (listRow (params.dim κ * params.dim κ) 0 keys.2) = S.val⁻¹ := by
    rw [hsk, listRow_zero_append (length_rightInverseBits _ _ (matToBits S.val))]
    simpa [matFromBits_matToBits] using matFromBits_rightInverseBits_eq_inv
      (m := params.dim κ) (Mbits := matToBits S.val) (by simpa [matFromBits_matToBits] using hSdet)
  have hPmat : (List.range (params.blockLen κ * params.blockLen κ)).map
      (fun i => keys.2.getD (params.dim κ * params.dim κ + i) false) =
      permMatBits (params.blockLen κ) (permOfEquiv P) := by
    rw [hsk]
    exact sliceBits_append (length_rightInverseBits _ _ _) (length_permMatBits _ _)
  have hc_perm : vecFromBits (params.blockLen κ) (wordHash (params.blockLen κ)
      (permMatBits (params.blockLen κ) (permOfEquiv P))
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits)) =
      Matrix.vecMul (Matrix.vecMul mv S.val) (params.code κ).G + (ev ∘ P) := by
    rw [vecFromBits_wordHash_perm hc_len P, hc_vec]
    ext i
    simp [mcElieceEncrypt, mcEliecePubKey, ← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix]
  have hwt : hammingNorm (ev ∘ P) ≤ (params.code κ).t := by
    have hnorm : hammingNorm (ev ∘ P) = hammingNorm ev := by
      simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
      exact Equiv.sum_comp P fun i => if ev i ≠ 0 then 1 else 0
    rw [hnorm, hew]; exact params.weight_le κ
  have hdec_map : (params.decodeWord κ (wordHash (params.blockLen κ)
      (permMatBits (params.blockLen κ) (permOfEquiv P))
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits))).map
      (vecFromBits (params.dim κ)) = some (Matrix.vecMul mv S.val) := by
    rw [← vecToBits_vecFromBits (length_wordHash _ _ _), hc_perm, params.decodeWord_eq κ]
    exact (params.code κ).hdec (Matrix.vecMul mv S.val) (ev ∘ P) hwt
  rcases Option.map_eq_some_iff.mp hdec_map with ⟨u, hu, hu_vec⟩
  simp only [mcElieceWordPKE, mcElieceWordDecrypt, hPmat, hu, Option.map_some]
  congr 1
  apply vecFromBits_injective (n := params.dim κ) (length_vecMatBits _ _ _ _) hm
  rw [vecFromBits_vecMatBits (length_listRow (params.dim κ) 0 u), hSinv, vecFromBits_listRow_zero,
    hu_vec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv S.val hSdet, Matrix.vecMul_one]

/-- Word-level Niederreiter decryption correctness for every supported keypair and weight-`≤ t`
error bitstring of length `blockLen κ`. -/
theorem niederreiterWordPKE_correct (params : WordCodeParams) (κ : ℕ)
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (niederreiterWordPKE params κ).keyGen).support)
    {ebits : List Bool} (helen : ebits.length = params.blockLen κ)
    (hewt : hammingNorm (vecFromBits (params.blockLen κ) ebits) ≤ (params.code κ).t) :
    (niederreiterWordPKE params κ).decrypt keys.2
        (wordHash (params.codim κ) keys.1 ebits) = some ebits := by
  rcases mem_support_niederreiterWordKeyGen hkey with ⟨M, P, hpk, hsk⟩
  let ev := vecFromBits (params.blockLen κ) ebits
  have hMdet : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
  have hMinv : matFromBits (params.codim κ) (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 keys.2) = M.val⁻¹ := by
    rw [hsk, listRow_zero_append (length_rightInverseBits _ _ (matToBits M.val))]
    simpa [matFromBits_matToBits] using matFromBits_rightInverseBits_eq_inv
      (m := params.codim κ) (Mbits := matToBits M.val)
      (by simpa [matFromBits_matToBits] using hMdet)
  have hPmat : (List.range (params.blockLen κ * params.blockLen κ)).map
      (fun i => keys.2.getD (params.codim κ * params.codim κ + i) false) =
      permMatBits (params.blockLen κ) (permOfEquiv P) := by
    rw [hsk]
    exact sliceBits_append (length_rightInverseBits _ _ _) (length_permMatBits _ _)
  have hsyn_eq : vecFromBits (params.codim κ) (wordHash (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 keys.2)
      (wordHash (params.codim κ) keys.1 ebits)) =
      Cslib.Code.syndrome (params.code κ).H (ev ∘ P) := by
    rw [vecFromBits_wordHash (length_wordHash _ _ _), hMinv, hpk,
      vecFromBits_wordHash helen, matFromBits_matToBits, niederreiterPubKey,
      Matrix.mulVec_mulVec, Matrix.mul_assoc M.val _ _, ← Matrix.mul_assoc M.val⁻¹ M.val _,
      Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mul, ← Matrix.mulVec_mulVec,
      Matrix.permMatrix_mulVec, ← Cslib.Code.syndrome_eq]
  have hwt : hammingNorm (ev ∘ P) ≤ (params.code κ).t := by
    have hnorm : hammingNorm (ev ∘ P) = hammingNorm ev := by
      simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
      exact Equiv.sum_comp P fun i => if ev i ≠ 0 then 1 else 0
    rwa [hnorm]
  have hdec : (params.synDecodeWord κ (wordHash (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 keys.2)
      (wordHash (params.codim κ) keys.1 ebits))).map
      (vecFromBits (params.blockLen κ)) = some (ev ∘ P) := by
    rw [← vecToBits_vecFromBits (length_wordHash _ _ _), hsyn_eq, params.synDecodeWord_eq κ]
    exact (params.code κ).hsyn (ev ∘ P) hwt
  rcases Option.map_eq_some_iff.mp hdec with ⟨u, hu, hu_vec⟩
  simp only [niederreiterWordPKE, niederreiterWordDecrypt, hu, Option.map_some, hPmat]
  congr 1
  apply vecFromBits_injective (n := params.blockLen κ) (length_vecMatBits _ _ _ _) helen
  rw [vecFromBits_vecMatBits (length_listRow (params.blockLen κ) 0 u), matFromBits_permMatBits,
    vecFromBits_listRow_zero, hu_vec, Matrix.vecMul_permMatrix]
  ext i; simp [ev]

/-! #### Strict-PPT and polytime certificates for word schemes -/

@[fun_prop]
theorem isPPTOn_mcElieceWordKeyGen (params : WordCodeParams) :
    IsPPTOn encUnary (encProd encBits encBits) (mcElieceWordKeyGen params) := by
  unfold mcElieceWordKeyGen
  ppt

@[fun_prop]
theorem isPPTOn_mcElieceWordEncrypt (params : WordCodeParams) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, m⟩ => mcElieceWordEncrypt params κ pk m) := by
  unfold mcElieceWordEncrypt
  have hs := isPPTOn_sampleSubsetProgram
    (m := fun p : ℕ × List Bool × List Bool => params.blockLen p.1)
    (n := fun p : ℕ × List Bool × List Bool => params.weight p.1)
    (width := fun p : ℕ × List Bool × List Bool => params.blockLen p.1 + p.1)
    (input := encKeyedInput encBits) (by fun_prop) (by fun_prop) (by fun_prop)
  exact (hs.map_with (f := fun p e =>
    vecXorBits (vecMatBits (params.dim p.1) (params.blockLen p.1) p.2.1 p.2.2) e)
    (by fun_prop)).congr fun ⟨_, _, _⟩ => by simp [bind_pure_comp]

private theorem computableInPolyTime_skInv {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => listRow (d p.1 * d p.1) 0 p.2.1)
      (encKeyedInput encBits) encBits :=
  ComputableInPolyTime.bitsRowWithInput (by fun_prop) (ComputableInPolyTime.const 0) (by fun_prop)

private theorem computableInPolyTime_skPerm {d b : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (List.range (b p.1 * b p.1)).map fun i => p.2.1.getD (d p.1 * d p.1 + i) false)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_bitsSlice (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_wordPostDecrypt {inRows outDim : ℕ → ℕ}
    (hout : ComputableInPolyTime outDim encUnary encUnary)
    {dec : ℕ → List Bool → Option (List Bool)}
    {inMat postMat : ℕ × List Bool × List Bool → List Bool}
    (hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => dec p.1 (wordHash (inRows p.1) (inMat p) p.2.2))
      (encKeyedInput encBits) (encSilentOption encBits))
    (hpost : ComputableInPolyTime postMat (encKeyedInput encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (dec p.1 (wordHash (inRows p.1) (inMat p) p.2.2)).map fun u =>
          vecMatBits (outDim p.1) (outDim p.1) (postMat p) (listRow (outDim p.1) 0 u))
      (encKeyedInput encBits) (encSilentOption encBits) := by
  refine ComputableInPolyTime.optionMapWithInput hdec ?_
  have hout' : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool => outDim p.1.1)
      (encProd (encKeyedInput encBits) encBits) encUnary :=
    (hout.comp (by fun_prop)).comp (ComputableInPolyTime.fst (encKeyedInput encBits) encBits)
  have hpost' := hpost.comp (ComputableInPolyTime.fst (encKeyedInput encBits) encBits)
  have hu := ComputableInPolyTime.bitsRowWithInput hout'
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.snd (encKeyedInput encBits) encBits)
  exact computableInPolyTime_vecMatBits hout' hout' hpost' hu

@[fun_prop]
theorem computableInPolyTime_mcElieceWordDecrypt (params : WordCodeParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      mcElieceWordDecrypt params p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold mcElieceWordDecrypt
  have hSinv := computableInPolyTime_skInv params.dim_poly
  have hPmat := computableInPolyTime_skPerm params.dim_poly params.blockLen_poly
  have hdec := computableInPolyTime_wordDecode params
    (f := fun p : ℕ × List Bool × List Bool => p.1)
    (w := fun p => wordHash (params.blockLen p.1) _ p.2.2) (by fun_prop)
    (computableInPolyTime_wordHash (by fun_prop) hPmat (by fun_prop))
  exact computableInPolyTime_wordPostDecrypt params.dim_poly hdec hSinv

@[fun_prop]
theorem isPPTOn_niederreiterWordKeyGen (params : WordCodeParams) :
    IsPPTOn encUnary (encProd encBits encBits) (niederreiterWordKeyGen params) := by
  unfold niederreiterWordKeyGen
  ppt

@[fun_prop]
theorem isPPTOn_niederreiterWordEncrypt (params : WordCodeParams) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, e⟩ => niederreiterWordEncrypt params κ pk e) := by
  unfold niederreiterWordEncrypt
  ppt

@[fun_prop]
theorem computableInPolyTime_niederreiterWordDecrypt (params : WordCodeParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      niederreiterWordDecrypt params p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold niederreiterWordDecrypt
  have hMinv := computableInPolyTime_skInv params.codim_poly
  have hPmat := computableInPolyTime_skPerm params.codim_poly params.blockLen_poly
  have hdec := computableInPolyTime_wordSynDecode params
    (f := fun p : ℕ × List Bool × List Bool => p.1)
    (w := fun p => wordHash (params.codim p.1) _ p.2.2) (by fun_prop)
    (computableInPolyTime_wordHash (by fun_prop) hMinv (by fun_prop))
  exact computableInPolyTime_wordPostDecrypt params.blockLen_poly hdec hPmat

end WordSchemes

/-! ### 4. Word-level OW-CPA games and certified PPT reductions -/

section WordReductions

/-- Word-level McEliece OW-CPA experiment at security parameter `κ`. -/
@[expose] noncomputable def mcElieceWordOWExperiment (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ProbComp Bool :=
  PKE.owExperiment (mcElieceWordPKE params κ) (Cslib.BitString.sampleList (params.dim κ)) (A κ)

/-- Word-level McEliece OW-CPA advantage at security parameter `κ`. -/
@[expose] noncomputable def mcElieceWordOWAdvantage (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ℝ≥0 :=
  PKE.owAdvantage (mcElieceWordPKE params κ) (Cslib.BitString.sampleList (params.dim κ)) (A κ)

/-- Word-level McEliece OW-CPA security ([BonehShoup2023] Section 12.6, Attack Game 12.6 and
Definition 12.5, p. 495): every uniform strict-PPT adversary succeeds with negligible
probability. Deviates from the source in two respects: adversaries are uniform **strict** PPT
(`IsPPTOn`), rather than efficient algorithms whose runtime bound may fail with negligible
probability, and the `sampleGLBits` / `samplePermList` / `sampleSubsetProgram` samplers are
within `2⁻ᵏ` total variation distance of exact uniform rather than exact uniform. -/
@[expose] def WordMcElieceOWCPA (params : WordCodeParams) : Prop :=
  ∀ A : ℕ → List Bool → List Bool → ProbComp (List Bool),
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A κ pk ct) →
    Negligible (fun κ => mcElieceWordOWAdvantage params κ A)

/-- Word-level Niederreiter OW-CPA experiment at security parameter `κ`. -/
@[expose] noncomputable def niederreiterWordOWExperiment (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ProbComp Bool :=
  PKE.owExperiment (niederreiterWordPKE params κ)
    (sampleSubsetProgram (params.blockLen κ) (params.weight κ) (params.blockLen κ + κ)) (A κ)

/-- Word-level Niederreiter OW-CPA advantage at security parameter `κ`. -/
@[expose] noncomputable def niederreiterWordOWAdvantage (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ℝ≥0 :=
  PKE.owAdvantage (niederreiterWordPKE params κ)
    (sampleSubsetProgram (params.blockLen κ) (params.weight κ) (params.blockLen κ + κ)) (A κ)

/-- Word-level Niederreiter OW-CPA security ([BonehShoup2023] Section 12.6, Attack Game 12.6 and
Definition 12.5, p. 495): every uniform strict-PPT adversary succeeds with negligible
probability. Deviates from the source in two respects: adversaries are uniform **strict** PPT
(`IsPPTOn`), rather than efficient algorithms whose runtime bound may fail with negligible
probability, and the `sampleGLBits` / `samplePermList` / `sampleSubsetProgram` samplers are
within `2⁻ᵏ` total variation distance of exact uniform rather than exact uniform. -/
@[expose] def WordNiederreiterOWCPA (params : WordCodeParams) : Prop :=
  ∀ A : ℕ → List Bool → List Bool → ProbComp (List Bool),
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A κ pk ct) →
    Negligible (fun κ => niederreiterWordOWAdvantage params κ A)

/-- Certified word-level McEliece-to-Niederreiter OW-CPA reduction. -/
@[expose] noncomputable def mcElieceToNiederreiterWord (params : WordCodeParams)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun κ G'bits ybits => do
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let M'bits ← sampleGLBits r (4 * κ)
    let H₀bits := dualMatrixBits k n G'bits
    let H''bits := matMulBits r (n - k) n M'bits H₀bits
    let sbits := wordHash r H''bits ybits
    let e'bits ← A_N κ H''bits sbits
    let R₀bits := rightInverseBits k n G'bits
    let s'bits := wordHash r H''bits e'bits
    return if e'bits.length == n then
      (if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
       else List.replicate k false)
    else List.replicate k false

/-- Uniform strict-PPT certificate for `mcElieceToNiederreiterWord params A_N`. -/
@[fun_prop]
theorem isPPTOn_mcElieceToNiederreiterWord (params : WordCodeParams)
    {A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A_N κ pk ct)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, ct⟩ => mcElieceToNiederreiterWord params A_N κ pk ct) := by
  unfold mcElieceToNiederreiterWord
  ppt

/-- Certified word-level Niederreiter-to-McEliece OW-CPA reduction. -/
@[expose] noncomputable def niederreiterToMcElieceWord (params : WordCodeParams)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun κ H'bits sbits => do
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let S'bits ← sampleGLBits k (4 * κ)
    let u ← Cslib.BitString.sampleList k
    let G₀bits := dualMatrixBits r n H'bits
    let G''bits := matMulBits k (n - r) n S'bits G₀bits
    let c₀bits := preimageBits r n H'bits sbits
    let ybits := vecXorBits (vecMatBits k n G''bits u) c₀bits
    let m'bits ← A_M κ G''bits ybits
    return if m'bits.length == k then vecXorBits ybits (vecMatBits k n G''bits m'bits) else []

/-- Uniform strict-PPT certificate for `niederreiterToMcElieceWord params A_M`. -/
@[fun_prop]
theorem isPPTOn_niederreiterToMcElieceWord (params : WordCodeParams)
    {A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A_M κ pk ct)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, ct⟩ => niederreiterToMcElieceWord params A_M κ pk ct) := by
  unfold niederreiterToMcElieceWord
  ppt

end WordReductions

/-! ### 5. Statistical-distance bridge (`CloseTo`) to ideal games -/

section TVBridge

private noncomputable def idealMcElieceWordOWPMF (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  (PMF.uniformOfFintype (GL (Fin (params.dim κ)) (ZMod 2))).bind fun S =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))).bind fun P =>
      (PMF.uniformOfFintype (Fin (params.dim κ) → ZMod 2)).bind fun m =>
        (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
            (params.weight_le_blockLen κ)).bind fun e =>
          let pk := matToBits (mcEliecePubKey S.val (params.code κ).G P)
          let c := vecToBits (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e)
          (ProbComp.eval (A κ pk c)).bind fun m' =>
            PMF.pure (decide (m' = vecToBits m))

private noncomputable def idealNiederreiterWordOWPMF (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  (PMF.uniformOfFintype (GL (Fin (params.codim κ)) (ZMod 2))).bind fun M =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))).bind fun P =>
      (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
          (params.weight_le_blockLen κ)).bind fun e =>
        let pk := matToBits (niederreiterPubKey M.val (params.code κ).H P)
        let s := vecToBits (Cslib.Code.syndrome (niederreiterPubKey M.val (params.code κ).H P) e)
        (ProbComp.eval (A κ pk s)).bind fun e' =>
          PMF.pure (decide (e' = vecToBits e))

private theorem closeTo_sampleGLBits_inv_two_pow (m κ : ℕ) :
    CloseTo (ProbComp.eval (sampleGLBits m (4 * κ)))
      ((PMF.uniformOfFintype (GL (Fin m) (ZMod 2))).map fun S => matToBits S.val)
      ((2⁻¹ : ℝ≥0∞) ^ κ) := by
  have hmap := (closeTo_sampleGLBits_uniform m (4 * κ)).map matToBits
  have hcomp : ((ProbComp.eval (sampleGLBits m (4 * κ))).map (matFromBits m m)).map matToBits =
      ProbComp.eval (sampleGLBits m (4 * κ)) := by
    rw [PMF.map_comp]
    ext w
    rw [PMF.map_apply]
    have hsupp : ∀ x ∈ (ProbComp.eval (sampleGLBits m (4 * κ))).support,
        matToBits (matFromBits m m x) = x := fun x hx =>
      matToBits_matFromBits (mem_support_sampleGLBits hx).1
    trans ∑' x : List Bool, if w = x then (ProbComp.eval (sampleGLBits m (4 * κ))) x else 0
    · refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (ProbComp.eval (sampleGLBits m (4 * κ))).support
      · simp [hsupp x hx]
      · simp only [PMF.mem_support_iff, not_not] at hx
        simp [hx]
    · rw [tsum_eq_single w fun x hx => ite_eq_right_iff.mpr fun h => absurd h.symm hx]
      simp
  rw [hcomp, PMF.map_comp] at hmap
  exact hmap.mono (three_quarters_pow_four_mul_le_inv_two_pow κ)

private theorem closeTo_samplePermList_inv_two_pow (n κ : ℕ) :
    CloseTo (ProbComp.eval (samplePermList n κ))
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map permOfEquiv) ((2⁻¹ : ℝ≥0∞) ^ κ) := by
  have hmap := (closeTo_samplePermList_uniform n κ).map permOfEquiv
  have hcomp : ((ProbComp.eval (samplePermList n κ)).map (permFromList n)).map permOfEquiv =
      ProbComp.eval (samplePermList n κ) := by
    rw [PMF.map_comp]
    ext w
    rw [PMF.map_apply]
    have hsupp : ∀ x ∈ (ProbComp.eval (samplePermList n κ)).support,
        permOfEquiv (permFromList n x) = x := fun x hx => by
      rcases mem_support_samplePermList hx with ⟨π, rfl⟩
      rw [permFromList_permOfEquiv]
    trans ∑' x : List ℕ, if w = x then (ProbComp.eval (samplePermList n κ)) x else 0
    · refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (ProbComp.eval (samplePermList n κ)).support
      · simp [hsupp x hx]
      · simp only [PMF.mem_support_iff, not_not] at hx
        simp [hx]
    · rw [tsum_eq_single w fun x hx => ite_eq_right_iff.mpr fun h => absurd h.symm hx]
      simp
  rw [hcomp] at hmap
  exact hmap

private theorem closeTo_sampleSubsetProgram_inv_two_pow {n t : ℕ} (ht : t ≤ n) (κ : ℕ) :
    CloseTo (ProbComp.eval (sampleSubsetProgram n t (n + κ)))
      ((uniformWeightVecPMF n t ht).map vecToBits) ((2⁻¹ : ℝ≥0∞) ^ κ) := by
  have hmap := (closeTo_sampleSubsetProgram_uniform (width := n + κ) ht).map vecToBits
  have hcomp : ((ProbComp.eval (sampleSubsetProgram n t (n + κ))).map (vecFromBits n)).map
      vecToBits = ProbComp.eval (sampleSubsetProgram n t (n + κ)) := by
    rw [PMF.map_comp]
    ext w
    rw [PMF.map_apply]
    have hsupp : ∀ x ∈ (ProbComp.eval (sampleSubsetProgram n t (n + κ))).support,
        vecToBits (vecFromBits n x) = x := fun x hx =>
      vecToBits_vecFromBits (mem_support_sampleSubsetProgram_bits ht hx).1
    trans ∑' x : List Bool,
        if w = x then (ProbComp.eval (sampleSubsetProgram n t (n + κ))) x else 0
    · refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (ProbComp.eval (sampleSubsetProgram n t (n + κ))).support
      · simp [hsupp x hx]
      · simp only [PMF.mem_support_iff, not_not] at hx
        simp [hx]
    · rw [tsum_eq_single w fun x hx => ite_eq_right_iff.mpr fun h => absurd h.symm hx]
      simp
  rw [hcomp] at hmap
  refine hmap.mono ((ENNReal.ofReal_le_ofReal (choose_div_two_pow_add_le n t κ)).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private theorem closeTo_mcElieceWordOW_ideal (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    CloseTo (ProbComp.eval (mcElieceWordOWExperiment params κ A))
      (idealMcElieceWordOWPMF params κ A) (3 * (2⁻¹ : ℝ≥0∞) ^ κ) := by
  set k := params.dim κ; set n := params.blockLen κ; set t := params.weight κ
  have hstep1 : ProbComp.eval (mcElieceWordOWExperiment params κ A) =
      (ProbComp.eval (sampleGLBits k (4 * κ))).bind fun Sbits =>
        (ProbComp.eval (samplePermList n κ)).bind fun Plist =>
          (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
            (ProbComp.eval (sampleSubsetProgram n t (n + κ))).bind fun ebits =>
              let pk := matMulBits k k n Sbits
                (matMulBits k n n (params.genMatWord κ) (permMatBits n Plist))
              let c := vecXorBits (vecMatBits k n pk (vecToBits m)) ebits
              (ProbComp.eval (A κ pk c)).bind fun m' =>
                PMF.pure (decide (m' = vecToBits m)) := by
    simp only [mcElieceWordOWExperiment, PKE.owExperiment, mcElieceWordPKE,
      mcElieceWordKeyGen, mcElieceWordEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleList_eq_uniform_vecToBits, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
    rfl
  have hideal : idealMcElieceWordOWPMF params κ A =
      ((PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map fun S => matToBits S.val).bind fun Sbits =>
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map permOfEquiv).bind fun Plist =>
          (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
            ((uniformWeightVecPMF n t (params.weight_le_blockLen κ)).map vecToBits).bind
              fun ebits =>
                let pk := matMulBits k k n Sbits
                  (matMulBits k n n (params.genMatWord κ) (permMatBits n Plist))
                let c := vecXorBits (vecMatBits k n pk (vecToBits m)) ebits
                (ProbComp.eval (A κ pk c)).bind fun m' =>
                  PMF.pure (decide (m' = vecToBits m)) := by
    simp only [idealMcElieceWordOWPMF, PMF.bind_map]
    congr 1; funext S; congr 1; funext P; congr 1; funext m; congr 1; funext e
    dsimp only [Function.comp_apply]
    have hpk_eq : matMulBits k k n (matToBits S.val)
        (matMulBits k n n (params.genMatWord κ) (permMatBits n (permOfEquiv P))) =
        matToBits (mcEliecePubKey S.val (params.code κ).G P) := by
      rw [params.genMatWord_eq κ, permMatBits_permOfEquiv,
        ← matToBits_matFromBits (length_matMulBits ..)]
      simp only [matFromBits_matMulBits, matFromBits_matToBits, mcEliecePubKey, Matrix.mul_assoc]
    have hc_len : (vecXorBits (vecMatBits k n
        (matToBits (mcEliecePubKey S.val (params.code κ).G P)) (vecToBits m))
        (vecToBits e)).length = n := by
      dsimp only [k, n]
      simp only [length_vecXorBits, length_vecMatBits, length_vecToBits, min_self]
    have hc_eq : vecXorBits (vecMatBits k n (matToBits (mcEliecePubKey S.val (params.code κ).G P))
        (vecToBits m)) (vecToBits e) =
        vecToBits (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e) := by
      rw [← vecToBits_vecFromBits hc_len,
        vecFromBits_vecXorBits (length_vecMatBits k n _ _) (length_vecToBits e),
        vecFromBits_vecMatBits (length_vecToBits m), matFromBits_matToBits, vecFromBits_vecToBits,
        vecFromBits_vecToBits, mcElieceEncrypt]
    rw [hpk_eq, hc_eq]
  rw [hstep1, hideal]
  refine (CloseTo.bind (closeTo_sampleGLBits_inv_two_pow k κ) fun _ _ =>
    CloseTo.bind (closeTo_samplePermList_inv_two_pow n κ) fun _ _ =>
    CloseTo.bind (CloseTo.refl _) fun _ _ =>
    CloseTo.bind (closeTo_sampleSubsetProgram_inv_two_pow (params.weight_le_blockLen κ) κ)
      fun _ _ => CloseTo.refl _).mono ?_
  simp only [add_zero, zero_add]
  exact (by ring : (2⁻¹ : ℝ≥0∞) ^ κ + ((2⁻¹ : ℝ≥0∞) ^ κ + (2⁻¹ : ℝ≥0∞) ^ κ) =
    3 * (2⁻¹ : ℝ≥0∞) ^ κ).le

private theorem closeTo_niederreiterWordOW_ideal (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    CloseTo (ProbComp.eval (niederreiterWordOWExperiment params κ A))
      (idealNiederreiterWordOWPMF params κ A) (3 * (2⁻¹ : ℝ≥0∞) ^ κ) := by
  set r := params.codim κ; set n := params.blockLen κ; set t := params.weight κ
  have hstep1 : ProbComp.eval (niederreiterWordOWExperiment params κ A) =
      (ProbComp.eval (sampleGLBits r (4 * κ))).bind fun Mbits =>
        (ProbComp.eval (samplePermList n κ)).bind fun Plist =>
          (ProbComp.eval (sampleSubsetProgram n t (n + κ))).bind fun ebits =>
            let pk := matMulBits r r n Mbits
              (matMulBits r n n (params.parityMatWord κ) (permMatBits n Plist))
            let s := wordHash r pk ebits
            (ProbComp.eval (A κ pk s)).bind fun e' =>
              PMF.pure (decide (e' = ebits)) := by
    simp only [niederreiterWordOWExperiment, PKE.owExperiment, niederreiterWordPKE,
      niederreiterWordKeyGen, niederreiterWordEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rfl
  have hideal : idealNiederreiterWordOWPMF params κ A =
      ((PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).map fun M => matToBits M.val).bind fun Mbits =>
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map permOfEquiv).bind fun Plist =>
          ((uniformWeightVecPMF n t (params.weight_le_blockLen κ)).map vecToBits).bind fun ebits =>
            let pk := matMulBits r r n Mbits
              (matMulBits r n n (params.parityMatWord κ) (permMatBits n Plist))
            let s := wordHash r pk ebits
            (ProbComp.eval (A κ pk s)).bind fun e' =>
              PMF.pure (decide (e' = ebits)) := by
    simp only [idealNiederreiterWordOWPMF, PMF.bind_map]
    congr 1; funext M; congr 1; funext P; congr 1; funext e
    dsimp only [Function.comp_apply]
    have hpk_eq : matMulBits r r n (matToBits M.val)
        (matMulBits r n n (params.parityMatWord κ) (permMatBits n (permOfEquiv P))) =
        matToBits (niederreiterPubKey M.val (params.code κ).H P) := by
      rw [params.parityMatWord_eq κ, permMatBits_permOfEquiv,
        ← matToBits_matFromBits (length_matMulBits ..)]
      simp only [matFromBits_matMulBits, matFromBits_matToBits, niederreiterPubKey,
        Matrix.mul_assoc]
    have hs_eq : wordHash r (matToBits (niederreiterPubKey M.val (params.code κ).H P))
        (vecToBits e) =
        vecToBits (Cslib.Code.syndrome (niederreiterPubKey M.val (params.code κ).H P) e) := by
      rw [← vecToBits_vecFromBits (n := r) (length_wordHash r _ _),
        vecFromBits_wordHash (length_vecToBits e), matFromBits_matToBits, vecFromBits_vecToBits,
        Cslib.Code.syndrome_eq]
    rw [hpk_eq, hs_eq]
  rw [hstep1, hideal]
  refine (CloseTo.bind (closeTo_sampleGLBits_inv_two_pow r κ) fun _ _ =>
    CloseTo.bind (closeTo_samplePermList_inv_two_pow n κ) fun _ _ =>
    CloseTo.bind (closeTo_sampleSubsetProgram_inv_two_pow (params.weight_le_blockLen κ) κ)
      fun _ _ => CloseTo.refl _).mono ?_
  simp only [add_zero]
  exact (by ring : (2⁻¹ : ℝ≥0∞) ^ κ + ((2⁻¹ : ℝ≥0∞) ^ κ + (2⁻¹ : ℝ≥0∞) ^ κ) =
    3 * (2⁻¹ : ℝ≥0∞) ^ κ).le

end TVBridge

/-! ### 6. Word-level reduction inequalities and asymptotic OW-CPA equivalence -/

section WordEquivalence

private theorem tsum_comm_mul {α β : Type*} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * f a b) = ∑' b, q b * ∑' a, p a * f a b := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

private theorem tsum_comm_niederreiter {α β γ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * ∑' c, r c * f a b c) =
      ∑' c, r c * ∑' a, p a * ∑' b, q b * f a b c :=
  (tsum_congr fun a => congrArg (p a * ·) (tsum_comm_mul q r (f a))).trans
    (tsum_comm_mul p r fun a c => ∑' b, q b * f a b c)

private theorem tsum_comm_mcEliece {α β γ δ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (s : PMF δ) (f : α → β → γ → δ → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * ∑' c, r c * ∑' d, s d * f a b c d) =
      ∑' c, r c * ∑' a, p a * ∑' d, s d * ∑' b, q b * f a b c d :=
  (tsum_congr fun a => congrArg (p a * ·)
    (tsum_comm_mul q r fun b c => ∑' d, s d * f a b c d)).trans
    ((tsum_comm_mul p r fun a c => ∑' b, q b * ∑' d, s d * f a b c d).trans
      (tsum_congr fun c => congrArg (r c * ·) (tsum_congr fun a => congrArg (p a * ·)
        (tsum_comm_mul q s fun b d => f a b c d))))

private theorem ideal_mcElieceToNiederreiterWord_pointwise {k r n : ℕ}
    {G' : Matrix (Fin k) (Fin n) (ZMod 2)} {H'' : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hR : G' * matFromBits n k (rightInverseBits k n (matToBits G')) = 1)
    (hGH : G' * H''.transpose = 0) (hrankG : G'.rank = k) (hrankH : H''.rank = r)
    (hdim : k + r = n) (e : Fin n → ZMod 2) (e'bits : List Bool) :
    ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
      (if (if e'bits.length == n then
            if vecFromBits r (wordHash r (matToBits H'') e'bits) =
                Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
            then vecToBits (Matrix.vecMul (mcElieceEncrypt G' m e - vecFromBits n e'bits)
              (matFromBits n k (rightInverseBits k n (matToBits G'))))
            else List.replicate k false
          else List.replicate k false) = vecToBits m then (1 : ℝ≥0∞) else 0) ≤
      (if e'bits = vecToBits e then (1 : ℝ≥0∞) else 0) + (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  have hsyn (m : Fin k → ZMod 2) :
      Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e) = Cslib.Code.syndrome H'' e :=
    syndrome_mcElieceEncrypt hGH m e
  by_cases hlen : e'bits.length = n
  · set e' := vecFromBits n e'bits
    have he' : e'bits = vecToBits e' := (vecToBits_vecFromBits hlen).symm
    have hsyn_bits : vecFromBits r (wordHash r (matToBits H'') e'bits) =
        Cslib.Code.syndrome H'' e' := by
      rw [vecFromBits_wordHash hlen, matFromBits_matToBits, Cslib.Code.syndrome_eq]
    have hm_iff (m : Fin k → ZMod 2) :
        ((if e'bits.length == n then
            (if vecFromBits r (wordHash r (matToBits H'') e'bits) =
                Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
             then vecToBits (Matrix.vecMul (mcElieceEncrypt G' m e - vecFromBits n e'bits)
                (matFromBits n k (rightInverseBits k n (matToBits G'))))
             else List.replicate k false)
          else List.replicate k false) = vecToBits m) ↔
          ((if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
            then Matrix.vecMul (mcElieceEncrypt G' m e - e')
                (matFromBits n k (rightInverseBits k n (matToBits G')))
            else 0) = m) := by
      simp only [hlen, beq_self_eq_true, ↓reduceIte, hsyn_bits]
      split_ifs with hs
      · exact vecToBits_injective.eq_iff
      · simp [← vecToBits_zero, vecToBits_injective.eq_iff, eq_comm]
    have hsum_eq : ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        (if (if e'bits.length == n then
            (if vecFromBits r (wordHash r (matToBits H'') e'bits) =
                Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
             then vecToBits (Matrix.vecMul (mcElieceEncrypt G' m e - vecFromBits n e'bits)
               (matFromBits n k (rightInverseBits k n (matToBits G'))))
             else List.replicate k false)
          else List.replicate k false) = vecToBits m then (1 : ℝ≥0∞) else 0) =
        (PMF.uniformOfFintype (Fin k → ZMod 2)).toOuterMeasure
          {m | (if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
            then Matrix.vecMul (mcElieceEncrypt G' m e - e')
              (matFromBits n k (rightInverseBits k n (matToBits G'))) else 0) = m} := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun m => ?_
      simp only [hm_iff, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [hsum_eq]
    have heq_e' : (e'bits = vecToBits e) ↔ (e' = e) := by
      rw [he', vecToBits_injective.eq_iff]
    simpa [heq_e'] using recover_decide_le_of_syndrome hR hGH hrankG hrankH hdim e e'
  · have hne : e'bits ≠ vecToBits e := fun h => hlen (by rw [h, length_vecToBits])
    simp only [beq_iff_eq, hlen, ↓reduceIte, ← vecToBits_zero, vecToBits_injective.eq_iff]
    have hzero : ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        (if (0 : Fin k → ZMod 2) = m then (1 : ℝ≥0∞) else 0) = (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [← uniformOfFintype_vec_zero, PMF.toOuterMeasure_apply]
      refine tsum_congr fun m => ?_
      by_cases hm : m = 0 <;> simp [hm, eq_comm]
    rw [hzero, ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add]

private theorem ideal_mcElieceToNiederreiterWord_swap_le (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2)
    (M'' : GL (Fin (params.codim κ)) (ZMod 2)) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let G' := mcEliecePubKey S.val (params.code κ).G P
    let H'' := niederreiterPubKey M''.val (params.code κ).H P
    ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
      ((ProbComp.eval (A_N κ (matToBits H'')
        (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))))).bind
        fun e'bits =>
          let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
          let y := mcElieceEncrypt G' m e
          let m'bits :=
            if e'bits.length == n then
              (if vecFromBits r (wordHash r (matToBits H'') e'bits) = Cslib.Code.syndrome H'' y
               then vecToBits (Matrix.vecMul (y - vecFromBits n e'bits) R₀)
               else List.replicate k false)
            else List.replicate k false
          PMF.pure (decide (m'bits = vecToBits m))).toOuterMeasure {true} ≤
      (ProbComp.eval (A_N κ (matToBits H'') (vecToBits (Cslib.Code.syndrome H'' e)))).toOuterMeasure
        {vecToBits e} + (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  intro k r n G' H''
  have hrankG : G'.rank = k := rank_masked_generator (params.code κ) S P
  have hrankH : H''.rank = r := rank_masked_parity (params.code κ) M'' P
  have hGH : G' * H''.transpose = 0 := by
    simpa [G', H''] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val M''.val
      (params.code κ).G (params.code κ).H P (params.code κ).orth
  have hR : G' * matFromBits n k (rightInverseBits k n (matToBits G')) = 1 := by
    simpa [matFromBits_matToBits] using rightInverseBits_spec (r := k) (c := n)
      (Mbits := matToBits G') (by simpa [matFromBits_matToBits] using hrankG)
  have hsyn (m : Fin k → ZMod 2) :
      Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e) = Cslib.Code.syndrome H'' e :=
    syndrome_mcElieceEncrypt hGH m e
  have hA (m : Fin k → ZMod 2) :
      A_N κ (matToBits H'') (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))) =
        A_N κ (matToBits H'') (vecToBits (Cslib.Code.syndrome H'' e)) := by
    rw [hsyn m]
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply,
    Set.mem_singleton_iff, decide_eq_true_eq]
  simp_rw [hA]
  rw [tsum_comm_mul]
  refine (tsum_le_tsum fun e'bits => mul_le_mul_of_nonneg_left
    (ideal_mcElieceToNiederreiterWord_pointwise hR hGH hrankG hrankH
      (params.code κ).dim_add e e'bits) zero_le).trans_eq ?_
  simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]
  rw [PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun e'bits => ?_
  by_cases he : e'bits = vecToBits e <;> simp [he]

private theorem exists_gl_canonicalDual_shift (params : WordCodeParams) (κ : ℕ)
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ))) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let G' := mcEliecePubKey S.val (params.code κ).G P
    ∃ Q : GL (Fin r) (ZMod 2),
      (∀ M' : GL (Fin r) (ZMod 2),
        M'.val * Matrix.reindex
          (finCongr (by have := (params.code κ).dim_add; omega : n - k = r))
          (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G'))) =
          niederreiterPubKey (M' * Q).val (params.code κ).H P) ∧
      (∀ M' : GL (Fin r) (ZMod 2),
        (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' =
          (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) (M' * Q)) := by
  intro k r n G'
  have horthP : G' * (niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2))
      (params.code κ).H P).transpose = 0 := by
    simpa [G'] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val
      (1 : Matrix (Fin r) (Fin r) (ZMod 2)) (params.code κ).G (params.code κ).H P
      (params.code κ).orth
  obtain ⟨Q, hQ⟩ := canonicalDual_eq_gl_mul_maskedParity (params.code κ) G' P
    (rank_masked_generator (params.code κ) S P) horthP
  refine ⟨Q, fun M' => ?_, fun _ => by simp [PMF.uniformOfFintype_apply]⟩
  rw [hQ, niederreiterPubKey, niederreiterPubKey, Matrix.one_mul]
  simp [Matrix.mul_assoc]

private theorem ideal_mcElieceToNiederreiterWord_inner_le (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let G' := mcEliecePubKey S.val (params.code κ).G P
    ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
      ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        (let H'' := M'.val * Matrix.reindex
          (finCongr (by have := (params.code κ).dim_add; omega : n - k = r))
          (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G')))
         (ProbComp.eval (A_N κ (matToBits H'')
          (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))))).bind
          fun e'bits =>
            let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
            let y := mcElieceEncrypt G' m e
            let m'bits :=
              if e'bits.length == n then
                (if vecFromBits r (wordHash r (matToBits H'') e'bits) = Cslib.Code.syndrome H'' y
                 then vecToBits (Matrix.vecMul (y - vecFromBits n e'bits) R₀)
                 else List.replicate k false)
              else List.replicate k false
            PMF.pure (decide (m'bits = vecToBits m))).toOuterMeasure {true} ≤
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        ((ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M''.val (params.code κ).H P))
          (vecToBits (Cslib.Code.syndrome (niederreiterPubKey M''.val (params.code κ).H P)
            e)))).toOuterMeasure {vecToBits e} + (2⁻¹ : ℝ≥0∞) ^ k) := by
  classical
  intro k r n G'
  obtain ⟨Q, hmul_eq, hunif⟩ := exists_gl_canonicalDual_shift params κ S P
  let inner : GL (Fin r) (ZMod 2) → (Fin k → ZMod 2) → ℝ≥0∞ := fun M' m =>
    let H'' := M'.val * Matrix.reindex
      (finCongr (by have := (params.code κ).dim_add; omega : n - k = r))
      (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G')))
    ((ProbComp.eval (A_N κ (matToBits H'')
      (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))))).bind fun e'bits =>
        let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
        let y := mcElieceEncrypt G' m e
        let m'bits :=
          if e'bits.length == n then
            (if vecFromBits r (wordHash r (matToBits H'') e'bits) = Cslib.Code.syndrome H'' y
             then vecToBits (Matrix.vecMul (y - vecFromBits n e'bits) R₀)
             else List.replicate k false)
          else List.replicate k false
        PMF.pure (decide (m'bits = vecToBits m))).toOuterMeasure {true}
  let rhsFactor : GL (Fin r) (ZMod 2) → ℝ≥0∞ := fun M'' =>
    (ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M''.val (params.code κ).H P))
      (vecToBits (Cslib.Code.syndrome (niederreiterPubKey M''.val (params.code κ).H P)
        e)))).toOuterMeasure {vecToBits e} + (2⁻¹ : ℝ≥0∞) ^ k
  change (∑' m, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
    ∑' M', (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' * inner M' m) ≤
    ∑' M'', (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' * rhsFactor M''
  rw [tsum_comm_mul]
  trans ∑' M' : GL (Fin r) (ZMod 2),
      (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' * rhsFactor (M' * Q)
  · refine tsum_le_tsum fun M' => mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [inner, rhsFactor]; rw [hmul_eq M']
    exact ideal_mcElieceToNiederreiterWord_swap_le params κ A_N S P e (M' * Q)
  · refine le_of_eq ((tsum_congr fun M' => ?_).trans ((Equiv.mulRight Q).tsum_eq fun M'' =>
      (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' * rhsFactor M''))
    exact congrArg (· * rhsFactor (M' * Q)) (hunif M')

private theorem ideal_mcElieceToNiederreiterWord_eq (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (m : Fin (params.dim κ) → ZMod 2) (e : Fin (params.blockLen κ) → ZMod 2)
    (M' : GL (Fin (params.codim κ)) (ZMod 2)) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let G' := mcEliecePubKey S.val (params.code κ).G P
    let H'' := M'.val * Matrix.reindex
      (finCongr (by have := (params.code κ).dim_add; omega : n - k = r))
      (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G')))
    ((ProbComp.eval (A_N κ (matToBits H'')
      (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))))).bind fun e'bits =>
        let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
        let y := mcElieceEncrypt G' m e
        let m'bits :=
          if e'bits.length == n then
            (if vecFromBits r (wordHash r (matToBits H'') e'bits) = Cslib.Code.syndrome H'' y
             then vecToBits (Matrix.vecMul (y - vecFromBits n e'bits) R₀)
             else List.replicate k false)
          else List.replicate k false
        PMF.pure (decide (m'bits = vecToBits m))).toOuterMeasure {true} =
      ((ProbComp.eval (A_N κ (matMulBits r (n - k) n (matToBits M'.val)
          (dualMatrixBits k n (matToBits G')))
        (wordHash r (matMulBits r (n - k) n (matToBits M'.val)
          (dualMatrixBits k n (matToBits G')))
          (vecToBits (mcElieceEncrypt G' m e))))).bind fun e'bits =>
          (PMF.pure (if e'bits.length == n then
            if wordHash r (matMulBits r (n - k) n (matToBits M'.val)
                (dualMatrixBits k n (matToBits G'))) e'bits ==
              wordHash r (matMulBits r (n - k) n (matToBits M'.val)
                (dualMatrixBits k n (matToBits G'))) (vecToBits (mcElieceEncrypt G' m e))
            then vecMatBits n k (rightInverseBits k n (matToBits G'))
              (vecXorBits (vecToBits (mcElieceEncrypt G' m e)) e'bits)
            else List.replicate k false else List.replicate k false)).bind fun m' =>
              PMF.pure (decide (m' = vecToBits m))).toOuterMeasure {true} := by
  intro k r n G' H''
  have hdim_nk : n - k = r := by have := (params.code κ).dim_add; omega
  have hH_bits : matMulBits r (n - k) n (matToBits M'.val) (dualMatrixBits k n (matToBits G')) =
      matToBits H'' := by
    rw [← matToBits_matFromBits (length_matMulBits ..), matMulBits_reindex_eq hdim_nk,
      matFromBits_matToBits]
  have hs_bits : wordHash r (matToBits H'') (vecToBits (mcElieceEncrypt G' m e)) =
      vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)) := by
    rw [← vecToBits_vecFromBits (n := r) (length_wordHash r _ _),
      vecFromBits_wordHash (length_vecToBits _), matFromBits_matToBits, vecFromBits_vecToBits,
      Cslib.Code.syndrome_eq]
  simp only [PMF.pure_bind, hH_bits, hs_bits]
  refine congrArg (fun x => PMF.toOuterMeasure x {true}) ?_
  congr 1; funext e'bits
  by_cases hlen : e'bits.length = n
  · simp only [hlen, beq_self_eq_true, ↓reduceIte]
    have heq_cond : (wordHash r (matToBits H'') e'bits ==
        vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))) =
        decide (vecFromBits r (wordHash r (matToBits H'') e'bits) =
          Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor <;> intro h
      · rw [h, vecFromBits_vecToBits]
      · exact vecFromBits_injective (length_wordHash r _ _) (length_vecToBits _)
          (by rwa [vecFromBits_vecToBits])
    rw [heq_cond]
    simp only [decide_eq_true_eq]
    split_ifs <;> try rfl
    congr 2
    have hxlen : (vecXorBits (vecToBits (mcElieceEncrypt G' m e)) e'bits).length = n := by
      dsimp only [n] at hlen ⊢
      simp [length_vecXorBits, hlen]
    rw [← vecToBits_vecFromBits (n := k) (length_vecMatBits n k _ _),
      vecFromBits_vecMatBits hxlen, vecFromBits_vecXorBits (length_vecToBits _) hlen,
      vecFromBits_vecToBits, zmod2_add_eq_sub]
  · simp [hlen]

private theorem succProb_le_of_closeTo (κ : ℕ) (e₁ e₂ : ProbComp Bool) (i₁ i₂ : PMF Bool)
    (c : ℝ≥0)
    (h₁ : CloseTo (ProbComp.eval e₁) i₁ (3 * (2⁻¹ : ℝ≥0∞) ^ κ))
    (h₂ : i₁.toOuterMeasure {true} ≤ i₂.toOuterMeasure {true} + (c : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) ^ κ)
    (h₃ : CloseTo i₂ (ProbComp.eval e₂) (3 * (2⁻¹ : ℝ≥0∞) ^ κ)) :
    (ProbComp.eval e₁ true).toNNReal ≤
      (ProbComp.eval e₂ true).toNNReal + c + 7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine ENNReal.coe_le_coe.mp ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
  refine ((h₁ {true}).trans (add_le_add h₂ le_rfl)).trans ?_
  refine (add_le_add (add_le_add (add_le_add (h₃ {true}) le_rfl) le_rfl) le_rfl).trans_eq ?_
  ring

private theorem bind_pure_decide_toOuterMeasure {α : Type*} [DecidableEq α] (p : PMF α) (x : α) :
    (p.bind fun a => PMF.pure (decide (a = x))).toOuterMeasure {true} = p.toOuterMeasure {x} := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a = x <;> simp [ha]

private noncomputable def idealMcElieceToNiederreiterMid (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
  (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).bind fun S =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
      (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
        (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)).bind fun e =>
          ((PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).map fun M => matToBits M.val).bind
            fun M'bits =>
              let G'bits := matToBits (mcEliecePubKey S.val (params.code κ).G P)
              let ybits := vecToBits (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P)
                m e)
              let H₀bits := dualMatrixBits k n G'bits
              let H''bits := matMulBits r (n - k) n M'bits H₀bits
              let sbits := wordHash r H''bits ybits
              (ProbComp.eval (A_N κ H''bits sbits)).bind fun e'bits =>
                let R₀bits := rightInverseBits k n G'bits
                let s'bits := wordHash r H''bits e'bits
                (PMF.pure (if e'bits.length == n then
                  (if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
                   else List.replicate k false) else List.replicate k false)).bind fun m' =>
                  PMF.pure (decide (m' = vecToBits m))

private theorem idealMcElieceToNiederreiterMid_apply (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    (idealMcElieceToNiederreiterMid params κ A_N).toOuterMeasure {true} =
      ∑' S : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S *
        ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
          ∑' e : Fin n → ZMod 2,
            (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)) e *
            ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
              ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
                (let G'bits := matToBits (mcEliecePubKey S.val (params.code κ).G P)
                 let ybits := vecToBits
                   (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e)
                 let H₀bits := dualMatrixBits k n G'bits
                 let H''bits := matMulBits r (n - k) n (matToBits M'.val) H₀bits
                 let sbits := wordHash r H''bits ybits
                 (ProbComp.eval (A_N κ H''bits sbits)).bind fun e'bits =>
                   let R₀bits := rightInverseBits k n G'bits
                   let s'bits := wordHash r H''bits e'bits
                   (PMF.pure (if e'bits.length == n then
                     (if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
                      else List.replicate k false) else List.replicate k false)).bind fun m' =>
                     PMF.pure (decide (m' = vecToBits m))).toOuterMeasure {true} := by
  intro k r n
  dsimp only [idealMcElieceToNiederreiterMid]
  rw [PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _)))]
  simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2))]
  simp_rw [PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _)]
  simp_rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2)))]
  dsimp only [Function.comp_apply]
  dsimp only [k, r, n]
  refine tsum_congr fun S => congrArg _ (tsum_congr fun P => congrArg _ ?_)
  exact tsum_comm_mul _ _ _

private theorem ideal_mcElieceToNiederreiterWord_mid_le (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    (idealMcElieceToNiederreiterMid params κ A_N).toOuterMeasure {true} ≤
      (idealNiederreiterWordOWPMF params κ A_N).toOuterMeasure {true} +
        (2⁻¹ : ℝ≥0∞) ^ params.dim κ := by
  rw [idealMcElieceToNiederreiterMid_apply]
  refine (tsum_le_tsum fun S => mul_le_mul_of_nonneg_left (tsum_le_tsum fun P =>
    mul_le_mul_of_nonneg_left (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
      (by simp_rw [← ideal_mcElieceToNiederreiterWord_eq params κ A_N S P _ e]
          exact ideal_mcElieceToNiederreiterWord_inner_le params κ A_N S P e)
      zero_le) zero_le) zero_le).trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]
  congr 1
  rw [idealNiederreiterWordOWPMF, PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
    PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _), bind_pure_decide_toOuterMeasure]
  exact tsum_comm_niederreiter _ _ _ _

private theorem ideal_mcElieceToNiederreiterWord_le (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    (idealMcElieceWordOWPMF params κ (mcElieceToNiederreiterWord params A_N)).toOuterMeasure
        {true} ≤
      (idealNiederreiterWordOWPMF params κ A_N).toOuterMeasure {true} +
        (2⁻¹ : ℝ≥0∞) ^ params.dim κ + (2⁻¹ : ℝ≥0∞) ^ κ := by
  have hclose : CloseTo
      (idealMcElieceWordOWPMF params κ (mcElieceToNiederreiterWord params A_N))
      (idealMcElieceToNiederreiterMid params κ A_N) ((2⁻¹ : ℝ≥0∞) ^ κ) := by
    have hinner : CloseTo
        (idealMcElieceWordOWPMF params κ (mcElieceToNiederreiterWord params A_N))
        (idealMcElieceToNiederreiterMid params κ A_N)
        (0 + (0 + (0 + (0 + ((2⁻¹ : ℝ≥0∞) ^ κ + 0))))) := by
      refine CloseTo.bind (CloseTo.refl _) fun S _ => CloseTo.bind (CloseTo.refl _) fun P _ =>
        CloseTo.bind (CloseTo.refl _) fun m _ => CloseTo.bind (CloseTo.refl _) fun e _ => ?_
      simp only [mcElieceToNiederreiterWord, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      exact CloseTo.bind (closeTo_sampleGLBits_inv_two_pow (params.codim κ) κ) fun _ _ =>
        CloseTo.refl _
    exact hinner.mono (by simp only [add_zero, zero_add, le_rfl])
  exact (hclose {true}).trans (add_le_add (ideal_mcElieceToNiederreiterWord_mid_le params κ A_N)
    le_rfl)

/-- **Concrete Converse Direction 1 (`Word McEliece(M(A_N)) ≤ Word Niederreiter(A_N)`):**
the reduction `mcElieceToNiederreiterWord params A_N` succeeds at most as often as `A_N` up to
the plaintext guessing floor `(2⁻¹) ^ params.dim κ` and sampler TV overhead. -/
theorem owAdvantage_mcElieceWord_le (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    mcElieceWordOWAdvantage params κ (mcElieceToNiederreiterWord params A_N) ≤
      niederreiterWordOWAdvantage params κ A_N + (2⁻¹ : ℝ≥0) ^ params.dim κ +
        7 * (2⁻¹ : ℝ≥0) ^ κ :=
  succProb_le_of_closeTo κ _ _ _ _ ((2⁻¹ : ℝ≥0) ^ params.dim κ)
    (closeTo_mcElieceWordOW_ideal params κ (mcElieceToNiederreiterWord params A_N))
    (by simpa only [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
          ENNReal.coe_ofNat] using ideal_mcElieceToNiederreiterWord_le params κ A_N)
    (closeTo_niederreiterWordOW_ideal params κ A_N).symm

private theorem ideal_mcElieceToNiederreiterWord_pointwise_ge {k r n : ℕ}
    {G' : Matrix (Fin k) (Fin n) (ZMod 2)} {H'' : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hR : G' * matFromBits n k (rightInverseBits k n (matToBits G')) = 1)
    (hGH : G' * H''.transpose = 0) (e : Fin n → ZMod 2) (e'bits : List Bool) :
    (if e'bits = vecToBits e then (1 : ℝ≥0∞) else 0) ≤
      ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        (if (if e'bits.length == n then
            (if vecFromBits r (wordHash r (matToBits H'') e'bits) =
                Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
             then vecToBits (Matrix.vecMul (mcElieceEncrypt G' m e - vecFromBits n e'bits)
               (matFromBits n k (rightInverseBits k n (matToBits G'))))
             else List.replicate k false)
          else List.replicate k false) = vecToBits m then (1 : ℝ≥0∞) else 0) := by
  by_cases he : e'bits = vecToBits e
  · subst he
    have hsyn (m : Fin k → ZMod 2) :
        vecFromBits r (wordHash r (matToBits H'') (vecToBits e)) =
          Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e) := by
      rw [vecFromBits_wordHash (length_vecToBits e), matFromBits_matToBits, vecFromBits_vecToBits,
        ← Cslib.Code.syndrome_eq, (syndrome_mcElieceEncrypt hGH m e).symm]
    have hrec (m : Fin k → ZMod 2) :
        Matrix.vecMul (mcElieceEncrypt G' m e - e)
          (matFromBits n k (rightInverseBits k n (matToBits G'))) = m := by
      rw [mcElieceEncrypt, add_sub_cancel_right, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
    have h1 : (∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        (if (if (vecToBits e).length == n then
            (if vecFromBits r (wordHash r (matToBits H'') (vecToBits e)) =
                Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
             then vecToBits (Matrix.vecMul (mcElieceEncrypt G' m e - vecFromBits n (vecToBits e))
               (matFromBits n k (rightInverseBits k n (matToBits G'))))
             else List.replicate k false)
          else List.replicate k false) = vecToBits m then (1 : ℝ≥0∞) else 0)) = 1 := by
      trans ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m
      · refine tsum_congr fun m => ?_
        simp only [length_vecToBits, beq_self_eq_true, ↓reduceIte, vecFromBits_vecToBits,
          hsyn m, hrec m, mul_one]
      · exact PMF.tsum_coe _
    exact le_of_eq ((ite_eq_left_iff.mpr fun h => absurd rfl h).trans h1.symm)
  · simp [he]

private theorem ideal_mcElieceToNiederreiterWord_swap_ge (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2)
    (M'' : GL (Fin (params.codim κ)) (ZMod 2)) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let G' := mcEliecePubKey S.val (params.code κ).G P
    let H'' := niederreiterPubKey M''.val (params.code κ).H P
    (ProbComp.eval (A_N κ (matToBits H'') (vecToBits (Cslib.Code.syndrome H'' e)))).toOuterMeasure
        {vecToBits e} ≤
      ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        ((ProbComp.eval (A_N κ (matToBits H'')
          (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))))).bind
          fun e'bits =>
            let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
            let y := mcElieceEncrypt G' m e
            let m'bits :=
              if e'bits.length == n then
                (if vecFromBits r (wordHash r (matToBits H'') e'bits) = Cslib.Code.syndrome H'' y
                 then vecToBits (Matrix.vecMul (y - vecFromBits n e'bits) R₀)
                 else List.replicate k false)
              else List.replicate k false
            PMF.pure (decide (m'bits = vecToBits m))).toOuterMeasure {true} := by
  classical
  intro k r n G' H''
  have hrankG : G'.rank = k := rank_masked_generator (params.code κ) S P
  have hGH : G' * H''.transpose = 0 := by
    simpa [G', H''] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val M''.val
      (params.code κ).G (params.code κ).H P (params.code κ).orth
  have hR : G' * matFromBits n k (rightInverseBits k n (matToBits G')) = 1 := by
    simpa [matFromBits_matToBits] using rightInverseBits_spec (r := k) (c := n)
      (Mbits := matToBits G') (by simpa [matFromBits_matToBits] using hrankG)
  have hA (m : Fin k → ZMod 2) :
      A_N κ (matToBits H'') (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))) =
        A_N κ (matToBits H'') (vecToBits (Cslib.Code.syndrome H'' e)) := by
    rw [syndrome_mcElieceEncrypt hGH m e]
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply,
    Set.mem_singleton_iff, decide_eq_true_eq]
  simp_rw [hA]
  rw [tsum_comm_mul]
  refine le_trans (le_of_eq ?_) (tsum_le_tsum fun e'bits => mul_le_mul_of_nonneg_left
    (ideal_mcElieceToNiederreiterWord_pointwise_ge hR hGH e e'bits) zero_le)
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun e'bits => ?_
  by_cases he : e'bits = vecToBits e <;> simp [he]

private theorem ideal_mcElieceToNiederreiterWord_inner_ge (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let G' := mcEliecePubKey S.val (params.code κ).G P
    ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
      (ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M''.val (params.code κ).H P))
        (vecToBits (Cslib.Code.syndrome (niederreiterPubKey M''.val (params.code κ).H P)
          e)))).toOuterMeasure {vecToBits e} ≤
      ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
          (let H'' := M'.val * Matrix.reindex
            (finCongr (by have := (params.code κ).dim_add; omega : n - k = r))
            (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G')))
           (ProbComp.eval (A_N κ (matToBits H'')
            (vecToBits (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e))))).bind
            fun e'bits =>
              let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
              let y := mcElieceEncrypt G' m e
              let m'bits :=
                if e'bits.length == n then
                  (if vecFromBits r (wordHash r (matToBits H'') e'bits) =
                      Cslib.Code.syndrome H'' y
                   then vecToBits (Matrix.vecMul (y - vecFromBits n e'bits) R₀)
                   else List.replicate k false)
                else List.replicate k false
              PMF.pure (decide (m'bits = vecToBits m))).toOuterMeasure {true} := by
  classical
  intro k r n G'
  obtain ⟨Q, hmul_eq, hunif⟩ := exists_gl_canonicalDual_shift params κ S P
  let lhsFactor : GL (Fin r) (ZMod 2) → ℝ≥0∞ := fun M'' =>
    (ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M''.val (params.code κ).H P))
      (vecToBits (Cslib.Code.syndrome (niederreiterPubKey M''.val (params.code κ).H P)
        e)))).toOuterMeasure {vecToBits e}
  have hshift : (∑' M'' : GL (Fin r) (ZMod 2),
      (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' * lhsFactor M'') =
      ∑' M' : GL (Fin r) (ZMod 2),
        (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' * lhsFactor (M' * Q) :=
    ((Equiv.mulRight Q).tsum_eq fun M'' =>
      (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' * lhsFactor M'').symm.trans
      (tsum_congr fun M' => congrArg (· * lhsFactor (M' * Q)) (hunif M').symm)
  rw [tsum_comm_mul, hshift]
  refine tsum_le_tsum fun M' => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [hmul_eq M']
  exact ideal_mcElieceToNiederreiterWord_swap_ge params κ A_N S P e (M' * Q)

private theorem ideal_mcElieceToNiederreiterWord_mid_ge (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    (idealNiederreiterWordOWPMF params κ A_N).toOuterMeasure {true} ≤
      (idealMcElieceToNiederreiterMid params κ A_N).toOuterMeasure {true} := by
  have hrhs : (idealNiederreiterWordOWPMF params κ A_N).toOuterMeasure {true} =
      ∑' S : GL (Fin (params.dim κ)) (ZMod 2),
        (PMF.uniformOfFintype (GL (Fin (params.dim κ)) (ZMod 2))) S *
        ∑' P : Equiv.Perm (Fin (params.blockLen κ)),
          (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))) P *
          ∑' e : Fin (params.blockLen κ) → ZMod 2,
            (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
              (params.weight_le_blockLen κ)) e *
            ∑' M'' : GL (Fin (params.codim κ)) (ZMod 2),
              (PMF.uniformOfFintype (GL (Fin (params.codim κ)) (ZMod 2))) M'' *
              (ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M''.val (params.code κ).H P))
                (vecToBits (Cslib.Code.syndrome (niederreiterPubKey M''.val (params.code κ).H P)
                  e)))).toOuterMeasure {vecToBits e} := by
    rw [idealNiederreiterWordOWPMF, PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
      PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _), bind_pure_decide_toOuterMeasure]
    refine (tsum_comm_niederreiter _ _ _ _).symm.trans ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hrhs, idealMcElieceToNiederreiterMid_apply]
  refine tsum_le_tsum fun S => mul_le_mul_of_nonneg_left (tsum_le_tsum fun P =>
    mul_le_mul_of_nonneg_left (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left ?_ zero_le)
      zero_le) zero_le
  simp_rw [← ideal_mcElieceToNiederreiterWord_eq params κ A_N S P _ e]
  exact ideal_mcElieceToNiederreiterWord_inner_ge params κ A_N S P e

private theorem owAdvantage_le_of_mid_ge (κ : ℕ) (e₁ e₂ : ProbComp Bool) (i₁ i₂ mid : PMF Bool)
    (h₁ : CloseTo (ProbComp.eval e₁) i₁ (3 * (2⁻¹ : ℝ≥0∞) ^ κ))
    (h₂ : i₁.toOuterMeasure {true} ≤ mid.toOuterMeasure {true})
    (hmid : CloseTo mid i₂ ((2⁻¹ : ℝ≥0∞) ^ κ))
    (h₃ : CloseTo i₂ (ProbComp.eval e₂) (3 * (2⁻¹ : ℝ≥0∞) ^ κ)) :
    (ProbComp.eval e₁ true).toNNReal ≤
      (ProbComp.eval e₂ true).toNNReal + 7 * (2⁻¹ : ℝ≥0) ^ κ := by
  have hmid' : i₁.toOuterMeasure {true} ≤
      i₂.toOuterMeasure {true} + ((0 : ℝ≥0) : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) ^ κ := by
    simpa only [ENNReal.coe_zero, add_zero] using h₂.trans (hmid {true})
  exact (succProb_le_of_closeTo κ e₁ e₂ i₁ i₂ 0 h₁ hmid' h₃).trans_eq (by simp only [add_zero])

/-- **Concrete Reduction Direction 1 (`Word Niederreiter ≤ Word McEliece`):** for every word
adversary `A_N`, `A_N`'s Niederreiter advantage is at most `mcElieceToNiederreiterWord params A_N`'s
McEliece advantage plus `7 * (2⁻¹) ^ κ` (with zero guessing-floor loss). -/
theorem owAdvantage_niederreiter_le_mcElieceWord (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    niederreiterWordOWAdvantage params κ A_N ≤
      mcElieceWordOWAdvantage params κ (mcElieceToNiederreiterWord params A_N) +
        7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine owAdvantage_le_of_mid_ge κ _ _ _ _ (idealMcElieceToNiederreiterMid params κ A_N)
    (closeTo_niederreiterWordOW_ideal params κ A_N)
    (ideal_mcElieceToNiederreiterWord_mid_ge params κ A_N) ?_
    (closeTo_mcElieceWordOW_ideal params κ (mcElieceToNiederreiterWord params A_N)).symm
  refine (CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ =>
    CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ => by
      simp only [mcElieceToNiederreiterWord, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      exact CloseTo.bind (closeTo_sampleGLBits_inv_two_pow (params.codim κ) κ).symm fun _ _ =>
        CloseTo.refl _).mono (by simp only [add_zero, zero_add, le_rfl])

private theorem ideal_niederreiterToMcElieceWord_pointwise {k n : ℕ}
    (G'' : Matrix (Fin k) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (hdec : ∀ u' m' : Fin k → ZMod 2,
      mcElieceEncrypt G'' u' e - Matrix.vecMul m' G'' = e ↔ m' = u')
    (A_M_out : PMF (List Bool)) (u' : Fin k → ZMod 2) :
    (A_M_out.bind fun m'bits =>
      let out := if m'bits.length == k then
        vecToBits (mcElieceEncrypt G'' u' e - Matrix.vecMul (vecFromBits k m'bits) G'') else []
      PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true} ≤
      A_M_out.toOuterMeasure {vecToBits u'} + (if n = 0 then (1 : ℝ≥0∞) else 0) := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  have hsum_le : ∑' m'bits : List Bool, A_M_out m'bits *
      (PMF.pure (decide ((if m'bits.length == k then
        vecToBits (mcElieceEncrypt G'' u' e - Matrix.vecMul (vecFromBits k m'bits) G'') else []) =
        vecToBits e))).toOuterMeasure {true} ≤
      ∑' m'bits : List Bool, A_M_out m'bits *
        ((if m'bits = vecToBits u' then (1 : ℝ≥0∞) else 0) +
          (if n = 0 then (1 : ℝ≥0∞) else 0)) := by
    refine tsum_le_tsum fun m'bits => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    by_cases hm : m'bits.length = k
    · have hiff : (vecToBits (mcElieceEncrypt G'' u' e -
          Matrix.vecMul (vecFromBits k m'bits) G'') = vecToBits e) ↔
          (m'bits = vecToBits u') := by
        rw [vecToBits_injective.eq_iff, hdec u']
        constructor <;> intro h
        · rw [← h, vecToBits_vecFromBits hm]
        · rw [h, vecFromBits_vecToBits]
      simp only [beq_iff_eq, hm, ↓reduceIte, hiff]
      exact le_self_add
    · have hne : m'bits ≠ vecToBits u' := fun h => hm (by rw [h, length_vecToBits])
      simp only [beq_iff_eq, hm, ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h hne),
        zero_add]
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte]; split_ifs <;> norm_num
      · have hnil : ([] : List Bool) ≠ vecToBits e := fun h =>
          hn0 (by simpa using congrArg List.length h.symm)
        simp [hn0, hnil]
  refine hsum_le.trans_eq ?_
  simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]
  congr 1
  refine tsum_congr fun m'bits => ?_
  by_cases heq : m'bits = vecToBits u' <;> simp [heq]

private theorem ideal_niederreiterToMcElieceWord_shift (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let H' := niederreiterPubKey M.val (params.code κ).H P
    (∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' *
      ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
        let G₀ := matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))
        let G'' := S'.val * Matrix.reindex
          (finCongr (by have := (params.code κ).dim_add; omega : n - r = k))
          (Equiv.refl (Fin n)) G₀
        let c₀ := vecFromBits n (preimageBits r n (matToBits H')
          (vecToBits (Cslib.Code.syndrome H' e)))
        let y := mcElieceEncrypt G'' u c₀
        ((ProbComp.eval (A_M κ (matToBits G'') (vecToBits y))).bind fun m'bits =>
          let out := if m'bits.length == k then
            vecToBits (y - Matrix.vecMul (vecFromBits k m'bits) G'') else []
          PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true}) =
      ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
        ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
          ((ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
            (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
              e)))).bind fun m'bits =>
              let out := if m'bits.length == k then
                vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u' e -
                  Matrix.vecMul (vecFromBits k m'bits)
                    (mcEliecePubKey S''.val (params.code κ).G P)) else []
              PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true} := by
  classical
  intro k r n H'
  obtain ⟨Q, m₀, hG, he⟩ := canonicalGen_preimage_shift (params.code κ) M P e
  have hunifS : ∀ S' : GL (Fin k) (ZMod 2),
      (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' =
        (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) (S' * Q) := fun _ => by
    simp [PMF.uniformOfFintype_apply]
  have hunifU : ∀ (S'' : GL (Fin k) (ZMod 2)) (u : Fin k → ZMod 2),
      (PMF.uniformOfFintype (Fin k → ZMod 2)) u =
        (PMF.uniformOfFintype (Fin k → ZMod 2)) (u + Matrix.vecMul m₀ S''.val⁻¹) := fun _ _ => by
    simp [PMF.uniformOfFintype_apply]
  let rhsBody (S'' : GL (Fin k) (ZMod 2)) (u' : Fin k → ZMod 2) : ℝ≥0∞ :=
    ((ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
      (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
        e)))).bind fun m'bits =>
        let out := if m'bits.length == k then
          vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u' e -
            Matrix.vecMul (vecFromBits k m'bits)
              (mcEliecePubKey S''.val (params.code κ).G P)) else []
        PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true}
  trans ∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) (S' * Q) *
      ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
        rhsBody (S' * Q) (u + Matrix.vecMul m₀ (S' * Q).val⁻¹)
  · refine tsum_congr fun S' => ?_
    rw [hunifS S']
    refine congrArg _ (tsum_congr fun u => congrArg _ ?_)
    dsimp only [rhsBody, k, r, n, H']
    rw [hG S', he S' u]
  refine ((Equiv.mulRight Q).tsum_eq fun S'' =>
    (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' * ∑' u : Fin k → ZMod 2,
      (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
        rhsBody S'' (u + Matrix.vecMul m₀ S''.val⁻¹)).trans ?_
  refine tsum_congr fun S'' => congrArg _ ?_
  refine (tsum_congr fun u => ?_).trans
    ((Equiv.addRight (Matrix.vecMul m₀ S''.val⁻¹)).tsum_eq fun u' =>
      (PMF.uniformOfFintype (Fin k → ZMod 2)) u' * rhsBody S'' u')
  rw [hunifU S'' u]
  rfl

private theorem ideal_niederreiterToMcElieceWord_inner_le (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let H' := niederreiterPubKey M.val (params.code κ).H P
    (∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' *
      ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
        let G₀ := matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))
        let G'' := S'.val * Matrix.reindex
          (finCongr (by have := (params.code κ).dim_add; omega : n - r = k))
          (Equiv.refl (Fin n)) G₀
        let c₀ := vecFromBits n (preimageBits r n (matToBits H')
          (vecToBits (Cslib.Code.syndrome H' e)))
        let y := mcElieceEncrypt G'' u c₀
        ((ProbComp.eval (A_M κ (matToBits G'') (vecToBits y))).bind fun m'bits =>
          let out := if m'bits.length == k then
            vecToBits (y - Matrix.vecMul (vecFromBits k m'bits) G'') else []
          PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true}) ≤
      ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
        ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
          (ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
            (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
              e)))).toOuterMeasure {vecToBits u'} + (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  intro k r n H'
  have hG_inj : Function.Injective (fun v : Fin k → ZMod 2 => Matrix.vecMul v (params.code κ).G) :=
    fun v₁ v₂ hv => by
      have h1 := congrArg (fun u => Matrix.vecMul u (params.code κ).R) hv
      simpa [Matrix.vecMul_vecMul, (params.code κ).rightInv] using h1
  have hdec (S'' : GL (Fin k) (ZMod 2)) (u' m' : Fin k → ZMod 2) :
      (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u' e -
        Matrix.vecMul m' (mcEliecePubKey S''.val (params.code κ).G P) = e) ↔ m' = u' := by
    rw [mcElieceEncrypt, add_sub_right_comm, ← Matrix.sub_vecMul, add_eq_right]
    have hinj := vecMul_mcEliecePubKey_injective hG_inj
      ((Matrix.isUnit_iff_isUnit_det S''.val).mp S''.isUnit) (P := P)
    exact ⟨fun h0 => (hinj (sub_eq_zero.mp (by simpa [Matrix.sub_vecMul] using h0))).symm,
      fun h => by subst h; simp⟩
  have hn_bound : (if n = 0 then (1 : ℝ≥0∞) else 0) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    by_cases hn0 : n = 0
    · have hk0 : k = 0 := by have := (params.code κ).dim_add; omega
      simp [hn0, hk0]
    · simp [hn0]
  rw [ideal_niederreiterToMcElieceWord_shift params κ A_M M P e]
  have hsum_le :
      (∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
        ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
          ((ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
            (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
              e)))).bind fun m'bits =>
              let out := if m'bits.length == k then
                vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u' e -
                  Matrix.vecMul (vecFromBits k m'bits)
                    (mcEliecePubKey S''.val (params.code κ).G P)) else []
              PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true}) ≤
      ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
        ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
          ((ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
            (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
              e)))).toOuterMeasure {vecToBits u'} + (2⁻¹ : ℝ≥0∞) ^ k) :=
    tsum_le_tsum fun S'' => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun u' => mul_le_mul_of_nonneg_left
        ((ideal_niederreiterToMcElieceWord_pointwise (mcEliecePubKey S''.val (params.code κ).G P) e
          (hdec S'') (ProbComp.eval (A_M κ
            (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
            (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u' e))))
          u').trans (add_le_add le_rfl hn_bound)) zero_le) zero_le
  refine hsum_le.trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem ideal_niederreiterToMcElieceWord_eq (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) (S' : GL (Fin (params.dim κ)) (ZMod 2))
    (u : Fin (params.dim κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let H' := niederreiterPubKey M.val (params.code κ).H P
    let G₀ := matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))
    let G'' := S'.val * Matrix.reindex
      (finCongr (by have := (params.code κ).dim_add; omega : n - r = k)) (Equiv.refl (Fin n)) G₀
    let c₀ := vecFromBits n (preimageBits r n (matToBits H')
      (vecToBits (Cslib.Code.syndrome H' e)))
    let y := mcElieceEncrypt G'' u c₀
    ((ProbComp.eval (A_M κ (matToBits G'') (vecToBits y))).bind fun m'bits =>
      let out := if m'bits.length == k then
        vecToBits (y - Matrix.vecMul (vecFromBits k m'bits) G'') else []
      PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true} =
    ((ProbComp.eval (A_M κ (matMulBits k (n - r) n (matToBits S'.val)
        (dualMatrixBits r n (matToBits H')))
      (vecXorBits (vecMatBits k n (matMulBits k (n - r) n (matToBits S'.val)
        (dualMatrixBits r n (matToBits H'))) (vecToBits u))
        (preimageBits r n (matToBits H') (vecToBits (Cslib.Code.syndrome H' e)))))).bind
        fun m'bits => (PMF.pure (if m'bits.length == k then
          vecXorBits (vecXorBits (vecMatBits k n (matMulBits k (n - r) n (matToBits S'.val)
            (dualMatrixBits r n (matToBits H'))) (vecToBits u))
            (preimageBits r n (matToBits H') (vecToBits (Cslib.Code.syndrome H' e))))
            (vecMatBits k n (matMulBits k (n - r) n (matToBits S'.val)
              (dualMatrixBits r n (matToBits H'))) m'bits)
          else [])).bind fun e' => PMF.pure (decide (e' = vecToBits e))).toOuterMeasure {true} := by
  intro k r n H' G₀ G'' c₀ y
  have hdim_nr : n - r = k := by have := (params.code κ).dim_add; omega
  have hG_bits : matMulBits k (n - r) n (matToBits S'.val) (dualMatrixBits r n (matToBits H')) =
      matToBits G'' := by
    rw [← matToBits_matFromBits (length_matMulBits ..), matMulBits_reindex_eq hdim_nr,
      matFromBits_matToBits]
  have hc0_len : (preimageBits r n (matToBits H')
      (vecToBits (Cslib.Code.syndrome H' e))).length = n := length_preimageBits_eq r n _ _
  have hy_len : (vecXorBits (vecMatBits k n (matToBits G'') (vecToBits u))
      (preimageBits r n (matToBits H') (vecToBits (Cslib.Code.syndrome H' e)))).length = n := by
    dsimp only [n] at hc0_len ⊢
    simp only [length_vecXorBits, length_vecMatBits, hc0_len, min_self]
  have hy_bits : vecXorBits (vecMatBits k n (matToBits G'') (vecToBits u))
      (preimageBits r n (matToBits H') (vecToBits (Cslib.Code.syndrome H' e))) =
      vecToBits y := by
    rw [← vecToBits_vecFromBits hy_len,
      vecFromBits_vecXorBits (length_vecMatBits k n _ _) hc0_len,
      vecFromBits_vecMatBits (length_vecToBits u), matFromBits_matToBits, vecFromBits_vecToBits]
    rfl
  simp only [PMF.pure_bind, hG_bits, hy_bits]
  refine congrArg (fun x => PMF.toOuterMeasure x {true}) ?_
  congr 1; funext m'bits
  by_cases hm : m'bits.length = k
  · simp only [hm, beq_self_eq_true, ↓reduceIte]
    congr 2
    have hyx_len : (vecXorBits (vecToBits y) (vecMatBits k n (matToBits G'') m'bits)).length =
        n := by
      dsimp only [n]
      simp [length_vecXorBits, length_vecMatBits]
    rw [← vecToBits_vecFromBits hyx_len,
      vecFromBits_vecXorBits (length_vecToBits y) (length_vecMatBits k n _ _),
      vecFromBits_vecToBits, vecFromBits_vecMatBits hm, matFromBits_matToBits, zmod2_add_eq_sub]
  · simp [hm]

private noncomputable def idealNiederreiterToMcElieceMid (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
  (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).bind fun M =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
      (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)).bind fun e =>
        ((PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map fun S => matToBits S.val).bind
          fun S'bits =>
            (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun u =>
              let H'bits := matToBits (niederreiterPubKey M.val (params.code κ).H P)
              let sbits := vecToBits (Cslib.Code.syndrome
                (niederreiterPubKey M.val (params.code κ).H P) e)
              let G₀bits := dualMatrixBits r n H'bits
              let G''bits := matMulBits k (n - r) n S'bits G₀bits
              let c₀bits := preimageBits r n H'bits sbits
              let ybits := vecXorBits (vecMatBits k n G''bits (vecToBits u)) c₀bits
              (ProbComp.eval (A_M κ G''bits ybits)).bind fun m'bits =>
                (PMF.pure (if m'bits.length == k then
                  vecXorBits ybits (vecMatBits k n G''bits m'bits) else [])).bind fun e' =>
                  PMF.pure (decide (e' = vecToBits e))

private theorem idealNiederreiterToMcElieceMid_apply (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    (idealNiederreiterToMcElieceMid params κ A_M).toOuterMeasure {true} =
      ∑' M : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M *
        ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
          ∑' e : Fin n → ZMod 2,
            (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)) e *
            ∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' *
              ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
                (let H'bits := matToBits (niederreiterPubKey M.val (params.code κ).H P)
                 let sbits := vecToBits (Cslib.Code.syndrome
                   (niederreiterPubKey M.val (params.code κ).H P) e)
                 let G₀bits := dualMatrixBits r n H'bits
                 let G''bits := matMulBits k (n - r) n (matToBits S'.val) G₀bits
                 let c₀bits := preimageBits r n H'bits sbits
                 let ybits := vecXorBits (vecMatBits k n G''bits (vecToBits u)) c₀bits
                 (ProbComp.eval (A_M κ G''bits ybits)).bind fun m'bits =>
                   (PMF.pure (if m'bits.length == k then
                     vecXorBits ybits (vecMatBits k n G''bits m'bits) else [])).bind fun e' =>
                     PMF.pure (decide (e' = vecToBits e))).toOuterMeasure {true} := by
  intro k r n
  dsimp only [idealNiederreiterToMcElieceMid]
  rw [PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _)))]
  simp_rw [PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _)]
  simp_rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2)))]
  dsimp only [Function.comp_apply]
  simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2))]
  dsimp only [k, r, n]

private theorem ideal_niederreiterToMcElieceWord_mid_le (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    (idealNiederreiterToMcElieceMid params κ A_M).toOuterMeasure {true} ≤
      (idealMcElieceWordOWPMF params κ A_M).toOuterMeasure {true} +
        (2⁻¹ : ℝ≥0∞) ^ params.dim κ := by
  rw [idealNiederreiterToMcElieceMid_apply]
  refine (tsum_le_tsum fun M => mul_le_mul_of_nonneg_left (tsum_le_tsum fun P =>
    mul_le_mul_of_nonneg_left (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
      (by simp_rw [← ideal_niederreiterToMcElieceWord_eq params κ A_M M P e]
          exact ideal_niederreiterToMcElieceWord_inner_le params κ A_M M P e)
      zero_le) zero_le) zero_le).trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]
  congr 1
  rw [idealMcElieceWordOWPMF, PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
    PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
    PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _), bind_pure_decide_toOuterMeasure]
  exact tsum_comm_mcEliece _ _ _ _ _

private theorem ideal_niederreiterToMcElieceWord_le (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    (idealNiederreiterWordOWPMF params κ (niederreiterToMcElieceWord params A_M)).toOuterMeasure
        {true} ≤
      (idealMcElieceWordOWPMF params κ A_M).toOuterMeasure {true} +
        (2⁻¹ : ℝ≥0∞) ^ params.dim κ + (2⁻¹ : ℝ≥0∞) ^ κ := by
  have hclose : CloseTo
      (idealNiederreiterWordOWPMF params κ (niederreiterToMcElieceWord params A_M))
      (idealNiederreiterToMcElieceMid params κ A_M) ((2⁻¹ : ℝ≥0∞) ^ κ) := by
    have hinner : CloseTo
        (idealNiederreiterWordOWPMF params κ (niederreiterToMcElieceWord params A_M))
        (idealNiederreiterToMcElieceMid params κ A_M)
        (0 + (0 + (0 + ((2⁻¹ : ℝ≥0∞) ^ κ + 0)))) := by
      refine CloseTo.bind (CloseTo.refl _) fun M _ => CloseTo.bind (CloseTo.refl _) fun P _ =>
        CloseTo.bind (CloseTo.refl _) fun e _ => ?_
      simp only [niederreiterToMcElieceWord, ProbComp.eval_bind, ProbComp.eval_pure,
        eval_sampleList_bind, PMF.bind_bind, PMF.pure_bind]
      exact CloseTo.bind (closeTo_sampleGLBits_inv_two_pow (params.dim κ) κ) fun _ _ =>
        CloseTo.refl _
    exact hinner.mono (by simp only [add_zero, zero_add, le_rfl])
  exact (hclose {true}).trans (add_le_add (ideal_niederreiterToMcElieceWord_mid_le params κ A_M)
    le_rfl)

/-- **Concrete Converse Direction 2 (`Word Niederreiter(N(A_M)) ≤ Word McEliece(A_M)`):**
the reduction `niederreiterToMcElieceWord params A_M` succeeds at most as often as `A_M` up to
the plaintext guessing floor `(2⁻¹) ^ params.dim κ` and sampler TV overhead. -/
theorem owAdvantage_niederreiterWord_le (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    niederreiterWordOWAdvantage params κ (niederreiterToMcElieceWord params A_M) ≤
      mcElieceWordOWAdvantage params κ A_M + (2⁻¹ : ℝ≥0) ^ params.dim κ +
        7 * (2⁻¹ : ℝ≥0) ^ κ :=
  succProb_le_of_closeTo κ _ _ _ _ ((2⁻¹ : ℝ≥0) ^ params.dim κ)
    (closeTo_niederreiterWordOW_ideal params κ (niederreiterToMcElieceWord params A_M))
    (by simpa only [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
          ENNReal.coe_ofNat] using ideal_niederreiterToMcElieceWord_le params κ A_M)
    (closeTo_mcElieceWordOW_ideal params κ A_M).symm

private theorem ideal_niederreiterToMcElieceWord_pointwise_ge {k n : ℕ}
    (G'' : Matrix (Fin k) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (A_M_out : PMF (List Bool)) (u' : Fin k → ZMod 2) :
    A_M_out.toOuterMeasure {vecToBits u'} ≤
      (A_M_out.bind fun m'bits =>
        let out := if m'bits.length == k then
          vecToBits (mcElieceEncrypt G'' u' e - Matrix.vecMul (vecFromBits k m'bits) G'') else []
        PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true} := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun m'bits => ?_
  by_cases hm : m'bits = vecToBits u'
  · subst hm
    simp [mcElieceEncrypt, vecFromBits_vecToBits]
  · simp [hm]

private theorem ideal_niederreiterToMcElieceWord_inner_ge (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let H' := niederreiterPubKey M.val (params.code κ).H P
    ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
      ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
        (ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
          (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
            e)))).toOuterMeasure {vecToBits u'} ≤
      ∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' *
        ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
          let G₀ := matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))
          let G'' := S'.val * Matrix.reindex
            (finCongr (by have := (params.code κ).dim_add; omega : n - r = k))
            (Equiv.refl (Fin n)) G₀
          let c₀ := vecFromBits n (preimageBits r n (matToBits H')
            (vecToBits (Cslib.Code.syndrome H' e)))
          let y := mcElieceEncrypt G'' u c₀
          ((ProbComp.eval (A_M κ (matToBits G'') (vecToBits y))).bind fun m'bits =>
            let out := if m'bits.length == k then
              vecToBits (y - Matrix.vecMul (vecFromBits k m'bits) G'') else []
            PMF.pure (decide (out = vecToBits e))).toOuterMeasure {true} := by
  classical
  intro k r n H'
  rw [ideal_niederreiterToMcElieceWord_shift params κ A_M M P e]
  exact tsum_le_tsum fun S'' => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun u' => mul_le_mul_of_nonneg_left
      (ideal_niederreiterToMcElieceWord_pointwise_ge
        (mcEliecePubKey S''.val (params.code κ).G P) e _ u') zero_le) zero_le

private theorem ideal_niederreiterToMcElieceWord_mid_ge (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    (idealMcElieceWordOWPMF params κ A_M).toOuterMeasure {true} ≤
      (idealNiederreiterToMcElieceMid params κ A_M).toOuterMeasure {true} := by
  have hrhs : (idealMcElieceWordOWPMF params κ A_M).toOuterMeasure {true} =
      ∑' M : GL (Fin (params.codim κ)) (ZMod 2),
        (PMF.uniformOfFintype (GL (Fin (params.codim κ)) (ZMod 2))) M *
        ∑' P : Equiv.Perm (Fin (params.blockLen κ)),
          (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))) P *
          ∑' e : Fin (params.blockLen κ) → ZMod 2,
            (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
              (params.weight_le_blockLen κ)) e *
            ∑' S'' : GL (Fin (params.dim κ)) (ZMod 2),
              (PMF.uniformOfFintype (GL (Fin (params.dim κ)) (ZMod 2))) S'' *
              ∑' u' : Fin (params.dim κ) → ZMod 2,
                (PMF.uniformOfFintype (Fin (params.dim κ) → ZMod 2)) u' *
                (ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
                  (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
                    e)))).toOuterMeasure {vecToBits u'} := by
    rw [idealMcElieceWordOWPMF, PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
      PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _),
      bind_pure_decide_toOuterMeasure]
    have hcomm := (tsum_comm_mcEliece
      (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ))))
      (uniformWeightVecPMF (params.blockLen κ) (params.weight κ) (params.weight_le_blockLen κ))
      (PMF.uniformOfFintype (GL (Fin (params.dim κ)) (ZMod 2)))
      (PMF.uniformOfFintype (Fin (params.dim κ) → ZMod 2))
      fun P e S'' u' =>
        (ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
          (vecToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P) u'
            e)))).toOuterMeasure {vecToBits u'}).symm
    rw [hcomm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hrhs, idealNiederreiterToMcElieceMid_apply]
  refine tsum_le_tsum fun M => mul_le_mul_of_nonneg_left (tsum_le_tsum fun P =>
    mul_le_mul_of_nonneg_left (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left ?_ zero_le)
      zero_le) zero_le
  simp_rw [← ideal_niederreiterToMcElieceWord_eq params κ A_M M P e]
  exact ideal_niederreiterToMcElieceWord_inner_ge params κ A_M M P e

/-- **Concrete Reduction Direction 2 (`Word McEliece ≤ Word Niederreiter`):** for every word
adversary `A_M`, `A_M`'s McEliece advantage is at most `niederreiterToMcElieceWord params A_M`'s
Niederreiter advantage plus `7 * (2⁻¹) ^ κ` (with zero guessing-floor loss). -/
theorem owAdvantage_mcEliece_le_niederreiterWord (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    mcElieceWordOWAdvantage params κ A_M ≤
      niederreiterWordOWAdvantage params κ (niederreiterToMcElieceWord params A_M) +
        7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine owAdvantage_le_of_mid_ge κ _ _ _ _ (idealNiederreiterToMcElieceMid params κ A_M)
    (closeTo_mcElieceWordOW_ideal params κ A_M)
    (ideal_niederreiterToMcElieceWord_mid_ge params κ A_M) ?_
    (closeTo_niederreiterWordOW_ideal params κ (niederreiterToMcElieceWord params A_M)).symm
  refine (CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ =>
    CloseTo.bind (CloseTo.refl _) fun _ _ => by
      simp only [niederreiterToMcElieceWord, ProbComp.eval_bind, ProbComp.eval_pure,
        eval_sampleList_bind, PMF.bind_bind, PMF.pure_bind]
      exact CloseTo.bind (closeTo_sampleGLBits_inv_two_pow (params.dim κ) κ).symm fun _ _ =>
        CloseTo.refl _).mono (by simp only [add_zero, zero_add, le_rfl])

/-- Constant all-zero guessing adversary wins against `mcElieceWordPKE` with probability
`(2⁻¹) ^ params.dim κ`, so `WordMcElieceOWCPA params` forces `Negligible (2⁻ᵏ)` automatically. -/
theorem negligible_inv_two_pow_dim_of_wordMcElieceOWCPA (params : WordCodeParams)
    (hM : WordMcElieceOWCPA params) :
    Negligible (fun κ => (2⁻¹ : ℝ≥0) ^ params.dim κ) := by
  let A₀ : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
    fun κ _ _ => pure (List.replicate (params.dim κ) false)
  have hA₀ : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A₀ κ pk ct) := by
    ppt
  have hcol : ∀ κ, (2⁻¹ : ℝ≥0) ^ params.dim κ ≤ mcElieceWordOWAdvantage params κ A₀ := by
    intro κ
    rw [← ENNReal.coe_le_coe]
    refine le_of_eq ?_
    rw [mcElieceWordOWAdvantage, PKE.owAdvantage, Experiment.succProbability, Game.succProbability,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ← PMF.toOuterMeasure_apply_singleton]
    simp only [PKE.owExperiment, mcElieceWordPKE, A₀, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleList_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply, ← vecToBits_zero,
      vecToBits_injective.eq_iff]
    have hinner (a : List Bool × List Bool) (m : Fin (params.dim κ) → ZMod 2) :
        (∑' c : List Bool, (ProbComp.eval (mcElieceWordEncrypt params κ a.1 (vecToBits m))) c *
          (PMF.pure (decide ((0 : Fin (params.dim κ) → ZMod 2) = m))).toOuterMeasure {true}) =
          (PMF.pure (decide ((0 : Fin (params.dim κ) → ZMod 2) = m))).toOuterMeasure {true} := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have h0 : (∑' m : Fin (params.dim κ) → ZMod 2,
        (PMF.uniformOfFintype (Fin (params.dim κ) → ZMod 2)) m *
          (PMF.pure (decide ((0 : Fin (params.dim κ) → ZMod 2) = m))).toOuterMeasure {true}) =
        (PMF.uniformOfFintype (Fin (params.dim κ) → ZMod 2)).toOuterMeasure {0} := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun m => ?_
      by_cases hm : m = 0 <;> simp [hm, eq_comm]
    rw [h0, uniformOfFintype_vec_zero]
    simp only [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  exact negligible_of_le (hM A₀ hA₀) hcol

/-- **Asymptotic Direction 1 (`Word McEliece OW-CPA → Word Niederreiter OW-CPA`):** holds
unconditionally for every `WordCodeParams`. -/
theorem wordNiederreiterOWCPA_of_wordMcElieceOWCPA (params : WordCodeParams)
    (hM : WordMcElieceOWCPA params) : WordNiederreiterOWCPA params := by
  intro A_N hA_N
  have hred := hM (mcElieceToNiederreiterWord params A_N)
    (isPPTOn_mcElieceToNiederreiterWord params hA_N)
  have h7 : Negligible (fun κ => (7 : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ κ) := by
    simpa only [one_div, inv_pow] using negligible_inv_two_pow.const_mul 7
  exact negligible_of_le (hred.add h7)
    (fun κ => owAdvantage_niederreiter_le_mcElieceWord params κ A_N)

/-- **Asymptotic Direction 2 (`Word Niederreiter OW-CPA → Word McEliece OW-CPA`):** holds
unconditionally for every `WordCodeParams`. -/
theorem wordMcElieceOWCPA_of_wordNiederreiterOWCPA (params : WordCodeParams)
    (hN : WordNiederreiterOWCPA params) : WordMcElieceOWCPA params := by
  intro A_M hA_M
  have hred := hN (niederreiterToMcElieceWord params A_M)
    (isPPTOn_niederreiterToMcElieceWord params hA_M)
  have h7 : Negligible (fun κ => (7 : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ κ) := by
    simpa only [one_div, inv_pow] using negligible_inv_two_pow.const_mul 7
  exact negligible_of_le (hred.add h7)
    (fun κ => owAdvantage_mcEliece_le_niederreiterWord params κ A_M)

/-- **Headline Equivalence:** word-level McEliece OW-CPA security holds if and only if
word-level Niederreiter OW-CPA security holds for every `WordCodeParams`. -/
theorem wordMcElieceOWCPA_iff_wordNiederreiterOWCPA (params : WordCodeParams) :
    WordMcElieceOWCPA params ↔ WordNiederreiterOWCPA params :=
  ⟨wordNiederreiterOWCPA_of_wordMcElieceOWCPA params,
    wordMcElieceOWCPA_of_wordNiederreiterOWCPA params⟩

end WordEquivalence

end Cslib.Crypto.Protocols.McEliece
