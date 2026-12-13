/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.OneWay
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Protocols.McEliece
public import CslibFrontier.Crypto.Protocols.McEliece.GF2LinAlg
import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite-Type McEliece & Niederreiter PKE and Exact OW-CPA Equivalence

Exact finite-type `Cslib.Crypto.PKE` instantiations of McEliece (1978) and Niederreiter (1986)
over a fixed binary `[n, k]` dual matrix pair `(G, H)` with bounded-weight error distributions,
together with the zero-loss, zero-error Li–Deng–Wang (1994) forward reductions in both directions
(`owAdvantage_finiteNiederreiter_le_mcElieceToNiederreiter` and
`owAdvantage_finiteNiederreiter_eq_mcEliece`). Key generation masks the fixed code `(G, H)` by
sampling `(S, P)` or `(M, P)` uniformly rather than sampling a fresh secret code per key.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.FiniteCode`: dual `[n, k]` binary code package `(G, H)`
  with `G * Hᵀ = 0`, `G.rank = k`, `H.rank = r`, `k + r = n`, and bounded-distance/syndrome
  decoders.
* `Cslib.Crypto.Protocols.McEliece.finiteMcEliecePKE`,
  `Cslib.Crypto.Protocols.McEliece.finiteNiederreiterPKE`: finite-type `PKE` schemes.
* `Cslib.Crypto.Protocols.McEliece.finiteMcElieceToNiederreiter`,
  `Cslib.Crypto.Protocols.McEliece.finiteNiederreiterToMcEliece`: explicit Li–Deng–Wang (1994)
  one-wayness reductions using `dualMatrixBits`, `rightInverseBits`, and `preimageBits`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.vecMul_injective_of_rank_eq`: full row rank over `ZMod 2`
  implies injectivity of `m ↦ m ᵥ* B`.
* `Cslib.Crypto.Protocols.McEliece.finiteMcEliecePKE_correct`,
  `Cslib.Crypto.Protocols.McEliece.finiteNiederreiterPKE_correct`: PKE completeness theorems.
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_finiteNiederreiter_le_mcElieceToNiederreiter`:
  zero-loss, zero-error forward reduction (`Adv_Niederreiter(A_N) ≤
  Adv_McEliece(finiteMcElieceToNiederreiter code A_N)`).
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_finiteNiederreiter_eq_mcEliece`:
  exact zero-loss, zero-error equality
  `Adv_Niederreiter(finiteNiederreiterToMcEliece code A_M) = Adv_McEliece(A_M)`.

## References

* `[LiDengWang1994]` Y.-X. Li, R. H. Deng, and X.-M. Wang, *On the Equivalence of McEliece's and
  Niederreiter's Public-Key Cryptosystems*, IEEE Transactions on Information Theory 40(1),
  pp. 271–273, 1994, doi:10.1109/18.272496 (bibliographic metadata verified; internal section and
  theorem locators unverified pending primary-text inspection). -/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Dual-code rank, row-space equivalence, and kernel representation -/

section DualCodeLinAlg

private noncomputable def rowMulSubmoduleMap {k r n : ℕ}
    (B : Matrix (Fin k) (Fin n) (ZMod 2)) (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (horth : B * A.transpose = 0) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] Cslib.Code.parityCheckCode A where
  toFun m := ⟨Matrix.vecMul m B, vecMul_mem_parityCheckCode horth m⟩
  map_add' m₁ m₂ := Subtype.ext (Matrix.add_vecMul B m₁ m₂)
  map_smul' a m := Subtype.ext (Matrix.smul_vecMul a m B)

/-- Full row rank over `ZMod 2` implies injectivity of left vector-matrix multiplication
`m ↦ m ᵥ* B`. -/
theorem vecMul_injective_of_rank_eq {k n : ℕ} {B : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hrank : B.rank = k) :
    Function.Injective (fun m : Fin k → ZMod 2 => Matrix.vecMul m B) := by
  have hcard : Fintype.card (Fin k) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i => B i)) := by
    rw [Fintype.card_fin, ← matrix_rank_eq_finrank_span_rows, hrank]
  have hli : LinearIndependent (ZMod 2) (fun i : Fin k => B i) :=
    linearIndependent_iff_card_eq_finrank_span.mpr hcard
  rw [Fintype.linearIndependent_iff] at hli
  intro m₁ m₂ h
  ext i
  have hdiff : Matrix.vecMul (fun j => m₁ j - m₂ j) B = 0 := by
    change Matrix.vecMul (m₁ - m₂) B = 0
    rw [Matrix.sub_vecMul, sub_eq_zero.mpr h]
  have hsum : ∑ j : Fin k, (m₁ j - m₂ j) • B j = 0 := by
    simpa [← Matrix.vecMul_eq_sum] using hdiff
  exact sub_eq_zero.mp (hli (fun j => m₁ j - m₂ j) hsum i)

private theorem rowMulSubmoduleMap_injective {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrank : B.rank = k) :
    Function.Injective (rowMulSubmoduleMap B A horth) :=
  fun _ _ h => vecMul_injective_of_rank_eq hrank (congrArg Subtype.val h)

private theorem rowMulSubmoduleMap_bijective {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k)
    (hrankA : A.rank = r) (hdim : k + r = n) :
    Function.Bijective (rowMulSubmoduleMap B A horth) := by
  have hinj := rowMulSubmoduleMap_injective horth hrankB
  have hfin_ker := Cslib.Code.finrank_parityCheckCode_add_rank A
  rw [hrankA, Fintype.card_fin] at hfin_ker
  have hfin_eq : Module.finrank (ZMod 2) (Fin k → ZMod 2) =
      Module.finrank (ZMod 2) (Cslib.Code.parityCheckCode A) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩

private noncomputable def rowMulEquivParityCheck {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k)
    (hrankA : A.rank = r) (hdim : k + r = n) :
    (Fin k → ZMod 2) ≃ₗ[ZMod 2] Cslib.Code.parityCheckCode A :=
  LinearEquiv.ofBijective (rowMulSubmoduleMap B A horth)
    (rowMulSubmoduleMap_bijective horth hrankB hrankA hdim)

private theorem exists_vecMul_eq_of_mem_parityCheckCode {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k) (hrankA : A.rank = r) (hdim : k + r = n)
    {w : Fin n → ZMod 2} (_hw : Matrix.mulVec A w = 0) :
    ∃ m : Fin k → ZMod 2, Matrix.vecMul m B = w := by
  let e := rowMulEquivParityCheck horth hrankB hrankA hdim
  have hw_mem : w ∈ Cslib.Code.parityCheckCode A := Cslib.Code.mem_parityCheckCode.mpr _hw
  refine ⟨e.symm ⟨w, hw_mem⟩, ?_⟩
  have happ := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw_mem⟩)
  exact happ

private theorem exists_gl_mul_eq_of_orth_rank {k r n : ℕ}
    {B₀ B₁ : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth₀ : B₀ * A.transpose = 0) (horth₁ : B₁ * A.transpose = 0)
    (hrank₀ : B₀.rank = k) (hrank₁ : B₁.rank = k) (hrankA : A.rank = r) (hdim : k + r = n) :
    ∃ Q : GL (Fin k) (ZMod 2), B₀ = Q.val * B₁ := by
  let e₀ := rowMulEquivParityCheck horth₀ hrank₀ hrankA hdim
  let e₁ := rowMulEquivParityCheck horth₁ hrank₁ hrankA hdim
  let eqv : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) := e₀.trans e₁.symm
  let Qmat : Matrix (Fin k) (Fin k) (ZMod 2) :=
    Matrix.of fun i j => eqv (Pi.single i 1) j
  have hQ_vec : ∀ m : Fin k → ZMod 2, Matrix.vecMul m Qmat = eqv m := by
    intro m
    have hm : m = ∑ i : Fin k, m i • Pi.single i 1 := by
      simpa using (Pi.basisFun (ZMod 2) (Fin k)).sum_equivFun m |>.symm
    ext j
    conv_rhs => rw [hm, map_sum]
    simp only [Matrix.vecMul, dotProduct, Qmat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_smul]
  have hQ_mul : Qmat * B₁ = B₀ := by
    ext i j
    have hrow := congrArg Subtype.val (e₁.apply_symm_apply (e₀ (Pi.single i 1)))
    have h1 := congrFun hrow j
    have heq : (e₁.symm (e₀ (Pi.single i 1))) = fun c => Qmat i c := rfl
    rw [heq] at h1
    simpa [rowMulEquivParityCheck, rowMulSubmoduleMap, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, e₀, e₁] using h1
  have hbij : Function.Injective Qmat.vecMulLinear := by
    have heqv_eq : Qmat.vecMulLinear = eqv.toLinearMap := by
      apply LinearMap.ext
      intro m
      ext j
      exact congrFun (hQ_vec m) j
    rw [heqv_eq]
    exact eqv.injective
  have hinj_mul : Function.Injective Qmat.transpose.mulVec := by
    intro x y hxy
    apply hbij
    ext j
    have hx := congrFun hxy j
    rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose] at hx
  have hunit_t : IsUnit Qmat.transpose := Matrix.mulVec_injective_iff_isUnit.mp hinj_mul
  have hunit : IsUnit Qmat := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      at hunit_t
  exact ⟨hunit.unit, hQ_mul.symm⟩

end DualCodeLinAlg

/-! ### 2. Finite McEliece & Niederreiter schemes and correctness -/

section Schemes

/-- Exact algebraic code package for finite-type McEliece (1978) and Niederreiter (1986). -/
structure FiniteCode (k r n : ℕ) where
  /-- Generator matrix `G : F₂^{k × n}`. -/
  G : Matrix (Fin k) (Fin n) (ZMod 2)
  /-- Parity-check matrix `H : F₂^{r × n}`. -/
  H : Matrix (Fin r) (Fin n) (ZMod 2)
  /-- Bounded error radius `t`. -/
  t : ℕ
  /-- Bounded-distance generator decoder up to weight `t`. -/
  decode : (Fin n → ZMod 2) → Option (Fin k → ZMod 2)
  /-- Bounded-weight syndrome decoder up to weight `t`. -/
  synDecode : (Fin r → ZMod 2) → Option (Fin n → ZMod 2)
  /-- Code duality `G * Hᵀ = 0`. -/
  orth : G * H.transpose = 0
  /-- Full row rank `G.rank = k`. -/
  rankG : G.rank = k
  /-- Full row rank `H.rank = r`. -/
  rankH : H.rank = r
  /-- Dimension identity `k + r = n`. -/
  dim_add : k + r = n
  /-- Correctness of `decode` up to weight `t`. -/
  hdec : IsBoundedDecoder G t decode
  /-- Correctness of `synDecode` up to weight `t`. -/
  hsyn : IsSyndromeDecoder H t synDecode

/-- Finite-type McEliece PKE scheme parameterized by a `FiniteCode` and an error distribution
`sampleErr : ProbComp (Fin n → ZMod 2)`. -/
@[expose] noncomputable def finiteMcEliecePKE {k r n : ℕ} (code : FiniteCode k r n)
    (sampleErr : ProbComp (Fin n → ZMod 2)) :
    PKE (Matrix (Fin k) (Fin n) (ZMod 2)) (GL (Fin k) (ZMod 2) × Equiv.Perm (Fin n))
      (Fin k → ZMod 2) (Fin n → ZMod 2) where
  keyGen := do
    let S ← ProbComp.uniform (GL (Fin k) (ZMod 2))
    let P ← ProbComp.uniform (Equiv.Perm (Fin n))
    return (mcEliecePubKey S.val code.G P, (S, P))
  encrypt G' m := do
    let e ← sampleErr
    return mcElieceEncrypt G' m e
  decrypt sk c := mcElieceDecrypt sk.1.val sk.2 code.decode c

/-- Finite-type Niederreiter PKE scheme parameterized by a `FiniteCode`, where plaintexts are
error words drawn from `sampleErr : ProbComp (Fin n → ZMod 2)`. -/
@[expose] noncomputable def finiteNiederreiterPKE {k r n : ℕ} (code : FiniteCode k r n) :
    PKE (Matrix (Fin r) (Fin n) (ZMod 2)) (GL (Fin r) (ZMod 2) × Equiv.Perm (Fin n))
      (Fin n → ZMod 2) (Fin r → ZMod 2) where
  keyGen := do
    let M ← ProbComp.uniform (GL (Fin r) (ZMod 2))
    let P ← ProbComp.uniform (Equiv.Perm (Fin n))
    return (niederreiterPubKey M.val code.H P, (M, P))
  encrypt H' e := pure (Cslib.Code.syndrome H' e)
  decrypt sk s := niederreiterDecrypt sk.1.val sk.2 code.synDecode s

/-- McEliece completeness whenever every error vector in `sampleErr.support` has Hamming weight
at most `code.t`. -/
theorem finiteMcEliecePKE_correct {k r n : ℕ} (code : FiniteCode k r n)
    (sampleErr : ProbComp (Fin n → ZMod 2))
    (hwt : ∀ e ∈ (ProbComp.eval sampleErr).support, hammingNorm e ≤ code.t) :
    (finiteMcEliecePKE code sampleErr).Correct := by
  rintro ⟨pk, ⟨S, P⟩⟩ hkey m c hc
  simp only [finiteMcEliecePKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey hc
  rcases hkey with ⟨S', _, P', _, hkey_eq⟩
  simp only [Prod.mk.injEq] at hkey_eq
  rcases hkey_eq with ⟨rfl, rfl, rfl⟩
  rcases hc with ⟨e, he, rfl⟩
  have hS : IsUnit S.val.det := (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
  exact mcElieceDecrypt_encrypt hS code.hdec (hwt e he)

/-- Niederreiter decryption correctness on every error vector of Hamming weight at most `code.t`. -/
theorem finiteNiederreiterPKE_correct {k r n : ℕ} (code : FiniteCode k r n)
    {keys : Matrix (Fin r) (Fin n) (ZMod 2) × (GL (Fin r) (ZMod 2) × Equiv.Perm (Fin n))}
    (hkey : keys ∈ (ProbComp.eval (finiteNiederreiterPKE code).keyGen).support)
    {e : Fin n → ZMod 2} (he : hammingNorm e ≤ code.t) :
    (finiteNiederreiterPKE code).decrypt keys.2 (Cslib.Code.syndrome keys.1 e) = some e := by
  rcases keys with ⟨pk, ⟨M, P⟩⟩
  simp only [finiteNiederreiterPKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
  rcases hkey with ⟨M', _, P', _, hkey_eq⟩
  simp only [Prod.mk.injEq] at hkey_eq
  rcases hkey_eq with ⟨rfl, rfl, rfl⟩
  have hM : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
  exact niederreiterDecrypt_isSyndromeDecoder hM code.hsyn e he

end Schemes

/-! ### 3. Zero-loss Li–Deng–Wang (1994) OW-CPA equivalence -/

section Reductions

/-- **McEliece-to-Niederreiter finite OW-CPA reduction:** given an adversary `A_N` inverting
Niederreiter syndromes, compute a canonical parity-check matrix `H₀` of `G'`, re-randomize it with
a fresh `M' ← GL_r(𝔽₂)`, run `A_N` on `(M' * H₀, (M' * H₀) *ᵥ y)`, check `H'' *ᵥ e' = s`, and
recover `m = (y - e') ᵥ* R₀` via a right inverse `R₀` of `G'` (returning `0` on invalid `e'`). -/
@[expose] noncomputable def finiteMcElieceToNiederreiter {k r n : ℕ} (code : FiniteCode k r n)
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2)) :
    Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ProbComp (Fin k → ZMod 2) :=
  fun G' y => do
    let M' ← ProbComp.uniform (GL (Fin r) (ZMod 2))
    let H₀ := matFromBits (n - k) n (dualMatrixBits k n (matToBits G'))
    let H'' : Matrix (Fin r) (Fin n) (ZMod 2) :=
      M'.val * Matrix.reindex (finCongr (by have := code.dim_add; omega : n - k = r))
        (Equiv.refl (Fin n)) H₀
    let s := Cslib.Code.syndrome H'' y
    let e' ← A_N H'' s
    let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
    if Cslib.Code.syndrome H'' e' = s then return Matrix.vecMul (y - e') R₀ else return 0

/-- **Niederreiter-to-McEliece finite OW-CPA reduction:** given an adversary `A_M` inverting
McEliece ciphertexts, compute a canonical dual generator matrix `G₀` of `H'`, randomize it with
`S' ← GL_k(𝔽₂)`, choose a syndrome preimage `c₀` with `H' *ᵥ c₀ = s`, shift by a fresh
`u ← Uniform(𝔽₂^k)`, run `A_M` on `(S' * G₀, u ᵥ* (S' * G₀) + c₀)`, and output `y - m' ᵥ* G''`. -/
@[expose] noncomputable def finiteNiederreiterToMcEliece {k r n : ℕ} (code : FiniteCode k r n)
    (A_M : Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ProbComp (Fin k → ZMod 2)) :
    Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2) :=
  fun H' s => do
    let S' ← ProbComp.uniform (GL (Fin k) (ZMod 2))
    let u ← ProbComp.uniform (Fin k → ZMod 2)
    let G₀ := matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))
    let G'' : Matrix (Fin k) (Fin n) (ZMod 2) :=
      S'.val * Matrix.reindex (finCongr (by have := code.dim_add; omega : n - r = k))
        (Equiv.refl (Fin n)) G₀
    let c₀ := vecFromBits n (preimageBits r n (matToBits H') (vecToBits s))
    let y := mcElieceEncrypt G'' u c₀
    let m' ← A_M G'' y
    return y - Matrix.vecMul m' G''

private theorem rank_mul_gl_perm {d n : ℕ} (A : Matrix (Fin d) (Fin n) (ZMod 2))
    (hrank : A.rank = d) (U : GL (Fin d) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (U.val * A * P.permMatrix (ZMod 2)).rank = d := by
  have hU := (Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit
  have hperm : P.permMatrix (ZMod 2) * (P.permMatrix (ZMod 2)).transpose = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hinv : U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2)) *
      (P.permMatrix (ZMod 2)).transpose = A := by
    calc U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2)) * (P.permMatrix (ZMod 2)).transpose
        = (U.val⁻¹ * U.val) * A * (P.permMatrix (ZMod 2) *
            (P.permMatrix (ZMod 2)).transpose) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [Matrix.nonsing_inv_mul _ hU, hperm, Matrix.one_mul, Matrix.mul_one]
  refine le_antisymm ((U.val * A * P.permMatrix (ZMod 2)).rank_le_card_height.trans (by simp)) ?_
  calc d = A.rank := hrank.symm
    _ = (U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2)) *
          (P.permMatrix (ZMod 2)).transpose).rank := by rw [hinv]
    _ ≤ (U.val⁻¹ * (U.val * A * P.permMatrix (ZMod 2))).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (U.val * A * P.permMatrix (ZMod 2)).rank := Matrix.rank_mul_le_right _ _

theorem rank_masked_generator {k r n : ℕ} (code : FiniteCode k r n)
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (mcEliecePubKey S.val code.G P).rank = k :=
  rank_mul_gl_perm code.G code.rankG S P

theorem rank_masked_parity {k r n : ℕ} (code : FiniteCode k r n)
    (M : GL (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (niederreiterPubKey M.val code.H P).rank = r :=
  rank_mul_gl_perm code.H code.rankH M P

private theorem canonicalDual_eq_gl_mul {a b n : ℕ} (hba : b + a = n)
    (M : Matrix (Fin a) (Fin n) (ZMod 2)) (N : Matrix (Fin b) (Fin n) (ZMod 2))
    (hrankN : N.rank = b) (hrankM : M.rank = a) (horth : M * N.transpose = 0) :
    ∃ Q : GL (Fin a) (ZMod 2),
      Matrix.reindex (finCongr (by omega : n - b = a)) (Equiv.refl (Fin n))
          (matFromBits (n - b) n (dualMatrixBits b n (matToBits N))) =
        Q.val * M := by
  have hdual := dualMatrixBits_spec (r := b) (c := n) (Mbits := matToBits N)
    (by simpa [matFromBits_matToBits] using hrankN)
  rw [matFromBits_matToBits] at hdual
  set D := Matrix.reindex (finCongr (by omega : n - b = a))
    (Equiv.refl (Fin n)) (matFromBits (n - b) n (dualMatrixBits b n (matToBits N)))
  have horth0 : D * N.transpose = 0 := by
    have ht := congrArg Matrix.transpose hdual.1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
    ext i j
    have hij := congrFun (congrFun ht ((finCongr (by omega : n - b = a)).symm i)) j
    simpa [D, Matrix.mul_apply] using hij
  have hrank0 : D.rank = a := by
    rw [Matrix.rank_reindex]
    exact hdual.2.trans (by omega)
  exact exists_gl_mul_eq_of_orth_rank horth0 horth hrank0 hrankM hrankN (by omega)

theorem canonicalDual_eq_gl_mul_maskedParity {k r n : ℕ} (code : FiniteCode k r n)
    (G' : Matrix (Fin k) (Fin n) (ZMod 2)) (P : Equiv.Perm (Fin n))
    (hrankG : G'.rank = k)
    (horthP : G' * (niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.H P).transpose =
      0) :
    ∃ Q : GL (Fin r) (ZMod 2),
      Matrix.reindex (finCongr (by have := code.dim_add; omega : n - k = r))
          (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G'))) =
        Q.val * niederreiterPubKey 1 code.H P := by
  have horth1 : niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.H P * G'.transpose =
      0 := by
    have ht := congrArg Matrix.transpose horthP
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
  exact canonicalDual_eq_gl_mul code.dim_add _ G' hrankG (rank_masked_parity code 1 P) horth1

private theorem tsum_uniform_comp {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α)
    (f : α → ℝ≥0∞) :
    (∑' x : α, (PMF.uniformOfFintype α) x * f (e x)) =
      ∑' y : α, (PMF.uniformOfFintype α) y * f y :=
  (tsum_congr fun _ => by simp [PMF.uniformOfFintype_apply]).trans
    (e.tsum_eq fun y => (PMF.uniformOfFintype α) y * f y)

private theorem tsum_decide_eq {α : Type*} [DecidableEq α] (p : PMF α) (u : α) :
    (∑' m', p m' * (PMF.pure (decide (m' = u))).toOuterMeasure {true}) =
      p.toOuterMeasure {u} := by
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun m' => by by_cases h : m' = u <;> simp [h]

private theorem eval_finiteMcElieceToNiederreiter_M'_sum_eq {k r n : ℕ}
    (code : FiniteCode k r n) (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n))
    (f : Matrix (Fin r) (Fin n) (ZMod 2) → ℝ≥0∞) :
    ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        f (M'.val * Matrix.reindex
          (finCongr (by have := code.dim_add; omega : n - k = r)) (Equiv.refl (Fin n))
          (matFromBits (n - k) n (dualMatrixBits k n
            (matToBits (mcEliecePubKey S.val code.G P))))) =
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        f (niederreiterPubKey M''.val code.H P) := by
  classical
  set G' := mcEliecePubKey S.val code.G P
  have horthP : G' * (niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.H P).transpose =
      0 := by
    simpa [G'] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val
      (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.G code.H P code.orth
  obtain ⟨Q, hQ⟩ := canonicalDual_eq_gl_mul_maskedParity code G' P
    (rank_masked_generator code S P) horthP
  have hmul_eq (M' : GL (Fin r) (ZMod 2)) :
      M'.val * Matrix.reindex (finCongr (by have := code.dim_add; omega : n - k = r))
        (Equiv.refl (Fin n)) (matFromBits (n - k) n (dualMatrixBits k n (matToBits G'))) =
        niederreiterPubKey (M' * Q).val code.H P := by
    rw [hQ, niederreiterPubKey, niederreiterPubKey, Matrix.one_mul]; simp [Matrix.mul_assoc]
  exact (tsum_congr fun M' => by rw [hmul_eq M']; rfl).trans
    (tsum_uniform_comp (Equiv.mulRight Q) fun M'' => f (niederreiterPubKey M''.val code.H P))

private noncomputable def mcElieceToNiederreiterInner {k r n : ℕ} (code : FiniteCode k r n)
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2))
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) (m : Fin k → ZMod 2)
    (e : Fin n → ZMod 2) (M' : GL (Fin r) (ZMod 2)) : ℝ≥0∞ :=
  let G' := mcEliecePubKey S.val code.G P
  let H'' := M'.val * Matrix.reindex
    (finCongr (by have := code.dim_add; omega : n - k = r)) (Equiv.refl (Fin n))
    (matFromBits (n - k) n (dualMatrixBits k n (matToBits G')))
  let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
  ∑' e' : Fin n → ZMod 2,
    (ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)))) e' *
      (ProbComp.eval (if Cslib.Code.syndrome H'' e' =
        Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
        then pure (Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀) else pure 0)).toOuterMeasure
          {m}

private theorem eval_finiteMcElieceToNiederreiter_inner_ge {k r n : ℕ}
    (code : FiniteCode k r n)
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2))
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) (m : Fin k → ZMod 2)
    (e : Fin n → ZMod 2) :
    ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        (ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
          (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure {e} ≤
      ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        mcElieceToNiederreiterInner code A_N S P m e M' := by
  classical
  set G' := mcEliecePubKey S.val code.G P
  set R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
  have hR : G' * R₀ = 1 := by
    simpa [R₀, matFromBits_matToBits] using rightInverseBits_spec (r := k) (c := n)
      (Mbits := matToBits G')
      (by simpa [matFromBits_matToBits] using rank_masked_generator code S P)
  let g : Matrix (Fin r) (Fin n) (ZMod 2) → ℝ≥0∞ := fun H'' =>
    ∑' e' : Fin n → ZMod 2,
      (ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)))) e' *
        (ProbComp.eval (if Cslib.Code.syndrome H'' e' =
          Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
          then pure (Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀) else pure 0)).toOuterMeasure
            {m}
  have hrhs : (∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        mcElieceToNiederreiterInner code A_N S P m e M') =
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        g (niederreiterPubKey M''.val code.H P) :=
    eval_finiteMcElieceToNiederreiter_M'_sum_eq code S P g
  rw [hrhs]
  refine tsum_le_tsum fun M'' => mul_le_mul_of_nonneg_left ?_ zero_le
  set H'' := niederreiterPubKey M''.val code.H P
  have hsyn := syndrome_mcElieceEncrypt (by
    simpa [G', H''] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val M''.val
      code.G code.H P code.orth) m e
  have hrec : Matrix.vecMul (mcElieceEncrypt G' m e - e) R₀ = m := by
    rw [mcElieceEncrypt, add_sub_cancel_right, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
  dsimp only [g]
  rw [hsyn, PMF.toOuterMeasure_apply_singleton]
  refine le_trans ?_ (le_tsum (f := _) e)
  simp [H'', hrec]

/-- **Forward finite reduction (`Niederreiter ≤ McEliece`):** for any finite Niederreiter
adversary `A_N`, `finiteMcElieceToNiederreiter code A_N` achieves at least as high an OW-CPA
advantage against `finiteMcEliecePKE` with zero multiplicative loss and zero additive error. -/
theorem owAdvantage_finiteNiederreiter_le_mcElieceToNiederreiter {k r n : ℕ}
    (code : FiniteCode k r n) (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2)) :
    PKE.owAdvantage (finiteNiederreiterPKE code) sampleErr A_N ≤
      PKE.owAdvantage (finiteMcEliecePKE code sampleErr)
        (ProbComp.uniform (Fin k → ZMod 2)) (finiteMcElieceToNiederreiter code A_N) := by
  classical
  rw [PKE.owAdvantage, PKE.owAdvantage, Experiment.succProbability, Experiment.succProbability,
    Game.succProbability, Game.succProbability, ← ENNReal.coe_le_coe,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  simp only [PKE.owExperiment, finiteMcEliecePKE, finiteMcElieceToNiederreiter,
    finiteNiederreiterPKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  simp_rw [tsum_decide_eq]
  calc
    _ = ∑' S : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S *
          ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
            ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
              ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
                ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
                  (ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
                    (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure
                      {e} := by
        symm
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        simp_rw [← ENNReal.tsum_mul_left]
        refine ((tsum_congr fun P => tsum_comm).trans tsum_comm).trans ?_
        exact tsum_congr fun M'' => tsum_congr fun P => tsum_congr fun e => by ac_rfl
    _ ≤ _ :=
        tsum_le_tsum fun S => mul_le_mul_of_nonneg_left
          (tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun m => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
                (eval_finiteMcElieceToNiederreiter_inner_ge code A_N S P m e)
                zero_le) zero_le) zero_le) zero_le

private theorem canonicalGen_eq_gl_mul_maskedGen {k r n : ℕ} (code : FiniteCode k r n)
    (H' : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Equiv.Perm (Fin n))
    (hrankH : H'.rank = r)
    (horthP : mcEliecePubKey (1 : Matrix (Fin k) (Fin k) (ZMod 2)) code.G P * H'.transpose = 0) :
    ∃ Q : GL (Fin k) (ZMod 2),
      Matrix.reindex (finCongr (by have := code.dim_add; omega : n - r = k))
          (Equiv.refl (Fin n)) (matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))) =
        Q.val * mcEliecePubKey 1 code.G P :=
  canonicalDual_eq_gl_mul (by have := code.dim_add; omega) _ H' hrankH
    (rank_masked_generator code 1 P) horthP

theorem canonicalGen_preimage_shift {k r n : ℕ} (code : FiniteCode k r n)
    (M : GL (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) (e : Fin n → ZMod 2) :
    ∃ Q : GL (Fin k) (ZMod 2), ∃ m₀ : Fin k → ZMod 2,
      (∀ S' : GL (Fin k) (ZMod 2),
        S'.val * Matrix.reindex
          (finCongr (by have := code.dim_add; omega : n - r = k)) (Equiv.refl (Fin n))
          (matFromBits (n - r) n (dualMatrixBits r n
            (matToBits (niederreiterPubKey M.val code.H P)))) =
          mcEliecePubKey (S' * Q).val code.G P) ∧
      (∀ (S' : GL (Fin k) (ZMod 2)) (u : Fin k → ZMod 2),
        mcElieceEncrypt (mcEliecePubKey (S' * Q).val code.G P) u
          (vecFromBits n (preimageBits r n (matToBits (niederreiterPubKey M.val code.H P))
            (vecToBits (Cslib.Code.syndrome (niederreiterPubKey M.val code.H P) e)))) =
          mcElieceEncrypt (mcEliecePubKey (S' * Q).val code.G P)
            (u + Matrix.vecMul m₀ (S' * Q).val⁻¹) e) := by
  set H' := niederreiterPubKey M.val code.H P
  have hrankH : H'.rank = r := rank_masked_parity code M P
  have horthP : mcEliecePubKey (1 : Matrix (Fin k) (Fin k) (ZMod 2)) code.G P * H'.transpose =
      0 := by
    simpa [H'] using mcEliecePubKey_mul_niederreiterPubKey_transpose
      (1 : Matrix (Fin k) (Fin k) (ZMod 2)) M.val code.G code.H P code.orth
  obtain ⟨Q, hQ⟩ := canonicalGen_eq_gl_mul_maskedGen code H' P hrankH horthP
  set c₀ := vecFromBits n (preimageBits r n (matToBits H')
    (vecToBits (Cslib.Code.syndrome H' e)))
  have hc₀_syn : Matrix.mulVec H' c₀ = Cslib.Code.syndrome H' e := by
    have hpre := preimageBits_spec (r := r) (c := n) (Mbits := matToBits H')
      (sbits := vecToBits (Cslib.Code.syndrome H' e))
      (by simpa [matFromBits_matToBits] using hrankH)
    simpa [c₀, matFromBits_matToBits, vecFromBits_vecToBits] using hpre
  have hdiff : Matrix.mulVec H' (e - c₀) = 0 := by
    rw [Matrix.mulVec_sub, hc₀_syn, Cslib.Code.syndrome_eq, sub_self]
  obtain ⟨m₀, hm₀⟩ := exists_vecMul_eq_of_mem_parityCheckCode horthP
    (rank_masked_generator code 1 P) hrankH code.dim_add hdiff
  refine ⟨Q, m₀, fun S' => ?_, fun S' u => ?_⟩
  · rw [hQ, mcEliecePubKey, mcEliecePubKey, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  · rw [mcElieceEncrypt, mcElieceEncrypt]
    have hsq : IsUnit (S' * Q).val.det :=
      (Matrix.isUnit_iff_isUnit_det (S' * Q).val).mp (S' * Q).isUnit
    have hmul_m0 : Matrix.vecMul (Matrix.vecMul m₀ (S' * Q).val⁻¹)
        (mcEliecePubKey (S' * Q).val code.G P) = Matrix.vecMul m₀
          (mcEliecePubKey 1 code.G P) := by
      rw [mcEliecePubKey, mcEliecePubKey, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsq, Matrix.one_mul]
    rw [Matrix.add_vecMul, hmul_m0, hm₀]
    ext i
    simp only [Pi.add_apply]
    have h2 : ∀ a b : ZMod 2, b = a - b + a := by decide
    simpa [Pi.sub_apply, add_assoc] using h2 (e i) (c₀ i)

private theorem eval_finiteNiederreiterToMcEliece_inner {k r n : ℕ} (code : FiniteCode k r n)
    (A_M : Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ProbComp (Fin k → ZMod 2))
    (M : GL (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) (e : Fin n → ZMod 2) :
    (ProbComp.eval (do
      let S' ← ProbComp.uniform (GL (Fin k) (ZMod 2))
      let u ← ProbComp.uniform (Fin k → ZMod 2)
      let H' := niederreiterPubKey M.val code.H P
      let G₀ := matFromBits (n - r) n (dualMatrixBits r n (matToBits H'))
      let G'' := S'.val * Matrix.reindex
        (finCongr (by have := code.dim_add; omega : n - r = k)) (Equiv.refl (Fin n)) G₀
      let c₀ := vecFromBits n (preimageBits r n (matToBits H')
        (vecToBits (Cslib.Code.syndrome H' e)))
      let y := mcElieceEncrypt G'' u c₀
      let m' ← A_M G'' y
      return decide (y - Matrix.vecMul m' G'' = e))).toOuterMeasure {true} =
    ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
      ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
        (ProbComp.eval (A_M (mcEliecePubKey S''.val code.G P)
          (mcElieceEncrypt (mcEliecePubKey S''.val code.G P) u' e))).toOuterMeasure {u'} := by
  classical
  obtain ⟨Q, m₀, hG, he⟩ := canonicalGen_preimage_shift code M P e
  have hdec (S'' : GL (Fin k) (ZMod 2)) (u' m' : Fin k → ZMod 2) :
      (mcElieceEncrypt (mcEliecePubKey S''.val code.G P) u' e -
        Matrix.vecMul m' (mcEliecePubKey S''.val code.G P) = e) ↔ m' = u' := by
    rw [mcElieceEncrypt, add_sub_right_comm, ← Matrix.sub_vecMul, add_eq_right]
    have hinj := vecMul_mcEliecePubKey_injective (vecMul_injective_of_rank_eq code.rankG)
      ((Matrix.isUnit_iff_isUnit_det S''.val).mp S''.isUnit) (P := P)
    exact ⟨fun h0 => (hinj (sub_eq_zero.mp (by simpa [Matrix.sub_vecMul] using h0))).symm,
      fun h => by subst h; simp⟩
  let body (S'' : GL (Fin k) (ZMod 2)) (u' : Fin k → ZMod 2) : ℝ≥0∞ :=
    (ProbComp.eval (A_M (mcEliecePubKey S''.val code.G P)
      (mcElieceEncrypt (mcEliecePubKey S''.val code.G P) u' e))).toOuterMeasure {u'}
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.toOuterMeasure_bind_apply]
  trans ∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' *
      ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
        body (S' * Q) (u + Matrix.vecMul m₀ (S' * Q).val⁻¹)
  · refine tsum_congr fun S' => congrArg _ (tsum_congr fun u => congrArg _ ?_)
    rw [hG S', he S' u]; simp_rw [hdec]; exact tsum_decide_eq _ _
  refine (tsum_uniform_comp (Equiv.mulRight Q) fun S'' =>
    ∑' u, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
      body S'' (u + Matrix.vecMul m₀ S''.val⁻¹)).trans ?_
  exact tsum_congr fun S'' => congrArg _
    (tsum_uniform_comp (Equiv.addRight (Matrix.vecMul m₀ S''.val⁻¹)) (body S''))

/-- **Exact two-way finite advantage equality (`Niederreiter ↔ McEliece` under
`finiteNiederreiterToMcEliece`):** the OW-CPA advantage against `finiteNiederreiterPKE` of
`finiteNiederreiterToMcEliece code A_M` equals the OW-CPA advantage of `A_M` against
`finiteMcEliecePKE`, with zero multiplicative loss and zero additive error. -/
theorem owAdvantage_finiteNiederreiter_eq_mcEliece {k r n : ℕ} (code : FiniteCode k r n)
    (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_M : Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ProbComp (Fin k → ZMod 2)) :
    PKE.owAdvantage (finiteNiederreiterPKE code) sampleErr
        (finiteNiederreiterToMcEliece code A_M) =
      PKE.owAdvantage (finiteMcEliecePKE code sampleErr)
        (ProbComp.uniform (Fin k → ZMod 2)) A_M := by
  refine ENNReal.coe_inj.mp ?_
  rw [PKE.owAdvantage, PKE.owAdvantage, Experiment.succProbability, Experiment.succProbability,
    Game.succProbability, Game.succProbability, ← PMF.toOuterMeasure_apply_singleton,
    ← PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  simp only [PKE.owExperiment, finiteNiederreiterPKE, finiteNiederreiterToMcEliece,
    finiteMcEliecePKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  have hlhs := fun M P e => by
    simpa only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply] using
      eval_finiteNiederreiterToMcEliece_inner code A_M M P e
  refine (tsum_congr fun M => congrArg _ (tsum_congr fun P => congrArg _
    (tsum_congr fun e => congrArg _ (hlhs M P e)))).trans ?_
  symm
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [tsum_decide_eq, ← ENNReal.tsum_mul_left]
  refine (tsum_congr fun S'' => tsum_congr fun P => tsum_comm).trans
    (tsum_comm.trans ((tsum_congr fun P => tsum_comm).trans ?_))
  exact tsum_congr fun P => tsum_congr fun e => tsum_congr fun S'' => tsum_congr fun u' => by
    ac_rfl

end Reductions

end Cslib.Crypto.Protocols.McEliece
