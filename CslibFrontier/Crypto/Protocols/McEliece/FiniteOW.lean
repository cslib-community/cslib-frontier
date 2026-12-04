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
over binary `[n, k]` dual matrix pairs `(G, H)` with bounded-weight error distributions, together
with the zero-loss, zero-error Li–Deng–Wang (1994) forward reductions in both directions
(`owAdvantage_finiteNiederreiter_le_mcElieceToNiederreiter` and
`owAdvantage_finiteNiederreiter_eq_mcEliece` /
`owAdvantage_finiteMcEliece_le_of_niederreiter_reduction`),
as well as the `+ (2⁻¹) ^ k` converse upper bound `owAdvantage_finiteMcEliece_le_niederreiter`.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.FiniteCode`: dual `[n, k]` binary code package `(G, H, R)`
  with `G * Hᵀ = 0`, `G * R = 1`, `G.rank = k`, `H.rank = r`, `k + r = n`, and decoders.
* `Cslib.Crypto.Protocols.McEliece.finiteMcEliecePKE`,
  `Cslib.Crypto.Protocols.McEliece.finiteNiederreiterPKE`: finite-type `PKE` schemes.
* `Cslib.Crypto.Protocols.McEliece.finiteMcElieceToNiederreiter`,
  `Cslib.Crypto.Protocols.McEliece.finiteNiederreiterToMcEliece`: explicit Li–Deng–Wang (1994)
  one-wayness reductions using `dualMatrixBits`, `rightInverseBits`, and `preimageBits`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.finiteMcEliecePKE_correct`,
  `Cslib.Crypto.Protocols.McEliece.finiteNiederreiterPKE_correct`: PKE completeness theorems.
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_finiteNiederreiter_le_mcElieceToNiederreiter`:
  zero-loss, zero-error forward reduction (`Adv_Niederreiter(A_N) ≤
  Adv_McEliece(finiteMcElieceToNiederreiter code A_N)`).
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_finiteMcEliece_le_niederreiter`: converse upper
  bound (`Adv_McEliece(finiteMcElieceToNiederreiter code A_N) ≤ Adv_Niederreiter(A_N) + 2⁻ᵏ`).
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_finiteNiederreiter_eq_mcEliece`,
  `Cslib.Crypto.Protocols.McEliece.owAdvantage_finiteMcEliece_le_of_niederreiter_reduction`,
  `Cslib.Crypto.Protocols.McEliece.owAdvantage_finiteNiederreiter_le_mcEliece`: exact zero-loss,
  zero-error equality `Adv_Niederreiter(finiteNiederreiterToMcEliece code A_M) = Adv_McEliece(A_M)`
  and both directed corollaries. -/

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

private theorem rowMulSubmoduleMap_injective {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrank : B.rank = k) :
    Function.Injective (rowMulSubmoduleMap B A horth) := by
  have hinj_vec : Function.Injective (fun m : Fin k → ZMod 2 => Matrix.vecMul m B) := by
    have hli : LinearIndependent (ZMod 2) (fun i : Fin k => B i) := by
      have hsp : B.rank =
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i => B i)) := by
        have heq : LinearMap.range B.transpose.mulVecLin =
            Submodule.span (ZMod 2) (Set.range (fun i => B i)) := by
          ext w
          rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
          simp_rw [Matrix.mulVecLin_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
            Matrix.vecMul_eq_sum]
        rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
        exact congrArg (fun S : Submodule (ZMod 2) (Fin n → ZMod 2) => Module.finrank (ZMod 2) S)
          heq
      have hcard : Fintype.card (Fin k) =
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i => B i)) := by
        rw [Fintype.card_fin, ← hsp, hrank]
      exact linearIndependent_iff_card_eq_finrank_span.mpr hcard
    rw [Fintype.linearIndependent_iff] at hli
    intro m₁ m₂ h
    ext i
    have hdiff : Matrix.vecMul (fun j => m₁ j - m₂ j) B = 0 := by
      have hm : (fun j => m₁ j - m₂ j) = m₁ - m₂ := rfl
      rw [hm, Matrix.sub_vecMul]
      exact sub_eq_zero.mpr h
    have hsum_zero : ∑ j : Fin k, (m₁ j - m₂ j) • B j = 0 := by
      simpa [← Matrix.vecMul_eq_sum] using hdiff
    exact sub_eq_zero.mp (hli (fun j => m₁ j - m₂ j) hsum_zero i)
  intro m₁ m₂ h
  exact hinj_vec (congrArg Subtype.val h)

private noncomputable def rowMulEquivParityCheck {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k)
    (hrankA : A.rank = r) (hdim : k + r = n) :
    (Fin k → ZMod 2) ≃ₗ[ZMod 2] Cslib.Code.parityCheckCode A := by
  have hinj := rowMulSubmoduleMap_injective horth hrankB
  have hfin_ker := Cslib.Code.finrank_parityCheckCode_add_rank A
  rw [hrankA, Fintype.card_fin] at hfin_ker
  have hfin_eq : Module.finrank (ZMod 2) (Fin k → ZMod 2) =
      Module.finrank (ZMod 2) (Cslib.Code.parityCheckCode A) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  exact LinearEquiv.ofBijective (rowMulSubmoduleMap B A horth)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩

theorem exists_vecMul_eq_of_mem_parityCheckCode {k r n : ℕ}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    (horth : B * A.transpose = 0) (hrankB : B.rank = k) (hrankA : A.rank = r) (hdim : k + r = n)
    {w : Fin n → ZMod 2} (_hw : Matrix.mulVec A w = 0) :
    ∃ m : Fin k → ZMod 2, Matrix.vecMul m B = w := by
  let e := rowMulEquivParityCheck horth hrankB hrankA hdim
  have hw_mem : w ∈ Cslib.Code.parityCheckCode A := Cslib.Code.mem_parityCheckCode.mpr _hw
  refine ⟨e.symm ⟨w, hw_mem⟩, ?_⟩
  have happ := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw_mem⟩)
  exact happ

theorem exists_gl_mul_eq_of_orth_rank {k r n : ℕ}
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
  /-- Right inverse `R : F₂^{n × k}` of `G`. -/
  R : Matrix (Fin n) (Fin k) (ZMod 2)
  /-- Bounded error radius `t`. -/
  t : ℕ
  /-- Bounded-distance generator decoder up to weight `t`. -/
  decode : (Fin n → ZMod 2) → Option (Fin k → ZMod 2)
  /-- Bounded-weight syndrome decoder up to weight `t`. -/
  synDecode : (Fin r → ZMod 2) → Option (Fin n → ZMod 2)
  /-- Code duality `G * Hᵀ = 0`. -/
  orth : G * H.transpose = 0
  /-- Right-inverse law `G * R = 1`. -/
  rightInv : G * R = 1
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

theorem rank_masked_generator {k r n : ℕ} (code : FiniteCode k r n)
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (mcEliecePubKey S.val code.G P).rank = k := by
  have hR : mcEliecePubKey S.val code.G P *
      ((P.permMatrix (ZMod 2)).transpose * code.R * S.val⁻¹) = 1 :=
    mcEliecePubKey_mul_rightInverse S.val code.G P code.R code.rightInv
      ((Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit)
  have hle : k ≤ (mcEliecePubKey S.val code.G P).rank := by
    have h1 := Matrix.rank_mul_le_left (mcEliecePubKey S.val code.G P)
      ((P.permMatrix (ZMod 2)).transpose * code.R * S.val⁻¹)
    rw [hR, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  exact le_antisymm ((mcEliecePubKey S.val code.G P).rank_le_card_height.trans (by simp)) hle

theorem rank_masked_parity {k r n : ℕ} (code : FiniteCode k r n)
    (M : GL (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    (niederreiterPubKey M.val code.H P).rank = r := by
  have h1 := Matrix.rank_le_card_height (niederreiterPubKey M.val code.H P)
  have hle : (niederreiterPubKey M.val code.H P).rank ≤ r := by simpa using h1
  have hge : r ≤ (niederreiterPubKey M.val code.H P).rank := by
    have hM := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
    have hperm_inv : P.permMatrix (ZMod 2) * (P.permMatrix (ZMod 2)).transpose = 1 := by
      ext i j
      simp [Matrix.mul_apply, Equiv.Perm.permMatrix, Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]
    have hinv : M.val⁻¹ * niederreiterPubKey M.val code.H P * (P.permMatrix (ZMod 2)).transpose =
        code.H := by
      rw [niederreiterPubKey]
      calc M.val⁻¹ * (M.val * code.H * P.permMatrix (ZMod 2)) * (P.permMatrix (ZMod 2)).transpose
          = (M.val⁻¹ * M.val) * code.H * (P.permMatrix (ZMod 2) *
              (P.permMatrix (ZMod 2)).transpose) := by
              simp only [Matrix.mul_assoc]
        _ = code.H := by
              rw [Matrix.nonsing_inv_mul _ hM, hperm_inv, Matrix.one_mul, Matrix.mul_one]
    calc r = code.H.rank := code.rankH.symm
      _ = (M.val⁻¹ * niederreiterPubKey M.val code.H P *
            (P.permMatrix (ZMod 2)).transpose).rank := by rw [hinv]
      _ ≤ (M.val⁻¹ * niederreiterPubKey M.val code.H P).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (niederreiterPubKey M.val code.H P).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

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

theorem recover_decide_le_of_syndrome {k r n : ℕ}
    {G' : Matrix (Fin k) (Fin n) (ZMod 2)} {R₀ : Matrix (Fin n) (Fin k) (ZMod 2)}
    {H'' : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hR : G' * R₀ = 1) (hGH : G' * H''.transpose = 0)
    (hrankG : G'.rank = k) (hrankH : H''.rank = r) (hdim : k + r = n)
    (e e' : Fin n → ZMod 2) :
    (PMF.uniformOfFintype (Fin k → ZMod 2)).toOuterMeasure
        {m | (if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
              then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m} ≤
      (if e' = e then 1 else 0) + (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  have hsyn_y (m : Fin k → ZMod 2) :
      Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e) = Cslib.Code.syndrome H'' e :=
    syndrome_mcElieceEncrypt hGH m e
  simp_rw [hsyn_y]
  by_cases hs : Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' e
  · have hm : ∃ Δm : Fin k → ZMod 2, Matrix.vecMul Δm G' = e - e' := by
      refine exists_vecMul_eq_of_mem_parityCheckCode hGH hrankG hrankH hdim ?_
      rw [Matrix.mulVec_sub, ← Cslib.Code.syndrome_eq, ← Cslib.Code.syndrome_eq, hs, sub_self]
    obtain ⟨Δm, hΔm⟩ := hm
    have hrec (m : Fin k → ZMod 2) :
        Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ = m + Δm := by
      have hvec : mcElieceEncrypt G' m e - e' = Matrix.vecMul (m + Δm) G' := by
        rw [mcElieceEncrypt, add_sub_assoc, ← hΔm, Matrix.add_vecMul]
      rw [hvec, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
    simp only [hs, ↓reduceIte, hrec]
    by_cases he : e' = e
    · subst he
      have huniv_le : (PMF.uniformOfFintype (Fin k → ZMod 2)).toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simp only [Set.indicator_univ]
        exact PMF.tsum_coe _
      exact ((PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans_eq huniv_le).trans (by simp)
    · have hΔ0 : Δm ≠ 0 := by
        intro h0
        rw [h0, Matrix.zero_vecMul, eq_comm, sub_eq_zero] at hΔm
        exact he hΔm.symm
      simp [hΔ0]
  · simp only [hs, ↓reduceIte]
    have he : e' ≠ e := fun heq => hs (by rw [heq])
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hcard : ({x : Fin k → ZMod 2 | x ∈ ({m | (0 : Fin k → ZMod 2) = m} : Set _)} :
        Finset _).card = 1 := by
      rw [Finset.card_eq_one]
      exact ⟨0, by ext m; simp [eq_comm]⟩
    rw [hcard, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_one, one_mul,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
    simp [he]

private theorem eval_finiteMcElieceToNiederreiter_swap_le {k r n : ℕ}
    (code : FiniteCode k r n)
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2))
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) (e : Fin n → ZMod 2)
    (M'' : GL (Fin r) (ZMod 2)) :
    ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
      ((ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
        (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P)
          (mcElieceEncrypt (mcEliecePubKey S.val code.G P) m e)))).bind
        (fun e' => PMF.pure (decide ((if Cslib.Code.syndrome
          (niederreiterPubKey M''.val code.H P) e' =
          Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P)
            (mcElieceEncrypt (mcEliecePubKey S.val code.G P) m e)
          then Matrix.vecMul (mcElieceEncrypt (mcEliecePubKey S.val code.G P) m e - e')
            (matFromBits n k (rightInverseBits k n (matToBits (mcEliecePubKey S.val code.G P))))
          else 0) = m)))).toOuterMeasure {true} ≤
    (ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
      (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure {e} +
      (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  set G' := mcEliecePubKey S.val code.G P
  set H'' := niederreiterPubKey M''.val code.H P
  set R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
  have hrankG : G'.rank = k := rank_masked_generator code S P
  have hR : G' * R₀ = 1 := by
    simpa [R₀, matFromBits_matToBits] using rightInverseBits_spec (r := k) (c := n)
      (Mbits := matToBits G') (by simpa [matFromBits_matToBits] using hrankG)
  have hGH : G' * H''.transpose = 0 := by
    simpa [G', H''] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val M''.val
      code.G code.H P code.orth
  have hsyn (m : Fin k → ZMod 2) :
      Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e) = Cslib.Code.syndrome H'' e :=
    syndrome_mcElieceEncrypt hGH m e
  simp only [G', H'', R₀, hsyn, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply,
    Set.mem_singleton_iff, decide_eq_true_eq]
  calc
    ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        ∑' e' : Fin n → ZMod 2,
          ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' e)) e' *
            (if (if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' e
              then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m
              then 1 else 0)
      = ∑' e' : Fin n → ZMod 2, ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' e)) e' *
          (PMF.uniformOfFintype (Fin k → ZMod 2)).toOuterMeasure
            {m | (if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
              then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m} := by
          simp_rw [hsyn, ← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun e' => ?_
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun m => ?_
          by_cases hm : (if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' e
              then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m
          · have hmem : m ∈ {m | (if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' e
                then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m} := hm
            simp only [hm, ↓reduceIte, mul_one, Set.indicator_of_mem hmem]
            exact mul_comm _ _
          · have hmem : m ∉ {m | (if Cslib.Code.syndrome H'' e' = Cslib.Code.syndrome H'' e
                then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m} := hm
            simp only [hm, ↓reduceIte, mul_zero, Set.indicator_of_notMem hmem]
    _ ≤ ∑' e' : Fin n → ZMod 2, ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' e)) e' *
          ((if e' = e then (1 : ℝ≥0∞) else 0) + (2⁻¹ : ℝ≥0∞) ^ k) := by
          refine tsum_le_tsum fun e' => mul_le_mul_of_nonneg_left ?_ zero_le
          exact recover_decide_le_of_syndrome hR hGH hrankG (rank_masked_parity code M'' P)
            code.dim_add e e'
    _ = (ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' e))).toOuterMeasure {e} +
          (2⁻¹ : ℝ≥0∞) ^ k := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right,
            PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun e' => ?_
          by_cases he : e' = e <;> simp [he]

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
    rw [hQ, niederreiterPubKey, niederreiterPubKey, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  have hunif : ∀ M' : GL (Fin r) (ZMod 2),
      (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' =
        (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) (M' * Q) := fun _ => by
    simp [PMF.uniformOfFintype_apply]
  trans ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) (M' * Q) *
      f (niederreiterPubKey (M' * Q).val code.H P)
  · exact tsum_congr fun M' => by rw [hunif M', hmul_eq M']
  · exact (Equiv.mulRight Q).tsum_eq fun M'' =>
      (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' * f (niederreiterPubKey M''.val code.H P)

private theorem eval_finiteMcElieceToNiederreiter_inner_le {k r n : ℕ}
    (code : FiniteCode k r n)
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2))
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) (e : Fin n → ZMod 2) :
    ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
      ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        (let G' := mcEliecePubKey S.val code.G P
         let H'' := M'.val * Matrix.reindex
           (finCongr (by have := code.dim_add; omega : n - k = r)) (Equiv.refl (Fin n))
           (matFromBits (n - k) n (dualMatrixBits k n (matToBits G')))
         let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
         (ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)))).bind
           (fun e' => PMF.pure (decide ((if Cslib.Code.syndrome H'' e' =
             Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
             then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m)))).toOuterMeasure
            {true} ≤
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        ((ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
          (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure {e} +
          (2⁻¹ : ℝ≥0∞) ^ k) := by
  classical
  set G' := mcEliecePubKey S.val code.G P
  set R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
  let inner : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin k → ZMod 2) → ℝ≥0∞ := fun H'' m =>
    (ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)))).bind
      (fun e' => PMF.pure (decide ((if Cslib.Code.syndrome H'' e' =
        Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
        then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m))) |>.toOuterMeasure
          {true}
  calc
    ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
        ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
          inner _ m
      = ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
          ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m * inner _ m := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          exact tsum_congr fun M' => tsum_congr fun m => mul_left_comm _ _ _
    _ = ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
          ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
            inner (niederreiterPubKey M''.val code.H P) m :=
          eval_finiteMcElieceToNiederreiter_M'_sum_eq code S P
            fun H'' => ∑' m, (PMF.uniformOfFintype (Fin k → ZMod 2)) m * inner H'' m
    _ ≤ _ := by
          refine tsum_le_tsum fun M'' => mul_le_mul_of_nonneg_left ?_ zero_le
          exact eval_finiteMcElieceToNiederreiter_swap_le code A_N S P e M''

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
      ∑' m' : Fin k → ZMod 2,
        (ProbComp.eval (if Cslib.Code.syndrome H'' e' =
          Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
          then pure (Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀) else pure 0)) m' *
          (PMF.pure (decide (m' = m))).toOuterMeasure {true}

private theorem mcElieceToNiederreiterInner_eq {k r n : ℕ} (code : FiniteCode k r n)
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2))
    (S : GL (Fin k) (ZMod 2)) (P : Equiv.Perm (Fin n)) (m : Fin k → ZMod 2)
    (e : Fin n → ZMod 2) (M' : GL (Fin r) (ZMod 2)) :
    mcElieceToNiederreiterInner code A_N S P m e M' =
      (let G' := mcEliecePubKey S.val code.G P
       let H'' := M'.val * Matrix.reindex
         (finCongr (by have := code.dim_add; omega : n - k = r)) (Equiv.refl (Fin n))
         (matFromBits (n - k) n (dualMatrixBits k n (matToBits G')))
       let R₀ := matFromBits n k (rightInverseBits k n (matToBits G'))
       ((ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)))).bind
         (fun e' => PMF.pure (decide ((if Cslib.Code.syndrome H'' e' =
           Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
           then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m))))).toOuterMeasure
           {true} := by
  dsimp only [mcElieceToNiederreiterInner]
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun e' => congrArg _ ?_
  split_ifs <;> simp [eq_comm]

private theorem owAdvantage_finiteMcEliece_outer_tsum_le {k r n : ℕ} (code : FiniteCode k r n)
    (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2)) :
    ∑' S : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S *
        ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
          ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
            ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
              ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
                mcElieceToNiederreiterInner code A_N S P m e M' ≤
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
          ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
            (ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
              (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure
                {e} + ((2⁻¹ : ℝ≥0) ^ k : ℝ≥0∞) := by
  classical
  have hinv : ((2⁻¹ : ℝ≥0) ^ k : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ k := by simp
  calc
    _ ≤ ∑' S : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S *
          ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
            ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
              ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
                ((ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
                  (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure
                    {e} + ((2⁻¹ : ℝ≥0) ^ k : ℝ≥0∞)) := by
          refine tsum_le_tsum fun S => mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) zero_le
          simp_rw [mcElieceToNiederreiterInner_eq, hinv]
          exact eval_finiteMcElieceToNiederreiter_inner_le code A_N S P e
    _ = _ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          congr 1
          simp_rw [← ENNReal.tsum_mul_left]
          refine ((tsum_congr fun P => tsum_comm).trans tsum_comm).trans ?_
          exact tsum_congr fun M'' => tsum_congr fun P => tsum_congr fun e => by ac_rfl

private theorem owExperiment_finiteMcElieceToNiederreiter_eq_tsum {k r n : ℕ}
    (code : FiniteCode k r n) (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2)) :
    (ProbComp.eval (PKE.owExperiment (finiteMcEliecePKE code sampleErr)
      (ProbComp.uniform (Fin k → ZMod 2)) (finiteMcElieceToNiederreiter code A_N))).toOuterMeasure
        {true} =
      ∑' S : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S *
        ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
          ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
            ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
              ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
                mcElieceToNiederreiterInner code A_N S P m e M' := by
  classical
  simp only [PKE.owExperiment, finiteMcEliecePKE, finiteMcElieceToNiederreiter,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  rfl

private theorem owExperiment_finiteNiederreiter_eq_tsum {k r n : ℕ}
    (code : FiniteCode k r n) (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2)) :
    (ProbComp.eval (PKE.owExperiment (finiteNiederreiterPKE code) sampleErr A_N)).toOuterMeasure
        {true} =
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
          ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
            (ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
              (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure
                {e} := by
  classical
  simp only [PKE.owExperiment, finiteNiederreiterPKE, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun M'' => congrArg _ (tsum_congr fun P => congrArg _
    (tsum_congr fun e => congrArg _ ?_))
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun e' => ?_
  by_cases he : e' = e <;> simp [he]

private theorem owAdvantage_finiteMcEliece_coe_le {k r n : ℕ} (code : FiniteCode k r n)
    (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2)) :
    (ProbComp.eval (PKE.owExperiment (finiteMcEliecePKE code sampleErr)
      (ProbComp.uniform (Fin k → ZMod 2))
      (finiteMcElieceToNiederreiter code A_N))).toOuterMeasure {true} ≤
      (ProbComp.eval (PKE.owExperiment (finiteNiederreiterPKE code)
        sampleErr A_N)).toOuterMeasure {true} + ((2⁻¹ : ℝ≥0) ^ k : ℝ≥0∞) := by
  classical
  rw [owExperiment_finiteMcElieceToNiederreiter_eq_tsum, owExperiment_finiteNiederreiter_eq_tsum]
  calc
    _ = ∑' S : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S *
          ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
            ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
              ∑' m : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) m *
                ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
                  mcElieceToNiederreiterInner code A_N S P m e M' := by
          refine tsum_congr fun S => congrArg _ (tsum_congr fun P => congrArg _ ?_)
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          exact tsum_congr fun e => tsum_congr fun m => tsum_congr fun M' => mul_left_comm _ _ _
    _ ≤ _ := owAdvantage_finiteMcEliece_outer_tsum_le code sampleErr A_N

/-- **Converse upper bound (`McEliece ≤ Niederreiter + 2⁻ᵏ`):** the OW-CPA advantage against
`finiteMcEliecePKE` of the reduction `finiteMcElieceToNiederreiter code A_N` is at most the OW-CPA
advantage of `A_N` against `finiteNiederreiterPKE` plus the `2⁻ᵏ` guessing floor. -/
theorem owAdvantage_finiteMcEliece_le_niederreiter {k r n : ℕ} (code : FiniteCode k r n)
    (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_N : Matrix (Fin r) (Fin n) (ZMod 2) → (Fin r → ZMod 2) → ProbComp (Fin n → ZMod 2)) :
    PKE.owAdvantage (finiteMcEliecePKE code sampleErr)
        (ProbComp.uniform (Fin k → ZMod 2)) (finiteMcElieceToNiederreiter code A_N) ≤
      PKE.owAdvantage (finiteNiederreiterPKE code) sampleErr A_N + (2⁻¹ : ℝ≥0) ^ k := by
  have hlhs_coe := owAdvantage_finiteMcEliece_coe_le code sampleErr A_N
  rw [PKE.owAdvantage, PKE.owAdvantage, Experiment.succProbability, Experiment.succProbability,
    Game.succProbability, Game.succProbability]
  refine ENNReal.coe_le_coe.mp ?_
  rw [ENNReal.coe_add, ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact hlhs_coe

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
  have hrankG : G'.rank = k := rank_masked_generator code S P
  have hR : G' * R₀ = 1 := by
    simpa [R₀, matFromBits_matToBits] using rightInverseBits_spec (r := k) (c := n)
      (Mbits := matToBits G') (by simpa [matFromBits_matToBits] using hrankG)
  let g : Matrix (Fin r) (Fin n) (ZMod 2) → ℝ≥0∞ := fun H'' =>
    (ProbComp.eval (A_N H'' (Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)))).bind
      (fun e' => PMF.pure (decide ((if Cslib.Code.syndrome H'' e' =
        Cslib.Code.syndrome H'' (mcElieceEncrypt G' m e)
        then Matrix.vecMul (mcElieceEncrypt G' m e - e') R₀ else 0) = m))) |>.toOuterMeasure
          {true}
  have hrhs : (∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        mcElieceToNiederreiterInner code A_N S P m e M') =
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
        g (niederreiterPubKey M''.val code.H P) := by
    have heq : (fun M' : GL (Fin r) (ZMod 2) => (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        mcElieceToNiederreiterInner code A_N S P m e M') = fun M' =>
        (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' * g _ :=
      funext fun M' => congrArg _ (mcElieceToNiederreiterInner_eq code A_N S P m e M')
    rw [heq]
    exact eval_finiteMcElieceToNiederreiter_M'_sum_eq code S P g
  rw [hrhs]
  refine tsum_le_tsum fun M'' => mul_le_mul_of_nonneg_left ?_ zero_le
  set H'' := niederreiterPubKey M''.val code.H P
  have hGH : G' * H''.transpose = 0 := by
    simpa [G', H''] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val M''.val
      code.G code.H P code.orth
  have hsyn := syndrome_mcElieceEncrypt hGH m e
  have hrec : Matrix.vecMul (mcElieceEncrypt G' m e - e) R₀ = m := by
    rw [mcElieceEncrypt, add_sub_cancel_right, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
  dsimp only [g]
  rw [hsyn, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine le_trans ?_ (le_tsum (f := _) e)
  simp [hrec]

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
  have hcoe : (ProbComp.eval (PKE.owExperiment (finiteNiederreiterPKE code)
      sampleErr A_N)).toOuterMeasure {true} ≤
      (ProbComp.eval (PKE.owExperiment (finiteMcEliecePKE code sampleErr)
        (ProbComp.uniform (Fin k → ZMod 2))
        (finiteMcElieceToNiederreiter code A_N))).toOuterMeasure {true} := by
    rw [owExperiment_finiteMcElieceToNiederreiter_eq_tsum, owExperiment_finiteNiederreiter_eq_tsum]
    calc
      ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
          ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
            ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
              (ProbComp.eval (A_N (niederreiterPubKey M''.val code.H P)
                (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P) e))).toOuterMeasure
                  {e}
        = ∑' S : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S *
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
      _ ≤ _ := by
            refine tsum_le_tsum fun S => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
                (tsum_le_tsum fun m => mul_le_mul_of_nonneg_left
                  (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
                    (eval_finiteMcElieceToNiederreiter_inner_ge code A_N S P m e)
                    zero_le) zero_le) zero_le) zero_le
  rw [PKE.owAdvantage, PKE.owAdvantage, Experiment.succProbability, Experiment.succProbability,
    Game.succProbability, Game.succProbability]
  refine ENNReal.coe_le_coe.mp ?_
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
    ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact hcoe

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

private theorem eval_finiteNiederreiterToMcEliece_change_S {k r n : ℕ} (code : FiniteCode k r n)
    (A_M : Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ProbComp (Fin k → ZMod 2))
    (M : GL (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) (e : Fin n → ZMod 2) :
    ∃ m₀ : Fin k → ZMod 2,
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
        ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
          (ProbComp.eval (A_M (mcEliecePubKey S''.val code.G P)
            (mcElieceEncrypt (mcEliecePubKey S''.val code.G P)
              (u + Matrix.vecMul m₀ S''.val⁻¹) e))).toOuterMeasure
            {m' | mcElieceEncrypt (mcEliecePubKey S''.val code.G P)
              (u + Matrix.vecMul m₀ S''.val⁻¹) e -
              Matrix.vecMul m' (mcEliecePubKey S''.val code.G P) = e} := by
  classical
  obtain ⟨Q, m₀, hG, he⟩ := canonicalGen_preimage_shift code M P e
  refine ⟨m₀, ?_⟩
  have hunifS : ∀ S' : GL (Fin k) (ZMod 2),
      (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' =
        (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) (S' * Q) := fun _ => by
    simp [PMF.uniformOfFintype_apply]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
    decide_eq_true_eq]
  trans ∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) (S' * Q) *
    ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
      (ProbComp.eval (A_M (mcEliecePubKey (S' * Q).val code.G P)
        (mcElieceEncrypt (mcEliecePubKey (S' * Q).val code.G P)
          (u + Matrix.vecMul m₀ (S' * Q).val⁻¹) e))).toOuterMeasure
        {m' | mcElieceEncrypt (mcEliecePubKey (S' * Q).val code.G P)
          (u + Matrix.vecMul m₀ (S' * Q).val⁻¹) e -
          Matrix.vecMul m' (mcEliecePubKey (S' * Q).val code.G P) = e}
  · refine tsum_congr fun S' => ?_
    rw [hunifS S']
    refine congrArg _ (tsum_congr fun u => congrArg _ ?_)
    rw [hG S', he S' u, PMF.toOuterMeasure_apply]
    refine tsum_congr fun m' => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hm : mcElieceEncrypt (mcEliecePubKey (S' * Q).val code.G P)
        (u + Matrix.vecMul m₀ (S' * Q).val⁻¹) e -
        Matrix.vecMul m' (mcEliecePubKey (S' * Q).val code.G P) = e
    · simp only [hm, ↓reduceIte, mul_one]
    · simp only [hm, ↓reduceIte, mul_zero]
  exact (Equiv.mulRight Q).tsum_eq fun S'' =>
    (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
      ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
        (ProbComp.eval (A_M (mcEliecePubKey S''.val code.G P)
          (mcElieceEncrypt (mcEliecePubKey S''.val code.G P)
            (u + Matrix.vecMul m₀ S''.val⁻¹) e))).toOuterMeasure
          {m' | mcElieceEncrypt (mcEliecePubKey S''.val code.G P)
            (u + Matrix.vecMul m₀ S''.val⁻¹) e -
            Matrix.vecMul m' (mcEliecePubKey S''.val code.G P) = e}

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
  obtain ⟨m₀, hshift⟩ := eval_finiteNiederreiterToMcEliece_change_S code A_M M P e
  have hG_inj : Function.Injective (fun v : Fin k → ZMod 2 => Matrix.vecMul v code.G) := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun u => Matrix.vecMul u code.R) hv
    simpa [Matrix.vecMul_vecMul, code.rightInv] using h1
  have hdec (S'' : GL (Fin k) (ZMod 2)) (u' m' : Fin k → ZMod 2) :
      (mcElieceEncrypt (mcEliecePubKey S''.val code.G P) u' e -
        Matrix.vecMul m' (mcEliecePubKey S''.val code.G P) = e) ↔ m' = u' := by
    rw [mcElieceEncrypt, add_sub_right_comm, ← Matrix.sub_vecMul, add_eq_right]
    have hinj := vecMul_mcEliecePubKey_injective hG_inj
      ((Matrix.isUnit_iff_isUnit_det S''.val).mp S''.isUnit) (P := P)
    exact ⟨fun h0 => (hinj (sub_eq_zero.mp (by simpa [Matrix.sub_vecMul] using h0))).symm,
      fun h => by subst h; simp⟩
  have hunifU : ∀ (S'' : GL (Fin k) (ZMod 2)) (u : Fin k → ZMod 2),
      (PMF.uniformOfFintype (Fin k → ZMod 2)) u =
        (PMF.uniformOfFintype (Fin k → ZMod 2)) (u + Matrix.vecMul m₀ S''.val⁻¹) := fun _ _ => by
    simp [PMF.uniformOfFintype_apply]
  refine hshift.trans (tsum_congr fun S'' => congrArg _ ?_)
  trans ∑' u : Fin k → ZMod 2,
      (PMF.uniformOfFintype (Fin k → ZMod 2)) (u + Matrix.vecMul m₀ S''.val⁻¹) *
        (ProbComp.eval (A_M (mcEliecePubKey S''.val code.G P)
          (mcElieceEncrypt (mcEliecePubKey S''.val code.G P)
            (u + Matrix.vecMul m₀ S''.val⁻¹) e))).toOuterMeasure
          {m' | mcElieceEncrypt (mcEliecePubKey S''.val code.G P)
            (u + Matrix.vecMul m₀ S''.val⁻¹) e -
            Matrix.vecMul m' (mcEliecePubKey S''.val code.G P) = e}
  · refine tsum_congr fun u => by rw [hunifU S'' u]
  refine ((Equiv.addRight (Matrix.vecMul m₀ S''.val⁻¹)).tsum_eq (fun u' =>
    (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
      (ProbComp.eval (A_M (mcEliecePubKey S''.val code.G P)
        (mcElieceEncrypt (mcEliecePubKey S''.val code.G P) u' e))).toOuterMeasure
        {m' | mcElieceEncrypt (mcEliecePubKey S''.val code.G P) u' e -
          Matrix.vecMul m' (mcEliecePubKey S''.val code.G P) = e})).trans
    (tsum_congr fun u' => congrArg _ ?_)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun m' => ?_
  by_cases hm' : m' = u'
  · subst hm'
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      (hdec S'' m' m').mpr rfl, ↓reduceIte]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff, hm',
      mt (hdec S'' u' m').mp hm', ↓reduceIte]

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
  have heq_coe : (PKE.owAdvantage (finiteNiederreiterPKE code) sampleErr
      (finiteNiederreiterToMcEliece code A_M) : ℝ≥0∞) =
      (PKE.owAdvantage (finiteMcEliecePKE code sampleErr)
        (ProbComp.uniform (Fin k → ZMod 2)) A_M : ℝ≥0∞) := by
    rw [PKE.owAdvantage, PKE.owAdvantage, Experiment.succProbability, Experiment.succProbability,
      Game.succProbability, Game.succProbability, ← PMF.toOuterMeasure_apply_singleton,
      ← PMF.toOuterMeasure_apply_singleton,
      ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    simp only [PKE.owExperiment, finiteNiederreiterPKE, finiteNiederreiterToMcEliece,
      finiteMcEliecePKE]
    conv_lhs =>
      rw [ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind,
        PMF.toOuterMeasure_bind_apply]
    trans ∑' M : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M *
        ∑' P : Equiv.Perm (Fin n), (PMF.uniformOfFintype (Equiv.Perm (Fin n))) P *
          ∑' e : Fin n → ZMod 2, (ProbComp.eval sampleErr) e *
            ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
              ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
                (ProbComp.eval (A_M (mcEliecePubKey S''.val code.G P)
                  (mcElieceEncrypt (mcEliecePubKey S''.val code.G P) u' e))).toOuterMeasure {u'}
    · refine tsum_congr fun M => congrArg _ ?_
      rw [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      simp only [ProbComp.eval_pure, PMF.pure_bind]
      rw [PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun P => congrArg _ ?_
      rw [ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun e => congrArg _ ?_
      simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] using
        eval_finiteNiederreiterToMcEliece_inner code A_M M P e
    symm
    have hm_collapse : ∀ {α : Type} [DecidableEq α] (p : PMF α) (u' : α),
        (∑' m', p m' * (PMF.pure (decide (m' = u'))).toOuterMeasure {true}) =
          p.toOuterMeasure {u'} := by
      intro _ _ p u'
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun m' => ?_
      by_cases hm' : m' = u' <;> simp [hm']
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hm_collapse]
    simp_rw [← ENNReal.tsum_mul_left]
    refine (tsum_congr fun S'' => tsum_congr fun P => tsum_comm).trans ?_
    refine tsum_comm.trans ((tsum_congr fun P => tsum_comm).trans ?_)
    exact tsum_congr fun P => tsum_congr fun e => tsum_congr fun S'' => tsum_congr fun u' => by
      ac_rfl
  exact ENNReal.coe_inj.mp heq_coe

/-- **Forward finite reduction (`McEliece ≤ Niederreiter`):** for any finite McEliece adversary
`A_M`, `finiteNiederreiterToMcEliece code A_M` achieves at least (in fact equal) OW-CPA advantage
against `finiteNiederreiterPKE` with zero multiplicative loss and zero additive error. -/
theorem owAdvantage_finiteMcEliece_le_of_niederreiter_reduction {k r n : ℕ}
    (code : FiniteCode k r n) (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_M : Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ProbComp (Fin k → ZMod 2)) :
    PKE.owAdvantage (finiteMcEliecePKE code sampleErr)
        (ProbComp.uniform (Fin k → ZMod 2)) A_M ≤
      PKE.owAdvantage (finiteNiederreiterPKE code) sampleErr
        (finiteNiederreiterToMcEliece code A_M) :=
  (owAdvantage_finiteNiederreiter_eq_mcEliece code sampleErr A_M).ge

/-- Converse inequality (`Niederreiter(finiteNiederreiterToMcEliece A_M) ≤ McEliece(A_M)`)
derived directly from `owAdvantage_finiteNiederreiter_eq_mcEliece`. -/
theorem owAdvantage_finiteNiederreiter_le_mcEliece {k r n : ℕ} (code : FiniteCode k r n)
    (sampleErr : ProbComp (Fin n → ZMod 2))
    (A_M : Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ProbComp (Fin k → ZMod 2)) :
    PKE.owAdvantage (finiteNiederreiterPKE code) sampleErr
        (finiteNiederreiterToMcEliece code A_M) ≤
      PKE.owAdvantage (finiteMcEliecePKE code sampleErr)
        (ProbComp.uniform (Fin k → ZMod 2)) A_M :=
  (owAdvantage_finiteNiederreiter_eq_mcEliece code sampleErr A_M).le

end Reductions

end Cslib.Crypto.Protocols.McEliece
