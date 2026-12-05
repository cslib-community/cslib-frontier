/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly
public import CslibFrontier.Crypto.Computational.SIS.Hermite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Distinct responses to the same ML-DSA challenge

Section 6.2.2 of [CRYSTALS-Dilithium v3.1][BaiEtAl2021Dilithium] treats the case where two
different responses to one challenge recover the same commitment. Subtracting the two
verification equations cancels the public-key term and produces a short nonzero vector in
the kernel of `[I | A]`. The two blocks have the joint bound of equation (8).

The second half of this module provides canonical binary encodings and total decoders for
`ResponsePair`, a total polynomial-time word-level computation `responseDifferenceWord` agreeing
with `ModuleSIS.encodeVec ∘ responseDifference` on arbitrary (including malformed) pair words, a
direct uniform strict-PPT certificate `isPPT_responseCollisionSolver` for `responseCollisionSolver`
over any polynomial-time parameter family `ResponseBindingFamily`, and the resulting asymptotic
Hermite normal form Module-SIS security step `negligible_responseCollisionGame_of_hermiteModuleSIS`
in the decoded-signature model.

## Main definitions

* `Cslib.Crypto.MLDSA.CompressedSignature.recover`, `Cslib.Crypto.MLDSA.responseDifference`:
  recovered high bits and the equation (8) integer kernel witness.
* `Cslib.Crypto.MLDSA.ResponsePair`, `Cslib.Crypto.MLDSA.responseCollisionGame`,
  `Cslib.Crypto.MLDSA.responseCollisionSolver`: the fixed-instance collision game and solver.
* `Cslib.Crypto.MLDSA.ResponsePair.encode`, `Cslib.Crypto.MLDSA.ResponsePair.decode`: canonical
  word encoding and total decoder for `ResponsePair`.
* `Cslib.Crypto.MLDSA.responseDifferenceWord`: total word-level equation (8) extractor.
* `Cslib.Crypto.MLDSA.ResponseBindingFamily`, `Cslib.Crypto.MLDSA.ResponseBindingFamily.IsPolyTime`,
  `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder`,
  `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder.IsPPT`,
  `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder.ofWord`: asymptotic parameter families,
  efficient schedules, and typed/word-level collision finders.

## Main results

* `Cslib.Crypto.MLDSA.isSolution_responseDifference`: distinct decoded responses with the same
  challenge and recovered commitment yield a Hermite Module-SIS solution at equation (8)'s radius.
* `Cslib.Crypto.MLDSA.succProbability_responseCollisionGame_le_hermite`: concrete MSIS bound.
* `Cslib.Crypto.MLDSA.responseDifferenceWord_eq`,
  `Cslib.Crypto.MLDSA.computableInPolyTime_responseDifferenceWord`: exactness and uniform
  polynomial-time certificate for `responseDifferenceWord`.
* `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder.isPPT_ofWord`: raw word-level strict-PPT
  finders induce strict-PPT typed finders via `ResponsePair.decode`.
* `Cslib.Crypto.MLDSA.isPPT_responseCollisionSolver`: direct uniform strict-PPT certificate for
  `responseCollisionSolver`.
* `Cslib.Crypto.MLDSA.negligible_responseCollisionGame_of_hermiteModuleSIS`: asymptotic same-
  challenge response-binding step under `HermiteModuleSIS`.

## References

* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium]
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature
  Scheme*][DucasEtAl2018]
-/

public section

namespace Cslib.Crypto.MLDSA

open Cslib.Probability

variable {P : Params}

/-- The high bits recovered by the compressed verifier from a decoded signature. -/
@[expose] def CompressedSignature.recover (σ : CompressedSignature P) (d : ℕ) (pk : PublicKey P) :
    Fin P.k → Fin P.n → ℤ :=
  fun i => useHintVec P.q P.γ₂ (σ.h i) (compressedVerifierCommitment P d pk σ.z σ.c i)

private def residual (d : ℕ) (pk : PublicKey P) (σ : CompressedSignature P) :
    Fin P.k → Fin P.n → ZMod P.q :=
  fun i j => hintResidual P.q P.γ₂ (σ.h i j) (compressedVerifierCommitment P d pk σ.z σ.c i j)

private def difference {a n q : ℕ} (x y : Fin a → Fin n → ZMod q) : Fin a → Fin n → ℤ :=
  fun i j => (x i j).valMinAbs - (y i j).valMinAbs

/-- Equation (8)'s integer witness, with the difference of the two hint residuals in the
identity block and the difference of the two responses in the matrix block. -/
def responseDifference (d : ℕ) (pk : PublicKey P) (σ σ' : CompressedSignature P) :
    Fin (P.k + P.ℓ) → Fin P.n → ℤ :=
  Fin.append (difference (residual d pk σ) (residual d pk σ')) (difference σ.z σ'.z)

/-- The same-challenge case of Dilithium v3.1 §6.2.2. Distinct decoded responses recovering
the same commitment yield an integer MSIS solution at the source radius. -/
theorem isSolution_responseDifference (hP : P.Valid) (hγq : 4 * P.γ₂ < P.q)
    (d : ℕ) (pk : PublicKey P) {σ σ' : CompressedSignature P} (hne : σ ≠ σ')
    (hc : σ.c = σ'.c) (hw : σ.recover d pk = σ'.recover d pk)
    (hz : ResponseShort P σ.z) (hz' : ResponseShort P σ'.z) :
    ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix pk.A)
      (max (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2)) (responseDifference d pk σ σ') := by
  let : NeZero P.q := ⟨by have := hP.one_lt_q; lia⟩
  let u := residual d pk σ
  let v := residual d pk σ'
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hzz : σ.z = σ'.z := funext fun i => funext fun j => ZMod.injective_valMinAbs <| by
      simpa [responseDifference, difference, sub_eq_zero] using
        congrFun (congrFun he (Fin.natAdd P.k i)) j
    refine hne (CompressedSignature.ext hzz (funext fun i => funext fun j => ?_) hc)
    apply useHint_injective hP.γ₂_pos hP.two_mul_γ₂_dvd hγq
      (compressedVerifierCommitment P d pk σ'.z σ'.c i j)
    simpa only [CompressedSignature.recover, useHintVec, hzz, hc] using
      congrFun (congrFun hw i) j
  · refine Fin.addCases (fun i j => ?_) (fun i j => ?_)
    · simp only [responseDifference, Fin.append_left, difference, residual]
      apply le_trans (abs_sub _ _)
      have h := abs_hintResidual_valMinAbs_le hP.γ₂_pos hP.two_mul_γ₂_dvd hγq
      have h₁ := h (σ.h i j) (compressedVerifierCommitment P d pk σ.z σ.c i j)
      have h₂ := h (σ'.h i j) (compressedVerifierCommitment P d pk σ'.z σ'.c i j)
      have hmax := Nat.le_max_right (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2)
      lia
    · simp only [responseDifference, Fin.append_right, difference]
      apply le_trans (abs_sub _ _)
      have h₁ := hz i j
      have h₂ := hz' i j
      have hmax := Nat.le_max_left (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2)
      lia
  · have hcast : (fun i j => ((responseDifference d pk σ σ' i j : ℤ) : ZMod P.q)) =
        Fin.append (u - v) (σ.z - σ'.z) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
        funext j <;> simp [responseDifference, difference, u, v]
    have hlinear : moduleSISMap pk.A (σ.z - σ'.z) =
        moduleSISMap pk.A σ.z - moduleSISMap pk.A σ'.z :=
      eq_sub_iff_add_eq.mpr (by rw [← moduleSISMap_add, sub_add_cancel])
    rw [hcast, ModuleSIS.moduleSISMap_hermiteMatrix, hlinear]
    funext i j
    have h := congrArg (fun w : Fin P.k → Fin P.n → ℤ =>
      ((w i j * (2 * P.γ₂ : ℕ) : ℤ) : ZMod P.q)) hw
    simp only [CompressedSignature.recover, useHintVec, useHint_mul_eq_add_hintResidual] at h
    simp only [u, v, residual, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    simp only [compressedVerifierCommitment, hc, Pi.sub_apply] at h ⊢
    linear_combination h

/-- A collision finder sees the public matrix and can choose the public vector along with
both decoded signatures. -/
structure ResponsePair (P : Params) where
  /-- Full vector from which the verifier computes the rounded public term. -/
  t : Fin P.k → Fin P.n → ZMod P.q
  /-- First decoded signature. -/
  first : CompressedSignature P
  /-- Second decoded signature. -/
  second : CompressedSignature P

variable (find : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q) → ProbComp (ResponsePair P))

/-- Draw a uniform matrix. The finder wins by returning distinct short responses to a common
challenge that recover the same commitment under its chosen public vector. -/
@[expose] noncomputable def responseCollisionGame [NeZero P.q] (d : ℕ) : Game := by
  classical
  exact (PMF.uniformOfFintype _).bind fun A => (find A).eval.map fun p =>
    let pk : PublicKey P := ⟨A, p.t⟩
    decide (p.first ≠ p.second ∧ p.first.c = p.second.c ∧
      p.first.recover d pk = p.second.recover d pk ∧ ResponseShort P p.first.z ∧
      ResponseShort P p.second.z)

/-- Run the finder once on the challenge matrix and return its response difference. -/
def responseCollisionSolver (d : ℕ)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) :
    ProbComp (Fin (P.k + P.ℓ) → Fin P.n → ℤ) :=
  (fun (p : ResponsePair P) => responseDifference d ⟨A, p.t⟩ p.first p.second) <$> find A

/-- Concrete MSIS bound for the same-challenge, same-commitment case of §6.2.2. -/
theorem succProbability_responseCollisionGame_le_hermite [NeZero P.q] (hP : P.Valid)
    (hγq : 4 * P.γ₂ < P.q) (d : ℕ) :
    (responseCollisionGame find d).succProbability ≤
      Game.succProbability (ModuleSIS.hermiteExperiment (max (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2))
        (responseCollisionSolver find d)).eval := by
  classical
  apply Game.succProbability_mono
  simp only [responseCollisionGame, ModuleSIS.hermiteExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform, responseCollisionSolver, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map]
  apply Probability.PMF.bind_apply_mono_on_support
  intro A _
  apply Probability.PMF.map_true_mono
  intro p _ hw
  simp only [decide_eq_true_eq] at hw ⊢
  obtain ⟨hne, hc, he, hz, hz'⟩ := hw
  exact isSolution_responseDifference hP hγq d ⟨A, p.t⟩ hne hc he hz hz'

/-! ### Word-level encodings, native extractor and asymptotic MSIS security -/

section WordLevel

open Turing.MultiTapeTM

private abbrev HintWord := List (List Bool)
private abbrev SigWord := List (List ℕ) × HintWord × List ℕ
private abbrev PairWord := List (List ℕ) × SigWord × SigWord

private abbrev encHintWord : HintWord ↪ List Bool :=
  encList (encList encBool)

private abbrev encSigWord : SigWord ↪ List Bool :=
  encProd encPolyVecResidues (encProd encHintWord (encList encNat))

private abbrev encPairWord : PairWord ↪ List Bool :=
  encProd encPolyVecResidues (encProd encSigWord encSigWord)

private def matRowsDecoder : Decoder encPolyVecResidues :=
  Decoder.list (Decoder.list Decoder.nat)

private def sigWordDecoder : Decoder encSigWord :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.pair (Decoder.list (Decoder.list Decoder.bool)) (Decoder.list Decoder.nat))

private def pairWordDecoder : Decoder encPairWord :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.pair sigWordDecoder sigWordDecoder)

private def boolVecList {k n : ℕ} (h : Fin k → Fin n → Bool) : HintWord :=
  List.ofFn fun i => List.ofFn fun j => h i j

private def decodePoly (n q : ℕ) (p : List ℕ) : Fin n → ZMod q :=
  fun j => (p.getD j.val 0 : ZMod q)

private def decodePolyVec (k n q : ℕ) (v : List (List ℕ)) : Fin k → Fin n → ZMod q :=
  fun i => decodePoly n q (v.getD i.val [])

private def decodeBoolVec (k n : ℕ) (v : HintWord) : Fin k → Fin n → Bool :=
  fun i j => (v.getD i.val []).getD j.val false

private def sigToWord {P : Params} (σ : CompressedSignature P) : SigWord :=
  (polyVecResidues σ.z, boolVecList σ.h, polyResidues σ.c)

private def decodeSig (P : Params) (s : SigWord) : CompressedSignature P :=
  let (z, h, c) := s
  ⟨decodePolyVec P.ℓ P.n P.q z, decodeBoolVec P.k P.n h, decodePoly P.n P.q c⟩

/-- Canonical binary encoding of a `ResponsePair`: the framed public-vector residue lists
`t` followed by the framed first and second `CompressedSignature` words, each encoding `(z, h, c)`
with `z` and `c` as framed binary canonical residues in `[0, q)` and `h` as a framed list of
framed Boolean lists. -/
def ResponsePair.encode {P : Params} (p : ResponsePair P) : List Bool :=
  encPairWord (polyVecResidues p.t, sigToWord p.first, sigToWord p.second)

/-- Total decoder for `ResponsePair.encode`: missing entries default to `0` (or `false`), excess
entries are ignored, and natural residues are reduced modulo `P.q`. -/
def ResponsePair.decode (P : Params) (w : List Bool) : ResponsePair P :=
  let (t, s₁, s₂) := pairWordDecoder.decode w
  ⟨decodePolyVec P.k P.n P.q t, decodeSig P s₁, decodeSig P s₂⟩

private theorem decodePoly_polyResidues {n q : ℕ} [NeZero q] (f : Fin n → ZMod q) :
    decodePoly n q (polyResidues f) = f := by
  funext j
  simp [decodePoly, polyResidues, List.getD_eq_getElem?_getD]

private theorem decodePolyVec_polyVecResidues {k n q : ℕ} [NeZero q]
    (v : Fin k → Fin n → ZMod q) :
    decodePolyVec k n q (polyVecResidues v) = v := by
  funext i
  simpa [decodePolyVec, polyVecResidues, List.getD_eq_getElem?_getD] using
    decodePoly_polyResidues (v i)

private theorem decodeBoolVec_boolVecList {k n : ℕ} (h : Fin k → Fin n → Bool) :
    decodeBoolVec k n (boolVecList h) = h := by
  funext i j
  simp [decodeBoolVec, boolVecList, List.getD_eq_getElem?_getD]

/-- Decoding inverts `ResponsePair.encode` for every nonzero modulus. -/
@[simp] theorem ResponsePair.decode_encode {P : Params} [NeZero P.q] (p : ResponsePair P) :
    ResponsePair.decode P (ResponsePair.encode p) = p := by
  cases p with
  | mk t f s =>
    cases f; cases s
    simp only [ResponsePair.decode, ResponsePair.encode, pairWordDecoder.decode_enc, decodeSig,
      sigToWord, decodePolyVec_polyVecResidues, decodeBoolVec_boolVecList, decodePoly_polyResidues]

/-- `ResponsePair.encode` is injective for every nonzero modulus. -/
theorem ResponsePair.encode_injective {P : Params} [NeZero P.q] :
    Function.Injective (ResponsePair.encode (P := P)) :=
  Function.LeftInverse.injective (ResponsePair.decode_encode (P := P))

/-! #### Native scalar and polynomial operations -/

private def valMinAbsNat (q r : ℕ) : ℤ :=
  let r' := r % q
  if r' ≤ q / 2 then (r' : ℤ) else (r' : ℤ) - (q : ℤ)

private def power2RoundHighRes (q d r : ℕ) : ℕ :=
  let r' := r % q
  let r₀ := valMinAbsNat (2 ^ min (q.size + 1) d) r'
  (((r' : ℤ) - r₀) % (q : ℤ)).toNat

private def decomposeNat (q γ₂ r : ℕ) : ℤ × ℤ :=
  let r' := r % q
  let α := 2 * γ₂
  let r₀ := valMinAbsNat α r'
  if (r' : ℤ) - r₀ = (q : ℤ) - 1 then (0, r₀ - 1)
  else (((((r' : ℤ) - r₀).toNat / α : ℕ) : ℤ), r₀)

private def useHintNat (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℤ :=
  let m := (q - 1) / (2 * γ₂)
  let p := decomposeNat q γ₂ r
  if h then
    (((if 0 < p.2 then p.1 + 1 else p.1 - 1) % (m : ℤ)).toNat : ℤ)
  else p.1

private def hintResidualCentered (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℤ :=
  valMinAbsNat q (((useHintNat q γ₂ h r * (2 * γ₂ : ℕ) - ((r % q : ℕ) : ℤ)) % (q : ℤ)).toNat)

private def padPoly (n q : ℕ) (p : List ℕ) : List ℕ :=
  (List.range n).map fun j => p.getD j 0 % q

private def padPolyVec (k n q : ℕ) (v : List (List ℕ)) : List (List ℕ) :=
  (List.range k).map fun i => padPoly n q (v.getD i [])

private def padBoolVec (k n : ℕ) (v : HintWord) : HintWord :=
  (List.range k).map fun i => (List.range n).map fun j => (v.getD i []).getD j false

private def normalizePairWord (n q k ℓ : ℕ) (w : List Bool) : List Bool :=
  let (t, (z₁, h₁, c₁), (z₂, h₂, c₂)) := pairWordDecoder.decode w
  encPairWord (padPolyVec k n q t,
    (padPolyVec ℓ n q z₁, padBoolVec k n h₁, padPoly n q c₁),
    (padPolyVec ℓ n q z₂, padBoolVec k n h₂, padPoly n q c₂))

private def sigResiduals (n q k ℓ γ₂ : ℕ) (aRows : List (List (List ℕ)))
    (tHigh : List (List ℕ)) (s : SigWord) : List (List ℤ) :=
  let (z, h, c) := s
  let z' := padPolyVec ℓ n q z
  let c' := padPoly n q c
  (List.range k).map fun i =>
    let r := subResidues q (negacyclicInnerResidues n q (aRows.getD i []) z')
      (negacyclicMulResidues n q c' (tHigh.getD i []))
    (List.range n).map fun j =>
      hintResidualCentered q γ₂ ((h.getD i []).getD j false) (r.getD j 0)

private def responseDifferenceFlat (n q k ℓ γ₂ d : ℕ) (aRows : List (List (List ℕ)))
    (pw : PairWord) : List ℤ :=
  let (t, s₁, s₂) := pw
  let tHigh := (List.range k).map fun i =>
    (List.range n).map fun j => power2RoundHighRes q d ((t.getD i []).getD j 0)
  let u := sigResiduals n q k ℓ γ₂ aRows tHigh s₁
  let v := sigResiduals n q k ℓ γ₂ aRows tHigh s₂
  let left := (List.range k).map fun i =>
    (List.range n).map fun j => (u.getD i []).getD j 0 - (v.getD i []).getD j 0
  let right := (List.range ℓ).map fun i =>
    (List.range n).map fun j =>
      valMinAbsNat q ((s₁.1.getD i []).getD j 0) - valMinAbsNat q ((s₂.1.getD i []).getD j 0)
  (left ++ right).flatten

/-- Total word-level equation (8) extractor: reads the expanded `k × ℓ` module matrix from
`matrixWord` and the pair `(t, σ, σ')` from `pairWord` via total decoders, and writes the
`ModuleSIS.encodeVec` representation of `responseDifference`. -/
def responseDifferenceWord (n q k ℓ γ₂ d : ℕ) (matrixWord pairWord : List Bool) : List Bool :=
  let aRows := ModuleLWE.entryResidues k ℓ n (matRowsDecoder.decode matrixWord)
  encList encIntBin (responseDifferenceFlat n q k ℓ γ₂ d aRows (pairWordDecoder.decode pairWord))

/-! #### Exact agreement with typed `responseDifference` -/

private theorem valMinAbsNat_eq {q : ℕ} [NeZero q] (r : ℕ) :
    valMinAbsNat q r = (r : ZMod q).valMinAbs := by
  rw [valMinAbsNat, ZMod.valMinAbs_def_pos, ZMod.val_natCast]

private theorem valMinAbs_pow_min {q d r : ℕ} (hr : r < q) :
    ((r : ℤ) : ZMod (2 ^ min (q.size + 1) d)).valMinAbs = ((r : ℤ) : ZMod (2 ^ d)).valMinAbs := by
  rcases le_total d (q.size + 1) with hle | hge
  · rw [min_eq_right hle]
  · rw [min_eq_left hge]
    have hpow : q < 2 ^ q.size := Nat.lt_size_self q
    have hhalf (m : ℕ) (hm : q.size + 1 ≤ m) : r ≤ 2 ^ m / 2 := by
      have hle' : 2 ^ q.size ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      omega
    have hlt (m : ℕ) (hm : q.size + 1 ≤ m) : r < 2 ^ m := by
      have hpos : 0 < 2 ^ (m - 1) := by positivity
      have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      have := hhalf m hm; omega
    have eval (m : ℕ) (hm : q.size + 1 ≤ m) : ((r : ℤ) : ZMod (2 ^ m)).valMinAbs = (r : ℤ) := by
      let : NeZero (2 ^ m) := ⟨by positivity⟩
      rw [Int.cast_natCast, ← valMinAbsNat_eq]
      dsimp only [valMinAbsNat]
      rw [Nat.mod_eq_of_lt (hlt m hm), ite_eq_left (hhalf m hm)]
    rw [eval (q.size + 1) le_rfl, eval d hge]

private theorem power2RoundHighRes_eq {q : ℕ} [NeZero q] (d r : ℕ) :
    power2RoundHighRes q d r =
      ((((power2Round q d (r : ZMod q)).1 * (2 ^ d : ℕ) : ℤ) : ZMod q)).val := by
  let : NeZero (2 ^ min (q.size + 1) d) := ⟨by positivity⟩
  have hval : (r : ZMod q).val = r % q := ZMod.val_natCast q r
  have hlt : r % q < q := Nat.mod_lt r (NeZero.pos q)
  have hr₀ : valMinAbsNat (2 ^ min (q.size + 1) d) (r % q) =
      (power2Round q d (r : ZMod q)).2 := by
    rw [valMinAbsNat_eq, ← Int.cast_natCast, valMinAbs_pow_min hlt, ← hval]; rfl
  have hrec := power2Round_high_mul_add_low (d := d) (r : ZMod q)
  dsimp only [power2RoundHighRes]
  rw [hr₀, ← hval]
  have hsub : ((r : ZMod q).val : ℤ) - (power2Round q d (r : ZMod q)).2 =
      (power2Round q d (r : ZMod q)).1 * (2 ^ d : ℕ) := by omega
  rw [hsub, ← ZMod.val_intCast, Int.toNat_natCast]

private theorem decomposeNat_eq {q γ₂ : ℕ} (hγ : 0 < γ₂) (r : ℕ) :
    decomposeNat q γ₂ r = decompose q γ₂ (r : ZMod q) := by
  let : NeZero (2 * γ₂) := ⟨by omega⟩
  have hval : (r : ZMod q).val = r % q := ZMod.val_natCast q r
  have hr₀ : valMinAbsNat (2 * γ₂) (r % q) = (((r : ZMod q).val : ℤ) : ZMod (2 * γ₂)).valMinAbs :=
    by rw [valMinAbsNat_eq, Int.cast_natCast, hval]
  have hnonneg : 0 ≤ ((r % q : ℕ) : ℤ) - valMinAbsNat (2 * γ₂) (r % q) := by
    dsimp only [valMinAbsNat]
    have hlt := Nat.mod_lt (r % q) (by omega : 0 < 2 * γ₂)
    by_cases hsmall : r % q ≤ γ₂
    · have hmod : r % q % (2 * γ₂) = r % q := Nat.mod_eq_of_lt (by omega)
      rw [hmod, ite_eq_left (by omega)]; omega
    · split_ifs <;> omega
  dsimp only [decomposeNat, decompose]
  rw [hr₀, hval]
  split_ifs with hw
  · rfl
  · congr 1
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (by rw [← hval, ← hr₀, hval]; exact hnonneg)]

private theorem useHintNat_eq {q γ₂ : ℕ} (hγ : 0 < γ₂) (hγq : 4 * γ₂ < q)
    (h : Bool) (r : ℕ) :
    useHintNat q γ₂ h r = useHint q γ₂ h (r : ZMod q) := by
  have hm : (0 : ℤ) < ((q - 1) / (2 * γ₂) : ℕ) := by
    exact_mod_cast Nat.div_pos (by omega) (by omega)
  cases h <;> simp only [useHintNat, useHint, decomposeNat_eq hγ, highBits, lowBits,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : 0 < (decompose q γ₂ (r : ZMod q)).2 <;>
    simp only [hpos, ↓reduceIte] <;>
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')

private theorem hintResidualCentered_eq {q γ₂ : ℕ} [NeZero q] (hγ : 0 < γ₂) (hγq : 4 * γ₂ < q)
    (h : Bool) (r : ℕ) :
    hintResidualCentered q γ₂ h r = (hintResidual q γ₂ h (r : ZMod q)).valMinAbs := by
  rw [hintResidualCentered, useHintNat_eq hγ hγq, valMinAbsNat_eq]
  congr 1
  have hcast :
      (((useHint q γ₂ h (r : ZMod q) * (2 * γ₂ : ℕ) - ((r % q : ℕ) : ℤ)) % (q : ℤ)).toNat :
        ZMod q) =
      (((useHint q γ₂ h (r : ZMod q) * (2 * γ₂ : ℕ) - ((r % q : ℕ) : ℤ)) : ℤ) : ZMod q) := by
    rw [← ZMod.val_intCast, Int.toNat_natCast, ZMod.natCast_zmod_val]
  rw [hcast, hintResidual, Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod]

private theorem padPoly_eq_polyResidues {n q : ℕ} (p : List ℕ) :
    padPoly n q p = polyResidues (decodePoly n q p) := by
  refine List.ext_getElem (by simp [padPoly, polyResidues]) fun j h₁ _ => ?_
  simp [padPoly, polyResidues, decodePoly, ZMod.val_natCast]

private theorem padPolyVec_eq_polyVecResidues {k n q : ℕ} (v : List (List ℕ)) :
    padPolyVec k n q v = polyVecResidues (decodePolyVec k n q v) := by
  refine List.ext_getElem (by simp [padPolyVec, polyVecResidues]) fun i h₁ _ => ?_
  simpa [padPolyVec, polyVecResidues, decodePolyVec] using padPoly_eq_polyResidues (v.getD i [])

private theorem padBoolVec_eq_boolVecList (k n : ℕ) (v : HintWord) :
    padBoolVec k n v = boolVecList (decodeBoolVec k n v) := by
  refine List.ext_getElem (by simp [padBoolVec, boolVecList]) fun i h₁ _ =>
    List.ext_getElem (by simp [padBoolVec, boolVecList]) fun j h₃ _ => ?_
  simp [padBoolVec, boolVecList, decodeBoolVec]

private theorem normalizePairWord_eq {P : Params} (w : List Bool) :
    normalizePairWord P.n P.q P.k P.ℓ w = ResponsePair.encode (ResponsePair.decode P w) := by
  simp only [normalizePairWord, ResponsePair.encode, ResponsePair.decode, decodeSig, sigToWord,
    padPolyVec_eq_polyVecResidues, padBoolVec_eq_boolVecList, padPoly_eq_polyResidues]

private theorem list_ofFn_flattenPolyVec {m n : ℕ} (z : Fin m → Fin n → ℤ) :
    List.ofFn (flattenPolyVec z) =
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => z i j).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← ih (fun i => z i.succ)]
    refine List.ext_getElem (by simp [Nat.succ_mul, Nat.add_comm]) fun k hk _ => ?_
    have hkn : k < (m + 1) * n := by simpa using hk
    rw [List.getElem_ofFn]
    by_cases h : k < n
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
      have hp : (⟨k, hkn⟩ : Fin ((m + 1) * n)) = finProdFinEquiv (0, ⟨k, h⟩) :=
        Fin.ext (by simp [finProdFinEquiv_apply_val])
      rw [hp, flattenPolyVec_apply]
    · have h' : k - n < m * n := by
        rw [Nat.succ_mul] at hkn; omega
      rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      let p := finProdFinEquiv.symm ⟨k - n, h'⟩
      have hp : (⟨k, hkn⟩ : Fin ((m + 1) * n)) = finProdFinEquiv (p.1.succ, p.2) := by
        apply Fin.ext
        have heq : (finProdFinEquiv p).val = k - n := by
          simp only [p, Equiv.apply_symm_apply]
        simp only [finProdFinEquiv_apply_val, Fin.val_succ] at heq ⊢
        lia
      rw [hp, flattenPolyVec_apply]
      simp only [List.length_ofFn]
      rfl

private theorem sigResiduals_eq {P : Params} (hP : P.Valid) (hγq : 4 * P.γ₂ < P.q) (d : ℕ)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) (t : List (List ℕ)) (s : SigWord) :
    let : NeZero P.q := ⟨by have := hP.one_lt_q; omega⟩
    let pk : PublicKey P := ⟨A, decodePolyVec P.k P.n P.q t⟩
    let tHigh := (List.range P.k).map fun i =>
      (List.range P.n).map fun j => power2RoundHighRes P.q d ((t.getD i []).getD j 0)
    sigResiduals P.n P.q P.k P.ℓ P.γ₂ (List.ofFn fun i => polyVecResidues (A i)) tHigh s =
      List.ofFn fun i : Fin P.k => List.ofFn fun j : Fin P.n =>
        (residual d pk (decodeSig P s) i j).valMinAbs := by
  let : NeZero P.q := ⟨by have := hP.one_lt_q; omega⟩
  let pk : PublicKey P := ⟨A, decodePolyVec P.k P.n P.q t⟩
  rcases s with ⟨z, h, c⟩
  refine List.ext_getElem (by simp [sigResiduals]) fun i hi _ => ?_
  have hik : i < P.k := by simpa [sigResiduals] using hi
  have ht : ((List.range P.k).map fun i' => (List.range P.n).map fun j =>
      power2RoundHighRes P.q d ((t.getD i' []).getD j 0)).getD i [] =
      polyResidues (publicKeyHighTerm P d pk ⟨i, hik⟩) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hik]
    refine List.ext_getElem (by simp [polyResidues]) fun j hj _ => ?_
    simp [polyResidues, publicKeyHighTerm, power2RoundVec, pk, decodePolyVec, decodePoly,
      power2RoundHighRes_eq]
  have hr : subResidues P.q
      (negacyclicInnerResidues P.n P.q ((List.ofFn fun i' => polyVecResidues (A i')).getD i [])
        (padPolyVec P.ℓ P.n P.q z))
      (negacyclicMulResidues P.n P.q (padPoly P.n P.q c)
        (((List.range P.k).map fun i' => (List.range P.n).map fun j =>
          power2RoundHighRes P.q d ((t.getD i' []).getD j 0)).getD i [])) =
      polyResidues (compressedVerifierCommitment P d pk (decodePolyVec P.ℓ P.n P.q z)
        (decodePoly P.n P.q c) ⟨i, hik⟩) := by
    rw [ht, padPolyVec_eq_polyVecResidues, padPoly_eq_polyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hik, Option.getD_some,
      negacyclicInnerResidues_polyVecResidues]
    simpa [polyResidues, compressedVerifierCommitment, moduleSISMap, innerPoly] using
      (congrArg (subResidues P.q _)
        (negacyclicMulResidues_ofFn (NeZero.pos P.q) (decodePoly P.n P.q c)
          (publicKeyHighTerm P d pk ⟨i, hik⟩))).trans (subResidues_polyResidues _ _)
  refine List.ext_getElem (by simp [sigResiduals]) fun j hj _ => ?_
  have hjn : j < P.n := by simpa [sigResiduals] using hj
  simp only [sigResiduals, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [hr]
  simp [polyResidues, List.getD_eq_getElem?_getD, hjn, hintResidualCentered_eq hP.γ₂_pos hγq,
    residual, decodeSig, decodeBoolVec, pk]

/-- On every canonical module-matrix encoding `ModuleSIS.encodeMatrix A` and every raw bitstring
`pairWord` (including malformed words), `responseDifferenceWord` produces the exact
`ModuleSIS.encodeVec` encoding of `responseDifference` on `ResponsePair.decode P pairWord`. -/
theorem responseDifferenceWord_eq {P : Params} (hP : P.Valid) (hγq : 4 * P.γ₂ < P.q) (d : ℕ)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) (pairWord : List Bool) :
    responseDifferenceWord P.n P.q P.k P.ℓ P.γ₂ d (ModuleSIS.encodeMatrix A) pairWord =
      ModuleSIS.encodeVec (responseDifference d ⟨A, (ResponsePair.decode P pairWord).t⟩
        (ResponsePair.decode P pairWord).first (ResponsePair.decode P pairWord).second) := by
  let : NeZero P.q := ⟨by have := hP.one_lt_q; omega⟩
  rw [responseDifferenceWord, matRowsDecoder, ModuleLWE.entryResidues_encodeMatrix,
    ModuleSIS.encodeVec, SIS.encodeVec, list_ofFn_flattenPolyVec]
  refine congrArg (encList encIntBin) ?_
  rcases hdec : pairWordDecoder.decode pairWord with ⟨t, ⟨z₁, h₁, c₁⟩, ⟨z₂, h₂, c₂⟩⟩
  have hdp : ResponsePair.decode P pairWord =
      ⟨decodePolyVec P.k P.n P.q t, decodeSig P (z₁, h₁, c₁), decodeSig P (z₂, h₂, c₂)⟩ := by
    simp [ResponsePair.decode, hdec]
  rw [hdp]
  have hu := sigResiduals_eq hP hγq d A t (z₁, h₁, c₁)
  have hv := sigResiduals_eq hP hγq d A t (z₂, h₂, c₂)
  dsimp only [responseDifferenceFlat]
  rw [hu, hv]
  clear hu hv
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi _ => ?_)
  have hlt : i < P.k + P.ℓ := by simpa using hi
  by_cases hik : i < P.k
  · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]
    have hfi : (⟨i, hlt⟩ : Fin (P.k + P.ℓ)) = Fin.castAdd P.ℓ ⟨i, hik⟩ := rfl
    rw [hfi]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjn : j < P.n := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, responseDifference,
      Fin.append_left, difference, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hik, hjn,
      dite_true, Option.getD_some]
  · have hiℓ : i - P.k < P.ℓ := by omega
    rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    have hfi : (⟨i, hlt⟩ : Fin (P.k + P.ℓ)) = Fin.natAdd P.k ⟨i - P.k, hiℓ⟩ :=
      Fin.ext (by simp; omega)
    rw [hfi]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjn : j < P.n := by simpa using hj
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, responseDifference, Fin.append_right, difference, decodeSig,
      decodePolyVec, decodePoly, valMinAbsNat_eq]

/-! #### Polynomial-time certificates -/

private theorem cpt_gridGetD {α β : Type} {input : α ↪ List Bool} {enc : β ↪ List Bool}
    {g : α → List (List β)} (hg : ComputableInPolyTime g input (encList (encList enc))) (d : β) :
    ComputableInPolyTime (fun p : (α × ℕ) × ℕ => ((g p.1.1).getD p.1.2 []).getD p.2 d)
      (encProd (encProd input encUnary) encUnary) enc :=
  ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput
      (hg.comp ((ComputableInPolyTime.fst input encUnary).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.snd input encUnary).comp (ComputableInPolyTime.fst _ _)) [])
    (ComputableInPolyTime.snd _ _) d

private theorem cpt_gridMap {α β : Type} {input : α ↪ List Bool} {enc : β ↪ List Bool}
    {r c : α → ℕ} {f : (α × ℕ) × ℕ → β}
    (hr : ComputableInPolyTime r input encUnary) (hc : ComputableInPolyTime c input encUnary)
    (hf : ComputableInPolyTime f (encProd (encProd input encUnary) encUnary) enc) :
    ComputableInPolyTime
      (fun x => (List.range (r x)).map fun i => (List.range (c x)).map fun j => f ((x, i), j))
      input (encList (encList enc)) :=
  ComputableInPolyTime.mapWithInput (f := fun x i => (List.range (c x)).map fun j => f ((x, i), j))
    (ComputableInPolyTime.range.comp hr)
    (ComputableInPolyTime.mapWithInput (f := fun p j => f (p, j))
      (ComputableInPolyTime.range.comp (hc.comp (ComputableInPolyTime.fst input encUnary))) hf)

private theorem cpt_valMinAbsNat {α : Type} {input : α ↪ List Bool} {q r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => valMinAbsNat (q x) (r x)) input encIntBin := by
  have hr' : ComputableInPolyTime (fun x => r x % q x) input encNat :=
    ComputableInPolyTime.binary_mod' hr hq
  have hhalf : ComputableInPolyTime (fun x => q x / 2) input encNat :=
    ComputableInPolyTime.binary_div' hq (ComputableInPolyTime.const 2)
  have hcond : ComputableInPolyTime (fun x => decide (r x % q x ≤ q x / 2)) input encBool :=
    ComputableInPolyTime.binary_le' hr' hhalf
  have hleft : ComputableInPolyTime (fun x => (r x % q x : ℤ)) input encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hr'
  have hright : ComputableInPolyTime (fun x => (r x % q x : ℤ) - (q x : ℤ)) input encIntBin :=
    ComputableInPolyTime.intBin_sub' hleft (ComputableInPolyTime.intBin_natCast.comp hq)
  exact (hcond.ite' hleft hright).of_enc_eq fun x => congrArg encIntBin (by simp [valMinAbsNat])

private theorem cpt_power2RoundHighRes {α : Type} {input : α ↪ List Bool} {q d r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hd : ComputableInPolyTime d input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => power2RoundHighRes (q x) (d x) (r x)) input encNat := by
  have hr' := ComputableInPolyTime.binary_mod' hr hq
  have hcap : ComputableInPolyTime (fun x => (q x).size + 1) input encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq)
      (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime (fun x => 2 ^ min ((q x).size + 1) (d x)) input encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.binary_min_unary' hcap hd)
  have hr₀ := cpt_valMinAbsNat hpow hr'
  exact ComputableInPolyTime.intBin_emodNat'
    (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_natCast.comp hr') hr₀) hq

private theorem cpt_decomposeNat {α : Type} {input : α ↪ List Bool} {q γ₂ r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => decomposeNat (q x) (γ₂ x) (r x)) input
      (encProd encIntBin encIntBin) := by
  have hr' := ComputableInPolyTime.binary_mod' hr hq
  have hα := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hγ₂
  have hr₀ := cpt_valMinAbsNat hα hr'
  have hdiff := ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_natCast.comp hr') hr₀
  have hq1 := ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_natCast.comp hq)
    (ComputableInPolyTime.const (encOut := encIntBin) 1)
  have hcond : ComputableInPolyTime
      (fun x => decide (((r x % q x : ℕ) : ℤ) - valMinAbsNat (2 * γ₂ x) (r x % q x) =
        (q x : ℤ) - 1)) input encBool :=
    (ComputableInPolyTime.intBin_isZero.comp (ComputableInPolyTime.intBin_sub' hdiff hq1)).of_enc_eq
      fun x => by simp [sub_eq_zero]
  have hwrap : ComputableInPolyTime
      (fun x => ((0 : ℤ), valMinAbsNat (2 * γ₂ x) (r x % q x) - 1)) input
      (encProd encIntBin encIntBin) :=
    (ComputableInPolyTime.const (encOut := encIntBin) 0).prod
      (ComputableInPolyTime.intBin_sub' hr₀ (ComputableInPolyTime.const (encOut := encIntBin) 1))
  have hquot := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.binary_div' (ComputableInPolyTime.intBin_toNat.comp hdiff) hα)
  exact (hcond.ite' hwrap (hquot.prod hr₀)).of_enc_eq fun x =>
    congrArg (encProd encIntBin encIntBin) (by simp [decomposeNat])

private theorem cpt_hintResidualCentered {α : Type} {input : α ↪ List Bool} {q γ₂ r : α → ℕ}
    {h : α → Bool} (hq : ComputableInPolyTime q input encNat)
    (hγ₂ : ComputableInPolyTime γ₂ input encNat) (hh : ComputableInPolyTime h input encBool)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => hintResidualCentered (q x) (γ₂ x) (h x) (r x)) input
      encIntBin := by
  have hα := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hγ₂
  have hm := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.const 1)) hα
  have hdec := cpt_decomposeNat hq hγ₂ hr
  have hd1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp hdec
  have hd2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp hdec
  have hshift := (ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const 0) hd2).ite'
    (ComputableInPolyTime.intBin_add' hd1 (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.intBin_sub' hd1 (ComputableInPolyTime.const 1))
  have hmod := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.intBin_emodNat' hshift hm)
  have huse : ComputableInPolyTime (fun x => useHintNat (q x) (γ₂ x) (h x) (r x)) input
      encIntBin :=
    (hh.ite' hmod hd1).of_enc_eq fun x => congrArg encIntBin (by simp [useHintNat])
  have hnum := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_mul' huse (ComputableInPolyTime.intBin_natCast.comp hα))
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_mod' hr hq))
  exact cpt_valMinAbsNat hq (ComputableInPolyTime.intBin_emodNat' hnum hq)

private theorem cpt_padPoly {α : Type} {input : α ↪ List Bool} {n q : α → ℕ} {p : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hp : ComputableInPolyTime p input (encList encNat)) :
    ComputableInPolyTime (fun x => padPoly (n x) (q x) (p x)) input (encList encNat) :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.listGetDWithInput (hp.comp (by fun_prop)) (by fun_prop) 0)
      (hq.comp (by fun_prop)))

private theorem cpt_padPolyVec {α : Type} {input : α ↪ List Bool} {k n q : α → ℕ}
    {v : α → List (List ℕ)} (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hv : ComputableInPolyTime v input encPolyVecResidues) :
    ComputableInPolyTime (fun x => padPolyVec (k x) (n x) (q x) (v x)) input encPolyVecResidues :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk)
    (cpt_padPoly (hn.comp (by fun_prop)) (hq.comp (by fun_prop))
      (ComputableInPolyTime.listGetDWithInput (hv.comp (by fun_prop)) (by fun_prop) []))

private theorem cpt_padBoolVec {α : Type} {input : α ↪ List Bool} {k n : α → ℕ}
    {v : α → HintWord} (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hv : ComputableInPolyTime v input encHintWord) :
    ComputableInPolyTime (fun x => padBoolVec (k x) (n x) (v x)) input encHintWord :=
  cpt_gridMap hk hn (cpt_gridGetD hv false)

private theorem cpt_sigResiduals {α : Type} {input : α ↪ List Bool} {n q k ℓ γ₂ : α → ℕ}
    {aRows : α → List (List (List ℕ))} {tHigh : α → List (List ℕ)} {s : α → SigWord}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hk : ComputableInPolyTime k input encUnary) (hℓ : ComputableInPolyTime ℓ input encUnary)
    (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (ha : ComputableInPolyTime aRows input (encList encPolyVecResidues))
    (ht : ComputableInPolyTime tHigh input encPolyVecResidues)
    (hs : ComputableInPolyTime s input encSigWord) :
    ComputableInPolyTime
      (fun x => sigResiduals (n x) (q x) (k x) (ℓ x) (γ₂ x) (aRows x) (tHigh x) (s x))
      input (encList (encList encIntBin)) := by
  let p1 := ComputableInPolyTime.fst input encUnary
  let p2 := ComputableInPolyTime.snd input encUnary
  let q1 := ComputableInPolyTime.fst (encProd input encUnary) encUnary
  let q2 := ComputableInPolyTime.snd (encProd input encUnary) encUnary
  have hz : ComputableInPolyTime (fun x => (s x).1) input encPolyVecResidues :=
    (ComputableInPolyTime.fst _ _).comp hs
  have hh : ComputableInPolyTime (fun x => (s x).2.1) input encHintWord :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs)
  have hc : ComputableInPolyTime (fun x => (s x).2.2) input (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs)
  have hmul := Cslib.computableInPolyTime_negacyclicMulResidues.comp
    (((hn.comp p1).prod (hq.comp p1)).prod
      (((cpt_padPoly hn hq hc).comp p1).prod
        (ComputableInPolyTime.listGetDWithInput (ht.comp p1) p2 [])))
  have hinner := ComputableInPolyTime.negacyclicInnerResidues (hn.comp p1) (hq.comp p1)
    (ComputableInPolyTime.listGetDWithInput (ha.comp p1) p2 [])
    ((cpt_padPolyVec hℓ hn hq hz).comp p1)
  have hr := ComputableInPolyTime.subResidues (hq.comp p1) hinner hmul
  simp only [Function.comp_def] at hr
  have hcoeff := cpt_hintResidualCentered (hq.comp (p1.comp q1)) (hγ₂.comp (p1.comp q1))
    (cpt_gridGetD hh false) (ComputableInPolyTime.listGetDWithInput (hr.comp q1) q2 0)
  simp only [Function.comp_def] at hcoeff
  exact cpt_gridMap hk hn hcoeff

private theorem cpt_matDiff {α : Type} {input : α ↪ List Bool} {k n : α → ℕ}
    {u v : α → List (List ℤ)} (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hu : ComputableInPolyTime u input (encList (encList encIntBin)))
    (hv : ComputableInPolyTime v input (encList (encList encIntBin))) :
    ComputableInPolyTime (fun x => (List.range (k x)).map fun i =>
      (List.range (n x)).map fun j => ((u x).getD i []).getD j 0 - ((v x).getD i []).getD j 0)
      input (encList (encList encIntBin)) :=
  cpt_gridMap hk hn (ComputableInPolyTime.intBin_sub' (cpt_gridGetD hu 0) (cpt_gridGetD hv 0))

/-- `responseDifferenceWord` is uniformly computable in polynomial time with unary dimensions
`(n, k, ℓ)` and binary arithmetic parameters `(q, γ₂, d)`. -/
theorem computableInPolyTime_responseDifferenceWord {α : Type} {input : α ↪ List Bool}
    {n q k ℓ γ₂ d : α → ℕ} {matrixWord pairWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hk : ComputableInPolyTime k input encUnary) (hℓ : ComputableInPolyTime ℓ input encUnary)
    (hγ₂ : ComputableInPolyTime γ₂ input encNat) (hd : ComputableInPolyTime d input encNat)
    (hmat : ComputableInPolyTime matrixWord input encBits)
    (hpair : ComputableInPolyTime pairWord input encBits) :
    ComputableInPolyTime
      (fun x => responseDifferenceWord (n x) (q x) (k x) (ℓ x) (γ₂ x) (d x)
        (matrixWord x) (pairWord x))
      input encBits := by
  let q1 := (ComputableInPolyTime.fst input encUnary).comp
    (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
  have ha := ComputableInPolyTime.entryResidues hk hℓ hn
    (matRowsDecoder.computableInPolyTime.comp hmat)
  have hpw := pairWordDecoder.computableInPolyTime.comp hpair
  have ht : ComputableInPolyTime (fun x => (pairWordDecoder.decode (pairWord x)).1) input
      encPolyVecResidues := (ComputableInPolyTime.fst _ _).comp hpw
  have hs₁ : ComputableInPolyTime (fun x => (pairWordDecoder.decode (pairWord x)).2.1) input
      encSigWord := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hpw)
  have hs₂ : ComputableInPolyTime (fun x => (pairWordDecoder.decode (pairWord x)).2.2) input
      encSigWord := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpw)
  have htCell := cpt_power2RoundHighRes (hq.comp q1) (hd.comp q1) (cpt_gridGetD ht 0)
  simp only [Function.comp_def] at htCell
  have htHigh := cpt_gridMap hk hn htCell
  have hleft := cpt_matDiff hk hn
    (cpt_sigResiduals hn hq hk hℓ hγ₂ ha htHigh hs₁)
    (cpt_sigResiduals hn hq hk hℓ hγ₂ ha htHigh hs₂)
  have hzCell {s : α → SigWord} (hs : ComputableInPolyTime s input encSigWord) :=
    cpt_valMinAbsNat (hq.comp q1) (cpt_gridGetD ((ComputableInPolyTime.fst _ _).comp hs) 0)
  have hrCell := ComputableInPolyTime.intBin_sub' (hzCell hs₁) (hzCell hs₂)
  simp only [Function.comp_def] at hrCell
  have hright := cpt_gridMap hℓ hn hrCell
  have hflat := (ComputableInPolyTime.flatten encIntBin).comp
    ((ComputableInPolyTime.listAppend (encList encIntBin)).comp (hleft.prod hright))
  simp only [Function.comp_def] at hflat
  exact hflat.encoding_comp.of_enc_eq fun _ => rfl

/-! #### Asymptotic family and Hermite Module-SIS security -/

/-- An asymptotic family of ML-DSA parameters for the same-challenge response-binding game,
equipped with the validity and `4 γ₂ < q` side conditions of Dilithium v3.1 §6.2.2 at every
security parameter. -/
structure ResponseBindingFamily where
  /-- ML-DSA parameter set at each security parameter. -/
  params : ℕ → Params
  /-- Dropped low-order public-key bits `d` at each security parameter. -/
  d : ℕ → ℕ
  /-- Validity side conditions at every security parameter. -/
  valid : ∀ κ, (params κ).Valid
  /-- Bucket separation `4 γ₂ < q` at every security parameter. -/
  four_mul_γ₂_lt_q : ∀ κ, 4 * (params κ).γ₂ < (params κ).q

namespace ResponseBindingFamily

variable (F : ResponseBindingFamily)

/-- Every parameter set in `F` has a nonzero modulus. -/
instance hq (κ : ℕ) : NeZero (F.params κ).q :=
  ⟨by have := (F.valid κ).one_lt_q; omega⟩

/-- The induced Hermite normal form Module-SIS parameter family at equation (8)'s radius
`max (2 * (γ₁ - β)) (4 * γ₂ + 2)`. -/
@[expose] def msisParams : ModuleSISParams where
  n κ := (F.params κ).n
  d κ := (F.params κ).k
  k κ := (F.params κ).ℓ
  q κ := (F.params κ).q
  β κ := max (2 * ((F.params κ).γ₁ - (F.params κ).β)) (4 * (F.params κ).γ₂ + 2)
  hq := F.hq

/-- Polynomial-time computability of the six parameter schedules read by `responseDifferenceWord`:
unary dimensions `(n, k, ℓ)` and binary arithmetic parameters `(q, γ₂, d)`. -/
structure IsPolyTime : Prop where
  /-- Ring degree `n` is computable in unary. -/
  n : ComputableInPolyTime (fun κ => (F.params κ).n) encUnary encUnary
  /-- Matrix row count `k` is computable in unary. -/
  k : ComputableInPolyTime (fun κ => (F.params κ).k) encUnary encUnary
  /-- Matrix column count `ℓ` is computable in unary. -/
  ℓ : ComputableInPolyTime (fun κ => (F.params κ).ℓ) encUnary encUnary
  /-- Modulus `q` is computable in binary. -/
  q : ComputableInPolyTime (fun κ => (F.params κ).q) encUnary encNat
  /-- Low-order rounding range `γ₂` is computable in binary. -/
  γ₂ : ComputableInPolyTime (fun κ => (F.params κ).γ₂) encUnary encNat
  /-- Dropped low-order bit count `d` is computable in binary. -/
  d : ComputableInPolyTime F.d encUnary encNat

/-- A family of typed response-collision finders for `F`. -/
abbrev Finder : Type :=
  (κ : ℕ) →
    Matrix (Fin (F.params κ).k) (Fin (F.params κ).ℓ) (Fin (F.params κ).n → ZMod (F.params κ).q) →
    ProbComp (ResponsePair (F.params κ))

/-- A finder family is uniform strict PPT when one strict-PPT machine reads `F.msisParams.encInput`
and writes `ResponsePair.encode` of its returned pair. -/
@[expose] def Finder.IsPPT {F : ResponseBindingFamily} (find : F.Finder) : Prop :=
  IsPPTOn F.msisParams.encInput encBits fun x =>
    ResponsePair.encode <$> find x.secParam x.matrix

/-- Turn a raw word-level finder (which may output malformed bitstrings) into a typed `F.Finder`
using `ModuleSIS.encodeMatrix` and the total decoder `ResponsePair.decode`. -/
@[expose] def Finder.ofWord (findWord : ℕ → List Bool → ProbComp (List Bool)) : F.Finder :=
  fun κ A => ResponsePair.decode (F.params κ) <$> findWord κ (ModuleSIS.encodeMatrix A)

private theorem cpt_inputWords {F : ResponseBindingFamily} :
    ComputableInPolyTime (ModuleSISParams.Input.words (M := F.msisParams))
      F.msisParams.encInput (encProd encUnary encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem cpt_inputSecParam {F : ResponseBindingFamily} :
    ComputableInPolyTime (fun p : F.msisParams.Input × List Bool => p.1.secParam)
      (encProd F.msisParams.encInput encBits) encUnary :=
  ((ComputableInPolyTime.fst encUnary encBits).comp (cpt_inputWords (F := F))).comp (by fun_prop)

/-- A uniform strict-PPT raw word finder induces a uniform strict-PPT typed `F.Finder`. -/
theorem Finder.isPPT_ofWord {F : ResponseBindingFamily} (hF : F.IsPolyTime)
    {findWord : ℕ → List Bool → ProbComp (List Bool)}
    (hfind : IsPPTOn (encProd encUnary encBits) encBits fun p => findWord p.1 p.2) :
    (Finder.ofWord F findWord).IsPPT := by
  have hκ := cpt_inputSecParam (F := F)
  have hpw := pairWordDecoder.computableInPolyTime.comp
    (ComputableInPolyTime.snd F.msisParams.encInput encBits)
  have hs₁ := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hpw)
  have hs₂ := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpw)
  have normSig (s : F.msisParams.Input × List Bool → SigWord)
      (hs : ComputableInPolyTime s (encProd F.msisParams.encInput encBits) encSigWord) :=
    (cpt_padPolyVec (hF.ℓ.comp hκ) (hF.n.comp hκ) (hF.q.comp hκ)
      ((ComputableInPolyTime.fst _ _).comp hs)).prod
      ((cpt_padBoolVec (hF.k.comp hκ) (hF.n.comp hκ)
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs))).prod
        (cpt_padPoly (hF.n.comp hκ) (hF.q.comp hκ)
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs))))
  have hnorm : ComputableInPolyTime (fun p : F.msisParams.Input × List Bool =>
      normalizePairWord (F.params p.1.secParam).n (F.params p.1.secParam).q
        (F.params p.1.secParam).k (F.params p.1.secParam).ℓ p.2)
      (encProd F.msisParams.encInput encBits) encBits :=
    ((cpt_padPolyVec (hF.k.comp hκ) (hF.n.comp hκ) (hF.q.comp hκ)
      ((ComputableInPolyTime.fst _ _).comp hpw)).prod
      ((normSig _ hs₁).prod (normSig _ hs₂))).encoding_comp
  exact ((hfind.preprocess (cpt_inputWords (F := F))).map_with
    (f := fun x w => normalizePairWord (F.params x.secParam).n (F.params x.secParam).q
      (F.params x.secParam).k (F.params x.secParam).ℓ w) hnorm).congr fun x => by
    dsimp only [Finder.ofWord, ModuleSISParams.Input.words, ResponseBindingFamily.msisParams]
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, normalizePairWord_eq]

end ResponseBindingFamily

/-- **Direct uniform strict-PPT certificate for `responseCollisionSolver`.** When the parameter
schedules of `F` are computable in polynomial time and `find` is uniform strict PPT, the
equation (8) solver family `fun κ => responseCollisionSolver (find κ) (F.d κ)` is a uniform
strict-PPT Hermite normal form Module-SIS solver. -/
theorem isPPT_responseCollisionSolver {F : ResponseBindingFamily} (hF : F.IsPolyTime)
    {find : F.Finder} (hfind : find.IsPPT) :
    ModuleSISParams.HermiteSolver.IsPPT (M := F.msisParams)
      (fun κ => responseCollisionSolver (find κ) (F.d κ)) := by
  have hκ := ResponseBindingFamily.cpt_inputSecParam (F := F)
  have hmat : ComputableInPolyTime
      (fun p : F.msisParams.Input × List Bool => ModuleSIS.encodeMatrix p.1.matrix)
      (encProd F.msisParams.encInput encBits) encBits :=
    ((ComputableInPolyTime.snd encUnary encBits).comp
      (ResponseBindingFamily.cpt_inputWords (F := F))).comp (by fun_prop)
  let g (x : F.msisParams.Input) (w : List Bool) : List Bool :=
    responseDifferenceWord (F.params x.secParam).n (F.params x.secParam).q
      (F.params x.secParam).k (F.params x.secParam).ℓ (F.params x.secParam).γ₂ (F.d x.secParam)
      (ModuleSIS.encodeMatrix x.matrix) w
  have hpost : ComputableInPolyTime (fun p : F.msisParams.Input × List Bool => g p.1 p.2)
      (encProd F.msisParams.encInput encBits) encBits :=
    (computableInPolyTime_responseDifferenceWord
      (hF.n.comp hκ) (hF.q.comp hκ) (hF.k.comp hκ) (hF.ℓ.comp hκ) (hF.γ₂.comp hκ) (hF.d.comp hκ)
      hmat (ComputableInPolyTime.snd F.msisParams.encInput encBits)).of_enc_eq fun _ => rfl
  refine (IsPPTOn.map_with (f := g) hfind hpost).congr fun x => ?_
  dsimp only [g, responseCollisionSolver, ResponseBindingFamily.msisParams]
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp,
    PMF.map_comp]
  refine congrArg (fun fn => PMF.map fn (find x.secParam x.matrix).eval) (funext fun p => ?_)
  exact (responseDifferenceWord_eq (F.valid x.secParam) (F.four_mul_γ₂_lt_q x.secParam)
    (F.d x.secParam) x.matrix (ResponsePair.encode p)).trans (by simp)

/-- Asymptotic same-challenge response-binding step of [BaiEtAl2021Dilithium], Section 6.2.2
(equation (8)), in the decoded-signature model: for any polynomial-time `ResponseBindingFamily`
`F`, if `HermiteModuleSIS F.msisParams` holds, then every uniform strict-PPT finder has negligible
success probability in `responseCollisionGame`.

This is a standalone step for the same-challenge, same-commitment case on decoded semantic
signatures with a caller-chosen public vector `t`; it does not cover the SHAKE256 collision branch
or FIPS 204 byte codecs (see `CslibFrontier.Crypto.Computational.MLDSA.FIPS204ResponseBinding`),
signing queries, or the full EUF-CMA/SUF-CMA theorem. Unlike the source's fixed-parameter concrete
bound, the statement is asymptotic over `F` against uniform classical strict-PPT adversaries. -/
theorem negligible_responseCollisionGame_of_hermiteModuleSIS {F : ResponseBindingFamily}
    (hF : F.IsPolyTime) (hMSIS : HermiteModuleSIS F.msisParams) {find : F.Finder}
    (hfind : find.IsPPT) :
    Negligible fun κ => (responseCollisionGame (find κ) (F.d κ)).succProbability :=
  negligible_of_le (hMSIS _ (isPPT_responseCollisionSolver hF hfind)) fun κ =>
    succProbability_responseCollisionGame_le_hermite (find κ)
      (F.valid κ) (F.four_mul_γ₂_lt_q κ) (F.d κ)

end WordLevel

end Cslib.Crypto.MLDSA
