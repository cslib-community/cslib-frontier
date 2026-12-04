/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly
-- Unfolds non-exposed `compressedForgeryLowPart`, `compressedKoaExperiment`,
-- `compressedForgeryDistinguisher`, and `compressedSelfTargetReduction`.
import all CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Strict-PPT certificates for compressed ML-DSA key-only reductions

This module gives total residue-list implementations and uniform classical strict polynomial-time
(`IsPPT`) certificates for the two semantic reductions in
`CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly`:

* `Cslib.Crypto.MLDSA.compressedForgeryDistinguisher`, the decision Module-LWE distinguisher
  induced by a compressed key-only forger (`isPPT_compressedForgeryDistinguisher`), and
* `Cslib.Crypto.MLDSA.compressedSelfTargetReduction`, the fixed-hash self-target Module-SIS solver
  induced by a compressed key-only forger (`isPPT_compressedSelfTargetReduction`).

Together with `succProbability_compressedKoaGame_le`, these certificates yield:

* the asymptotic Module-LWE key-switch bound
  `negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith` under the standard short-secret
  assumption `DecisionModuleLWEWith`, and
* the combined asymptotic key-only security step
  `negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS` under
  `DecisionModuleLWEWith` and the novel fixed-hash assumption `FixedHashSelfTargetMSIS`.

Parameters are encoded with unary dimensions (`n`, `k`, `ℓ`) and binary scalar bounds (`q`, `η`,
`γ₁`, `γ₂`, `τ`, `β`) via `encCompressedParams`; the `Power2Round` bit width `d` is given in unary
so `2 ^ d` is polynomial-time computable in binary.

## Main definitions

* `Cslib.Crypto.MLDSA.encCompressedParams`: encoding of `Params` with unary dimensions and binary
  moduli/bounds.
* `Cslib.Crypto.MLDSA.CompressedForgeryResidues`,
  `Cslib.Crypto.MLDSA.SelfTargetCandidateResidues`, `Cslib.Crypto.MLDSA.CompressedHashInput`:
  named residue-list layouts and their `enc_structure` encodings.
* `Cslib.Crypto.MLDSA.CompressedHashFamily`, `Cslib.Crypto.MLDSA.CompressedForger`,
  `Cslib.Crypto.MLDSA.CompressedSelfTargetSolver` and their efficiency predicates.
* `Cslib.Crypto.MLDSA.centeredDivMod`, `Cslib.Crypto.MLDSA.power2RoundResidue`,
  `Cslib.Crypto.MLDSA.publicKeyHighTermResidues`, `Cslib.Crypto.MLDSA.publicKeyLowPartResidues`,
  `Cslib.Crypto.MLDSA.decomposeResidue`, `Cslib.Crypto.MLDSA.useHintResidue`,
  `Cslib.Crypto.MLDSA.hintResidualResidue`, `Cslib.Crypto.MLDSA.responseShortResidues`,
  `Cslib.Crypto.MLDSA.inBallResidues`, `Cslib.Crypto.MLDSA.compressedVerifierCommitmentResidues`,
  `Cslib.Crypto.MLDSA.useHintVecResidues`, `Cslib.Crypto.MLDSA.compressedForgeryLowPartResidues`,
  `Cslib.Crypto.MLDSA.ofCompressedForgeryResidues`: total residue-list algorithms.
* `Cslib.Crypto.MLDSA.FixedHashSelfTargetMSIS`: uniform strict-PPT fixed-hash self-target
  Module-SIS hardness assumption (novel to this library).

## Main results

* `Cslib.Crypto.MLDSA.isPPT_compressedForgeryDistinguisher`: uniform strict-PPT certificate for
  `compressedForgeryDistinguisher` as a `ModuleLWE.Distinguisher`.
* `Cslib.Crypto.MLDSA.isPPT_compressedSelfTargetReduction`: uniform strict-PPT certificate for
  `compressedSelfTargetReduction` as a `CompressedSelfTargetSolver`.
* `Cslib.Crypto.MLDSA.negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith`: asymptotic
  honest-to-uniform key-switch bound under `DecisionModuleLWEWith`.
* `Cslib.Crypto.MLDSA.negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS`
  (asymptotic compressed key-only security step under `DecisionModuleLWEWith` and
  `FixedHashSelfTargetMSIS`).

## References

* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium]
* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204]
-/

@[expose] public section

namespace Cslib.Crypto.MLDSA

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Encodings and named residue records -/

/-- Framed list of matrix rows, each a polynomial vector in `encPolyVecResidues`. -/
abbrev encCompressedMatrixResidues : List (List (List ℕ)) ↪ List Bool :=
  encList encPolyVecResidues

/-- Framed list of signed-integer polynomial coefficient lists. -/
abbrev encCompressedIntVec : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- Framed list of Boolean hint-bit polynomial lists. -/
abbrev encCompressedHintVec : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Encoding of `Params`: ring degree `n` and module dimensions `k`, `ℓ` in unary; modulus `q` and
bounds `η`, `γ₁`, `γ₂`, `τ`, `β` in binary. -/
enc_structure encCompressedParams : Params where
  n : encUnary, q : encNat, k : encUnary, ℓ : encUnary, η : encNat,
  γ₁ : encNat, γ₂ : encNat, τ : encNat, β : encNat

/-- Residue-list representation of a compressed key-only forgery `(msg, (z, h, c))`. -/
@[ext] structure CompressedForgeryResidues where
  /-- Forged message bit string. -/
  msg : List Bool
  /-- Canonical residue lists of the response vector `z`. -/
  z : List (List ℕ)
  /-- Coefficientwise hint-bit lists `h`. -/
  h : List (List Bool)
  /-- Canonical residue list of the challenge polynomial `c`. -/
  c : List ℕ

/-- Encoding of `CompressedForgeryResidues`. -/
enc_structure encCompressedForgeryResidues : CompressedForgeryResidues where
  msg : encBits, z : encPolyVecResidues, h : encCompressedHintVec, c : (encList encNat)

/-- Residue-list representation of a `SelfTargetCandidate (msg, u, z, c)`. -/
@[ext] structure SelfTargetCandidateResidues where
  /-- Message bit string. -/
  msg : List Bool
  /-- Canonical residue lists of the low vector `u`. -/
  u : List (List ℕ)
  /-- Canonical residue lists of the response vector `z`. -/
  z : List (List ℕ)
  /-- Canonical residue list of the challenge polynomial `c`. -/
  c : List ℕ

/-- Encoding of `SelfTargetCandidateResidues`. -/
enc_structure encSelfTargetCandidateResidues : SelfTargetCandidateResidues where
  msg : encBits, u : encPolyVecResidues, z : encPolyVecResidues, c : (encList encNat)

/-- Convert a matrix of integers `Fin k → Fin n → ℤ` to nested lists in index order. -/
def intVecList {k n : ℕ} (w : Fin k → Fin n → ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => w i j

/-- Read a nested integer list back into `Fin k → Fin n → ℤ`, padding missing entries with `0`. -/
private def ofIntVecList (k n : ℕ) (rows : List (List ℤ)) : Fin k → Fin n → ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

/-- Bit-string encoding of a signed-integer polynomial vector `Fin k → Fin n → ℤ`. -/
def encodeIntVec {k n : ℕ} (w : Fin k → Fin n → ℤ) : List Bool :=
  encCompressedIntVec (intVecList w)

/-- `encodeIntVec` is injective for fixed dimensions `k` and `n`. -/
theorem encodeIntVec_injective {k n : ℕ} : Function.Injective (encodeIntVec (k := k) (n := n)) := by
  intro w w' h
  have hl : intVecList w = intVecList w' := encCompressedIntVec.injective h
  funext i j
  have hi := congrArg (fun rows => (rows.getD i.val []).getD j.val 0) hl
  simpa only [intVecList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt,
    dite_true, Option.getD_some] using hi

/-- Convert a coefficientwise Boolean hint vector `Fin k → Fin n → Bool` to nested lists. -/
def hintVecBits {k n : ℕ} (h : Fin k → Fin n → Bool) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => h i j

/-- Convert a module matrix `Fin k → Fin ℓ → Fin n → ZMod q` to row-major residue lists. -/
def compressedMatrixResidues {k ℓ n q : ℕ} (A : Matrix (Fin k) (Fin ℓ) (Fin n → ZMod q)) :
    List (List (List ℕ)) :=
  List.ofFn fun i => polyVecResidues (A i)

/-- Residue-list image of a typed compressed forgery `(msg, σ)`. -/
def CompressedForgeryResidues.ofTyped {P : Params}
    (out : List Bool × CompressedSignature P) : CompressedForgeryResidues where
  msg := out.1
  z := polyVecResidues out.2.z
  h := hintVecBits out.2.h
  c := polyResidues out.2.c

/-- Residue-list image of a typed self-target candidate `cand`. -/
def SelfTargetCandidateResidues.ofTyped {P : Params}
    (cand : SelfTargetCandidate P) : SelfTargetCandidateResidues where
  msg := cand.msg
  u := polyVecResidues cand.u
  z := polyVecResidues cand.z
  c := polyResidues cand.c

/-- Input `(κ, w₁, msg)` of a uniform family of ML-DSA commitment hash functions. -/
structure CompressedHashInput (P : ℕ → Params) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- High-bits integer vector `w₁ ∈ ℤ^{k × n}`. -/
  highBits : Fin (P secParam).k → Fin (P secParam).n → ℤ
  /-- Message bit string. -/
  msg : List Bool

/-- Encoding of `CompressedHashInput P`. -/
enc_structure encCompressedHashInput (P : ℕ → Params) : CompressedHashInput P where
  secParam : encUnary,
  highBits : (encodeIntVec (k := (P secParam).k) (n := (P secParam).n))
    using (encodeIntVec_injective (k := (P secParam).k) (n := (P secParam).n)),
  msg : encBits

/-- A family of ML-DSA commitment hash functions indexed by the security parameter `κ`. -/
abbrev CompressedHashFamily (P : ℕ → Params) : Type :=
  (κ : ℕ) → Hash (P κ)

/-- A commitment hash family is uniform deterministic polynomial-time when one machine maps
`encCompressedHashInput P` to the canonical challenge residues `polyResidues (H κ (w₁, msg))`. -/
def CompressedHashFamily.IsPolyTime {P : ℕ → Params} (H : CompressedHashFamily P) : Prop :=
  ComputableInPolyTime
    (fun x : CompressedHashInput P => polyResidues (H x.secParam (x.highBits, x.msg)))
    (encCompressedHashInput P) (encList encNat)

/-- A family of compressed key-only forgers indexed by the security parameter `κ`. -/
abbrev CompressedForger (P : ℕ → Params) : Type :=
  (κ : ℕ) → PublicKey (P κ) → ProbComp (List Bool × CompressedSignature (P κ))

/-- Uniform classical strict-PPT efficiency of a compressed key-only forger on
`ModuleLWE.encInput`. -/
def CompressedForger.IsPPT {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (adv : CompressedForger P) : Prop :=
  IsPPTOn
    (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
      (fun κ => (P κ).q))
    encCompressedForgeryResidues
    fun x => CompressedForgeryResidues.ofTyped <$> adv x.secParam ⟨x.matrix, x.target⟩

/-- A family of self-target Module-SIS solvers indexed by the security parameter `κ`. -/
abbrev CompressedSelfTargetSolver (P : ℕ → Params) : Type :=
  (κ : ℕ) → PublicKey (P κ) → ProbComp (SelfTargetCandidate (P κ))

/-- Uniform classical strict-PPT efficiency of a self-target Module-SIS solver on
`ModuleLWE.encInput`. -/
def CompressedSelfTargetSolver.IsPPT {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (B : CompressedSelfTargetSolver P) : Prop :=
  IsPPTOn
    (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
      (fun κ => (P κ).q))
    encSelfTargetCandidateResidues
    fun x => SelfTargetCandidateResidues.ofTyped <$> B x.secParam ⟨x.matrix, x.target⟩

/-! ### Total residue-list algorithms -/

/-- Centered division and remainder of `r : ℕ` modulo `m : ℕ`: returns `((r - r₀) / m, r₀)` where
`r₀ = ((r : ℤ) : ZMod m).valMinAbs`, using only natural division and remainder. -/
def centeredDivMod (m r : ℕ) : ℤ × ℤ :=
  if m = 0 then (0, (r : ℤ))
  else
    let u := r % m
    let q₀ := r / m
    if u ≤ m / 2 then ((q₀ : ℤ), (u : ℤ))
    else (((q₀ + 1 : ℕ) : ℤ), (u : ℤ) - (m : ℤ))

/-- Native `Power2Round` on a canonical residue `r : ℕ` at width `d`. -/
def power2RoundResidue (d r : ℕ) : ℤ × ℤ :=
  centeredDivMod (2 ^ d) r

/-- Native `publicKeyHighTerm` (`t₁ · 2^d mod q`) on a vector of residue lists. -/
def publicKeyHighTermResidues (q d : ℕ) (t : List (List ℕ)) : List (List ℕ) :=
  t.map fun poly => poly.map fun r =>
    (((power2RoundResidue d r).1 * ((2 ^ d : ℕ) : ℤ)) % (q : ℤ)).toNat

/-- Native `publicKeyLowPart` (`t₀ mod q`) on a vector of residue lists. -/
def publicKeyLowPartResidues (q d : ℕ) (t : List (List ℕ)) : List (List ℕ) :=
  t.map fun poly => poly.map fun r => ((power2RoundResidue d r).2 % (q : ℤ)).toNat

/-- Native `Decompose` on a canonical residue `r : ℕ` with modulus `q` and range `2 * γ₂`. -/
def decomposeResidue (q γ₂ r : ℕ) : ℤ × ℤ :=
  let p := centeredDivMod (2 * γ₂) r
  if (r : ℤ) - p.2 = (q : ℤ) - 1 then (0, p.2 - 1) else p

/-- Native `UseHint` on a hint bit `h` and canonical residue `r : ℕ`. -/
def useHintResidue (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℤ :=
  let m := (q - 1) / (2 * γ₂)
  let p := decomposeResidue q γ₂ r
  if h then
    if 0 < p.2 then (p.1 + 1) % (m : ℤ) else (p.1 - 1) % (m : ℤ)
  else p.1

/-- Native `hintResidual` (`(2 * γ₂ * UseHint(h, r) - r) mod q`) on a canonical residue `r : ℕ`. -/
def hintResidualResidue (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℕ :=
  ((useHintResidue q γ₂ h r * ((2 * γ₂ : ℕ) : ℤ) - (r : ℤ)) % (q : ℤ)).toNat

/-- Native response infinity-norm test `∀ i j, |z_{i,j}| < γ₁ - β` on residue lists. -/
def responseShortResidues (P : Params) (z : List (List ℕ)) : Bool :=
  z.all fun poly => poly.all fun r =>
    decide ((((centeredDivMod P.q r).2.natAbs : ℕ) : ℤ) < (P.γ₁ : ℤ) - (P.β : ℤ))

/-- Native challenge-ball test `InBall τ c` on a residue list `c`. -/
def inBallResidues (q τ : ℕ) (c : List ℕ) : Bool :=
  c.all (fun r => decide ((centeredDivMod q r).2.natAbs ≤ 1)) &&
    decide ((c.map fun r => if r = 0 then 0 else 1).sum = τ)

/-- Native compressed verifier commitment `A z - c (t₁ 2^d)` on residue lists. -/
def compressedVerifierCommitmentResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t z : List (List ℕ)) (c : List ℕ) : List (List ℕ) :=
  let tHigh := publicKeyHighTermResidues P.q d t
  (List.range P.k).map fun i =>
    subResidues P.q (negacyclicInnerResidues P.n P.q (A.getD i []) z)
      (negacyclicMulResidues P.n P.q c (tHigh.getD i []))

/-- Native recovered high-bits vector `UseHint(h, A z - c t₁ 2^d)` on residue lists, padded to
exact shape `P.k × P.n`. -/
def useHintVecResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t : List (List ℕ)) (f : CompressedForgeryResidues) : List (List ℤ) :=
  let w := compressedVerifierCommitmentResidues P d A t f.z f.c
  (List.range P.k).map fun i =>
    (List.range P.n).map fun j =>
      useHintResidue P.q P.γ₂ ((f.h.getD i []).getD j false) ((w.getD i []).getD j 0)

/-- Native low component `u' = hintResidual(h, r) + c t₀` of a compressed forgery. -/
def compressedForgeryLowPartResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t : List (List ℕ)) (f : CompressedForgeryResidues) : List (List ℕ) :=
  let w := compressedVerifierCommitmentResidues P d A t f.z f.c
  let tLow := publicKeyLowPartResidues P.q d t
  (List.range P.k).map fun i =>
    let hRes := (List.range P.n).map fun j =>
      hintResidualResidue P.q P.γ₂ ((f.h.getD i []).getD j false) ((w.getD i []).getD j 0)
    addResidues P.q hRes (negacyclicMulResidues P.n P.q f.c (tLow.getD i []))

/-- Native `SelfTargetCandidate.ofCompressedForgery` on residue lists. -/
def ofCompressedForgeryResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t : List (List ℕ)) (f : CompressedForgeryResidues) : SelfTargetCandidateResidues where
  msg := f.msg
  u := compressedForgeryLowPartResidues P d A t f
  z := f.z
  c := f.c

/-! ### Exact agreement with the typed operations -/

section Agreement

private theorem toNat_emod_eq_val {q : ℕ} [NeZero q] (z : ℤ) :
    (z % (q : ℤ)).toNat = (z : ZMod q).val := by
  rw [← ZMod.val_intCast, Int.toNat_natCast]

/-- `centeredDivMod m r` equals `((r - r₀) / m, r₀)` where `r₀` is the centered remainder of `r`
modulo `m`, for every `m` and `r`. -/
theorem centeredDivMod_eq (m r : ℕ) :
    centeredDivMod m r =
      (((r : ℤ) - ((r : ℤ) : ZMod m).valMinAbs) / (m : ℕ), ((r : ℤ) : ZMod m).valMinAbs) := by
  unfold centeredDivMod
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, Nat.cast_zero, Int.ediv_zero]
    rfl
  · have : NeZero m := ⟨hm⟩
    have hval : ((r : ℤ) : ZMod m).val = r % m := by
      rw [Int.cast_natCast, ZMod.val_natCast]
    have hrem : ((r : ℤ) : ZMod m).valMinAbs =
        if r % m ≤ m / 2 then ((r % m : ℕ) : ℤ) else ((r % m : ℕ) : ℤ) - (m : ℤ) := by
      rw [ZMod.valMinAbs_def_pos, hval]
    have hdiv : ((r / m : ℕ) : ℤ) * (m : ℤ) + ((r % m : ℕ) : ℤ) = (r : ℤ) := by
      exact_mod_cast Nat.div_add_mod' r m
    have hm_ne : (m : ℤ) ≠ 0 := by omega
    simp only [hm, ↓reduceIte, hrem]
    split_ifs with hle
    · refine Prod.ext ?_ rfl
      have hsub : (r : ℤ) - ((r % m : ℕ) : ℤ) = ((r / m : ℕ) : ℤ) * (m : ℤ) := by omega
      rw [hsub, Int.mul_ediv_cancel _ hm_ne]
    · refine Prod.ext ?_ rfl
      have hsucc : ((r / m + 1 : ℕ) : ℤ) = ((r / m : ℕ) : ℤ) + 1 := by simp only [Nat.cast_add,
        Nat.cast_one]
      have hsub : (r : ℤ) - (((r % m : ℕ) : ℤ) - (m : ℤ)) = ((r / m + 1 : ℕ) : ℤ) * (m : ℤ) := by
        rw [hsucc]; linarith
      rw [hsub, Int.mul_ediv_cancel _ hm_ne]

/-- The second projection of `centeredDivMod q x.val` is `x.valMinAbs`. -/
private theorem centeredDivMod_snd_val {q : ℕ} [NeZero q] (x : ZMod q) :
    (centeredDivMod q x.val).2 = x.valMinAbs := by
  rw [centeredDivMod_eq, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `power2RoundResidue` agrees with `power2Round` on canonical residues. -/
theorem power2RoundResidue_val {q : ℕ} (d : ℕ) (x : ZMod q) :
    power2RoundResidue d x.val = power2Round q d x :=
  centeredDivMod_eq (2 ^ d) x.val

/-- `publicKeyHighTermResidues` computes `publicKeyHighTerm`. -/
theorem publicKeyHighTermResidues_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P) :
    publicKeyHighTermResidues P.q d (polyVecResidues pk.t) =
      polyVecResidues (publicKeyHighTerm P d pk) := by
  refine List.ext_getElem (by simp [publicKeyHighTermResidues, polyVecResidues]) fun i _ _ =>
    List.ext_getElem (by simp [publicKeyHighTermResidues, polyVecResidues, polyResidues])
      fun j _ _ => ?_
  simp only [publicKeyHighTermResidues, polyVecResidues, polyResidues, publicKeyHighTerm,
    power2RoundVec, List.getElem_map, List.getElem_ofFn, power2RoundResidue_val, toNat_emod_eq_val]

/-- `publicKeyLowPartResidues` computes `publicKeyLowPart`. -/
theorem publicKeyLowPartResidues_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P) :
    publicKeyLowPartResidues P.q d (polyVecResidues pk.t) =
      polyVecResidues (publicKeyLowPart P d pk) := by
  refine List.ext_getElem (by simp [publicKeyLowPartResidues, polyVecResidues]) fun i _ _ =>
    List.ext_getElem (by simp [publicKeyLowPartResidues, polyVecResidues, polyResidues])
      fun j _ _ => ?_
  simp only [publicKeyLowPartResidues, polyVecResidues, polyResidues, publicKeyLowPart,
    power2RoundVec, List.getElem_map, List.getElem_ofFn, power2RoundResidue_val, toNat_emod_eq_val]

/-- `decomposeResidue` agrees with `decompose` on canonical residues. -/
theorem decomposeResidue_val (q γ₂ : ℕ) (x : ZMod q) :
    decomposeResidue q γ₂ x.val = decompose q γ₂ x := by
  simp only [decomposeResidue, decompose, centeredDivMod_eq]

/-- `useHintResidue` agrees with `useHint` on canonical residues. -/
theorem useHintResidue_val (q γ₂ : ℕ) (h : Bool) (x : ZMod q) :
    useHintResidue q γ₂ h x.val = useHint q γ₂ h x := by
  cases h <;> simp only [useHintResidue, useHint, highBits, lowBits, decomposeResidue_val,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `hintResidualResidue` agrees with `(hintResidual q γ₂ h x).val` on canonical residues. -/
theorem hintResidualResidue_val (q γ₂ : ℕ) [NeZero q] (h : Bool) (x : ZMod q) :
    hintResidualResidue q γ₂ h x.val = (hintResidual q γ₂ h x).val := by
  simp only [hintResidualResidue, hintResidual, useHintResidue_val, toNat_emod_eq_val,
    Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `responseShortResidues` computes `decide (ResponseShort P z)`. -/
theorem responseShortResidues_eq (P : Params) [NeZero P.q] (z : Fin P.ℓ → Fin P.n → ZMod P.q) :
    responseShortResidues P (polyVecResidues z) = decide (ResponseShort P z) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [responseShortResidues, polyVecResidues, polyResidues, ResponseShort, List.all_eq_true,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq,
    centeredDivMod_snd_val, Int.natCast_natAbs]

/-- `inBallResidues` computes `decide (InBall τ c)`. -/
theorem inBallResidues_eq {n q : ℕ} [NeZero q] (τ : ℕ) (c : Fin n → ZMod q) :
    inBallResidues q τ (polyResidues c) = decide (InBall τ c) := by
  have hcard :
      ((polyResidues c).map fun r => if r = 0 then 0 else 1).sum =
        (Finset.univ.filter fun i => c i ≠ 0).card := by
    simp only [polyResidues, List.map_ofFn, Function.comp_def, List.sum_ofFn, ZMod.val_eq_zero,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = 0 <;> simp [h]
  apply Bool.eq_iff_iff.mpr
  rw [inBallResidues, Bool.and_eq_true, decide_eq_true_iff, hcard, decide_eq_true_iff, InBall]
  simp only [List.all_eq_true, decide_eq_true_eq, polyResidues, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, centeredDivMod_snd_val, Int.abs_eq_natAbs]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun i => by exact_mod_cast h₁ i, h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun i => by exact_mod_cast h₁ i, h₂⟩⟩

/-- `compressedVerifierCommitmentResidues` computes `compressedVerifierCommitment`. -/
theorem compressedVerifierCommitmentResidues_eq (P : Params) [NeZero P.q] (d : ℕ)
    (pk : PublicKey P) (z : Fin P.ℓ → Fin P.n → ZMod P.q) (c : Fin P.n → ZMod P.q) :
    compressedVerifierCommitmentResidues P d (compressedMatrixResidues pk.A)
        (polyVecResidues pk.t) (polyVecResidues z) (polyResidues c) =
      polyVecResidues (compressedVerifierCommitment P d pk z c) := by
  rw [compressedVerifierCommitmentResidues, publicKeyHighTermResidues_eq]
  refine List.ext_getElem (by simp [polyVecResidues]) fun i hi _ => ?_
  have hik : i < P.k := by simpa using hi
  have hA : (compressedMatrixResidues pk.A).getD i [] = polyVecResidues (pk.A ⟨i, hik⟩) := by
    simp [compressedMatrixResidues, hik]
  have ht : (polyVecResidues (publicKeyHighTerm P d pk)).getD i [] =
      polyResidues (publicKeyHighTerm P d pk ⟨i, hik⟩) := by
    simp [polyVecResidues, hik]
  simp only [List.getElem_map, List.getElem_range]
  rw [hA, ht, negacyclicInnerResidues_polyVecResidues,
    show negacyclicMulResidues P.n P.q (polyResidues c)
        (polyResidues (publicKeyHighTerm P d pk ⟨i, hik⟩)) =
      polyResidues (negacyclicMul c (publicKeyHighTerm P d pk ⟨i, hik⟩)) from
      negacyclicMulResidues_ofFn (NeZero.pos P.q) _ _,
    subResidues_polyResidues]
  simp only [polyVecResidues, List.getElem_ofFn]
  rfl

/-- `useHintVecResidues` always produces `P.k` rows of length `P.n`, so reading it back with
`ofIntVecList` preserves it verbatim. -/
private theorem intVecList_ofIntVecList_useHintVecResidues (P : Params) (d : ℕ)
    (A : List (List (List ℕ))) (t : List (List ℕ)) (f : CompressedForgeryResidues) :
    intVecList (ofIntVecList P.k P.n (useHintVecResidues P d A t f)) =
      useHintVecResidues P d A t f := by
  refine List.ext_getElem (by simp [intVecList, useHintVecResidues]) fun i hi _ => ?_
  refine List.ext_getElem (by simp [intVecList, useHintVecResidues]) fun j hj _ => ?_
  simp [intVecList, ofIntVecList, useHintVecResidues]

/-- `useHintVecResidues` computes the coefficientwise `useHintVec` of the compressed verifier. -/
theorem useHintVecResidues_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P)
    (msg : List Bool) (σ : CompressedSignature P) :
    useHintVecResidues P d (compressedMatrixResidues pk.A) (polyVecResidues pk.t)
        (CompressedForgeryResidues.ofTyped (msg, σ)) =
      intVecList fun i =>
        useHintVec P.q P.γ₂ (σ.h i) (compressedVerifierCommitment P d pk σ.z σ.c i) := by
  rw [useHintVecResidues, CompressedForgeryResidues.ofTyped,
    compressedVerifierCommitmentResidues_eq]
  refine List.ext_getElem (by simp [intVecList]) fun i hi _ => ?_
  have hik : i < P.k := by simpa using hi
  refine List.ext_getElem (by simp [intVecList]) fun j hj _ => ?_
  have hjn : j < P.n := by simpa using hj
  simp [intVecList, hintVecBits, polyVecResidues, polyResidues, useHintVec, hik, hjn,
    useHintResidue_val]

/-- `ofIntVecList` recovers the exact typed `useHintVec` from `useHintVecResidues`. -/
private theorem ofIntVecList_useHintVecResidues_eq (P : Params) [NeZero P.q] (d : ℕ)
    (pk : PublicKey P) (msg : List Bool) (σ : CompressedSignature P) :
    ofIntVecList P.k P.n
        (useHintVecResidues P d (compressedMatrixResidues pk.A) (polyVecResidues pk.t)
          (CompressedForgeryResidues.ofTyped (msg, σ))) =
      fun i => useHintVec P.q P.γ₂ (σ.h i) (compressedVerifierCommitment P d pk σ.z σ.c i) := by
  apply encodeIntVec_injective
  rw [encodeIntVec, encodeIntVec, intVecList_ofIntVecList_useHintVecResidues, useHintVecResidues_eq]

/-- `compressedForgeryLowPartResidues` computes `compressedForgeryLowPart`. -/
theorem compressedForgeryLowPartResidues_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P)
    (msg : List Bool) (σ : CompressedSignature P) :
    compressedForgeryLowPartResidues P d (compressedMatrixResidues pk.A) (polyVecResidues pk.t)
        (CompressedForgeryResidues.ofTyped (msg, σ)) =
      polyVecResidues (compressedForgeryLowPart P d pk σ) := by
  rw [compressedForgeryLowPartResidues, CompressedForgeryResidues.ofTyped,
    compressedVerifierCommitmentResidues_eq, publicKeyLowPartResidues_eq]
  refine List.ext_getElem (by simp [polyVecResidues]) fun i hi _ => ?_
  have hik : i < P.k := by simpa using hi
  have hhRes :
      (List.range P.n).map (fun j => hintResidualResidue P.q P.γ₂
        (((hintVecBits σ.h).getD i []).getD j false)
        (((polyVecResidues (compressedVerifierCommitment P d pk σ.z σ.c)).getD i []).getD j 0)) =
      polyResidues fun j => hintResidual P.q P.γ₂ (σ.h ⟨i, hik⟩ j)
        (compressedVerifierCommitment P d pk σ.z σ.c ⟨i, hik⟩ j) := by
    refine List.ext_getElem (by simp [polyResidues]) fun j hj _ => ?_
    have hjn : j < P.n := by simpa using hj
    simp [hintVecBits, polyVecResidues, polyResidues, hik, hjn, hintResidualResidue_val]
  have ht : (polyVecResidues (publicKeyLowPart P d pk)).getD i [] =
      polyResidues (publicKeyLowPart P d pk ⟨i, hik⟩) := by
    simp [polyVecResidues, hik]
  simp only [List.getElem_map, List.getElem_range]
  rw [hhRes, ht,
    show negacyclicMulResidues P.n P.q (polyResidues σ.c)
        (polyResidues (publicKeyLowPart P d pk ⟨i, hik⟩)) =
      polyResidues (negacyclicMul σ.c (publicKeyLowPart P d pk ⟨i, hik⟩)) from
      negacyclicMulResidues_ofFn (NeZero.pos P.q) _ _,
    addResidues_polyResidues]
  simp only [polyVecResidues, List.getElem_ofFn]
  rfl

/-- `ofCompressedForgeryResidues` computes `SelfTargetCandidate.ofCompressedForgery`. -/
theorem ofCompressedForgeryResidues_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P)
    (msg : List Bool) (σ : CompressedSignature P) :
    ofCompressedForgeryResidues P d (compressedMatrixResidues pk.A) (polyVecResidues pk.t)
        (CompressedForgeryResidues.ofTyped (msg, σ)) =
      SelfTargetCandidateResidues.ofTyped
        (SelfTargetCandidate.ofCompressedForgery P d pk msg σ) := by
  rw [ofCompressedForgeryResidues, compressedForgeryLowPartResidues_eq]
  rfl

private theorem polyResidues_injective {n q : ℕ} [NeZero q] :
    Function.Injective (polyResidues (n := n) (m := q)) := by
  intro f g h
  funext i
  exact ZMod.val_injective q (congrFun (List.ofFn_inj.mp h) i)

end Agreement

/-! ### Polynomial-time certificates for the native helpers -/

section PolyTimeHelpers

variable {α : Type} {input : α ↪ List Bool}

private theorem computable_binary_le {a b : α → ℕ} (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat) :
    ComputableInPolyTime (fun x => decide (a x ≤ b x)) input encBool :=
  (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hb ha)).of_enc_eq fun x => by
    simp only [Function.comp_apply]
    congr 1
    by_cases h : a x ≤ b x
    · simp [h]
    · simp [h, show b x < a x by omega]

private theorem computable_centeredDivMod {m r : α → ℕ}
    (hm : ComputableInPolyTime m input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => centeredDivMod (m x) (r x)) input
      (encProd encIntBin encIntBin) := by
  unfold centeredDivMod
  have hm0 := ComputableInPolyTime.beq hm (ComputableInPolyTime.const 0)
  have hu := ComputableInPolyTime.binary_mod' hr hm
  have hq₀ := ComputableInPolyTime.binary_div' hr hm
  have hhalf := ComputableInPolyTime.binary_div' hm (ComputableInPolyTime.const 2)
  have hle := computable_binary_le hu hhalf
  have hz : ComputableInPolyTime (fun x => ((0 : ℤ), (r x : ℤ))) input
      (encProd encIntBin encIntBin) :=
    (ComputableInPolyTime.const 0).prod (ComputableInPolyTime.intBin_natCast.comp hr)
  have hlo : ComputableInPolyTime (fun x => ((r x / m x : ℕ) : ℤ)) input encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hq₀
  have hhi : ComputableInPolyTime (fun x => ((r x / m x + 1 : ℕ) : ℤ)) input encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_add' hq₀ (ComputableInPolyTime.const 1))
  have hinner := hle.ite'
    (hlo.prod (ComputableInPolyTime.intBin_natCast.comp hu))
    (hhi.prod (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_natCast.comp hu)
      (ComputableInPolyTime.intBin_natCast.comp hm)))
  refine (hm0.ite' hz hinner).of_enc_eq fun x => congrArg (encProd encIntBin encIntBin) ?_
  by_cases h : m x = 0 <;> simp [h]

private theorem computable_intModNat {z : α → ℤ} {m : α → ℕ}
    (hz : ComputableInPolyTime z input encIntBin) (hm : ComputableInPolyTime m input encNat) :
    ComputableInPolyTime (fun x => z x % (m x : ℤ)) input encIntBin := by
  have hm0 := ComputableInPolyTime.beq hm (ComputableInPolyTime.const 0)
  have hmod := ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.intBin_emodNat' hz hm)
  refine (hm0.ite' hz hmod).of_enc_eq fun x => congrArg encIntBin ?_
  by_cases h : m x = 0
  · simp [h]
  · simp only [h, beq_iff_eq, ↓reduceIte, Function.comp_apply]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg (z x) (Nat.cast_ne_zero.mpr h))).symm

private theorem computable_power2RoundResidue {d r : α → ℕ}
    (hd : ComputableInPolyTime d input encUnary) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => power2RoundResidue (d x) (r x)) input
      (encProd encIntBin encIntBin) :=
  computable_centeredDivMod (ComputableInPolyTime.binary_two_pow.comp hd) hr

private theorem computable_mapPolyVecNat {g : α → ℕ → ℕ} {t : α → List (List ℕ)}
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hg : ComputableInPolyTime (fun p : α × ℕ => g p.1 p.2) (encProd input encNat) encNat) :
    ComputableInPolyTime (fun x => (t x).map fun poly => poly.map (g x)) input
      encPolyVecResidues :=
  ComputableInPolyTime.mapWithInput ht <|
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd input (encList encNat))
      (hg.comp (((ComputableInPolyTime.fst input (encList encNat)).comp
        (ComputableInPolyTime.fst (encProd input (encList encNat)) encNat)).prod
        (ComputableInPolyTime.snd (encProd input (encList encNat)) encNat)))

private theorem computable_publicKeyHighTermResidues {q d : α → ℕ} {t : α → List (List ℕ)}
    (hq : ComputableInPolyTime q input encNat) (hd : ComputableInPolyTime d input encUnary)
    (ht : ComputableInPolyTime t input encPolyVecResidues) :
    ComputableInPolyTime (fun x => publicKeyHighTermResidues (q x) (d x) (t x)) input
      encPolyVecResidues :=
  computable_mapPolyVecNat ht <|
    let hf := ComputableInPolyTime.fst input encNat
    let hp := computable_power2RoundResidue (hd.comp hf) (ComputableInPolyTime.snd input encNat)
    let hstep := ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_two_pow.comp (hd.comp hf))
    ComputableInPolyTime.intBin_emodNat'
      (ComputableInPolyTime.intBin_mul' hp.fst' hstep) (hq.comp hf)

private theorem computable_publicKeyLowPartResidues {q d : α → ℕ} {t : α → List (List ℕ)}
    (hq : ComputableInPolyTime q input encNat) (hd : ComputableInPolyTime d input encUnary)
    (ht : ComputableInPolyTime t input encPolyVecResidues) :
    ComputableInPolyTime (fun x => publicKeyLowPartResidues (q x) (d x) (t x)) input
      encPolyVecResidues :=
  computable_mapPolyVecNat ht <|
    let hf := ComputableInPolyTime.fst input encNat
    let hp := computable_power2RoundResidue (hd.comp hf) (ComputableInPolyTime.snd input encNat)
    ComputableInPolyTime.intBin_emodNat' hp.snd' (hq.comp hf)

private theorem computable_decomposeResidue {q γ₂ r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => decomposeResidue (q x) (γ₂ x) (r x)) input
      (encProd encIntBin encIntBin) := by
  unfold decomposeResidue
  have hα := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hγ₂
  have hp := computable_centeredDivMod hα hr
  have hlhs := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_natCast.comp hr) hp.snd'
  have hrhs := ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_natCast.comp hq)
    (ComputableInPolyTime.const 1)
  have hwrap := ComputableInPolyTime.beq hlhs hrhs
  have hzero := (ComputableInPolyTime.const (encOut := encIntBin) (0 : ℤ)).prod
    (ComputableInPolyTime.intBin_sub' hp.snd' (ComputableInPolyTime.const 1))
  refine (hwrap.ite' hzero hp).of_enc_eq fun x => congrArg (encProd encIntBin encIntBin) ?_
  by_cases h : (r x : ℤ) - (centeredDivMod (2 * γ₂ x) (r x)).2 = (q x : ℤ) - 1 <;> simp [h]

private theorem computable_useHintResidue {q γ₂ : α → ℕ} {h : α → Bool} {r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (hh : ComputableInPolyTime h input encBool) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => useHintResidue (q x) (γ₂ x) (h x) (r x)) input encIntBin := by
  unfold useHintResidue
  have hm := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hγ₂)
  have hp := computable_decomposeResidue hq hγ₂ hr
  have hpos := ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const 0) hp.snd'
  have hup := computable_intModNat
    (ComputableInPolyTime.intBin_add' hp.fst' (ComputableInPolyTime.const 1)) hm
  have hdn := computable_intModNat
    (ComputableInPolyTime.intBin_sub' hp.fst' (ComputableInPolyTime.const 1)) hm
  exact (hh.ite' (hpos.ite' hup hdn) hp.fst').of_enc_eq fun x => by
    cases h x <;> simp

private theorem computable_hintResidualResidue {q γ₂ : α → ℕ} {h : α → Bool} {r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (hh : ComputableInPolyTime h input encBool) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => hintResidualResidue (q x) (γ₂ x) (h x) (r x)) input encNat := by
  unfold hintResidualResidue
  have hu := computable_useHintResidue hq hγ₂ hh hr
  have hα := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hγ₂)
  exact ComputableInPolyTime.intBin_emodNat'
    (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_mul' hu hα)
      (ComputableInPolyTime.intBin_natCast.comp hr)) hq

private theorem computable_responseShortResidues {P : α → Params} {z : α → List (List ℕ)}
    (hP : ComputableInPolyTime P input encCompressedParams)
    (hz : ComputableInPolyTime z input encPolyVecResidues) :
    ComputableInPolyTime (fun x => responseShortResidues (P x) (z x)) input encBool := by
  unfold responseShortResidues
  let I := encProd input (encList encNat)
  have hx := (ComputableInPolyTime.fst input (encList encNat)).comp
    (ComputableInPolyTime.fst I encNat)
  have hPx : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => P p.1.1) (encProd I encNat)
      encCompressedParams := hP.comp hx
  have hrem := computable_centeredDivMod
    (by fun_prop : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => (P p.1.1).q)
      (encProd I encNat) encNat)
    (ComputableInPolyTime.snd I encNat)
  have habs := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.intBin_natAbs.comp hrem.snd')
  have hbound := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_natCast.comp (by fun_prop :
      ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => (P p.1.1).γ₁) (encProd I encNat) encNat))
    (ComputableInPolyTime.intBin_natCast.comp (by fun_prop :
      ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => (P p.1.1).β) (encProd I encNat) encNat))
  have hpoly := ComputableInPolyTime.allWith
    (ComputableInPolyTime.intBin_lt' habs hbound) ComputableInPolyTime.id'
    (ComputableInPolyTime.snd input (encList encNat))
  exact ComputableInPolyTime.allWith hpoly ComputableInPolyTime.id' hz

private theorem computable_inBallResidues {q τ : α → ℕ} {c : α → List ℕ}
    (hq : ComputableInPolyTime q input encNat) (hτ : ComputableInPolyTime τ input encNat)
    (hc : ComputableInPolyTime c input (encList encNat)) :
    ComputableInPolyTime (fun x => inBallResidues (q x) (τ x) (c x)) input encBool := by
  unfold inBallResidues
  have hrem := computable_centeredDivMod
    (hq.comp (ComputableInPolyTime.fst input encNat)) (ComputableInPolyTime.snd input encNat)
  have hall := ComputableInPolyTime.allWith
    (computable_binary_le (ComputableInPolyTime.intBin_natAbs.comp hrem.snd')
      (ComputableInPolyTime.const 1)) ComputableInPolyTime.id' hc
  have hnz : ComputableInPolyTime (fun p : α × ℕ => if p.2 = 0 then 0 else 1)
      (encProd input encNat) encNat :=
    ((ComputableInPolyTime.beq (ComputableInPolyTime.snd input encNat)
      (ComputableInPolyTime.const 0)).ite' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 1)).of_enc_eq fun p => congrArg encNat (by
        by_cases h : p.2 = 0 <;> simp [h])
  have hsum := ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput (f := fun (_ : α) (r : ℕ) => if r = 0 then 0 else 1) hc hnz)
  have hwt : ComputableInPolyTime
      (fun x => decide (((c x).map fun r => if r = 0 then 0 else 1).sum = τ x)) input encBool :=
    (ComputableInPolyTime.beq hsum hτ).of_enc_eq fun x => congrArg encBool <|
      Bool.eq_iff_iff.mpr (by simp only [Function.comp_apply, decide_eq_true_eq, beq_iff_eq])
  exact ComputableInPolyTime.bool_and.comp (hall.prod hwt)

private theorem computable_compressedVerifierCommitmentResidues {P : α → Params} {d : α → ℕ}
    {A : α → List (List (List ℕ))} {t z : α → List (List ℕ)} {c : α → List ℕ}
    (hP : ComputableInPolyTime P input encCompressedParams)
    (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encCompressedMatrixResidues)
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hz : ComputableInPolyTime z input encPolyVecResidues)
    (hc : ComputableInPolyTime c input (encList encNat)) :
    ComputableInPolyTime
      (fun x => compressedVerifierCommitmentResidues (P x) (d x) (A x) (t x) (z x) (c x))
      input encPolyVecResidues := by
  unfold compressedVerifierCommitmentResidues
  have hq : ComputableInPolyTime (fun x => (P x).q) input encNat := by fun_prop
  have hn : ComputableInPolyTime (fun x => (P x).n) input encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun x => (P x).k) input encUnary := by fun_prop
  have htH := computable_publicKeyHighTermResidues hq hd ht
  have hf := ComputableInPolyTime.fst input encUnary
  have hi := ComputableInPolyTime.snd input encUnary
  have hrow := ComputableInPolyTime.listGetDWithInput (hA.comp hf) hi []
  have hAz := ComputableInPolyTime.negacyclicInnerResidues (hn.comp hf) (hq.comp hf) hrow
    (hz.comp hf)
  have htHi := ComputableInPolyTime.listGetDWithInput (htH.comp hf) hi []
  have hct := Cslib.computableInPolyTime_negacyclicMulResidues.comp
    (((hn.comp hf).prod (hq.comp hf)).prod ((hc.comp hf).prod htHi))
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk)
    (ComputableInPolyTime.subResidues (hq.comp hf) hAz hct)

private theorem computable_hintCommitRow {β : Type} {encB : β ↪ List Bool}
    {P : α → Params} {h : α → List (List Bool)} {w : α → List (List ℕ)}
    {op : ℕ → ℕ → Bool → ℕ → β}
    (hP : ComputableInPolyTime P input encCompressedParams)
    (hh : ComputableInPolyTime h input encCompressedHintVec)
    (hw : ComputableInPolyTime w input encPolyVecResidues)
    (hop : ∀ {γ : Type} {encG : γ ↪ List Bool} {q γ₂ : γ → ℕ} {hb : γ → Bool} {r : γ → ℕ},
      ComputableInPolyTime q encG encNat → ComputableInPolyTime γ₂ encG encNat →
      ComputableInPolyTime hb encG encBool → ComputableInPolyTime r encG encNat →
      ComputableInPolyTime (fun y => op (q y) (γ₂ y) (hb y) (r y)) encG encB) :
    ComputableInPolyTime
      (fun p : α × ℕ => (List.range (P p.1).n).map fun j =>
        op (P p.1).q (P p.1).γ₂ (((h p.1).getD p.2 []).getD j false)
          (((w p.1).getD p.2 []).getD j 0))
      (encProd input encUnary) (encList encB) := by
  let I := encProd input encUnary
  have hx := (ComputableInPolyTime.fst input encUnary).comp (ComputableInPolyTime.fst I encUnary)
  have hi := (ComputableInPolyTime.snd input encUnary).comp (ComputableInPolyTime.fst I encUnary)
  have hj := ComputableInPolyTime.snd I encUnary
  have hhij := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (hh.comp hx) hi []) hj false
  have hwij := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (hw.comp hx) hi []) hj 0
  have hcoeff := hop
    ((encCompressedParams_q_polyTime hP).comp hx)
    ((encCompressedParams_γ₂_polyTime hP).comp hx) hhij hwij
  simp only [Function.comp_def] at hcoeff
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : α × ℕ) (j : ℕ) =>
      op (P p.1).q (P p.1).γ₂ (((h p.1).getD p.2 []).getD j false)
        (((w p.1).getD p.2 []).getD j 0))
    (ComputableInPolyTime.range.comp
      ((encCompressedParams_n_polyTime hP).comp (ComputableInPolyTime.fst input encUnary))) hcoeff

private theorem computable_useHintVecResidues {P : α → Params} {d : α → ℕ}
    {A : α → List (List (List ℕ))} {t : α → List (List ℕ)}
    {f : α → CompressedForgeryResidues}
    (hP : ComputableInPolyTime P input encCompressedParams)
    (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encCompressedMatrixResidues)
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hf : ComputableInPolyTime f input encCompressedForgeryResidues) :
    ComputableInPolyTime
      (fun x => useHintVecResidues (P x) (d x) (A x) (t x) (f x))
      input encCompressedIntVec :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (encCompressedParams_k_polyTime hP))
    (computable_hintCommitRow hP (encCompressedForgeryResidues_h_polyTime hf)
      (computable_compressedVerifierCommitmentResidues hP hd hA ht
        (encCompressedForgeryResidues_z_polyTime hf) (encCompressedForgeryResidues_c_polyTime hf))
      computable_useHintResidue)

private theorem computable_ofCompressedForgeryResidues {P : α → Params} {d : α → ℕ}
    {A : α → List (List (List ℕ))} {t : α → List (List ℕ)}
    {f : α → CompressedForgeryResidues}
    (hP : ComputableInPolyTime P input encCompressedParams)
    (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encCompressedMatrixResidues)
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hf : ComputableInPolyTime f input encCompressedForgeryResidues) :
    ComputableInPolyTime
      (fun x => ofCompressedForgeryResidues (P x) (d x) (A x) (t x) (f x))
      input encSelfTargetCandidateResidues := by
  have hq := encCompressedParams_q_polyTime hP
  have hn := encCompressedParams_n_polyTime hP
  have hw := computable_compressedVerifierCommitmentResidues hP hd hA ht
    (encCompressedForgeryResidues_z_polyTime hf) (encCompressedForgeryResidues_c_polyTime hf)
  have hhRes := computable_hintCommitRow hP (encCompressedForgeryResidues_h_polyTime hf) hw
    computable_hintResidualResidue
  have hfst := ComputableInPolyTime.fst input encUnary
  have htL := computable_publicKeyLowPartResidues hq hd ht
  have hct := Cslib.computableInPolyTime_negacyclicMulResidues.comp
    (((hn.comp hfst).prod (hq.comp hfst)).prod
      (((encCompressedForgeryResidues_c_polyTime hf).comp hfst).prod
        (ComputableInPolyTime.listGetDWithInput (htL.comp hfst)
          (ComputableInPolyTime.snd input encUnary) [])))
  have hu : ComputableInPolyTime
      (fun x => compressedForgeryLowPartResidues (P x) (d x) (A x) (t x) (f x))
      input encPolyVecResidues :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (encCompressedParams_k_polyTime hP))
      (ComputableInPolyTime.addResidues (hq.comp hfst) hhRes hct)
  exact encSelfTargetCandidateResidues_mk_polyTime
    (encCompressedForgeryResidues_msg_polyTime hf) hu
    (encCompressedForgeryResidues_z_polyTime hf) (encCompressedForgeryResidues_c_polyTime hf)

private theorem decoder_polyTime {β : Type} {e : β ↪ List Bool} (D : Decoder e) :
    ComputableInPolyTime D.decode encBits e := by
  obtain ⟨_, _, h⟩ := D.computable
  exact h.computableInPolyTime

private theorem computable_input_secParam {P : ℕ → Params} [∀ κ, NeZero (P κ).q] :
    ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
          (fun κ => (P κ).q) => x.secParam)
      (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
        (fun κ => (P κ).q)) encUnary :=
  (ComputableInPolyTime.fst encUnary encBits).comp
    (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words) fun _ => rfl)

private theorem computable_input_sampleDecoded {P : ℕ → Params} [∀ κ, NeZero (P κ).q] :
    ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
          (fun κ => (P κ).q) =>
        ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (x.matrix, x.target)))
      (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
        (fun κ => (P κ).q)) (encProd encBits (encList encNat)) :=
  (decoder_polyTime ModuleLWE.sampleDecoder).comp <|
    (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words) fun _ => rfl)

private theorem computable_input_matrixResidues {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encCompressedParams) :
    ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
          (fun κ => (P κ).q) => compressedMatrixResidues x.matrix)
      (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
        (fun κ => (P κ).q)) encCompressedMatrixResidues := by
  have hPx := hP.comp (computable_input_secParam (P := P))
  have hrows := (decoder_polyTime (Decoder.list (Decoder.list Decoder.nat))).comp
    (computable_input_sampleDecoded (P := P)).fst'
  refine (ComputableInPolyTime.entryResidues (encCompressedParams_k_polyTime hPx)
    (encCompressedParams_ℓ_polyTime hPx) (encCompressedParams_n_polyTime hPx) hrows).of_enc_eq
    fun x => congrArg encCompressedMatrixResidues ?_
  simpa only [Function.comp_apply, ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc,
    compressedMatrixResidues] using (ModuleLWE.entryResidues_encodeMatrix x.matrix).symm

private theorem computable_input_targetResidues {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encCompressedParams) :
    ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
          (fun κ => (P κ).q) => polyVecResidues x.target)
      (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
        (fun κ => (P κ).q)) encPolyVecResidues := by
  have hPx := hP.comp (computable_input_secParam (P := P))
  refine (ComputableInPolyTime.chunkResidues (encCompressedParams_k_polyTime hPx)
    (encCompressedParams_n_polyTime hPx) (computable_input_sampleDecoded (P := P)).snd').of_enc_eq
    fun x => congrArg encPolyVecResidues ?_
  simpa only [Function.comp_apply, ModuleLWE.encodeSample,
    ModuleLWE.sampleDecoder.decode_enc] using
    (ModuleLWE.chunkResidues_flattenPolyVec x.target).symm

end PolyTimeHelpers

/-! ### Direct strict-PPT certificates for both reductions -/

section Certificates

variable {P : ℕ → Params} [∀ κ, NeZero (P κ).q]

private def compressedVerifyPost (d : ℕ → ℕ) (H : CompressedHashFamily P)
    (x : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
      (fun κ => (P κ).q))
    (f : CompressedForgeryResidues) : Bool :=
  let w₁ := ofIntVecList (P x.secParam).k (P x.secParam).n
    (useHintVecResidues (P x.secParam) (d x.secParam)
      (compressedMatrixResidues x.matrix) (polyVecResidues x.target) f)
  responseShortResidues (P x.secParam) f.z &&
    inBallResidues (P x.secParam).q (P x.secParam).τ f.c &&
    (polyResidues (H x.secParam (w₁, f.msg)) == f.c)

private theorem computable_compressedVerifyPost {d : ℕ → ℕ} {H : CompressedHashFamily P}
    (hP : ComputableInPolyTime P encUnary encCompressedParams)
    (hd : ComputableInPolyTime d encUnary encUnary) (hH : H.IsPolyTime) :
    ComputableInPolyTime (fun p => compressedVerifyPost d H p.1 p.2)
      (encProd (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
        (fun κ => (P κ).q)) encCompressedForgeryResidues) encBool := by
  let encIn := ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
    (fun κ => (P κ).q)
  have hfst := ComputableInPolyTime.fst encIn encCompressedForgeryResidues
  have hsnd := ComputableInPolyTime.snd encIn encCompressedForgeryResidues
  have hκ := (computable_input_secParam (P := P)).comp hfst
  have hPx := hP.comp hκ
  have hshort := computable_responseShortResidues hPx
    (encCompressedForgeryResidues_z_polyTime hsnd)
  have hball := computable_inBallResidues (encCompressedParams_q_polyTime hPx)
    (encCompressedParams_τ_polyTime hPx) (encCompressedForgeryResidues_c_polyTime hsnd)
  have hw₁List := computable_useHintVecResidues hPx (hd.comp hκ)
    ((computable_input_matrixResidues hP).comp hfst)
    ((computable_input_targetResidues hP).comp hfst) hsnd
  have hw₁Word : ComputableInPolyTime
      (fun p : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
          (fun κ => (P κ).q) × CompressedForgeryResidues =>
        encodeIntVec (ofIntVecList (P p.1.secParam).k (P p.1.secParam).n
          (useHintVecResidues (P p.1.secParam) (d p.1.secParam)
            (compressedMatrixResidues p.1.matrix) (polyVecResidues p.1.target) p.2)))
      (encProd encIn encCompressedForgeryResidues) encBits :=
    hw₁List.encoding_comp.of_enc_eq fun p => by
      simp only [encBits, Function.Embedding.coe_refl, id_eq, encodeIntVec,
        intVecList_ofIntVecList_useHintVecResidues, Function.comp_apply]
  have hHashIn := encCompressedHashInput_mk_polyTime P hκ hw₁Word
    (encCompressedForgeryResidues_msg_polyTime hsnd)
  have hEq := ComputableInPolyTime.beq (hH.comp hHashIn)
    (encCompressedForgeryResidues_c_polyTime hsnd)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hshort.prod hball)).prod hEq)

/-- **Uniform strict-PPT certificate for `compressedForgeryDistinguisher`.** When the parameter
family `P` is polynomial-time computable in `encCompressedParams`, the rounding width `d` is unary
polynomial-time, the hash family `H` is uniform polynomial-time, and the compressed forger `adv` is
uniform strict PPT, `compressedForgeryDistinguisher` is a uniform strict-PPT
`ModuleLWE.Distinguisher`. -/
theorem isPPT_compressedForgeryDistinguisher {d : ℕ → ℕ} {H : CompressedHashFamily P}
    {adv : CompressedForger P} (hP : ComputableInPolyTime P encUnary encCompressedParams)
    (hd : ComputableInPolyTime d encUnary encUnary) (hH : H.IsPolyTime) (hadv : adv.IsPPT) :
    ModuleLWE.Distinguisher.IsPPT fun κ =>
      compressedForgeryDistinguisher (P κ) (d κ) (H κ) (adv κ) := by
  refine (hadv.map_with (computable_compressedVerifyPost hP hd hH)).congr fun x => ?_
  simp only [compressedForgeryDistinguisher, compressedKoaExperiment, Functor.map_map,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  congr 1 with ⟨msg, σ⟩
  simp only [Function.comp_apply]
  congr 1
  dsimp only [compressedVerifyPost]
  rw [ofIntVecList_useHintVecResidues_eq (pk := ⟨x.matrix, x.target⟩)]
  simp only [compressedVerify, CompressedForgeryResidues.ofTyped, responseShortResidues_eq,
    inBallResidues_eq]
  apply congrArg fun b => PMF.pure (decide (ResponseShort (P x.secParam) σ.z) &&
    decide (InBall (P x.secParam).τ σ.c) && b)
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, polyResidues_injective.eq_iff]

/-- **Uniform strict-PPT certificate for `compressedSelfTargetReduction`.** When the parameter
family `P` is polynomial-time computable in `encCompressedParams`, the rounding width `d` is unary
polynomial-time, and the compressed forger `adv` is uniform strict PPT,
`compressedSelfTargetReduction` is a uniform strict-PPT `CompressedSelfTargetSolver`. -/
theorem isPPT_compressedSelfTargetReduction {d : ℕ → ℕ} {adv : CompressedForger P}
    (hP : ComputableInPolyTime P encUnary encCompressedParams)
    (hd : ComputableInPolyTime d encUnary encUnary) (hadv : adv.IsPPT) :
    CompressedSelfTargetSolver.IsPPT fun κ =>
      compressedSelfTargetReduction (P κ) (d κ) (adv κ) := by
  have hfst := ComputableInPolyTime.fst
    (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
      (fun κ => (P κ).q)) encCompressedForgeryResidues
  have hκ := (computable_input_secParam (P := P)).comp hfst
  let post (x : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
      (fun κ => (P κ).q)) (f : CompressedForgeryResidues) : SelfTargetCandidateResidues :=
    ofCompressedForgeryResidues (P x.secParam) (d x.secParam)
      (compressedMatrixResidues x.matrix) (polyVecResidues x.target) f
  have hpost : ComputableInPolyTime (fun p => post p.1 p.2)
      (encProd (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
        (fun κ => (P κ).q)) encCompressedForgeryResidues) encSelfTargetCandidateResidues :=
    computable_ofCompressedForgeryResidues (hP.comp hκ) (hd.comp hκ)
      ((computable_input_matrixResidues hP).comp hfst)
      ((computable_input_targetResidues hP).comp hfst)
      (ComputableInPolyTime.snd _ encCompressedForgeryResidues)
  refine (hadv.map_with hpost).congr fun x => ?_
  simp only [compressedSelfTargetReduction, post, Functor.map_map, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]
  congr 1 with ⟨msg, σ⟩
  simp only [Function.comp_apply, ofCompressedForgeryResidues_eq (pk := ⟨x.matrix, x.target⟩)]

end Certificates

/-! ### Fixed-hash self-target assumption and asymptotic bounds -/

/-- Uniform classical strict-PPT hardness of the fixed-hash self-target Module-SIS game
`selfTargetGame` over uniform public keys `uniformKeyLaw (P κ)` for the induced high-bits hash
`selfTargetHash (P κ) (H κ)` and radius schedule `ζ`: every uniform strict-PPT
`CompressedSelfTargetSolver` succeeds with negligible probability.

This assumption is novel to this library. The closest source is `SelfTargetMSIS` in
[BaiEtAl2021Dilithium], §6.1, which gives the solver oracle access to a random oracle `H`
(reduced to `ModuleSIS` by forking in `CslibFrontier.Crypto.Computational.SIS.SelfTargetFork`).
Here `H κ` is a fixed deterministic commitment hash family without oracle access (matching the
simplified fixed-hash model of `CslibFrontier.Crypto.Computational.MLDSA.KeyOnly`), so neither an
implication from `ModuleSIS` nor an implication to random-oracle `SelfTargetMSIS` is proved here.
For growing parameter families and cryptographic hash instantiations, plausibility reflects
heuristic standard-model hardness against uniform strict-PPT solvers given a fresh uniform pair
`(A, t)`. At trivial instances (for example `τ = 0` with the constant-zero hash), the assumption
fails (`not_fixedHashSelfTargetMSIS_constZero`). -/
def FixedHashSelfTargetMSIS (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (H : CompressedHashFamily P) (ζ : ℕ → ℕ) : Prop :=
  ∀ B : CompressedSelfTargetSolver P, B.IsPPT →
    Negligible fun κ =>
      (selfTargetGame (P κ) (uniformKeyLaw (P κ)) (selfTargetHash (P κ) (H κ)) (ζ κ)
        (B κ)).succProbability

/-- **Asymptotic Module-LWE key-switch bound for compressed key-only ML-DSA.** Under short-secret
decision Module-LWE (`DecisionModuleLWEWith`), the honest-key and uniform-key compressed key-only
forgery games are negligibly close for every uniform strict-PPT forger `adv`, parameter family `P`,
unary rounding-width schedule `d`, and polynomial-time commitment hash family `H`. -/
theorem negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith
    {P : ℕ → Params} [∀ κ, NeZero (P κ).q] {d : ℕ → ℕ}
    {secret : (κ : ℕ) → PMF (ZMod (P κ).q)}
    {H : CompressedHashFamily P} {adv : CompressedForger P}
    (hP : ComputableInPolyTime P encUnary encCompressedParams)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hH : H.IsPolyTime) (hadv : adv.IsPPT)
    (hmlwe : DecisionModuleLWEWith
      (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n) (fun κ => (P κ).q)
      (fun κ => PMF.pi fun _ : Fin (P κ).ℓ => PMF.pi fun _ : Fin (P κ).n => secret κ)
      (fun κ => PMF.pi fun _ : Fin (P κ).k => PMF.pi fun _ : Fin (P κ).n => secret κ)) :
    Negligible fun κ =>
      Game.advantage
        (compressedKoaGame (P κ) (d κ) (keyLaw (P κ) (secret κ)) (H κ) (adv κ))
        (compressedKoaGame (P κ) (d κ) (uniformKeyLaw (P κ)) (H κ) (adv κ)) := by
  have h := hmlwe _ (isPPT_compressedForgeryDistinguisher hP hd hH hadv)
  simpa only [compressedKoaGame_keyLaw, compressedKoaGame_uniformKeyLaw] using h

/-- Asymptotic security step for compressed key-only ML-DSA forgery: under short-secret decision
Module-LWE (`DecisionModuleLWEWith`) and the novel fixed-hash assumption `FixedHashSelfTargetMSIS`
for `H` at `compressedSelfTargetRadius (P κ) (d κ)`, every uniform strict-PPT compressed key-only
forger succeeds with negligible probability.

This lifts the finite inequality `succProbability_compressedKoaGame_le` to uniform strict-PPT
families via `isPPT_compressedForgeryDistinguisher` and `isPPT_compressedSelfTargetReduction`.
It remains a step in the simplified fixed-hash, full-pair, no-signing-query model rather than full
FIPS 204 EUF-CMA security. -/
theorem negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS
    {P : ℕ → Params} [∀ κ, NeZero (P κ).q] {d : ℕ → ℕ}
    (hvalid : ∀ κ, (P κ).Valid) (hγq : ∀ κ, 4 * (P κ).γ₂ < (P κ).q) (hdpos : ∀ κ, 0 < d κ)
    {secret : (κ : ℕ) → PMF (ZMod (P κ).q)}
    {H : CompressedHashFamily P} {adv : CompressedForger P}
    (hP : ComputableInPolyTime P encUnary encCompressedParams)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hH : H.IsPolyTime) (hadv : adv.IsPPT)
    (hmlwe : DecisionModuleLWEWith
      (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n) (fun κ => (P κ).q)
      (fun κ => PMF.pi fun _ : Fin (P κ).ℓ => PMF.pi fun _ : Fin (P κ).n => secret κ)
      (fun κ => PMF.pi fun _ : Fin (P κ).k => PMF.pi fun _ : Fin (P κ).n => secret κ))
    (hst : FixedHashSelfTargetMSIS P H (fun κ => compressedSelfTargetRadius (P κ) (d κ))) :
    Negligible fun κ =>
      (compressedKoaGame (P κ) (d κ) (keyLaw (P κ) (secret κ)) (H κ) (adv κ)).succProbability := by
  have h1 := hmlwe _ (isPPT_compressedForgeryDistinguisher hP hd hH hadv)
  have h2 := hst _ (isPPT_compressedSelfTargetReduction hP hd hadv)
  negligible [ModuleLWE.advantage, Game.succProbability] using
    fun κ => succProbability_compressedKoaGame_le (hvalid κ) (hγq κ) (hdpos κ) (secret κ)
      (H κ) (adv κ)

end Cslib.Crypto.MLDSA
