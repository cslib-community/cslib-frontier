/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Word-Level KZG Polynomial Commitments and Uniform Strict-PPT Certificates

Word-level realization of the Kate–Zaverucha–Goldberg (KZG) polynomial commitment scheme
([KateZaveruchaGoldberg2010]) over any `P : Cslib.Crypto.PairingGroupFamily`, bridging the
algebraic operations of `CslibFrontier/Crypto/Protocols/KZG.lean`:

1. **SRS encodings, setup, and instance bundling (`KZGSRSWord`, `KZGSRS.toWord`, `encKZGSRS`,
   `KZGInstance`, `KZGOpeningWord`, `kzgSetupWord`, `kzgSampleSetupWord`):** bit-string encodings
   via `enc_structure`, canonical decoders, deterministic polynomial-time SRS generation
   (`computableInPolyTime_kzgSetupWord`), and approximate uniform `sampleExp`-based PPT setup
   within statistical distance `1 / 2 ^ n` (`closeTo_kzgSampleSetupWord`).
2. **Modular coefficient arithmetic & shared MSM (`groupMsmWord`, `kzgCommitWord`,
   `kzgCommitG1Word`, `polyDivSubMod`, `nodalPolyMod`, `interpPolyMod`, `multiQuotientMod`):**
   computes commitments in `G₀` and `G₁`, single-point Ruffini/Horner quotients `(f - f(z))/(X - z)`
   modulo `q`, nodal/Lagrange interpolants, and iterated multi-point quotients modulo prime `q`
   with `ComputableInPolyTime` / `IsPPTOn` certificates.
3. **Word-level opening, verification, completeness, and homomorphism (`kzgOpenSingleWord`,
   `kzgVerifySingleWord`, `kzgOpenMultiWord`, `kzgVerifyMultiWord`):** exact encoding bridges to
   `kzgCommit`, `kzgOpenSingle`, `kzgVerifySingle`, `kzgOpenMulti`, and `kzgVerifyMulti`,
   word-level additive/scalar commitment and opening homomorphisms, single- and multi-point
   completeness (`kzgVerifySingleWord_openSingleWord`, `kzgVerifyMultiWord_openMultiWord`), and
   singleton batch agreement (`kzgVerifyMultiWord_singleton`).

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability Protocols Protocols.KZG Polynomial Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section Encodings

/-- Raw word representation of a KZG structured reference string: lists of bit-string group
elements for `[τ ^ i]₀` and `[τ ^ i]₁`, plus `[τ]₁`. -/
@[ext] structure KZGSRSWord where
  /-- Encoded `G₀` powers `[τ ^ i]₀` for `0 ≤ i ≤ deg`. -/
  g0Pow : List (List Bool)
  /-- Encoded `G₁` trapdoor point `[τ]₁`. -/
  g1Tau : List Bool
  /-- Encoded `G₁` powers `[τ ^ i]₁` for `0 ≤ i ≤ deg`. -/
  g1Pow : List (List Bool)
  deriving DecidableEq

/-- Framed bit-string encoding of `KZGSRSWord`. -/
enc_structure encKZGSRSWord : KZGSRSWord where
  g0Pow : (encList encBits),
  g1Tau : encBits,
  g1Pow : (encList encBits)

/-- Word-level opening record `(value, proof)` with natural residue `value` and encoded `G₀`
proof word. -/
@[ext] structure KZGOpeningWord where
  /-- Claimed evaluation residue modulo `P.G₀.order desc`. -/
  value : ℕ
  /-- Encoded proof group element in `P.G₀`. -/
  proof : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `KZGOpeningWord`: binary value followed by proof bit string. -/
enc_structure encKZGOpeningWord : KZGOpeningWord where
  value : encNat,
  proof : encBits

/-- Convert a typed `KZGSRS P desc d` to its canonical `KZGSRSWord`. -/
@[expose] def kzgSRSToWord {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (srs : KZGSRS P desc d) : KZGSRSWord where
  g0Pow := List.ofFn fun i => P.G₀.encode desc (srs.g0Pow i)
  g1Tau := P.G₁.encode desc srs.g1Tau
  g1Pow := List.ofFn fun i => P.G₁.encode desc (srs.g1Pow i)

/-- Convert a typed single-point KZG opening to its canonical `KZGOpeningWord`. -/
@[expose] def kzgOpeningToWord {P : PairingGroupFamily} (desc : P.G₀.Desc)
    (opening : PolyCommitScheme.Opening (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) :
    KZGOpeningWord where
  value := opening.value.val
  proof := P.G₀.encode desc opening.proof

theorem kzgSRSToWord_injective (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    Function.Injective (kzgSRSToWord (P := P) (desc := desc) (d := d)) := by
  intro s₁ s₂ h
  have h0 : List.ofFn (fun i => P.G₀.encode desc (s₁.g0Pow i)) =
      List.ofFn (fun i => P.G₀.encode desc (s₂.g0Pow i)) := congrArg KZGSRSWord.g0Pow h
  have ht : P.G₁.encode desc s₁.g1Tau = P.G₁.encode desc s₂.g1Tau :=
    congrArg KZGSRSWord.g1Tau h
  have h1 : List.ofFn (fun i => P.G₁.encode desc (s₁.g1Pow i)) =
      List.ofFn (fun i => P.G₁.encode desc (s₂.g1Pow i)) := congrArg KZGSRSWord.g1Pow h
  cases s₁ with | mk a0 at1 a1 =>
  cases s₂ with | mk b0 bt1 b1 =>
  dsimp only at h0 ht h1
  congr 1
  · funext i
    have hi := congrArg (fun l => l[i.val]?.getD []) h0
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta] at hi
    exact P.G₀.encode_injective desc hi
  · exact P.G₁.encode_injective desc ht
  · funext i
    have hi := congrArg (fun l => l[i.val]?.getD []) h1
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta] at hi
    exact P.G₁.encode_injective desc hi

/-- Canonical injective bit-string encoding of `KZGSRS P desc d`. -/
@[expose] def encKZGSRS (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    KZGSRS P desc d ↪ List Bool where
  toFun srs := encKZGSRSWord (kzgSRSToWord srs)
  inj' := encKZGSRSWord.injective.comp (kzgSRSToWord_injective P desc d)

theorem encKZGSRS_apply (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (srs : KZGSRS P desc d) :
    encKZGSRS P desc d srs = encKZGSRSWord (kzgSRSToWord srs) := rfl

/-- Decode any bit string into a `KZGSRSWord`, inverting `encKZGSRSWord`. -/
@[expose] def decodeKZGSRSWord (w : List Bool) : KZGSRSWord :=
  let dec := Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  let (g0Pow, g1Tau, g1Pow) := dec.decode w
  ⟨g0Pow, g1Tau, g1Pow⟩

theorem decodeKZGSRSWord_encKZGSRSWord (srsW : KZGSRSWord) :
    decodeKZGSRSWord (encKZGSRSWord srsW) = srsW := by
  let dec := Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  have h : dec.decode (encKZGSRSWord srsW) = (srsW.g0Pow, srsW.g1Tau, srsW.g1Pow) :=
    dec.decode_enc (srsW.g0Pow, srsW.g1Tau, srsW.g1Pow)
  change KZGSRSWord.mk (dec.decode (encKZGSRSWord srsW)).1
    (dec.decode (encKZGSRSWord srsW)).2.1 (dec.decode (encKZGSRSWord srsW)).2.2 = srsW
  rw [h]

@[simp] theorem decodeKZGSRSWord_encKZGSRS (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (srs : KZGSRS P desc d) :
    decodeKZGSRSWord (encKZGSRS P desc d srs) = kzgSRSToWord srs :=
  decodeKZGSRSWord_encKZGSRSWord (kzgSRSToWord srs)

/-- Decoding a bit string to `KZGSRSWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeKZGSRSWord :
    ComputableInPolyTime decodeKZGSRSWord encBits encKZGSRSWord := by
  let dec := Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  have hdec : ComputableInPolyTime dec.decode encBits
      (encProd (encList encBits) (encProd encBits (encList encBits))) :=
    dec.computableInPolyTime
  exact (encKZGSRSWord_mk_polyTime hdec.fst' hdec.snd'.fst' hdec.snd'.snd').of_enc_eq
    fun _ => rfl

/-- Bundled public KZG parameters: group parameters `desc`, max degree `degree`, and SRS. -/
structure KZGInstance (P : PairingGroupFamily) where
  /-- Public pairing-group parameters. -/
  desc : P.G₀.Desc
  /-- Supported maximum polynomial degree `d`. -/
  degree : ℕ
  /-- Structured reference string for degree `d`. -/
  srs : KZGSRS P desc degree

/-- Encoding of a `KZGInstance`: `P.G₀.encDesc`, unary `degree`, and `encKZGSRS`. -/
enc_structure encKZGInstance (P : PairingGroupFamily) : KZGInstance P where
  desc : P.G₀.encDesc,
  degree : encUnary,
  srs : (encKZGSRS P desc degree) using (encKZGSRS P desc degree).injective

/-- Encoding of a `KZGInstance` paired with a natural-number list (polynomial coefficients or
evaluation points). -/
abbrev encKZGNatListInput (P : PairingGroupFamily) :
    (KZGInstance P × List ℕ) ↪ List Bool :=
  encProd (encKZGInstance P) (encList encNat)

/-- Canonical bit-string predicate for a field scalar `< q` in little-endian binary without
trailing zeros. -/
@[expose] def CanonicalScalarWord (q : ℕ) (w : List Bool) : Prop :=
  ofBits w < q ∧ (ofBits w).bits = w

/-- Boolean decision test for `CanonicalScalarWord q w`. -/
@[expose] def canonicalScalarWordBool (q : ℕ) (w : List Bool) : Bool :=
  decide (ofBits w < q) && decide ((ofBits w).bits = w)

theorem canonicalScalarWordBool_eq_true_iff (q : ℕ) (w : List Bool) :
    canonicalScalarWordBool q w = true ↔ CanonicalScalarWord q w := by
  simp [canonicalScalarWordBool, CanonicalScalarWord]

@[fun_prop] theorem computableInPolyTime_canonicalScalarWordBool :
    ComputableInPolyTime (fun p : ℕ × List Bool => canonicalScalarWordBool p.1 p.2)
      (encProd encNat encBits) encBool := by
  unfold canonicalScalarWordBool
  fun_prop

/-- Canonical binary encoding of `ZMod q` via least-significant-first `val.bits` (for `NeZero q`).
-/
@[expose] def encZModBits (q : ℕ) [NeZero q] : ZMod q ↪ List Bool where
  toFun a := a.val.bits
  inj' _ _ h := ZMod.val_injective q (encNat.injective h)

/-- Interpret a list of natural-number coefficients (constant term first) as a polynomial over
`ZMod q`. -/
@[expose] noncomputable def polyOfNatList (q : ℕ) (coeffs : List ℕ) : Polynomial (ZMod q) :=
  Polynomial.ofCoeffList (coeffs.map Nat.cast)

/-- Canonical reduced coefficient list of a polynomial `f` over `ZMod q`: empty for `f = 0`, and
`f.natDegree + 1` canonical `< q` entries otherwise. -/
@[expose] noncomputable def polyCanonicalCoeffs (q : ℕ) (f : Polynomial (ZMod q)) : List ℕ :=
  (List.range (if f = 0 then 0 else f.natDegree + 1)).map fun i => (f.coeff i).val

/-- Fixed-length `(d + 1)` reduced coefficient list of `f` over `ZMod q`. -/
@[expose] noncomputable def polyCoeffsBelow (q d : ℕ) (f : Polynomial (ZMod q)) : List ℕ :=
  (f.coeffsBelow (d + 1)).map ZMod.val

theorem polyOfNatList_polyCanonicalCoeffs (q : ℕ) [NeZero q] (f : Polynomial (ZMod q)) :
    polyOfNatList q (polyCanonicalCoeffs q f) = f := by
  ext i
  simp only [polyOfNatList, polyCanonicalCoeffs, List.map_map, Function.comp_def, coeff_ofCoeffList]
  by_cases hf : f = 0
  · simp [hf]
  · simp only [hf, ↓reduceIte, ZMod.natCast_zmod_val]
    by_cases hi : i < f.natDegree + 1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
        coeff_eq_zero_of_natDegree_lt (by omega)]

theorem polyOfNatList_polyCoeffsBelow {q d : ℕ} [NeZero q] {f : Polynomial (ZMod q)}
    (hf : f.natDegree ≤ d) :
    polyOfNatList q (polyCoeffsBelow q d f) = f := by
  have hmap : (polyCoeffsBelow q d f).map (Nat.cast : ℕ → ZMod q) = f.coeffsBelow (d + 1) := by
    simp only [polyCoeffsBelow, List.map_map, Function.comp_def, ZMod.natCast_zmod_val,
      List.map_id']
  rw [polyOfNatList, hmap]
  exact ofCoeffList_coeffsBelow (Nat.lt_succ_of_le hf)

end Encodings

section SRSSetup

/-- Deterministic word-level SRS generation from group description `d`, unary degree bound `deg`,
and natural trapdoor `τ`. -/
@[expose] def kzgSetupWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg τ : ℕ) : KZGSRSWord :=
  let q := P.G₀.order d
  let g0 := P.G₀.encode d (P.G₀.generator d)
  let g1 := P.G₁.encode d (P.G₁.generator d)
  { g0Pow := (List.range (deg + 1)).map fun i => P.G₀.smul (d, powMod q τ i, g0)
    g1Tau := P.G₁.smul (d, τ, g1)
    g1Pow := (List.range (deg + 1)).map fun i => P.G₁.smul (d, powMod q τ i, g1) }

theorem kzgSetupWord_eq_toWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg τ : ℕ) :
    kzgSetupWord P d deg τ =
      kzgSRSToWord (KZGSRS.setup P d deg (τ : ZMod (P.G₀.order d))) := by
  have hpow (i : ℕ) :
      ((powMod (P.G₀.order d) τ i : ℕ) : ZMod (P.G₀.order d)) = (τ : ZMod (P.G₀.order d)) ^ i := by
    rw [powMod_of_ne_zero (P.G₀.prime_order d).ne_zero, ZMod.natCast_mod, Nat.cast_pow]
  refine KZGSRSWord.ext ?_ ?_ ?_
  · apply List.ext_getElem (by simp [kzgSetupWord, kzgSRSToWord])
    intro i hi₁ hi₂
    simp only [kzgSetupWord, kzgSRSToWord, KZGSRS.setup, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, P.G₀.smul_encode, hpow]
  · simp [kzgSetupWord, kzgSRSToWord, KZGSRS.setup, P.G₁.smul_encode]
  · apply List.ext_getElem (by simp [kzgSetupWord, kzgSRSToWord])
    intro i hi₁ hi₂
    simp only [kzgSetupWord, kzgSRSToWord, KZGSRS.setup, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, P.G₁.smul_encode, hpow]

private theorem computableInPolyTime_kzgSetupPow (P : PairingGroupFamily)
    (G : P.G₀.Companion) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ =>
        (List.range (p.2.1 + 1)).map fun i =>
          G.smul (p.1, powMod (P.G₀.order p.1) p.2.2 i, G.encode p.1 (G.generator p.1)))
      (encProd P.G₀.encDesc (encProd encUnary encNat)) (encList encBits) := by
  let E := encProd P.G₀.encDesc (encProd encUnary encNat)
  have hd : ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => p.1) E P.G₀.encDesc := by fun_prop
  have hdeg : ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => p.2.1 + 1) E encUnary :=
    ComputableInPolyTime.unary_add' (by fun_prop) (.const 1)
  have hlist : ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => List.range (p.2.1 + 1)) E
      (encList encUnary) := ComputableInPolyTime.range.comp hdeg
  refine ComputableInPolyTime.mapWith (encP := E) (encA := encUnary) (encB := encBits)
    (f := fun q : (P.G₀.Desc × ℕ × ℕ) × ℕ =>
      G.smul (q.1.1, powMod (P.G₀.order q.1.1) q.1.2.2 q.2, G.encode q.1.1 (G.generator q.1.1)))
    ?_ (.id') hlist
  let Q := encProd E encUnary
  have hqd : ComputableInPolyTime (fun q : (P.G₀.Desc × ℕ × ℕ) × ℕ => q.1.1) Q P.G₀.encDesc := by
    fun_prop
  have hqτ : ComputableInPolyTime (fun q : (P.G₀.Desc × ℕ × ℕ) × ℕ => q.1.2.2) Q encNat := by
    fun_prop
  have hqord := P.G₀.computableInPolyTime_order.comp hqd
  have hqi : ComputableInPolyTime (fun q : (P.G₀.Desc × ℕ × ℕ) × ℕ => q.2) Q encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hpow := computableInPolyTime_powMod hqord hqτ hqi
  have hgen := G.computableInPolyTime_encode_generator hqd
  exact G.computableInPolyTime_smul.comp (hqd.prod (hpow.prod hgen))

/-- Word-level KZG SRS setup is computable in polynomial time in `(d, deg, τ)` with `deg` in
unary and `τ` in binary. -/
@[fun_prop] theorem computableInPolyTime_kzgSetupWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => kzgSetupWord P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encUnary encNat)) encKZGSRSWord := by
  let E := encProd P.G₀.encDesc (encProd encUnary encNat)
  have hd : ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => p.1) E P.G₀.encDesc := by fun_prop
  have hg0 := computableInPolyTime_kzgSetupPow P P.G₀.self
  have hg1 := computableInPolyTime_kzgSetupPow P P.G₁
  have htau : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ =>
        P.G₁.smul (p.1, p.2.2, P.G₁.encode p.1 (P.G₁.generator p.1))) E encBits :=
    P.G₁.computableInPolyTime_smul.comp
      (hd.prod ((by fun_prop : ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => p.2.2) E
        encNat).prod (P.G₁.computableInPolyTime_encode_generator hd)))
  exact (encKZGSRSWord_mk_polyTime hg0 htau hg1).of_enc_eq fun _ => rfl

/-- Fair-coin PPT KZG SRS sampler drawing `τ ← P.G₀.sampleExp n d` and evaluating
`kzgSetupWord`. -/
@[expose] noncomputable def kzgSampleSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (deg : ℕ) : ProbComp KZGSRSWord := do
  let τ ← P.G₀.sampleExp n d
  return kzgSetupWord P d deg τ

/-- Fair-coin PPT `KZGInstance` sampler drawing `τ ← P.G₀.sampleExp n d`. -/
@[expose] noncomputable def kzgSampleInstance (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (deg : ℕ) : ProbComp (KZGInstance P) := do
  let τ ← P.G₀.sampleExp n d
  return ⟨d, deg, KZGSRS.setup P d deg (τ : ZMod (P.G₀.order d))⟩

/-- `kzgSampleSetupWord` is uniformly strict PPT in `(1^n, d, 1^deg)`. -/
theorem isPPTOn_kzgSampleSetupWord (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encUnary)) encKZGSRSWord
      fun p => kzgSampleSetupWord P p.1 p.2.1 p.2.2 := by
  unfold kzgSampleSetupWord
  refine (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with ?_
  let Q := encProd (encProd encUnary (encProd P.G₀.encDesc encUnary)) encNat
  have hd : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ => q.1.2.1) Q P.G₀.encDesc := by
    fun_prop
  have hdeg : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ => q.1.2.2) Q encUnary := by
    fun_prop
  have htau : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ => q.2) Q encNat := by
    fun_prop
  exact ((computableInPolyTime_kzgSetupWord P).comp (hd.prod (hdeg.prod htau))).isPPTOn

/-- `kzgSampleInstance` is uniformly strict PPT in `(1^n, d, 1^deg)`. -/
theorem isPPTOn_kzgSampleInstance (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encUnary)) (encKZGInstance P)
      fun p => kzgSampleInstance P p.1 p.2.1 p.2.2 := by
  unfold kzgSampleInstance
  refine (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with ?_
  let Q := encProd (encProd encUnary (encProd P.G₀.encDesc encUnary)) encNat
  have hd : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ => q.1.2.1) Q P.G₀.encDesc := by
    fun_prop
  have hdeg : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ => q.1.2.2) Q encUnary := by
    fun_prop
  have htau : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ => q.2) Q encNat := by
    fun_prop
  have hsrsWord := (computableInPolyTime_kzgSetupWord P).comp (hd.prod (hdeg.prod htau))
  have hsrsBits : ComputableInPolyTime
      (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ =>
        encKZGSRS P q.1.2.1 q.1.2.2 (KZGSRS.setup P q.1.2.1 q.1.2.2 (q.2 : ZMod _)))
      Q encBits := by
    have hwordEnc : ComputableInPolyTime (fun w : KZGSRSWord => encKZGSRSWord w)
        encKZGSRSWord encBits :=
      ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
    refine (hwordEnc.comp hsrsWord).of_enc_eq fun q => ?_
    simp only [encBits_apply, Function.comp_apply, encKZGSRS_apply, kzgSetupWord_eq_toWord]
  exact (encKZGInstance_mk_polyTime P hd hdeg hsrsBits).isPPTOn

/-- Statistical closeness of `kzgSampleSetupWord P n d deg` to the ideal uniform-trapdoor SRS word
distribution within `1 / 2 ^ n`. -/
theorem closeTo_kzgSampleSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (deg : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
        fun τ => kzgSRSToWord (KZGSRS.setup P d deg τ))
      (ProbComp.eval (kzgSampleSetupWord P n d deg)) (1 / 2 ^ n : ℝ≥0) := by
  have heval :
      ProbComp.eval (kzgSampleSetupWord P n d deg) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
          fun τ => kzgSRSToWord (KZGSRS.setup P d deg τ) := by
    simp only [kzgSampleSetupWord, ProbComp.eval_bind, ProbComp.eval_pure, kzgSetupWord_eq_toWord]
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  rw [heval]
  exact (P.G₀.closeTo_uniform_sampleExp n d).map _

/-- Statistical closeness of `kzgSampleInstance P n d deg` to the ideal uniform-trapdoor
`KZGInstance` distribution within `1 / 2 ^ n`. -/
theorem closeTo_kzgSampleInstance (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (deg : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
        fun τ => ⟨d, deg, KZGSRS.setup P d deg τ⟩)
      (ProbComp.eval (kzgSampleInstance P n d deg)) (1 / 2 ^ n : ℝ≥0) := by
  have heval :
      ProbComp.eval (kzgSampleInstance P n d deg) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
          fun τ => (⟨d, deg, KZGSRS.setup P d deg τ⟩ : KZGInstance P) := by
    simp only [kzgSampleInstance, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  rw [heval]
  exact (P.G₀.closeTo_uniform_sampleExp n d).map _

end SRSSetup

section SharedMSM

/-- Shared word-level multi-scalar multiplication over any companion `C` of `F`: computes
`∑ i, (coeffs[i] : ZMod q) • gens[i]` starting from the encoded identity `C.encode d 0`. -/
@[expose] def groupMsmWord {F : PrimeOrderGroupFamily} (C : F.Companion) (d : F.Desc)
    (coeffs : List ℕ) (gens : List (List Bool)) : List Bool :=
  let zero := C.smul (d, 0, C.encode d (C.generator d))
  (coeffs.zip gens).foldl (fun acc p => C.add (d, acc, C.smul (d, p.1, p.2))) zero

private theorem groupMsmWord_fold_pairs {F : PrimeOrderGroupFamily} (C : F.Companion)
    (d : F.Desc) (init : C.Carrier d) (pairs : List (ℕ × C.Carrier d)) :
    pairs.foldl
        (fun acc p => C.add (d, acc, C.smul (d, p.1, C.encode d p.2))) (C.encode d init) =
      C.encode d (init + (pairs.map fun p => (p.1 : ZMod (F.order d)) • p.2).sum) := by
  induction pairs generalizing init with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, C.smul_encode, C.add_encode, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem list_sum_eq_sum_range_getD {M : Type*} [AddCommMonoid M] (l : List M) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, List.getD_cons_zero,
      List.getD_cons_succ, add_comm]

theorem groupMsmWord_ofFn_eq {F : PrimeOrderGroupFamily} (C : F.Companion) (d : F.Desc)
    (k : ℕ) (coeffs : List ℕ) (G : Fin (k + 1) → C.Carrier d) :
    groupMsmWord C d coeffs (List.ofFn fun i => C.encode d (G i)) =
      C.encode d
        (∑ i : Fin (k + 1), (polyOfNatList (F.order d) coeffs).coeff i.val • G i) := by
  let gs := List.ofFn G
  have hgens : (List.ofFn fun i => C.encode d (G i)) = gs.map (C.encode d) := by
    simp [gs, List.ofFn_eq_map]
  have hzero : C.smul (d, 0, C.encode d (C.generator d)) = C.encode d 0 := by
    rw [C.smul_encode, Nat.cast_zero, zero_smul]
  have hzip : coeffs.zip (gs.map (C.encode d)) =
      (coeffs.zip gs).map fun p => (p.1, C.encode d p.2) := by
    rw [List.zip_map_right]
    rfl
  rw [groupMsmWord, hgens, hzero, hzip, List.foldl_map]
  change (coeffs.zip gs).foldl
      (fun acc p => C.add (d, acc, C.smul (d, p.1, C.encode d p.2))) (C.encode d 0) = _
  rw [groupMsmWord_fold_pairs, zero_add]
  congr 1
  let terms := (coeffs.zip gs).map fun p => (p.1 : ZMod (F.order d)) • p.2
  rw [list_sum_eq_sum_range_getD terms]
  have hlen : terms.length = min coeffs.length (k + 1) := by simp [terms, gs]
  let termFn : ℕ → C.Carrier d := fun i =>
    if hi : i < k + 1 then (polyOfNatList (F.order d) coeffs).coeff i • G ⟨i, hi⟩ else 0
  have hfin : (∑ i : Fin (k + 1), (polyOfNatList (F.order d) coeffs).coeff i.val • G i) =
      ∑ i ∈ Finset.range (k + 1), termFn i := by
    have h1 : (∑ i : Fin (k + 1), (polyOfNatList (F.order d) coeffs).coeff i.val • G i) =
        ∑ i : Fin (k + 1), termFn i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [termFn]
      simp only [i.isLt, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range termFn]
  rw [hfin, hlen]
  refine Eq.trans ?_
    (Finset.sum_subset (f := termFn) (Finset.range_mono (Nat.min_le_right coeffs.length (k + 1)))
      ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : i < coeffs.length := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.min_le_left _ _)
    have hi2 : i < k + 1 := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.min_le_right _ _)
    have hlenT : i < terms.length := by rw [hlen]; exact Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlenT, Option.getD_some]
    simp only [terms, List.getElem_map, List.getElem_zip, gs, List.getElem_ofFn, termFn, hi2,
      ↓reduceDIte, polyOfNatList, coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi1, Option.map_some, Option.getD_some]
  · intro i hi hni
    simp only [Finset.mem_range, not_lt] at hi hni
    have hic : coeffs.length ≤ i := by omega
    simp only [termFn, hi, ↓reduceDIte, polyOfNatList, coeff_ofCoeffList,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hic, Option.map_none,
      Option.getD_none, zero_smul]

/-- `groupMsmWord` is computable in polynomial time whenever every candidate basis word in `gens`
is a valid `C.encode` image. -/
theorem computableInPolyTime_groupMsmWord {F : PrimeOrderGroupFamily} (C : F.Companion)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {coeffs : γ → List ℕ} {gens : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList encNat))
    (hgens : ComputableInPolyTime gens encIn (encList encBits))
    (hvalid : ∀ x w, w ∈ gens x → ∃ y : C.Carrier (d x), w = C.encode (d x) y) :
    ComputableInPolyTime (fun x => groupMsmWord C (d x) (coeffs x) (gens x)) encIn encBits := by
  obtain ⟨c, k, hlen⟩ := C.toFamily.exists_length_encode_le
  have hzero : ComputableInPolyTime
      (fun x => C.smul (d x, 0, C.encode (d x) (C.generator (d x)))) encIn encBits :=
    C.computableInPolyTime_smul.comp
      (hd.prod ((ComputableInPolyTime.const 0).prod (C.computableInPolyTime_encode_generator hd)))
  have hpairs : ComputableInPolyTime (fun x => (coeffs x).zip (gens x)) encIn
      (encList (encProd encNat encBits)) :=
    (ComputableInPolyTime.zip encNat encBits).comp (hcoeffs.prod hgens)
  have hstep : ComputableInPolyTime
      (fun q : (F.Desc × List Bool) × (ℕ × List Bool) =>
        C.add (q.1.1, q.1.2, C.smul (q.1.1, q.2.1, q.2.2)))
      (encProd (encProd F.encDesc encBits) (encProd encNat encBits)) encBits := by
    let Q := encProd (encProd F.encDesc encBits) (encProd encNat encBits)
    have hqd : ComputableInPolyTime (fun q : (F.Desc × List Bool) × (ℕ × List Bool) => q.1.1)
        Q F.encDesc := by fun_prop
    have hqacc : ComputableInPolyTime (fun q : (F.Desc × List Bool) × (ℕ × List Bool) => q.1.2)
        Q encBits := by fun_prop
    have hqp : ComputableInPolyTime (fun q : (F.Desc × List Bool) × (ℕ × List Bool) => q.2)
        Q (encProd encNat encBits) := by fun_prop
    have hqsmul := C.computableInPolyTime_smul.comp (hqd.prod hqp)
    exact C.computableInPolyTime_add.comp (hqd.prod (hqacc.prod hqsmul))
  have hsize : PolyBounded (fun x => (encIn x).length)
      (fun x => c * ((F.encDesc (d x)).length + 1) ^ k) :=
    (PolyBounded.const c).mul (((hd.polyBounded_length.add (.const 1))).pow k)
  refine ComputableInPolyTime.foldlWith_inv (encP := F.encDesc) (encA := encProd encNat encBits)
    (encB := encBits) (encL := encList (encProd encNat encBits))
    (step := fun d acc p => C.add (d, acc, C.smul (d, p.1, p.2)))
    hd hpairs hzero hstep (fun x acc => ∃ g : C.Carrier (d x), acc = C.encode (d x) g)
    (fun x => ⟨0, by rw [C.smul_encode, Nat.cast_zero, zero_smul]⟩)
    (fun x acc a ha ⟨g, hg⟩ => ?_) hsize (fun x acc ⟨g, hg⟩ => by
      simpa only [encBits_apply, hg] using hlen (d x) g)
  obtain ⟨y, hy⟩ := hvalid x a.2 (List.of_mem_zip ha).2
  exact ⟨g + (a.1 : ZMod (F.order (d x))) • y, by rw [hg, hy, C.smul_encode, C.add_encode]⟩

/-- Word-level KZG commitment in `G₀`. -/
@[expose] def kzgCommitWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (coeffs : List ℕ) : List Bool :=
  groupMsmWord P.G₀.self d coeffs srsW.g0Pow

/-- Word-level auxiliary KZG commitment in `G₁`. -/
@[expose] def kzgCommitG1Word (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (coeffs : List ℕ) : List Bool :=
  groupMsmWord P.G₁ d coeffs srsW.g1Pow

theorem kzgCommitWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (coeffs : List ℕ) :
    kzgCommitWord P d (kzgSRSToWord srs) coeffs =
      P.G₀.encode d (kzgCommit srs (polyOfNatList (P.G₀.order d) coeffs)) :=
  groupMsmWord_ofFn_eq P.G₀.self d deg coeffs srs.g0Pow

theorem kzgCommitG1Word_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (coeffs : List ℕ) :
    kzgCommitG1Word P d (kzgSRSToWord srs) coeffs =
      P.G₁.encode d (kzgCommitG1 srs (polyOfNatList (P.G₀.order d) coeffs)) :=
  groupMsmWord_ofFn_eq P.G₁ d deg coeffs srs.g1Pow

private theorem g0Pow_toWord_valid (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) {w : List Bool} (hw : w ∈ (kzgSRSToWord srs).g0Pow) :
    ∃ y : P.G₀.Carrier d, w = P.G₀.encode d y := by
  simp only [kzgSRSToWord, List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  exact ⟨srs.g0Pow i, rfl⟩

private theorem g1Pow_toWord_valid (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) {w : List Bool} (hw : w ∈ (kzgSRSToWord srs).g1Pow) :
    ∃ y : P.G₁.Carrier d, w = P.G₁.encode d y := by
  simp only [kzgSRSToWord, List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  exact ⟨srs.g1Pow i, rfl⟩

/-- `kzgCommitWord` on a `KZGInstance` and binary coefficient list is computable in polynomial time.
-/
@[fun_prop] theorem computableInPolyTime_kzgCommitWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : KZGInstance P × List ℕ => kzgCommitWord P p.1.desc (kzgSRSToWord p.1.srs) p.2)
      (encKZGNatListInput P) encBits := by
  let E := encProd (encKZGInstance P) (encList encNat)
  have hinst : ComputableInPolyTime (fun p : KZGInstance P × List ℕ => p.1) E
      (encKZGInstance P) := by fun_prop
  have hd : ComputableInPolyTime (fun p : KZGInstance P × List ℕ => p.1.desc) E P.G₀.encDesc :=
    encKZGInstance_desc_polyTime P hinst
  have hsrsWord : ComputableInPolyTime
      (fun p : KZGInstance P × List ℕ => kzgSRSToWord p.1.srs) E encKZGSRSWord := by
    have hsrsBits := encKZGInstance_srs_polyTime P hinst
    have hdec := computableInPolyTime_decodeKZGSRSWord.comp hsrsBits
    refine hdec.of_enc_eq fun p => ?_
    simp only [Function.comp_apply, decodeKZGSRSWord_encKZGSRS]
  exact computableInPolyTime_groupMsmWord P.G₀.self hd (by fun_prop)
    (encKZGSRSWord_g0Pow_polyTime hsrsWord) fun p w hw => g0Pow_toWord_valid P p.1.desc _ p.1.srs hw

/-- `kzgCommitG1Word` on a `KZGInstance` and binary coefficient list is computable in polynomial
time. -/
@[fun_prop] theorem computableInPolyTime_kzgCommitG1Word (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : KZGInstance P × List ℕ => kzgCommitG1Word P p.1.desc (kzgSRSToWord p.1.srs) p.2)
      (encKZGNatListInput P) encBits := by
  let E := encProd (encKZGInstance P) (encList encNat)
  have hinst : ComputableInPolyTime (fun p : KZGInstance P × List ℕ => p.1) E
      (encKZGInstance P) := by fun_prop
  have hd : ComputableInPolyTime (fun p : KZGInstance P × List ℕ => p.1.desc) E P.G₀.encDesc :=
    encKZGInstance_desc_polyTime P hinst
  have hsrsWord : ComputableInPolyTime
      (fun p : KZGInstance P × List ℕ => kzgSRSToWord p.1.srs) E encKZGSRSWord := by
    have hsrsBits := encKZGInstance_srs_polyTime P hinst
    have hdec := computableInPolyTime_decodeKZGSRSWord.comp hsrsBits
    refine hdec.of_enc_eq fun p => ?_
    simp only [Function.comp_apply, decodeKZGSRSWord_encKZGSRS]
  exact computableInPolyTime_groupMsmWord P.G₁ hd (by fun_prop)
    (encKZGSRSWord_g1Pow_polyTime hsrsWord) fun p w hw => g1Pow_toWord_valid P p.1.desc _ p.1.srs hw

end SharedMSM

section ModularPoly

/-- Safe modular inverse modulo prime `q`: returns `0` when `x % max q 1 = 0` and
`powMod (max q 1) x (max q 1 - 2)` otherwise. -/
@[expose] def invModPrime (q x : ℕ) : ℕ :=
  let q' := max q 1
  if x % q' = 0 then 0 else powMod q' x (q' - 2)

theorem invModPrime_eq_inv {q : ℕ} [Fact (Nat.Prime q)] (x : ℕ) :
    ((invModPrime q x : ℕ) : ZMod q) = (x : ZMod q)⁻¹ := by
  have hq : Nat.Prime q := Fact.out
  have hmax : max q 1 = q := max_eq_left hq.one_lt.le
  unfold invModPrime
  rw [hmax]
  by_cases hx : x % q = 0
  · have hzx : (x : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff x q).mpr (Nat.dvd_of_mod_eq_zero hx)
    simp [hx, hzx]
  · have hzx : (x : ZMod q) ≠ 0 := by
      intro h0
      exact hx (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff x q).mp h0))
    simp only [hx, ↓reduceIte, powMod_of_ne_zero hq.ne_zero, ZMod.natCast_mod, Nat.cast_pow]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    have h2 : 2 ≤ q := hq.two_le
    rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hzx

theorem invModPrime_lt (q x : ℕ) : invModPrime q x < max q 1 := by
  have hq' : 0 < max q 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1)
  unfold invModPrime
  dsimp only
  split_ifs
  · exact hq'
  · rw [powMod_of_ne_zero hq'.ne']
    exact Nat.mod_lt _ hq'

@[fun_prop] theorem computableInPolyTime_invModPrime {α : Type} {enc : α ↪ List Bool}
    {q x : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => invModPrime (q a) (x a)) enc encNat := by
  unfold invModPrime
  have hq' := ComputableInPolyTime.binary_max' hq (.const 1)
  have hmod := ComputableInPolyTime.binary_mod' hx hq'
  refine ComputableInPolyTime.ite_decide (condition := fun a => x a % max (q a) 1 = 0)
    (.decide_eq' hmod (.const 0)) (.const 0) ?_
  exact computableInPolyTime_powMod hq' hx (ComputableInPolyTime.binary_sub' hq' (.const 2))

/-- Scale polynomial coefficient list `xs` by `c` modulo `max q 1`. -/
@[expose] def polyScaleMod (q c : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map fun a => (c * a) % max q 1

theorem polyScaleMod_length (q c : ℕ) (xs : List ℕ) :
    (polyScaleMod q c xs).length = xs.length := by
  simp [polyScaleMod]

theorem polyScaleMod_lt (q c : ℕ) (xs : List ℕ) {a : ℕ} (ha : a ∈ polyScaleMod q c xs) :
    a < max q 1 := by
  simp only [polyScaleMod, List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1))

theorem polyOfNatList_polyScaleMod (q : ℕ) [NeZero q] (c : ℕ) (xs : List ℕ) :
    polyOfNatList q (polyScaleMod q c xs) = (c : ZMod q) • polyOfNatList q xs := by
  have hmax : max q 1 = q := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne q))
  ext i
  simp only [polyOfNatList, polyScaleMod, hmax, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_ofCoeffList, List.getD_eq_getElem?_getD]
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem (by simp [hi])]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    simp

@[fun_prop] theorem computableInPolyTime_polyScaleMod {α : Type} {enc : α ↪ List Bool}
    {q c : α → ℕ} {xs : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encNat) (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => polyScaleMod (q a) (c a) (xs a)) enc (encList encNat) := by
  unfold polyScaleMod
  have hpar := (ComputableInPolyTime.binary_max' hq (.const 1)).prod hc
  refine ComputableInPolyTime.mapWith (encP := encProd encNat encNat) (encA := encNat)
    (encB := encNat) (f := fun p : (ℕ × ℕ) × ℕ => (p.1.2 * p.2) % p.1.1) ?_ hpar hxs
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop)) (by fun_prop)

/-- Add two polynomial coefficient lists componentwise modulo `max q 1`. -/
@[expose] def polyAddMod (q : ℕ) (xs ys : List ℕ) : List ℕ :=
  (List.range (max xs.length ys.length)).map fun i => (xs.getD i 0 + ys.getD i 0) % max q 1

theorem polyAddMod_length (q : ℕ) (xs ys : List ℕ) :
    (polyAddMod q xs ys).length = max xs.length ys.length := by
  simp [polyAddMod]

theorem polyAddMod_lt (q : ℕ) (xs ys : List ℕ) {a : ℕ} (ha : a ∈ polyAddMod q xs ys) :
    a < max q 1 := by
  simp only [polyAddMod, List.mem_map] at ha
  obtain ⟨i, _, rfl⟩ := ha
  exact Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1))

private theorem map_natCast_getD (q : ℕ) (xs : List ℕ) (i : ℕ) :
    (xs.map (Nat.cast : ℕ → ZMod q)).getD i 0 = (xs.getD i 0 : ZMod q) := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ, ih]

theorem polyOfNatList_polyAddMod (q : ℕ) [NeZero q] (xs ys : List ℕ) :
    polyOfNatList q (polyAddMod q xs ys) = polyOfNatList q xs + polyOfNatList q ys := by
  have hmax : max q 1 = q := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne q))
  ext i
  simp only [polyOfNatList, polyAddMod, hmax, coeff_add, coeff_ofCoeffList, map_natCast_getD]
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < max xs.length ys.length
  · rw [List.getElem?_eq_getElem (by simp [hi])]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, ZMod.natCast_mod,
      Nat.cast_add]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show xs.length ≤ i by omega),
      List.getElem?_eq_none (show ys.length ≤ i by omega),
      Option.getD_none, Nat.cast_zero, add_zero]

@[fun_prop] theorem computableInPolyTime_polyAddMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {xs ys : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hys : ComputableInPolyTime ys enc (encList encNat)) :
    ComputableInPolyTime (fun a => polyAddMod (q a) (xs a) (ys a)) enc (encList encNat) := by
  unfold polyAddMod
  have hlen1 := ComputableInPolyTime.length_list' hxs
  have hlen2 := ComputableInPolyTime.length_list' hys
  have hrange : ComputableInPolyTime (fun a => List.range (max (xs a).length (ys a).length)) enc
      (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_max.comp (hlen1.prod hlen2))
  let P := encProd (encProd (encList encNat) (encList encNat)) encNat
  have hpar : ComputableInPolyTime (fun a => ((xs a, ys a), max (q a) 1)) enc P :=
    (hxs.prod hys).prod (ComputableInPolyTime.binary_max' hq (.const 1))
  refine ComputableInPolyTime.mapWith (encP := P) (encA := encUnary) (encB := encNat)
    (f := fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => (p.1.1.1.getD p.2 0 + p.1.1.2.getD p.2 0) % p.1.2)
    ?_ hpar hrange
  let Q := encProd P encUnary
  have hgx : ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1.getD p.2 0)
      Q encNat := ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hgy : ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2.getD p.2 0)
      Q encNat := ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hgx hgy) (by fun_prop)

/-- Multiply polynomial coefficient list `xs` by linear factor `(X - z)` modulo `max q 1`. -/
@[expose] def polyMulLinearMod (q z : ℕ) (xs : List ℕ) : List ℕ :=
  let q' := max q 1
  polyAddMod q (0 :: xs) (polyScaleMod q (q' - z % q') xs)

theorem polyMulLinearMod_length (q z : ℕ) (xs : List ℕ) :
    (polyMulLinearMod q z xs).length = xs.length + 1 := by
  simp [polyMulLinearMod, polyAddMod_length, polyScaleMod_length]

theorem polyMulLinearMod_lt (q z : ℕ) (xs : List ℕ) {a : ℕ}
    (ha : a ∈ polyMulLinearMod q z xs) : a < max q 1 :=
  polyAddMod_lt _ _ _ ha

private theorem polyOfNatList_cons_zero (q : ℕ) (xs : List ℕ) :
    polyOfNatList q (0 :: xs) = X * polyOfNatList q xs := by
  ext i
  cases i with
  | zero => simp [polyOfNatList, coeff_ofCoeffList]
  | succ i =>
    simp [polyOfNatList, coeff_ofCoeffList]

theorem polyOfNatList_polyMulLinearMod (q : ℕ) [NeZero q] (z : ℕ) (xs : List ℕ) :
    polyOfNatList q (polyMulLinearMod q z xs) = polyOfNatList q xs * (X - C (z : ZMod q)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmax : max q 1 = q := max_eq_left hq
  have hneg : ((q - z % q : ℕ) : ZMod q) = -(z : ZMod q) := by
    rw [Nat.cast_sub (Nat.mod_lt z hq).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  unfold polyMulLinearMod
  rw [hmax, polyOfNatList_polyAddMod, polyOfNatList_cons_zero, polyOfNatList_polyScaleMod, hneg,
    smul_eq_C_mul, map_neg]
  ring

@[fun_prop] theorem computableInPolyTime_polyMulLinearMod {α : Type} {enc : α ↪ List Bool}
    {q z : α → ℕ} {xs : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hz : ComputableInPolyTime z enc encNat) (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => polyMulLinearMod (q a) (z a) (xs a)) enc (encList encNat) := by
  unfold polyMulLinearMod
  have hq' := ComputableInPolyTime.binary_max' hq (.const 1)
  have hneg := ComputableInPolyTime.binary_sub' hq' (ComputableInPolyTime.binary_mod' hz hq')
  exact computableInPolyTime_polyAddMod hq
    ((ComputableInPolyTime.const 0).cons' hxs) (computableInPolyTime_polyScaleMod hq hneg hxs)

/-- Word-level nodal polynomial `∏ z ∈ pts, (X - z)` modulo `max q 1`. -/
@[expose] def nodalPolyMod (q : ℕ) (pts : List ℕ) : List ℕ :=
  pts.foldl (fun acc z => polyMulLinearMod q z acc) [1 % max q 1]

private theorem nodalPolyMod_fold_inv (q : ℕ) (pts : List ℕ) :
    (pts.foldl (fun acc z => polyMulLinearMod q z acc) [1 % max q 1]).length ≤ pts.length + 1 ∧
      ∀ a ∈ pts.foldl (fun acc z => polyMulLinearMod q z acc) [1 % max q 1], a < max q 1 := by
  have hgen (init : List ℕ) (l : List ℕ) (hinit : ∀ a ∈ init, a < max q 1) :
      (l.foldl (fun acc z => polyMulLinearMod q z acc) init).length = init.length + l.length ∧
        ∀ a ∈ l.foldl (fun acc z => polyMulLinearMod q z acc) init, a < max q 1 := by
    induction l generalizing init with
    | nil => exact ⟨by simp, hinit⟩
    | cons z zs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hz := ih (polyMulLinearMod q z init) fun a ha => polyMulLinearMod_lt q z init ha
      rw [polyMulLinearMod_length] at hz
      exact ⟨by omega, hz.2⟩
  have h0 : ∀ a ∈ [1 % max q 1], a < max q 1 := fun a ha => by
    simp only [List.mem_singleton] at ha
    subst ha
    exact Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1))
  have hr := hgen [1 % max q 1] pts h0
  exact ⟨by rw [hr.1]; simp; omega, hr.2⟩

theorem nodalPolyMod_length (q : ℕ) (pts : List ℕ) :
    (nodalPolyMod q pts).length ≤ pts.length + 1 :=
  (nodalPolyMod_fold_inv q pts).1

theorem nodalPolyMod_lt (q : ℕ) (pts : List ℕ) {a : ℕ} (ha : a ∈ nodalPolyMod q pts) :
    a < max q 1 :=
  (nodalPolyMod_fold_inv q pts).2 a ha

theorem polyOfNatList_nodalPolyMod (q : ℕ) [NeZero q] (pts : List ℕ) :
    polyOfNatList q (nodalPolyMod q pts) =
      (pts.map fun z : ℕ => X - C (z : ZMod q)).prod := by
  have hgen (init : List ℕ) (l : List ℕ) :
      polyOfNatList q (l.foldl (fun acc z => polyMulLinearMod q z acc) init) =
        polyOfNatList q init * (l.map fun z : ℕ => X - C (z : ZMod q)).prod := by
    induction l generalizing init with
    | nil => simp
    | cons z zs ih =>
      rw [List.foldl_cons, ih (polyMulLinearMod q z init), polyOfNatList_polyMulLinearMod]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
  have h1 : polyOfNatList q [1 % max q 1] = 1 := by
    have hmax : max q 1 = q := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne q))
    ext i
    cases i with
    | zero => simp [polyOfNatList, coeff_ofCoeffList, hmax]
    | succ i => simp [polyOfNatList, coeff_ofCoeffList, coeff_one]
  simpa only [nodalPolyMod, h1, one_mul] using hgen [1 % max q 1] pts

@[fun_prop] theorem computableInPolyTime_nodalPolyMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {pts : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hpts : ComputableInPolyTime pts enc (encList encNat)) :
    ComputableInPolyTime (fun a => nodalPolyMod (q a) (pts a)) enc (encList encNat) := by
  unfold nodalPolyMod
  have hq' := ComputableInPolyTime.binary_max' hq (.const 1)
  have hinit : ComputableInPolyTime (fun a => [1 % max (q a) 1]) enc (encList encNat) :=
    (ComputableInPolyTime.binary_mod' (.const 1) hq').cons' (.const [])
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ => polyMulLinearMod p.1.1 p.2 p.1.2)
      (encProd (encProd encNat (encList encNat)) encNat) (encList encNat) :=
    computableInPolyTime_polyMulLinearMod (by fun_prop) (by fun_prop) (by fun_prop)
  have hlen := ComputableInPolyTime.length_list' hpts
  have hboundPoly : PolyBounded (fun a => (enc a).length)
      (fun a => ((pts a).length + 1) * (2 * (encNat (max (q a) 1)).length + 1)) :=
    (hlen.polyBounded.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul hq'.polyBounded_length).add (PolyBounded.const 1))
  refine ComputableInPolyTime.foldlWith (encP := encNat) (encA := encNat)
    (encB := encList encNat) (encL := encList encNat)
    (step := fun q' acc z => polyMulLinearMod q' z acc)
    hq hpts hinit hstep hboundPoly ?_
  intro a i hi
  have hinv := nodalPolyMod_fold_inv (q a) ((pts a).take i)
  have hlenTake : ((pts a).take i).length + 1 ≤ (pts a).length + 1 := by
    rw [List.length_take]
    omega
  refine (length_encList_le_mul encNat (hinv.1.trans hlenTake) ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  intro x hx
  exact length_encNat_mono (hinv.2 x hx).le

/-- Ruffini / Horner division step producing quotient and evaluation modulo `max q 1` in one pass.
-/
@[expose] def polyDivSubStep (q z a : ℕ) (acc : List ℕ × ℕ) : List ℕ × ℕ :=
  (acc.2 :: acc.1, (a + z * acc.2) % max q 1)

/-- Ruffini / Horner division of `polyOfNatList q coeffs` by `(X - z)` modulo `max q 1`:
returns `(quotCoeffs, evalMod)` satisfying `polyOfNatList q quotCoeffs = kzgQuotient f z` and
`evalMod = evalCoeffListMod q z coeffs`. -/
@[expose] def polyDivSubMod (q z : ℕ) (coeffs : List ℕ) : List ℕ × ℕ :=
  coeffs.foldr (polyDivSubStep q z) ([], 0)

theorem polyDivSubMod_spec (q : ℕ) [NeZero q] (z : ℕ) (coeffs : List ℕ) :
    polyOfNatList q (polyDivSubMod q z coeffs).1 * (X - C (z : ZMod q)) +
        C (((polyDivSubMod q z coeffs).2 : ℕ) : ZMod q) =
      polyOfNatList q coeffs ∧
    ((polyDivSubMod q z coeffs).2 : ZMod q) = (polyOfNatList q coeffs).eval (z : ZMod q) := by
  have hmax : max q 1 = q := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne q))
  induction coeffs with
  | nil => simp [polyDivSubMod, polyOfNatList]
  | cons a as ih =>
    rcases ih with ⟨ihmul, iheval⟩
    change polyOfNatList q ((polyDivSubMod q z as).2 :: (polyDivSubMod q z as).1) *
          (X - C (z : ZMod q)) +
          C (((a + z * (polyDivSubMod q z as).2) % max q 1 : ℕ) : ZMod q) =
        polyOfNatList q (a :: as) ∧
      (((a + z * (polyDivSubMod q z as).2) % max q 1 : ℕ) : ZMod q) =
        (polyOfNatList q (a :: as)).eval (z : ZMod q)
    have hcons (x : ℕ) (l : List ℕ) :
        polyOfNatList q (x :: l) = C (x : ZMod q) + X * polyOfNatList q l := by
      ext i
      cases i with
      | zero => simp [polyOfNatList, coeff_ofCoeffList]
      | succ i =>
        simp [polyOfNatList, coeff_ofCoeffList, List.getD_eq_getElem?_getD]
    rw [hcons, hcons a as, hmax]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    refine ⟨?_, ?_⟩
    · calc (C ((polyDivSubMod q z as).2 : ZMod q) +
              X * polyOfNatList q (polyDivSubMod q z as).1) * (X - C (z : ZMod q)) +
            C ((a : ZMod q) + (z : ZMod q) * ((polyDivSubMod q z as).2 : ZMod q))
          = C (a : ZMod q) +
              X * (polyOfNatList q (polyDivSubMod q z as).1 * (X - C (z : ZMod q)) +
                C ((polyDivSubMod q z as).2 : ZMod q)) := by
            simp only [map_add, map_mul]
            ring
        _ = C (a : ZMod q) + X * polyOfNatList q as := by rw [ihmul]
    · simp [eval_add, eval_mul, eval_X, iheval]

theorem polyOfNatList_polyDivSubMod_fst (q : ℕ) [Fact (Nat.Prime q)] (z : ℕ) (coeffs : List ℕ) :
    polyOfNatList q (polyDivSubMod q z coeffs).1 =
      kzgQuotient (polyOfNatList q coeffs) (z : ZMod q) := by
  have ⟨hmul, heval⟩ := polyDivSubMod_spec q z coeffs
  refine mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (z : ZMod q)) ?_
  rw [kzgQuotient_mul_X_sub_C]
  calc polyOfNatList q (polyDivSubMod q z coeffs).1 * (X - C (z : ZMod q))
      = polyOfNatList q coeffs - C (((polyDivSubMod q z coeffs).2 : ℕ) : ZMod q) :=
        eq_sub_of_add_eq hmul
    _ = polyOfNatList q coeffs - C ((polyOfNatList q coeffs).eval (z : ZMod q)) := by rw [heval]

theorem polyDivSubMod_snd_eq (q z : ℕ) (coeffs : List ℕ) :
    (polyDivSubMod q z coeffs).2 = Polynomial.evalCoeffListMod q z coeffs := by
  induction coeffs with
  | nil => simp [polyDivSubMod, Polynomial.evalCoeffListMod]
  | cons a as ih =>
    change (a + z * (polyDivSubMod q z as).2) % max q 1 =
      (a + z * Polynomial.evalCoeffListMod q z as) % max q 1
    rw [ih]

private theorem polyDivSubMod_fold_inv (q z : ℕ) (l : List ℕ) :
    let res := l.foldl (fun acc a => polyDivSubStep q z a acc) ([], 0)
    res.1.length = l.length ∧ (∀ x ∈ res.1, x < max q 1) ∧ res.2 < max q 1 := by
  have hgen (init : List ℕ × ℕ) (xs : List ℕ)
      (h1 : ∀ x ∈ init.1, x < max q 1) (h2 : init.2 < max q 1) :
      let res := xs.foldl (fun acc a => polyDivSubStep q z a acc) init
      res.1.length = init.1.length + xs.length ∧ (∀ x ∈ res.1, x < max q 1) ∧
        res.2 < max q 1 := by
    induction xs generalizing init with
    | nil => exact ⟨by simp, h1, h2⟩
    | cons a as ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hq' : 0 < max q 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1)
      have hstep1 : ∀ x ∈ (polyDivSubStep q z a init).1, x < max q 1 := by
        intro x hx
        simp only [polyDivSubStep, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h2
        · exact h1 x hx
      have hstep2 : (polyDivSubStep q z a init).2 < max q 1 := by
        simpa [polyDivSubStep] using Nat.mod_lt _ hq'
      have hr := ih (polyDivSubStep q z a init) hstep1 hstep2
      have hlen : (polyDivSubStep q z a init).1.length = init.1.length + 1 := by
        simp [polyDivSubStep]
      exact ⟨by omega, hr.2.1, hr.2.2⟩
  have hr := hgen ([], 0) l (by simp) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1))
  exact ⟨by simpa using hr.1, hr.2.1, hr.2.2⟩

theorem polyDivSubMod_length (q z : ℕ) (coeffs : List ℕ) :
    (polyDivSubMod q z coeffs).1.length = coeffs.length := by
  have h : polyDivSubMod q z coeffs =
      coeffs.reverse.foldl (fun acc a => polyDivSubStep q z a acc) ([], 0) := by
    simp [polyDivSubMod, List.foldl_reverse]
  rw [h]
  simpa using (polyDivSubMod_fold_inv q z coeffs.reverse).1

theorem polyDivSubMod_lt (q z : ℕ) (coeffs : List ℕ) :
    (∀ x ∈ (polyDivSubMod q z coeffs).1, x < max q 1) ∧
      (polyDivSubMod q z coeffs).2 < max q 1 := by
  have h : polyDivSubMod q z coeffs =
      coeffs.reverse.foldl (fun acc a => polyDivSubStep q z a acc) ([], 0) := by
    simp [polyDivSubMod, List.foldl_reverse]
  rw [h]
  exact (polyDivSubMod_fold_inv q z coeffs.reverse).2

@[fun_prop] theorem computableInPolyTime_polyDivSubMod {α : Type} {enc : α ↪ List Bool}
    {q z : α → ℕ} {coeffs : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hz : ComputableInPolyTime z enc encNat)
    (hcoeffs : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => polyDivSubMod (q a) (z a) (coeffs a)) enc
      (encProd (encList encNat) encNat) := by
  have heq : (fun a => polyDivSubMod (q a) (z a) (coeffs a)) = fun a =>
      (coeffs a).reverse.foldl (fun acc x => polyDivSubStep (max (q a) 1) (z a) x acc) ([], 0) :=
    funext fun a => by
      have hfun : (fun acc x => polyDivSubStep (max (q a) 1) (z a) x acc) =
          fun acc x => polyDivSubStep (q a) (z a) x acc := by
        funext acc x
        simp [polyDivSubStep]
      rw [hfun, polyDivSubMod, List.foldl_reverse]
  rw [heq]
  have hq' := ComputableInPolyTime.binary_max' hq (.const 1)
  have hpar := hq'.prod hz
  have hrev := ComputableInPolyTime.listReverseWithInput hcoeffs
  have hinit : ComputableInPolyTime (fun _ : α => (([] : List ℕ), 0)) enc
      (encProd (encList encNat) encNat) :=
    (ComputableInPolyTime.const []).prod (.const 0)
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => polyDivSubStep p.1.1.1 p.1.1.2 p.2 p.1.2)
      (encProd (encProd (encProd encNat encNat) (encProd (encList encNat) encNat)) encNat)
      (encProd (encList encNat) encNat) := by
    unfold polyDivSubStep
    let Q := encProd (encProd (encProd encNat encNat) (encProd (encList encNat) encNat)) encNat
    have hqfst : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ =>
        p.1.2.2 :: p.1.2.1) Q (encList encNat) :=
      ComputableInPolyTime.cons' (by fun_prop) (by fun_prop)
    have hqrem : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => p.1.2.2) Q
        encNat := by fun_prop
    have hqmod : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => p.1.1.1) Q
        encNat := by fun_prop
    have hqz : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => p.1.1.2) Q
        encNat := by fun_prop
    have hqa : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => p.2) Q encNat := by
      fun_prop
    have hqsnd := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' hqa (ComputableInPolyTime.binary_mul' hqz hqrem))
      (ComputableInPolyTime.binary_max' hqmod (.const 1))
    exact hqfst.prod hqsnd
  have hlen := ComputableInPolyTime.length_list' hcoeffs
  have hbound : PolyBounded (fun a => (enc a).length) (fun a =>
      2 * ((coeffs a).length * (2 * (encNat (max (q a) 1)).length + 1)) + 1 +
        (encNat (max (q a) 1)).length) :=
    (((PolyBounded.const 2).mul (hlen.polyBounded.mul
      (((PolyBounded.const 2).mul hq'.polyBounded_length).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)).add hq'.polyBounded_length
  refine ComputableInPolyTime.foldlWith (encP := encProd encNat encNat) (encA := encNat)
    (encB := encProd (encList encNat) encNat) (encL := encList encNat)
    (par := fun a => (max (q a) 1, z a)) (step := fun par acc x => polyDivSubStep par.1 par.2 x acc)
    hpar hrev hinit hstep hbound ?_
  intro a i hi
  have hinv := polyDivSubMod_fold_inv (max (q a) 1) (z a) ((coeffs a).reverse.take i)
  have hlenTake : ((coeffs a).reverse.take i).length ≤ (coeffs a).length := by
    rw [List.length_take, List.length_reverse]
    exact Nat.min_le_right _ _
  have hm : max (max (q a) 1) 1 = max (q a) 1 := max_eq_left (le_max_right _ _)
  have hinv1 : (((coeffs a).reverse.take i).foldl
      (fun acc x => polyDivSubStep (max (q a) 1) (z a) x acc) ([], 0)).1.length ≤
      (coeffs a).length := hinv.1.le.trans hlenTake
  have hinv2 : ∀ x ∈ (((coeffs a).reverse.take i).foldl
      (fun acc x => polyDivSubStep (max (q a) 1) (z a) x acc) ([], 0)).1, x < max (q a) 1 := by
    intro x hx
    exact hm ▸ hinv.2.1 x hx
  have hinvRem : (((coeffs a).reverse.take i).foldl
      (fun acc x => polyDivSubStep (max (q a) 1) (z a) x acc) ([], 0)).2 < max (q a) 1 :=
    lt_of_lt_of_eq hinv.2.2 hm
  simp only [length_encProd]
  have hL := length_encList_le_mul encNat hinv1 fun x hx => length_encNat_mono (hinv2 x hx).le
  have hR := length_encNat_mono hinvRem.le
  omega

/-- Encoding of a list of `(point, value)` pairs for modular Lagrange interpolation and multi-point
KZG verification. -/
abbrev encEvalPointList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encProd encNat encNat)

/-- Single Lagrange basis term for entry `((z, y), j)` in `ptsYs.zipIdx` modulo prime `q`. -/
@[expose] def lagrangeTermMod (q : ℕ) (ptsYs : List (ℕ × ℕ)) (entry : (ℕ × ℕ) × ℕ) : List ℕ :=
  let q' := max q 1
  let ((z, y), idx) := entry
  let others := (ptsYs.zipIdx.filter fun e => !(e.2 == idx)).map fun ((x, _), _) => x
  let numPoly := nodalPolyMod q others
  let denom := others.foldl
    (fun acc w => (acc * ((z + q' - w % q') % q')) % q') (1 % q')
  let coeff := (y * invModPrime q denom) % q'
  polyScaleMod q coeff numPoly

private theorem lagrangeTermMod_eq_proj (q : ℕ) (ptsYs : List (ℕ × ℕ)) (entry : (ℕ × ℕ) × ℕ) :
    lagrangeTermMod q ptsYs entry =
      let q' := max q 1
      let others := (ptsYs.zipIdx.filter fun e => !(e.2 == entry.2)).map fun e => e.1.1
      let numPoly := nodalPolyMod q others
      let denom := others.foldl
        (fun acc w => (acc * ((entry.1.1 + q' - w % q') % q')) % q') (1 % q')
      let coeff := (entry.1.2 * invModPrime q denom) % q'
      polyScaleMod q coeff numPoly := by
  have hmap : (fun ((x, _), _) => x) = (fun e : (ℕ × ℕ) × ℕ => e.1.1) := by
    funext ⟨⟨x, _⟩, _⟩; rfl
  rcases entry with ⟨⟨z, y⟩, idx⟩
  unfold lagrangeTermMod
  rw [hmap]

/-- Word-level Lagrange interpolation polynomial `I_S` for `(point, value)` pairs `ptsYs` modulo
prime `q`. -/
@[expose] def interpPolyMod (q : ℕ) (ptsYs : List (ℕ × ℕ)) : List ℕ :=
  ptsYs.zipIdx.foldl (fun acc entry => polyAddMod q acc (lagrangeTermMod q ptsYs entry)) []

private theorem lagrangeTermMod_inv (q : ℕ) (ptsYs : List (ℕ × ℕ)) (entry : (ℕ × ℕ) × ℕ) :
    (lagrangeTermMod q ptsYs entry).length ≤ ptsYs.length + 1 ∧
      ∀ a ∈ lagrangeTermMod q ptsYs entry, a < max q 1 := by
  have hot : ((ptsYs.zipIdx.filter fun e => !(e.2 == entry.2)).map fun e => e.1.1).length ≤
      ptsYs.length := by
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  rw [lagrangeTermMod_eq_proj]
  dsimp only
  rw [polyScaleMod_length]
  refine ⟨(nodalPolyMod_length q _).trans (by omega), fun a ha => polyScaleMod_lt _ _ _ ha⟩

private theorem lagrangeTermMod_length_le_pts (q : ℕ) {ptsYs : List (ℕ × ℕ)} {entry : (ℕ × ℕ) × ℕ}
    (he : entry ∈ ptsYs.zipIdx) :
    (lagrangeTermMod q ptsYs entry).length ≤ ptsYs.length := by
  have hfilter : (ptsYs.zipIdx.filter fun e => !(e.2 == entry.2)).length < ptsYs.length := by
    have hnot : entry ∉ ptsYs.zipIdx.filter fun e => !(e.2 == entry.2) := by
      simp [List.mem_filter]
    have hsub := (List.filter_sublist :
      (ptsYs.zipIdx.filter fun e => !(e.2 == entry.2)).Sublist ptsYs.zipIdx).length_le
    rw [List.length_zipIdx] at hsub
    by_cases hge : ptsYs.length ≤ (ptsYs.zipIdx.filter fun e => !(e.2 == entry.2)).length
    · have heqLen : (ptsYs.zipIdx.filter fun e => !(e.2 == entry.2)).length =
          ptsYs.zipIdx.length := by
        rw [List.length_zipIdx]
        omega
      have hperm := List.Sublist.eq_of_length (List.filter_sublist :
        (ptsYs.zipIdx.filter fun e => !(e.2 == entry.2)).Sublist ptsYs.zipIdx) heqLen
      rw [hperm] at hnot
      exact False.elim (hnot he)
    · omega
  rw [lagrangeTermMod_eq_proj]
  dsimp only
  rw [polyScaleMod_length]
  exact (nodalPolyMod_length q _).trans (by simp; omega)

private theorem interpPolyMod_length_le_pts (q : ℕ) (ptsYs : List (ℕ × ℕ)) :
    (interpPolyMod q ptsYs).length ≤ ptsYs.length := by
  have hgen (init : List ℕ) (l : List ((ℕ × ℕ) × ℕ))
      (hsub : ∀ e ∈ l, e ∈ ptsYs.zipIdx) (hinit : init.length ≤ ptsYs.length) :
      (l.foldl (fun acc entry => polyAddMod q acc (lagrangeTermMod q ptsYs entry)) init).length ≤
        ptsYs.length := by
    induction l generalizing init with
    | nil => exact hinit
    | cons e es ih =>
      simp only [List.foldl_cons]
      refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_
      rw [polyAddMod_length]
      exact max_le hinit (lagrangeTermMod_length_le_pts q (hsub e (List.mem_cons_self ..)))
  exact hgen [] ptsYs.zipIdx (fun _ h => h) (by simp)

private theorem lagrangeTermMod_denom_eq {q : ℕ} [Fact (Nat.Prime q)]
    {ptsYs : List (ℕ × ℕ)} (hnodup : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).Nodup)
    {j : ℕ} (hj : j < ptsYs.length) :
    let others := (ptsYs.zipIdx.filter fun e => !(e.2 == j)).map fun e => e.1.1
    let denom := others.foldl (fun acc w => (acc * ((ptsYs[j].1 + q - w % q) % q)) % q) (1 % q)
    (denom : ZMod q) = ((others.map fun w : ℕ => (ptsYs[j].1 : ZMod q) - (w : ZMod q))).prod ∧
      (denom : ZMod q) ≠ 0 := by
  have hq : Nat.Prime q := Fact.out
  let others := (ptsYs.zipIdx.filter fun e => !(e.2 == j)).map fun e => e.1.1
  let denom := others.foldl (fun acc w => (acc * ((ptsYs[j].1 + q - w % q) % q)) % q) (1 % q)
  have hfold (init : ℕ) (ws : List ℕ) :
      ((ws.foldl (fun acc w => (acc * ((ptsYs[j].1 + q - w % q) % q)) % q) init : ℕ) : ZMod q) =
        (init : ZMod q) * (ws.map fun w : ℕ => (ptsYs[j].1 : ZMod q) - (w : ZMod q)).prod := by
    induction ws generalizing init with
    | nil => simp
    | cons w ws ih =>
      have hwlt : w % q < ptsYs[j].1 + q :=
        lt_of_lt_of_le (Nat.mod_lt w hq.pos) (Nat.le_add_left q _)
      have hsub : (((ptsYs[j].1 + q - w % q) % q : ℕ) : ZMod q) =
          (ptsYs[j].1 : ZMod q) - (w : ZMod q) := by
        rw [ZMod.natCast_mod, Nat.cast_sub hwlt.le, Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_mod]
      rw [List.foldl_cons, ih ((init * ((ptsYs[j].1 + q - w % q) % q)) % q)]
      simp only [ZMod.natCast_mod, Nat.cast_mul, hsub, List.map_cons, List.prod_cons, mul_assoc]
  have hdenom : (denom : ZMod q) =
      ((others.map fun w : ℕ => (ptsYs[j].1 : ZMod q) - (w : ZMod q))).prod := by
    simpa [denom] using hfold (1 % q) others
  refine ⟨hdenom, ?_⟩
  rw [hdenom]
  refine List.prod_ne_zero ?_
  simp only [List.mem_map, others]
  rintro ⟨w, ⟨⟨⟨p, k⟩, hmem, hw⟩, hsub⟩⟩
  rw [List.mem_filter] at hmem
  have hzip := List.mem_zipIdx hmem.1
  simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and] at hzip
  obtain ⟨hklt, hp⟩ := hzip
  have hkNe : k ≠ j := by simpa using hmem.2
  have heq : (ptsYs.map fun t : ℕ × ℕ => (t.1 : ZMod q))[j]'(by simp [hj]) =
      (ptsYs.map fun t : ℕ × ℕ => (t.1 : ZMod q))[k]'(by simp [hklt]) := by
    simp only [List.getElem_map]
    have hpk : ptsYs[k].1 = w := by simpa [hp] using hw
    rw [hpk]
    exact sub_eq_zero.mp hsub
  have hfin : (⟨j, by simp [hj]⟩ : Fin (ptsYs.map fun t : ℕ × ℕ => (t.1 : ZMod q)).length) =
      ⟨k, by simp [hklt]⟩ :=
    List.nodup_iff_injective_getElem.mp hnodup heq
  exact hkNe (Fin.ext_iff.mp hfin).symm

private theorem polyOfNatList_lagrangeTermMod_eval {q : ℕ} [Fact (Nat.Prime q)]
    {ptsYs : List (ℕ × ℕ)} (hnodup : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).Nodup)
    {i j : ℕ} (hi : i < ptsYs.length) (hj : j < ptsYs.length) :
    (polyOfNatList q (lagrangeTermMod q ptsYs (ptsYs[j], j))).eval (ptsYs[i].1 : ZMod q) =
      if i = j then (ptsYs[j].2 : ZMod q) else 0 := by
  have hq : Nat.Prime q := Fact.out
  have hmax : max q 1 = q := max_eq_left hq.one_lt.le
  let others := (ptsYs.zipIdx.filter fun e => !(e.2 == j)).map fun e => e.1.1
  have ⟨hdenom, hne0⟩ := lagrangeTermMod_denom_eq hnodup hj
  have hevalNodal :
      (polyOfNatList q (nodalPolyMod q others)).eval (ptsYs[i].1 : ZMod q) =
        ((others.map fun w : ℕ => (ptsYs[i].1 : ZMod q) - (w : ZMod q))).prod := by
    rw [polyOfNatList_nodalPolyMod]
    simp [eval_list_prod, List.map_map, Function.comp_def]
  rw [lagrangeTermMod_eq_proj]
  dsimp only
  rw [hmax, polyOfNatList_polyScaleMod, eval_smul, smul_eq_mul, ZMod.natCast_mod, Nat.cast_mul,
    invModPrime_eq_inv, hevalNodal]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← hdenom, mul_assoc, inv_mul_cancel₀ hne0, mul_one]
  · simp only [hij, ↓reduceIte]
    have hzero : ((others.map fun w : ℕ => (ptsYs[i].1 : ZMod q) - (w : ZMod q))).prod = 0 := by
      refine List.prod_eq_zero (List.mem_map.mpr ⟨ptsYs[i].1, ?_, sub_self _⟩)
      refine List.mem_map.mpr ⟨(ptsYs[i], i), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi], by simp⟩
      · simp [hij]
    rw [hzero, mul_zero]

private theorem polyOfNatList_interpPolyMod_fold {q : ℕ} [NeZero q] (ptsYs : List (ℕ × ℕ))
    (init : List ℕ) (l : List ((ℕ × ℕ) × ℕ)) :
    polyOfNatList q
        (l.foldl (fun acc entry => polyAddMod q acc (lagrangeTermMod q ptsYs entry)) init) =
      polyOfNatList q init +
        (l.map fun entry => polyOfNatList q (lagrangeTermMod q ptsYs entry)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons entry es ih =>
    simp only [List.foldl_cons, ih, polyOfNatList_polyAddMod, List.map_cons, List.sum_cons,
      add_assoc]

theorem polyOfNatList_interpPolyMod {q : ℕ} [Fact (Nat.Prime q)] {ptsYs : List (ℕ × ℕ)}
    (hnodup : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).Nodup)
    (y : ZMod q → ZMod q) (hy : ∀ p ∈ ptsYs, y (p.1 : ZMod q) = (p.2 : ZMod q)) :
    polyOfNatList q (interpPolyMod q ptsYs) =
      _root_.Lagrange.interpolate (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).toFinset id y := by
  let S := (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).toFinset
  by_cases hEmpty : ptsYs = []
  · subst hEmpty
    simp [interpPolyMod, polyOfNatList]
  have hlenPos : 0 < ptsYs.length := List.length_pos_of_ne_nil hEmpty
  have hcard : S.card = ptsYs.length := by simp [S, List.toFinset_card_of_nodup hnodup]
  have hdeg : (polyOfNatList q (interpPolyMod q ptsYs)).degree < S.card := by
    by_cases hp0 : polyOfNatList q (interpPolyMod q ptsYs) = 0
    · simp [hp0, hcard]
    · rw [Polynomial.degree_eq_natDegree hp0, hcard]
      have hlen : (interpPolyMod q ptsYs).length ≤ ptsYs.length :=
        interpPolyMod_length_le_pts q ptsYs
      have hnat : (polyOfNatList q (interpPolyMod q ptsYs)).natDegree ≤
          (interpPolyMod q ptsYs).length - 1 := by
        simpa only [polyOfNatList, List.length_map] using Polynomial.natDegree_ofCoeffList_le
          ((interpPolyMod q ptsYs).map (Nat.cast : ℕ → ZMod q))
      exact_mod_cast (show (polyOfNatList q (interpPolyMod q ptsYs)).natDegree < ptsYs.length by
        omega)
  have heqInterp := _root_.Lagrange.eq_interpolate (s := S) (v := id)
    Function.injective_id.injOn hdeg
  have heval : ∀ z ∈ S, (polyOfNatList q (interpPolyMod q ptsYs)).eval z = y z := by
    intro z hz
    simp only [S, List.mem_toFinset, List.mem_map] at hz
    obtain ⟨p, hpMem, rfl⟩ := hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpMem
    rw [hy _ hpMem]
    have hsum :
        polyOfNatList q (interpPolyMod q ptsYs) =
          (List.ofFn fun j : Fin ptsYs.length =>
            polyOfNatList q (lagrangeTermMod q ptsYs (ptsYs[j], j.val))).sum := by
      rw [interpPolyMod, polyOfNatList_interpPolyMod_fold,
        show polyOfNatList q [] = 0 by simp [polyOfNatList], zero_add]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj₁ hj₂
      simp [List.getElem_zipIdx]
    have hevalList (ls : List (Polynomial (ZMod q))) (a : ZMod q) :
        ls.sum.eval a = (ls.map (Polynomial.eval a)).sum := by
      induction ls with
      | nil => simp
      | cons p ps ih => simp [ih]
    rw [hsum, hevalList, List.map_ofFn, List.sum_ofFn]
    dsimp only [Function.comp_apply]
    have hterm :
        (∑ j : Fin ptsYs.length,
          (polyOfNatList q (lagrangeTermMod q ptsYs (ptsYs[j], j.val))).eval
            (ptsYs[i].1 : ZMod q)) =
          ∑ j : Fin ptsYs.length, if i = j.val then (ptsYs[j].2 : ZMod q) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact polyOfNatList_lagrangeTermMod_eval hnodup hi j.isLt
    rw [hterm, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hne
      have hne' : i ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [heqInterp]
  exact _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun z hz => by
    rw [id_eq]
    exact heval z hz

@[fun_prop] theorem computableInPolyTime_lagrangeTermMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ptsYs : α → List (ℕ × ℕ)} {entry : α → (ℕ × ℕ) × ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hptsYs : ComputableInPolyTime ptsYs enc encEvalPointList)
    (hentry : ComputableInPolyTime entry enc (encProd (encProd encNat encNat) encUnary)) :
    ComputableInPolyTime (fun a => lagrangeTermMod (q a) (ptsYs a) (entry a)) enc
      (encList encNat) := by
  simp_rw [lagrangeTermMod_eq_proj]
  have hq' := ComputableInPolyTime.binary_max' hq (.const 1)
  have hzip : ComputableInPolyTime (fun a => (ptsYs a).zipIdx) enc
      (encList (encProd (encProd encNat encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encProd encNat encNat)).comp hptsYs
  have hnot : ComputableInPolyTime Bool.not encBool encBool := ComputableInPolyTime.of_finite _
  have hfilt : ComputableInPolyTime
      (fun a => (ptsYs a).zipIdx.filter fun e => !(e.2 == (entry a).2)) enc
      (encList (encProd (encProd encNat encNat) encUnary)) := by
    let P := encProd (encProd encNat encNat) encUnary
    let F := encProd P P
    have he1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.2) F
        encUnary := by fun_prop
    have he2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => p.1.2) F
        encUnary := by fun_prop
    refine ComputableInPolyTime.filterWith (encP := P) (encA := P)
      (test := fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => !(q.2.2 == q.1.2))
      ?_ hentry hzip
    exact hnot.comp (ComputableInPolyTime.unary_beq he1 he2)
  have hothers : ComputableInPolyTime
      (fun a => ((ptsYs a).zipIdx.filter fun e => !(e.2 == (entry a).2)).map fun e => e.1.1) enc
      (encList encNat) :=
    ComputableInPolyTime.mapWith
      (encP := encBool) (encA := encProd (encProd encNat encNat) encUnary) (encB := encNat)
      (f := fun p => p.2.1.1) (by fun_prop) (.const true) hfilt
  have hnumPoly := computableInPolyTime_nodalPolyMod hq hothers
  have hdenom : ComputableInPolyTime
      (fun a =>
        (((ptsYs a).zipIdx.filter fun e => !(e.2 == (entry a).2)).map fun e => e.1.1).foldl
          (fun acc w => (acc * (((entry a).1.1 + max (q a) 1 - w % max (q a) 1) % max (q a) 1)) %
            max (q a) 1) (1 % max (q a) 1))
      enc encNat := by
    let P := encProd encNat encNat
    let Q := encProd (encProd P encNat) encNat
    have hpar : ComputableInPolyTime (fun a => ((entry a).1.1, max (q a) 1)) enc P :=
      (by fun_prop : ComputableInPolyTime (fun a => (entry a).1.1) enc encNat).prod hq'
    have hinit := ComputableInPolyTime.binary_mod' (.const 1) hq'
    have hstep : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
          (p.1.2 * ((p.1.1.1 + p.1.1.2 - p.2 % p.1.1.2) % p.1.1.2)) % p.1.1.2) Q encNat := by
      have hz : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) Q encNat := by
        fun_prop
      have hm' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) Q encNat := by
        fun_prop
      have hacc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) Q encNat := by
        fun_prop
      have hw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) Q encNat := by fun_prop
      have hm := ComputableInPolyTime.binary_mod' hw hm'
      have hdiff := ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' hz hm') hm
      have hdiffMod := ComputableInPolyTime.binary_mod' hdiff hm'
      exact ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul' hacc hdiffMod) hm'
    refine ComputableInPolyTime.foldlWith_inv (encP := P) (encA := encNat) (encB := encNat)
      (encL := encList encNat)
      (step := fun p acc w => (acc * ((p.1 + p.2 - w % p.2) % p.2)) % p.2)
      hpar hothers hinit hstep
      (fun a acc => acc ≤ max (q a) 1) (fun a => (Nat.mod_lt 1 (by omega)).le) ?_
      hq'.polyBounded_length fun a acc hacc => length_encNat_mono hacc
    intro a acc w _ _
    exact (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right (q a) 1))).le
  have hy : ComputableInPolyTime (fun a => (entry a).1.2) enc encNat := by fun_prop
  have hcoeff := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hy
      (computableInPolyTime_invModPrime hq hdenom)) hq'
  exact computableInPolyTime_polyScaleMod hq hcoeff hnumPoly

@[fun_prop] theorem computableInPolyTime_interpPolyMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ptsYs : α → List (ℕ × ℕ)} (hq : ComputableInPolyTime q enc encNat)
    (hptsYs : ComputableInPolyTime ptsYs enc encEvalPointList) :
    ComputableInPolyTime (fun a => interpPolyMod (q a) (ptsYs a)) enc (encList encNat) := by
  unfold interpPolyMod
  have hq' := ComputableInPolyTime.binary_max' hq (.const 1)
  have hzip : ComputableInPolyTime (fun a => (ptsYs a).zipIdx) enc
      (encList (encProd (encProd encNat encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encProd encNat encNat)).comp hptsYs
  have hpar := hq.prod hptsYs
  have hinit : ComputableInPolyTime (fun _ : α => ([] : List ℕ)) enc (encList encNat) :=
    .const []
  let Q := encProd (encProd (encProd encNat (encList (encProd encNat encNat))) (encList encNat))
    (encProd (encProd encNat encNat) encUnary)
  have hid : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ((ℕ × ℕ) × ℕ) => p) Q Q :=
    ComputableInPolyTime.id'
  have h1 := hid.fst'.fst'
  have hqP := h1.fst'
  have hptsP := h1.snd'
  have haccP := hid.fst'.snd'
  have hentP := hid.snd'
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        polyAddMod p.1.1.1 p.1.2 (lagrangeTermMod p.1.1.1 p.1.1.2 p.2)) Q (encList encNat) :=
    computableInPolyTime_polyAddMod hqP haccP (computableInPolyTime_lagrangeTermMod hqP hptsP hentP)
  have hlen := ComputableInPolyTime.length_list' hptsYs
  have hsize : PolyBounded (fun a => (enc a).length) (fun a => ((ptsYs a).length + 1) *
      (2 * (encNat (max (q a) 1)).length + 1)) :=
    (hlen.polyBounded.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul hq'.polyBounded_length).add (PolyBounded.const 1))
  refine ComputableInPolyTime.foldlWith_inv
    (encP := encProd encNat (encList (encProd encNat encNat)))
    (encA := encProd (encProd encNat encNat) encUnary)
    (encB := encList encNat)
    (encL := encList (encProd (encProd encNat encNat) encUnary))
    (par := fun a => (q a, ptsYs a))
    (list := fun a => (ptsYs a).zipIdx)
    (init := fun _ => ([] : List ℕ))
    (step := fun p acc entry => polyAddMod p.1 acc (lagrangeTermMod p.1 p.2 entry))
    hpar hzip hinit hstep
    (fun a acc => acc.length ≤ (ptsYs a).length + 1 ∧ ∀ x ∈ acc, x < max (q a) 1)
    (fun a => ⟨by simp, by simp⟩) (fun a acc entry _ ⟨hacc1, hacc2⟩ => ?_) hsize
    fun a acc ⟨h1, h2⟩ =>
      length_encList_le_mul encNat h1 fun x hx => length_encNat_mono (h2 x hx).le
  have hterm := lagrangeTermMod_inv (q a) (ptsYs a) entry
  rw [polyAddMod_length]
  exact ⟨max_le hacc1 hterm.1, fun x hx => polyAddMod_lt _ _ _ hx⟩

/-- Word-level iterated multi-point quotient `((f - I_S) / Z_S)` modulo prime `q` via sequential
Ruffini division along `pts`. -/
@[expose] def multiQuotientMod (q : ℕ) (pts coeffs : List ℕ) : List ℕ :=
  pts.foldl (fun cur z => (polyDivSubMod q z cur).1) coeffs

theorem multiQuotientMod_length (q : ℕ) (pts coeffs : List ℕ) :
    (multiQuotientMod q pts coeffs).length = coeffs.length := by
  unfold multiQuotientMod
  induction pts generalizing coeffs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons, ih, polyDivSubMod_length]

private theorem nodal_dvd_of_eval_eq_zero {F : Type*} [Field F]
    {S : Finset F} {P : Polynomial F} (h : ∀ z ∈ S, P.eval z = 0) :
    _root_.Lagrange.nodal S id ∣ P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | insert z S hz ih =>
    have hS : _root_.Lagrange.nodal S id ∣ P := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    rcases hS with ⟨Q, rfl⟩
    have hzP : (_root_.Lagrange.nodal S id).eval z * Q.eval z = 0 := by
      simpa [eval_mul] using h z (Finset.mem_insert_self z S)
    have hnodalNe : (_root_.Lagrange.nodal S id).eval z ≠ 0 :=
      _root_.Lagrange.eval_nodal_not_at_node fun w hw => by
        intro heq; exact hz (heq ▸ hw)
    have hzQ : Q.eval z = 0 := (mul_eq_zero.mp hzP).resolve_left hnodalNe
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hzQ
    refine ⟨R, ?_⟩
    rw [_root_.Lagrange.nodal_insert_eq_nodal hz, id_eq, hR]
    ring

private theorem kzgMultiQuotient_mul_nodal_eq {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) (S : Finset F) :
    kzgMultiQuotient f S * _root_.Lagrange.nodal S id =
      f - _root_.Lagrange.interpolate S id (fun z => f.eval z) := by
  have hdvd : _root_.Lagrange.nodal S id ∣
      f - _root_.Lagrange.interpolate S id (fun z => f.eval z) := by
    refine nodal_dvd_of_eval_eq_zero fun z hz => ?_
    have hzI := _root_.Lagrange.eval_interpolate_at_node (fun w => f.eval w)
      Function.injective_id.injOn hz
    rw [id_eq] at hzI
    rw [eval_sub, hzI, sub_self]
  rw [kzgMultiQuotient, mul_comm]
  exact EuclideanDomain.mul_div_cancel' _root_.Lagrange.nodal_ne_zero hdvd

private theorem kzgMultiQuotient_empty {F : Type*} [Field F] [DecidableEq F] (f : Polynomial F) :
    kzgMultiQuotient f (∅ : Finset F) = f := by
  have hnodal : (_root_.Lagrange.nodal (∅ : Finset F) id) = 1 := by
    simp [_root_.Lagrange.nodal]
  have hinterp : _root_.Lagrange.interpolate (∅ : Finset F) id (fun z => f.eval z) = 0 := by
    simp [_root_.Lagrange.interpolate]
  have h := kzgMultiQuotient_mul_nodal_eq f ∅
  simpa [hnodal, hinterp] using h

private theorem kzgMultiQuotient_kzgQuotient {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) {z : F} {S : Finset F} (hz : z ∉ S) :
    kzgMultiQuotient (kzgQuotient f z) S = kzgMultiQuotient f (insert z S) := by
  let Q₁ := kzgQuotient f z
  let Q₂ := kzgMultiQuotient Q₁ S
  let R := C (f.eval z) + _root_.Lagrange.interpolate S id (fun w => Q₁.eval w) * (X - C z)
  have hnodal : _root_.Lagrange.nodal (insert z S) id =
      _root_.Lagrange.nodal S id * (X - C z) := by
    simp [_root_.Lagrange.nodal, hz, mul_comm]
  have hmul : Q₂ * _root_.Lagrange.nodal (insert z S) id = f - R := by
    calc Q₂ * _root_.Lagrange.nodal (insert z S) id
        = (Q₂ * _root_.Lagrange.nodal S id) * (X - C z) := by rw [hnodal, mul_assoc]
      _ = (Q₁ - _root_.Lagrange.interpolate S id (fun w => Q₁.eval w)) * (X - C z) := by
          rw [kzgMultiQuotient_mul_nodal_eq]
      _ = Q₁ * (X - C z) - _root_.Lagrange.interpolate S id (fun w => Q₁.eval w) * (X - C z) :=
          sub_mul _ _ _
      _ = (f - C (f.eval z)) -
            _root_.Lagrange.interpolate S id (fun w => Q₁.eval w) * (X - C z) := by
          rw [kzgQuotient_mul_X_sub_C]
      _ = f - R := by dsimp [R]; ring
  have hdeg : R.degree < (insert z S).card := by
    have hcard : (insert z S).card = S.card + 1 := Finset.card_insert_of_notMem hz
    rw [hcard]
    have hC : (C (f.eval z)).degree < ((S.card + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos S.card)
    have hI : (_root_.Lagrange.interpolate S id (fun w => Q₁.eval w) * (X - C z)).degree <
        ((S.card + 1 : ℕ) : WithBot ℕ) := by
      have hltI : (_root_.Lagrange.interpolate S id (fun w => Q₁.eval w)).degree <
          (S.card : WithBot ℕ) := by
        by_cases hS : S = ∅
        · subst hS
          simp
        · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
          by_cases h0 : _root_.Lagrange.interpolate S id (fun w => Q₁.eval w) = 0
          · simp [h0]
          · exact _root_.Lagrange.degree_interpolate_lt (fun w => Q₁.eval w)
              Function.injective_id.injOn
      calc (_root_.Lagrange.interpolate S id (fun w => Q₁.eval w) * (X - C z)).degree
          ≤ (_root_.Lagrange.interpolate S id (fun w => Q₁.eval w)).degree + (X - C z).degree :=
            degree_mul_le _ _
        _ = (_root_.Lagrange.interpolate S id (fun w => Q₁.eval w)).degree + (1 : WithBot ℕ) := by
            rw [degree_X_sub_C]
        _ < (S.card : WithBot ℕ) + (1 : WithBot ℕ) :=
            WithBot.add_lt_add_right (by simp) hltI
        _ = ((S.card + 1 : ℕ) : WithBot ℕ) := by norm_cast
    exact (degree_add_le _ _).trans_lt (max_lt hC hI)
  have heval : ∀ w ∈ insert z S, R.eval w = f.eval w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · simp [R]
    · simp only [R, eval_add, eval_C, eval_mul, eval_sub, eval_X]
      rw [← id_eq (a := w), _root_.Lagrange.eval_interpolate_at_node (fun t => Q₁.eval t)
        Function.injective_id.injOn hwS, id_eq]
      have hq := congrArg (fun p => Polynomial.eval w p) (kzgQuotient_mul_X_sub_C f z)
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hq
      calc f.eval z + Q₁.eval w * (w - z) = f.eval z + (f.eval w - f.eval z) := by rw [hq]
        _ = f.eval w := by ring
  have hR : R = _root_.Lagrange.interpolate (insert z S) id (fun w => f.eval w) := by
    rw [_root_.Lagrange.eq_interpolate (s := insert z S) (v := id)
      Function.injective_id.injOn hdeg]
    rw [_root_.Lagrange.interpolate]
    exact Finset.sum_congr rfl fun w hw => by
      have h := heval w hw
      dsimp only [id_eq] at h ⊢
      rw [h]
  refine mul_right_cancel₀ (_root_.Lagrange.nodal_ne_zero (s := insert z S) (v := id)) ?_
  rw [hmul, hR, kzgMultiQuotient_mul_nodal_eq]

theorem polyOfNatList_multiQuotientMod {q : ℕ} [Fact (Nat.Prime q)] {pts : List ℕ}
    (hnodup : (pts.map fun z : ℕ => (z : ZMod q)).Nodup) (coeffs : List ℕ) :
    polyOfNatList q (multiQuotientMod q pts coeffs) =
      kzgMultiQuotient (polyOfNatList q coeffs)
        (pts.map fun z : ℕ => (z : ZMod q)).toFinset := by
  unfold multiQuotientMod
  induction pts generalizing coeffs with
  | nil =>
    simp [kzgMultiQuotient_empty]
  | cons z zs ih =>
    have hnodup' := List.nodup_cons.mp hnodup
    have hzNot : (z : ZMod q) ∉ (zs.map fun x : ℕ => (x : ZMod q)).toFinset := by
      simpa using hnodup'.1
    rw [List.foldl_cons, ih hnodup'.2 _, polyOfNatList_polyDivSubMod_fst]
    simpa only [List.map_cons, List.toFinset_cons] using kzgMultiQuotient_kzgQuotient _ hzNot

@[fun_prop] theorem computableInPolyTime_multiQuotientMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {pts coeffs : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hcoeffs : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => multiQuotientMod (q a) (pts a) (coeffs a)) enc
      (encList encNat) := by
  unfold multiQuotientMod
  have hq' := ComputableInPolyTime.binary_max' hq (.const 1)
  let Q := encProd (encProd encNat (encList encNat)) encNat
  have hsq : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.1) Q encNat := by fun_prop
  have hsz : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.2) Q encNat := by fun_prop
  have hsc : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.2) Q
      (encList encNat) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ => (polyDivSubMod p.1.1 p.2 p.1.2).1) Q (encList encNat) :=
    (computableInPolyTime_polyDivSubMod hsq hsz hsc).fst'
  have hlen := ComputableInPolyTime.length_list' hcoeffs
  have hsize : PolyBounded (fun a => (enc a).length) (fun a =>
      (encList encNat (coeffs a)).length +
        (coeffs a).length * (2 * (encNat (max (q a) 1)).length + 1)) :=
    hcoeffs.polyBounded_length.add
      (hlen.polyBounded.mul
        (((PolyBounded.const 2).mul hq'.polyBounded_length).add (PolyBounded.const 1)))
  refine ComputableInPolyTime.foldlWith_inv (encP := encNat) (encA := encNat)
    (encB := encList encNat) (encL := encList encNat)
    (step := fun q' cur z => (polyDivSubMod q' z cur).1)
    hq hpts hcoeffs hstep
    (fun a acc => acc = coeffs a ∨ (acc.length ≤ (coeffs a).length ∧ ∀ x ∈ acc, x < max (q a) 1))
    (fun a => Or.inl rfl) ?_ hsize ?_
  · intro a acc z _ hacc
    right
    rcases hacc with rfl | ⟨hlenAcc, hltAcc⟩
    · exact ⟨(polyDivSubMod_length _ _ _).le, (polyDivSubMod_lt _ _ _).1⟩
    · exact ⟨(polyDivSubMod_length _ _ _).le.trans hlenAcc, (polyDivSubMod_lt _ _ _).1⟩
  · intro a acc hacc
    rcases hacc with rfl | ⟨hlenAcc, hltAcc⟩
    · exact Nat.le_add_right _ _
    · exact (length_encList_le_mul encNat hlenAcc fun x hx =>
        length_encNat_mono (hltAcc x hx).le).trans (Nat.le_add_left _ _)

end ModularPoly

section OpeningAndVerify

/-- Word-level single-point KZG opening: computes evaluation `evalCoeffListMod q z coeffs` and
commitment `kzgCommitWord` to the Ruffini quotient `(f - f(z)) / (X - z)` in one pass. -/
@[expose] def kzgOpenSingleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (coeffs : List ℕ) (z : ℕ) : KZGOpeningWord :=
  let res := polyDivSubMod (P.G₀.order d) z coeffs
  ⟨res.2, kzgCommitWord P d srsW res.1⟩

/-- Word-level single-point KZG verification: checks `e(C - y • g₀, g₁) = e(π, [τ]₁ - z • g₁)`
on bit-string encodings. -/
@[expose] def kzgVerifySingleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (comm : List Bool) (z y : ℕ) (pi : List Bool) : Bool :=
  let q := P.G₀.order d
  let g0 := P.G₀.encode d (P.G₀.generator d)
  let g1 := P.G₁.encode d (P.G₁.generator d)
  let lhs₀ := P.G₀.add (d, comm, P.G₀.smul (d, q - y % q, g0))
  let lhs := P.pairEncoded (d, lhs₀, g1)
  let rhs₁ := P.G₁.add (d, srsW.g1Tau, P.G₁.smul (d, q - z % q, g1))
  let rhs := P.pairEncoded (d, pi, rhs₁)
  decide (lhs = rhs)

/-- Word-level multi-point KZG opening proof `kzgCommitWord` to `multiQuotientMod`. -/
@[expose] def kzgOpenMultiWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (pts coeffs : List ℕ) : List Bool :=
  kzgCommitWord P d srsW (multiQuotientMod (P.G₀.order d) pts coeffs)

/-- Word-level multi-point KZG verification: checks `e(C - [I_S]₀, g₁) = e(π, [Z_S]₁)` on
paired point/value lists `ptsYs` using `interpPolyMod` and `nodalPolyMod`. -/
@[expose] def kzgVerifyMultiWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (comm : List Bool) (ptsYs : List (ℕ × ℕ)) (pi : List Bool) : Bool :=
  let q := P.G₀.order d
  let g1 := P.G₁.encode d (P.G₁.generator d)
  let cInterp := kzgCommitWord P d srsW (interpPolyMod q ptsYs)
  let lhs₀ := P.G₀.add (d, comm, P.G₀.smul (d, q - 1, cInterp))
  let lhs := P.pairEncoded (d, lhs₀, g1)
  let zS := kzgCommitG1Word P d srsW (nodalPolyMod q (ptsYs.map Prod.fst))
  let rhs := P.pairEncoded (d, pi, zS)
  decide (lhs = rhs)

theorem kzgOpenSingleWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (coeffs : List ℕ) (z : ℕ) :
    let q := P.G₀.order d
    let openT := kzgOpenSingle srs (polyOfNatList q coeffs) (z : ZMod q)
    (kzgOpenSingleWord P d (kzgSRSToWord srs) coeffs z).value = openT.value.val ∧
      (kzgOpenSingleWord P d (kzgSRSToWord srs) coeffs z).proof = P.G₀.encode d openT.proof := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have ⟨_, heval⟩ := polyDivSubMod_spec (P.G₀.order d) z coeffs
  have hlt : (polyDivSubMod (P.G₀.order d) z coeffs).2 < P.G₀.order d := by
    have h := (polyDivSubMod_lt (P.G₀.order d) z coeffs).2
    rwa [max_eq_left hq] at h
  refine ⟨?_, ?_⟩
  · have hval : (((polyDivSubMod (P.G₀.order d) z coeffs).2 : ZMod (P.G₀.order d)).val) =
        (polyDivSubMod (P.G₀.order d) z coeffs).2 := ZMod.val_natCast_of_lt hlt
    simp only [kzgOpenSingleWord, kzgOpenSingle, ← heval, hval]
  · simp only [kzgOpenSingleWord, kzgOpenSingle, kzgCommitWord_eq, polyOfNatList_polyDivSubMod_fst]

theorem kzgVerifySingleWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (comm : P.G₀.Carrier d) (z y : ℕ) (pi : P.G₀.Carrier d) :
    kzgVerifySingleWord P d (kzgSRSToWord srs) (P.G₀.encode d comm) z y (P.G₀.encode d pi) =
      kzgVerifySingle srs comm (z : ZMod (P.G₀.order d)) (y : ZMod (P.G₀.order d)) pi := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hneg (x : ℕ) :
      ((P.G₀.order d - x % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
        -(x : ZMod (P.G₀.order d)) := by
    rw [Nat.cast_sub (Nat.mod_lt x hq).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  unfold kzgVerifySingleWord kzgVerifySingle
  dsimp only [kzgSRSToWord]
  rw [P.G₀.smul_encode, hneg y, neg_smul, P.G₀.add_encode, ← sub_eq_add_neg, P.pairEncoded_encode]
  rw [P.G₁.smul_encode, hneg z, neg_smul, P.G₁.add_encode, ← sub_eq_add_neg, P.pairEncoded_encode]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, (P.GT.encode_injective d).eq_iff]

theorem kzgOpenMultiWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) {pts : List ℕ}
    (hnodup : (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).Nodup) (coeffs : List ℕ) :
    kzgOpenMultiWord P d (kzgSRSToWord srs) pts coeffs =
      P.G₀.encode d
        (kzgOpenMulti srs (polyOfNatList (P.G₀.order d) coeffs)
          (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).toFinset) := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  simp only [kzgOpenMultiWord, kzgOpenMulti, kzgCommitWord_eq,
    polyOfNatList_multiQuotientMod hnodup]

theorem kzgVerifyMultiWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (comm : P.G₀.Carrier d) {ptsYs : List (ℕ × ℕ)}
    (hnodup : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).Nodup)
    (y : ZMod (P.G₀.order d) → ZMod (P.G₀.order d))
    (hy : ∀ p ∈ ptsYs, y (p.1 : ZMod (P.G₀.order d)) = (p.2 : ZMod (P.G₀.order d)))
    (pi : P.G₀.Carrier d) :
    kzgVerifyMultiWord P d (kzgSRSToWord srs) (P.G₀.encode d comm) ptsYs (P.G₀.encode d pi) =
      kzgVerifyMulti srs comm
        (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).toFinset y pi := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hneg1 : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
    rw [Nat.cast_sub hq, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hI := polyOfNatList_interpPolyMod hnodup y hy
  have hZ : polyOfNatList (P.G₀.order d) (nodalPolyMod (P.G₀.order d) (ptsYs.map Prod.fst)) =
      _root_.Lagrange.nodal
        (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).toFinset id := by
    rw [polyOfNatList_nodalPolyMod, _root_.Lagrange.nodal]
    have hlist : ((ptsYs.map Prod.fst).map fun z : ℕ => X - C (z : ZMod (P.G₀.order d))) =
        (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).map (fun z => X - C (id z)) := by
      simp only [List.map_map, Function.comp_def, id_eq]
    rw [hlist, List.prod_toFinset _ hnodup]
  rw [Bool.eq_iff_iff, kzgVerifyMulti_eq_true_iff]
  unfold kzgVerifyMultiWord
  dsimp only
  rw [kzgCommitWord_eq, hI, P.G₀.smul_encode, hneg1, neg_one_smul, P.G₀.add_encode,
    ← sub_eq_add_neg, P.pairEncoded_encode]
  rw [kzgCommitG1Word_eq, hZ, P.pairEncoded_encode]
  rw [decide_eq_true_eq, (P.GT.encode_injective d).eq_iff]

/-- Word-level single-point KZG completeness: an opening produced by `kzgOpenSingleWord` on a
polynomial of length `≤ deg + 1` verifies under `kzgVerifySingleWord` for `KZGSRS.setup`. -/
theorem kzgVerifySingleWord_openSingleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) {coeffs : List ℕ} (hlen : coeffs.length ≤ deg + 1) (z : ℕ) :
    let srsW := kzgSetupWord P d deg τ.val
    let comm := kzgCommitWord P d srsW coeffs
    let op := kzgOpenSingleWord P d srsW coeffs z
    kzgVerifySingleWord P d srsW comm z op.value op.proof = true := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hsetup : kzgSetupWord P d deg τ.val = kzgSRSToWord (KZGSRS.setup P d deg τ) := by
    simpa only [ZMod.natCast_zmod_val] using kzgSetupWord_eq_toWord P d deg τ.val
  dsimp only
  rw [hsetup, kzgCommitWord_eq]
  have ⟨hval, hproof⟩ := kzgOpenSingleWord_eq P d deg (KZGSRS.setup P d deg τ) coeffs z
  rw [hval, hproof, kzgVerifySingleWord_eq]
  have hdeg : (polyOfNatList (P.G₀.order d) coeffs).natDegree ≤ deg :=
    (Polynomial.natDegree_ofCoeffList_le _).trans (by simp; omega)
  simpa only [kzgOpenSingle, ZMod.natCast_zmod_val] using
    kzgVerifySingle_openSingle (P := P) (desc := d) (d := deg) τ hdeg (z : ZMod (P.G₀.order d))

/-- Word-level batch multi-point KZG completeness under `KZGSRS.setup`. -/
theorem kzgVerifyMultiWord_openMultiWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) {coeffs : List ℕ} (hlen : coeffs.length ≤ deg + 1)
    {pts : List ℕ} (hnodup : (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).Nodup)
    (hpts : pts.length ≤ deg) :
    let q := P.G₀.order d
    let srsW := kzgSetupWord P d deg τ.val
    let comm := kzgCommitWord P d srsW coeffs
    let ptsYs := pts.map fun z => (z, Polynomial.evalCoeffListMod q z coeffs)
    let pi := kzgOpenMultiWord P d srsW pts coeffs
    kzgVerifyMultiWord P d srsW comm ptsYs pi = true := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hsetup : kzgSetupWord P d deg τ.val = kzgSRSToWord (KZGSRS.setup P d deg τ) := by
    simpa only [ZMod.natCast_zmod_val] using kzgSetupWord_eq_toWord P d deg τ.val
  dsimp only
  rw [hsetup, kzgCommitWord_eq, kzgOpenMultiWord_eq P d deg _ hnodup coeffs]
  let f := polyOfNatList (P.G₀.order d) coeffs
  let S := (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).toFinset
  have hnodup' : ((pts.map fun z => (z, Polynomial.evalCoeffListMod (P.G₀.order d) z coeffs)).map
      fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).Nodup := by
    simpa only [List.map_map, Function.comp_def] using hnodup
  have hS : ((pts.map fun z => (z, Polynomial.evalCoeffListMod (P.G₀.order d) z coeffs)).map
      fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).toFinset = S := by
    simp only [S, List.map_map, Function.comp_def]
  have hy : ∀ p ∈ pts.map (fun z => (z, Polynomial.evalCoeffListMod (P.G₀.order d) z coeffs)),
      f.eval (p.1 : ZMod (P.G₀.order d)) = (p.2 : ZMod (P.G₀.order d)) := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨z, _, rfl⟩ := hp
    rw [← polyDivSubMod_snd_eq]
    exact (polyDivSubMod_spec (P.G₀.order d) z coeffs).2.symm
  rw [kzgVerifyMultiWord_eq P d deg _ _ hnodup' f.eval hy, hS]
  have hdeg : f.natDegree ≤ deg := (Polynomial.natDegree_ofCoeffList_le _).trans (by simp; omega)
  have hcard : S.card ≤ deg :=
    (List.toFinset_card_le _).trans (by simp [hpts])
  exact kzgVerifyMulti_openMulti (P := P) (desc := d) (d := deg) τ hdeg hcard

/-- Singleton batch verification agreement at the word level (`1 ≤ deg`). -/
theorem kzgVerifyMultiWord_singleton (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (hd : 1 ≤ deg) (τ : ZMod (P.G₀.order d)) (comm : P.G₀.Carrier d) (z y : ℕ)
    (pi : P.G₀.Carrier d) :
    let srsW := kzgSetupWord P d deg τ.val
    kzgVerifyMultiWord P d srsW (P.G₀.encode d comm) [(z, y)] (P.G₀.encode d pi) =
      kzgVerifySingleWord P d srsW (P.G₀.encode d comm) z y (P.G₀.encode d pi) := by
  have hsetup : kzgSetupWord P d deg τ.val = kzgSRSToWord (KZGSRS.setup P d deg τ) := by
    simpa only [ZMod.natCast_zmod_val] using kzgSetupWord_eq_toWord P d deg τ.val
  dsimp only
  rw [hsetup, kzgVerifySingleWord_eq]
  have hnodup : ([(z, y)].map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).Nodup := by simp
  have hy : ∀ p ∈ [(z, y)], (fun _ => (y : ZMod (P.G₀.order d))) (p.1 : ZMod (P.G₀.order d)) =
      (p.2 : ZMod (P.G₀.order d)) := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    rfl
  rw [kzgVerifyMultiWord_eq P d deg _ comm hnodup (fun _ => (y : ZMod (P.G₀.order d))) hy pi]
  simpa using kzgVerifyMulti_singleton (P := P) (desc := d) (d := deg) τ hd comm
    (z : ZMod (P.G₀.order d)) (fun _ => (y : ZMod (P.G₀.order d))) pi

@[fun_prop] theorem computableInPolyTime_kzgOpenSingleWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (KZGInstance P × List ℕ) × ℕ =>
        kzgOpenSingleWord P p.1.1.desc (kzgSRSToWord p.1.1.srs) p.1.2 p.2)
      (encProd (encKZGNatListInput P) encNat) encKZGOpeningWord := by
  unfold kzgOpenSingleWord
  let E := encProd (encProd (encKZGInstance P) (encList encNat)) encNat
  have hinst : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × ℕ => p.1.1) E
      (encKZGInstance P) := by fun_prop
  have hd : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × ℕ => p.1.1.desc) E
      P.G₀.encDesc :=
    encKZGInstance_desc_polyTime P hinst
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hz : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × ℕ => p.2) E encNat := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × ℕ => p.1.2) E
      (encList encNat) := by fun_prop
  have hdiv := computableInPolyTime_polyDivSubMod hq hz hc
  have hval := hdiv.snd'
  have hproof := (computableInPolyTime_kzgCommitWord P).comp (hinst.prod hdiv.fst')
  exact (encKZGOpeningWord_mk_polyTime hval hproof).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_kzgVerifySingleWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (((P.G₀.Desc × KZGSRSWord) × List Bool) × (ℕ × ℕ)) × List Bool =>
        kzgVerifySingleWord P p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd (encProd P.G₀.encDesc encKZGSRSWord) encBits)
        (encProd encNat encNat)) encBits)
      encBool := by
  unfold kzgVerifySingleWord
  let E := encProd (encProd (encProd (encProd P.G₀.encDesc encKZGSRSWord) encBits)
    (encProd encNat encNat)) encBits
  have hd : ComputableInPolyTime
      (fun p : (((P.G₀.Desc × KZGSRSWord) × List Bool) × (ℕ × ℕ)) × List Bool => p.1.1.1.1) E
      P.G₀.encDesc := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hg0 := P.G₀.computableInPolyTime_encode_generator hd
  have hg1 := P.G₁.computableInPolyTime_encode_generator hd
  have hy : ComputableInPolyTime
      (fun p : (((P.G₀.Desc × KZGSRSWord) × List Bool) × (ℕ × ℕ)) × List Bool => p.1.2.2) E
      encNat := by fun_prop
  have hz : ComputableInPolyTime
      (fun p : (((P.G₀.Desc × KZGSRSWord) × List Bool) × (ℕ × ℕ)) × List Bool => p.1.2.1) E
      encNat := by fun_prop
  have hcomm : ComputableInPolyTime
      (fun p : (((P.G₀.Desc × KZGSRSWord) × List Bool) × (ℕ × ℕ)) × List Bool => p.1.1.2) E
      encBits := by fun_prop
  have hpi : ComputableInPolyTime
      (fun p : (((P.G₀.Desc × KZGSRSWord) × List Bool) × (ℕ × ℕ)) × List Bool => p.2) E
      encBits := by fun_prop
  have hnegY := ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hy hq)
  have hnegYg0 := P.G₀.computableInPolyTime_smul.comp (hd.prod (hnegY.prod hg0))
  have hlhs0 := P.G₀.computableInPolyTime_add.comp (hd.prod (hcomm.prod hnegYg0))
  have hlhs := P.computableInPolyTime_pairEncoded.comp (hd.prod (hlhs0.prod hg1))
  have hnegZ := ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hz hq)
  have hnegZg1 := P.G₁.computableInPolyTime_smul.comp (hd.prod (hnegZ.prod hg1))
  have hsrs : ComputableInPolyTime
      (fun p : (((P.G₀.Desc × KZGSRSWord) × List Bool) × (ℕ × ℕ)) × List Bool => p.1.1.1.2) E
      encKZGSRSWord := by fun_prop
  have hrhs1 := P.G₁.computableInPolyTime_add.comp
    (hd.prod ((encKZGSRSWord_g1Tau_polyTime hsrs).prod hnegZg1))
  have hrhs := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hrhs1))
  exact ComputableInPolyTime.decide_eq' hlhs hrhs

@[fun_prop] theorem computableInPolyTime_kzgOpenMultiWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (KZGInstance P × List ℕ) × List ℕ =>
        kzgOpenMultiWord P p.1.1.desc (kzgSRSToWord p.1.1.srs) p.1.2 p.2)
      (encProd (encKZGNatListInput P) (encList encNat)) encBits := by
  unfold kzgOpenMultiWord
  let E := encProd (encProd (encKZGInstance P) (encList encNat)) (encList encNat)
  have hinst : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × List ℕ => p.1.1) E
      (encKZGInstance P) := by fun_prop
  have hd : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × List ℕ => p.1.1.desc) E
      P.G₀.encDesc :=
    encKZGInstance_desc_polyTime P hinst
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hpts : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × List ℕ => p.1.2) E
      (encList encNat) := by fun_prop
  have hcoeffs : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × List ℕ => p.2) E
      (encList encNat) := by fun_prop
  have hquot := computableInPolyTime_multiQuotientMod hq hpts hcoeffs
  exact (computableInPolyTime_kzgCommitWord P).comp (hinst.prod hquot)

@[fun_prop] theorem computableInPolyTime_kzgVerifyMultiWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : ((KZGInstance P × List Bool) × List (ℕ × ℕ)) × List Bool =>
        kzgVerifyMultiWord P p.1.1.1.desc (kzgSRSToWord p.1.1.1.srs) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encKZGInstance P) encBits) encEvalPointList) encBits)
      encBool := by
  unfold kzgVerifyMultiWord
  let E := encProd (encProd (encProd (encKZGInstance P) encBits)
    (encList (encProd encNat encNat))) encBits
  have hinst : ComputableInPolyTime
      (fun p : ((KZGInstance P × List Bool) × List (ℕ × ℕ)) × List Bool => p.1.1.1) E
      (encKZGInstance P) := by fun_prop
  have hd : ComputableInPolyTime
      (fun p : ((KZGInstance P × List Bool) × List (ℕ × ℕ)) × List Bool => p.1.1.1.desc) E
      P.G₀.encDesc :=
    encKZGInstance_desc_polyTime P hinst
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hg1 := P.G₁.computableInPolyTime_encode_generator hd
  have hptsYs : ComputableInPolyTime
      (fun p : ((KZGInstance P × List Bool) × List (ℕ × ℕ)) × List Bool => p.1.2) E
      (encList (encProd encNat encNat)) := by fun_prop
  have hcomm : ComputableInPolyTime
      (fun p : ((KZGInstance P × List Bool) × List (ℕ × ℕ)) × List Bool => p.1.1.2) E
      encBits := by fun_prop
  have hpi : ComputableInPolyTime
      (fun p : ((KZGInstance P × List Bool) × List (ℕ × ℕ)) × List Bool => p.2) E
      encBits := by fun_prop
  have hinterp := computableInPolyTime_interpPolyMod hq hptsYs
  have hcInterp := (computableInPolyTime_kzgCommitWord P).comp (hinst.prod hinterp)
  have hneg1 := ComputableInPolyTime.binary_sub' hq (.const 1)
  have hnegC := P.G₀.computableInPolyTime_smul.comp (hd.prod (hneg1.prod hcInterp))
  have hlhs0 := P.G₀.computableInPolyTime_add.comp (hd.prod (hcomm.prod hnegC))
  have hlhs := P.computableInPolyTime_pairEncoded.comp (hd.prod (hlhs0.prod hg1))
  have hpts : ComputableInPolyTime
      (fun p : ((KZGInstance P × List Bool) × List (ℕ × ℕ)) × List Bool =>
        p.1.2.map Prod.fst) E (encList encNat) :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encProd encNat encNat)
      (encB := encNat) (f := fun q => q.2.1) (by fun_prop) (.const true) hptsYs
  have hnodal := computableInPolyTime_nodalPolyMod hq hpts
  have hzS := (computableInPolyTime_kzgCommitG1Word P).comp (hinst.prod hnodal)
  have hrhs := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpi.prod hzS))
  exact ComputableInPolyTime.decide_eq' hlhs hrhs

/-- Word-level additive commitment homomorphism: committing to `polyAddMod q c₁ c₂` adds the
encoded commitments in `P.G₀`. -/
theorem kzgCommitWord_polyAddMod (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (c₁ c₂ : List ℕ) :
    kzgCommitWord P d (kzgSRSToWord srs) (polyAddMod (P.G₀.order d) c₁ c₂) =
      P.G₀.add (d, kzgCommitWord P d (kzgSRSToWord srs) c₁,
        kzgCommitWord P d (kzgSRSToWord srs) c₂) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [kzgCommitWord_eq, kzgCommitWord_eq, kzgCommitWord_eq, polyOfNatList_polyAddMod, kzgCommit_add,
    P.G₀.add_encode]

/-- Word-level scalar commitment homomorphism: committing to `polyScaleMod q c coeffs` scales
the encoded commitment by `c` in `P.G₀`. -/
theorem kzgCommitWord_polyScaleMod (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (c : ℕ) (coeffs : List ℕ) :
    kzgCommitWord P d (kzgSRSToWord srs) (polyScaleMod (P.G₀.order d) c coeffs) =
      P.G₀.smul (d, c, kzgCommitWord P d (kzgSRSToWord srs) coeffs) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [kzgCommitWord_eq, kzgCommitWord_eq, polyOfNatList_polyScaleMod, kzgCommit_smul,
    P.G₀.smul_encode]

/-- Word-level additive opening-proof homomorphism at point `z`. -/
theorem kzgOpenSingleWord_polyAddMod_proof (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (c₁ c₂ : List ℕ) (z : ℕ) :
    (kzgOpenSingleWord P d (kzgSRSToWord srs) (polyAddMod (P.G₀.order d) c₁ c₂) z).proof =
      P.G₀.add (d, (kzgOpenSingleWord P d (kzgSRSToWord srs) c₁ z).proof,
        (kzgOpenSingleWord P d (kzgSRSToWord srs) c₂ z).proof) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [(kzgOpenSingleWord_eq P d deg srs _ z).2, (kzgOpenSingleWord_eq P d deg srs c₁ z).2,
    (kzgOpenSingleWord_eq P d deg srs c₂ z).2, polyOfNatList_polyAddMod, kzgOpenSingle_add_proof,
    P.G₀.add_encode]

/-- Word-level scalar opening-proof homomorphism at point `z`. -/
theorem kzgOpenSingleWord_polyScaleMod_proof (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (c : ℕ) (coeffs : List ℕ) (z : ℕ) :
    (kzgOpenSingleWord P d (kzgSRSToWord srs) (polyScaleMod (P.G₀.order d) c coeffs) z).proof =
      P.G₀.smul (d, c, (kzgOpenSingleWord P d (kzgSRSToWord srs) coeffs z).proof) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [(kzgOpenSingleWord_eq P d deg srs _ z).2, (kzgOpenSingleWord_eq P d deg srs coeffs z).2,
    polyOfNatList_polyScaleMod, kzgOpenSingle_smul_proof, P.G₀.smul_encode]

end OpeningAndVerify

end Cslib.Crypto.PairingGroupFamily
