/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.PPT

/-!
# Word-level linearly homomorphic signatures over decodable pairing groups

Formalizes the executable word-level algorithms, polynomial-time / uniform strict-PPT
certificates, and algebraic correctness bridges for the BFKW09 linearly homomorphic signature
scheme instantiated over a `DecodablePairingGroupFamily` `P`.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.LHSTaggedWord`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordPublicKey`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordKeyPair`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordBasisSig`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordForgery`: word-level data structures and encoders.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordKeyGen`: uniform strict-PPT key generation.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordSign`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis`: uniform strict oracle-PPT vector and
  basis signing algorithms querying a word-level random oracle on channel `true`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordVerify`: polynomial-time homomorphic signature
  combination and uniform strict oracle-PPT pairing verification.
* `Cslib.Crypto.LinearHomomorphicSig.lhsParams`: bridge from `DecodablePairingGroupFamily` to
  `LinearHomomorphicSig.Params`.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.isPPTOn_lhsWordKeyGen`,
  `Cslib.Crypto.LinearHomomorphicSig.isOraclePPTOn_lhsWordSign`,
  `Cslib.Crypto.LinearHomomorphicSig.isOraclePPTOn_lhsWordSignBasis`,
  `Cslib.Crypto.LinearHomomorphicSig.computableInPolyTime_lhsWordCombine`,
  `Cslib.Crypto.LinearHomomorphicSig.isOraclePPTOn_lhsWordVerify`: efficiency certificates.
* `Cslib.Crypto.LinearHomomorphicSig.leftNondegenerate_lhsParams`: left-nondegeneracy of the
  instantiated pairing on `P.G₀` and `P.G₁.generator`.
* `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordSignBasis_det`,
  `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordVerify_det`: exact joint realization against
  any stateful random oracle on `P.G₀.Carrier desc`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis_verifies`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine_verifies`: completeness and homomorphic
  verification correctness.
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators

/-! ### Word-level structures and algebraic conversions -/

/-- Word-level tagged vector carrying natural-number payload and basis-coefficient lists. -/
structure LHSTaggedWord where
  /-- Payload coordinate list (reduced modulo `q`). -/
  data : List ℕ
  /-- Basis-coefficient coordinate list (reduced modulo `q`). -/
  coeff : List ℕ
  deriving DecidableEq

/-- Framed binary encoding of `LHSTaggedWord`. -/
enc_structure encLHSTaggedWord : LHSTaggedWord where
  data : (encList encNat),
  coeff : (encList encNat)

/-- Interpret `LHSTaggedWord` as an algebraic `TaggedVec q d m` by casting entries modulo `q`. -/
@[expose] def LHSTaggedWord.toTaggedVec (q d m : ℕ) (tv : LHSTaggedWord) : TaggedVec q d m :=
  ⟨fun i => (tv.data.getD i.val 0 : ZMod q), fun j => (tv.coeff.getD j.val 0 : ZMod q)⟩

/-- Structural dimension check on `LHSTaggedWord`. -/
@[expose] def LHSTaggedWord.isValid (d m : ℕ) (tv : LHSTaggedWord) : Bool :=
  tv.data.length == d && tv.coeff.length == m

/-- Interpret an `m × d` natural-number basis matrix modulo `q`. -/
@[expose] def toBasis {q : ℕ} (d m : ℕ) (basis : List (List ℕ)) : Fin m → Fin d → ZMod q :=
  fun j i => ((basis.getD j.val []).getD i.val 0 : ZMod q)

/-- Structural dimension check on a basis matrix. -/
@[expose] def isValidBasis (d m : ℕ) (basis : List (List ℕ)) : Bool :=
  basis.length == m && basis.all (fun row => row.length == d)

/-- Canonicalize every entry of a basis matrix modulo `q` (using `0` when `q = 0`). -/
@[expose] def basisMod (q : ℕ) (basis : List (List ℕ)) : List (List ℕ) :=
  basis.map (List.map fun x => if q = 0 then 0 else x % q)

theorem toBasis_basisMod {q d m : ℕ} (hq : q ≠ 0) (basis : List (List ℕ)) :
    toBasis (q := q) d m (basisMod q basis) = toBasis (q := q) d m basis := by
  ext j i
  simp only [toBasis, basisMod]
  by_cases hj : j.val < basis.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    by_cases hi : i.val < basis[j.val].length
    · simp only [List.getElem?_eq_getElem hi, Option.map_some,
        Option.getD_some, hq, ↓reduceIte, ZMod.natCast_mod]
    · simp only [not_lt] at hi
      simp [List.getElem?_eq_none (by simpa using hi)]
  · simp only [not_lt] at hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj)]

theorem length_basisMod {q : ℕ} (basis : List (List ℕ)) :
    (basisMod q basis).length = basis.length := by
  simp [basisMod]

theorem isValidBasis_basisMod {q d m : ℕ} (basis : List (List ℕ)) :
    isValidBasis d m (basisMod q basis) = isValidBasis d m basis := by
  simp [isValidBasis, basisMod, List.all_map, Function.comp_def]

/-- Word-level public key `(groupParameters, dataGenerators, pkElement)`. -/
structure LHSWordPublicKey (F : PrimeOrderGroupFamily) where
  /-- Group description `desc`. -/
  groupParameters : F.Desc
  /-- Encoded data-coordinate generators `g₀', ..., g_{d-1}' ∈ F.Carrier desc`. -/
  dataGenerators : List (List Bool)
  /-- Encoded public key element `sk • g₁ ∈ G₁`. -/
  pkElement : List Bool

/-- Framed binary encoding of `LHSWordPublicKey F`. -/
enc_structure encLHSWordPublicKey (F : PrimeOrderGroupFamily) : LHSWordPublicKey F where
  groupParameters : F.encDesc,
  dataGenerators : (encList encBits),
  pkElement : encBits

/-- Word-level key pair containing the public key and scalar secret key `sk`. -/
structure LHSWordKeyPair (F : PrimeOrderGroupFamily) where
  /-- Public key. -/
  publicKey : LHSWordPublicKey F
  /-- Natural-number representative of the secret key in `ZMod (F.order desc)`. -/
  secretKey : ℕ

/-- Framed binary encoding of `LHSWordKeyPair F`. -/
enc_structure encLHSWordKeyPair (F : PrimeOrderGroupFamily) : LHSWordKeyPair F where
  publicKey : (encLHSWordPublicKey F),
  secretKey : encNat

/-- Output of signing a basis: fresh file identifier `id` and list of basis signatures. -/
structure LHSWordBasisSig where
  /-- Fresh file identifier. -/
  id : List Bool
  /-- Basis signatures in `P.G₀`. -/
  sigs : List (List Bool)
  deriving DecidableEq

/-- Framed binary encoding of `LHSWordBasisSig`. -/
enc_structure encLHSWordBasisSig : LHSWordBasisSig where
  id : encBits,
  sigs : (encList encBits)

/-- Output of an unforgeability adversary: identifier `id`, tagged vector `vec`, and signature
word. -/
structure LHSWordForgery where
  /-- Target file identifier. -/
  id : List Bool
  /-- Target augmented vector. -/
  vec : LHSTaggedWord
  /-- Candidate signature in `P.G₀`. -/
  signature : List Bool
  deriving DecidableEq

/-- Framed binary encoding of `LHSWordForgery`. -/
enc_structure encLHSWordForgery : LHSWordForgery where
  id : encBits,
  vec : encLHSTaggedWord,
  signature : encBits

/-! ### Canonical element guards and word-level linear combinations -/

/-- Guard a candidate `P.G₀` word by `P.isElem₀`, falling back to `P.G₀.encode desc 0`. -/
@[expose] def elem₀OrZero (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (w : List Bool) : List Bool :=
  if P.isElem₀ (desc, w) then w else P.G₀.encode desc 0

theorem elem₀OrZero_eq_encode (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (w : List Bool) :
    elem₀OrZero P desc w = P.G₀.encode desc ((P.decode₀ desc w).getD 0) := by
  exact (P.toDecodableG₀.encode_decode_getD desc w (0 : P.G₀.Carrier desc)).symm

theorem elem₀OrZero_encode (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (x : P.G₀.Carrier desc) :
    elem₀OrZero P desc (P.G₀.encode desc x) = P.G₀.encode desc x := by
  have he : P.isElem₀ (desc, P.G₀.encode desc x) = true :=
    P.toDecodableG₀.isElem_encode desc x
  simp [elem₀OrZero, he]

/-- Word-level `P.G₀` linear combination `∑ i, scalars[i] • elems[i]`, guarding malformed inputs
to `0`. -/
@[expose] def wordLinearComb₀ (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (scalars : List ℕ) (elems : List (List Bool)) : List Bool :=
  (scalars.zip elems).foldl
    (fun acc p => P.G₀.add (desc, acc, P.G₀.smul (desc, p.1, elem₀OrZero P desc p.2)))
    (P.G₀.encode desc 0)

theorem wordLinearComb₀_eq_fold (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (scalars : List ℕ) (elems : List (List Bool)) :
    wordLinearComb₀ P desc scalars elems =
      P.G₀.encode desc ((scalars.zip elems).foldl
        (fun acc p => acc + (p.1 : ZMod (P.G₀.order desc)) •
          (P.decode₀ desc p.2).getD (0 : P.G₀.Carrier desc)) (0 : P.G₀.Carrier desc)) := by
  let stepW (ac : List Bool) (p : ℕ × List Bool) :=
    P.G₀.add (desc, ac, P.G₀.smul (desc, p.1, elem₀OrZero P desc p.2))
  let stepA (ac : P.G₀.Carrier desc) (p : ℕ × List Bool) :=
    ac + (p.1 : ZMod (P.G₀.order desc)) • (P.decode₀ desc p.2).getD (0 : P.G₀.Carrier desc)
  have hgen : ∀ (pairs : List (ℕ × List Bool)) (acc : P.G₀.Carrier desc),
      pairs.foldl stepW (P.G₀.encode desc acc) = P.G₀.encode desc (pairs.foldl stepA acc) := by
    intro pairs
    induction pairs with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, stepW]
      rw [elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.add_encode]
      exact ih (stepA acc hd)
  exact hgen (scalars.zip elems) 0

private theorem foldl_add_zip_eq_sum {M : Type*} [AddCommMonoid M]
    {k : ℕ} (f : ℕ → List Bool → M) (scalars : List ℕ) (elems : List (List Bool))
    (hs : scalars.length = k) (he : elems.length = k) :
    (scalars.zip elems).foldl (fun (acc : M) (p : ℕ × List Bool) => acc + f p.1 p.2) 0 =
      ∑ i : Fin k, f (scalars.getD i.val 0) (elems.getD i.val []) := by
  have hfold : ∀ (l : List (ℕ × List Bool)) (a : M),
      l.foldl (fun acc p => acc + f p.1 p.2) a = a + (l.map fun p => f p.1 p.2).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  rw [hfold (scalars.zip elems) 0, zero_add]
  have hlen : (scalars.zip elems).length = k := by simp [hs, he]
  have hlist : (scalars.zip elems).map (fun p => f p.1 p.2) =
      List.ofFn (fun i : Fin k => f (scalars.getD i.val 0) (elems.getD i.val [])) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi1 : i < scalars.length := hs ▸ (by simpa [hlen] using hi)
    have hi2 : i < elems.length := he ▸ (by simpa [hlen] using hi)
    simp [List.getD_eq_getElem?_getD, hi1, hi2]
  rw [hlist, List.sum_ofFn]

theorem wordLinearComb₀_eq (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) {k : ℕ}
    (scalars : List ℕ) (elems : List (List Bool)) (hs : scalars.length = k)
    (he : elems.length = k) :
    wordLinearComb₀ P desc scalars elems =
      P.G₀.encode desc (∑ i : Fin k, (scalars.getD i.val 0 : ZMod (P.G₀.order desc)) •
        ((P.decode₀ desc (elems.getD i.val [])).getD (0 : P.G₀.Carrier desc))) := by
  rw [wordLinearComb₀_eq_fold]
  exact congrArg (P.G₀.encode desc)
    (foldl_add_zip_eq_sum
      (fun s e => (s : ZMod (P.G₀.order desc)) • (P.decode₀ desc e).getD (0 : P.G₀.Carrier desc))
      scalars elems hs he)

/-- Single fold step adding scaled row `p.1 * p.2` into `acc` modulo `q` (or `0` when `q = 0`). -/
@[expose] def wordVecStep (q : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip (p.2.map fun x => p.1 * x)).map
    fun ab => if q = 0 then 0 else (ab.1 + ab.2) % q

/-- Word-level vector linear combination `∑ j, coeffs[j] * vecs[j]` modulo `q` (or `0` when
`q = 0`), padded/truncated to dimension `d`. -/
@[expose] def wordVecLinComb (q d : ℕ) (coeffs : List ℕ) (vecs : List (List ℕ)) : List ℕ :=
  (coeffs.zip vecs).foldl (wordVecStep q) (List.replicate d 0)

theorem length_wordVecLinComb_le (q d : ℕ) (coeffs : List ℕ) (vecs : List (List ℕ)) :
    (wordVecLinComb q d coeffs vecs).length ≤ d := by
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      acc.length ≤ d → (pairs.foldl (wordVecStep q) acc).length ≤ d := by
    intro pairs
    induction pairs with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
      intro acc h
      refine ih _ ?_
      simp only [wordVecStep, List.length_map, List.length_zip]
      exact (Nat.min_le_left _ _).trans h
  exact hgen (coeffs.zip vecs) (List.replicate d 0) (by simp)

theorem wordVecLinComb_mem_lt {q d : ℕ} (hq : 0 < q) (coeffs : List ℕ) (vecs : List (List ℕ))
    {x : ℕ} (hx : x ∈ wordVecLinComb q d coeffs vecs) : x < q := by
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ y ∈ acc, y < q) → ∀ z ∈ pairs.foldl (wordVecStep q) acc, z < q := by
    intro pairs
    induction pairs with
    | nil => intro acc h z hz; exact h z hz
    | cons hd tl ih =>
      intro acc h z hz
      refine ih _ (fun y hy => ?_) z hz
      simp only [wordVecStep, List.mem_map] at hy
      obtain ⟨ab, -, rfl⟩ := hy
      simp only [hq.ne', ↓reduceIte]
      exact Nat.mod_lt _ hq
  exact hgen (coeffs.zip vecs) (List.replicate d 0) (fun y hy => by
    rw [List.mem_replicate] at hy
    obtain ⟨_, rfl⟩ := hy
    exact hq) x hx

private theorem length_wordVecLinComb_eq (q d : ℕ) (coeffs : List ℕ) (vecs : List (List ℕ))
    (hvecs : ∀ v ∈ vecs, v.length = d) :
    (wordVecLinComb q d coeffs vecs).length = d := by
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ p ∈ pairs, p.2.length = d) → acc.length = d →
      (pairs.foldl (wordVecStep q) acc).length = d := by
    intro pairs
    induction pairs with
    | nil => intro acc _ h; exact h
    | cons hd tl ih =>
      intro acc hp ha
      refine ih _ (fun p mp => hp p (List.mem_cons_of_mem _ mp)) ?_
      simp [wordVecStep, ha, hp hd List.mem_cons_self]
  exact hgen (coeffs.zip vecs) (List.replicate d 0)
    (fun p hp => hvecs p.2 (List.of_mem_zip hp).2) (by simp)

theorem wordVecLinComb_getD_cast {q d k : ℕ} (hq : q ≠ 0) (coeffs : List ℕ)
    (vecs : List (List ℕ)) (hc : coeffs.length = k) (hv : vecs.length = k)
    (hdim : ∀ v ∈ vecs, v.length = d) {i : ℕ} (hi : i < d) :
    ((wordVecLinComb q d coeffs vecs).getD i 0 : ZMod q) =
      ∑ j : Fin k, (coeffs.getD j.val 0 : ZMod q) *
        (((vecs.getD j.val []).getD i 0 : ℕ) : ZMod q) := by
  have hstep_get (acc : List ℕ) (hd : ℕ × List ℕ) (ha : acc.length = d)
      (hh : hd.2.length = d) :
      ((wordVecStep q acc hd).getD i 0 : ZMod q) =
        (acc.getD i 0 : ZMod q) + (hd.1 : ZMod q) * ((hd.2.getD i 0 : ℕ) : ZMod q) := by
    have hs : i < (wordVecStep q acc hd).length := by simp [wordVecStep, ha, hh, hi]
    have hia : i < acc.length := ha.symm ▸ hi
    have hih : i < hd.2.length := hh.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hih]
    simp only [Option.getD_some, wordVecStep, List.getElem_map, List.getElem_zip, hq, ↓reduceIte,
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ p ∈ pairs, p.2.length = d) → acc.length = d →
      ((pairs.foldl (wordVecStep q) acc).getD i 0 : ZMod q) =
        (acc.getD i 0 : ZMod q) +
          (pairs.map fun p => (p.1 : ZMod q) * ((p.2.getD i 0 : ℕ) : ZMod q)).sum := by
    intro pairs
    induction pairs with
    | nil => intro acc _ _; simp
    | cons hd tl ih =>
      intro acc hp ha
      have hdlen : hd.2.length = d := hp hd List.mem_cons_self
      have hstep_len : (wordVecStep q acc hd).length = d := by simp [wordVecStep, ha, hdlen]
      rw [List.foldl_cons, ih _ (fun p mp => hp p (List.mem_cons_of_mem _ mp)) hstep_len]
      rw [hstep_get acc hd ha hdlen]
      simp only [List.map_cons, List.sum_cons]
      ring
  have hsum := hgen (coeffs.zip vecs) (List.replicate d 0)
    (fun p hp => hdim p.2 (List.of_mem_zip hp).2) (by simp)
  rw [show (List.replicate d 0).getD i 0 = 0 by simp [List.getD_eq_getElem?_getD, hi]] at hsum
  simp only [Nat.cast_zero, zero_add] at hsum
  rw [wordVecLinComb, hsum]
  have hlen : (coeffs.zip vecs).length = k := by simp [hc, hv]
  have hlist : (coeffs.zip vecs).map
        (fun p => (p.1 : ZMod q) * ((p.2.getD i 0 : ℕ) : ZMod q)) =
      List.ofFn (fun j : Fin k =>
        (coeffs.getD j.val 0 : ZMod q) * (((vecs.getD j.val []).getD i 0 : ℕ) : ZMod q)) := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj _
    have hj1 : j < coeffs.length := hc ▸ (by simpa [hlen] using hj)
    have hj2 : j < vecs.length := hv ▸ (by simpa [hlen] using hj)
    simp [List.getD_eq_getElem?_getD, hj1, hj2]
  rw [hlist, List.sum_ofFn]

/-! ### Polynomial-time certificates for word operations -/

@[fun_prop] theorem computableInPolyTime_elem₀OrZero (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → P.G₀.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => elem₀OrZero P (desc a) (w a)) enc encBits :=
  (ComputableInPolyTime.ite' (P.computableInPolyTime_isElem₀_app hd hw) hw
    (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_addMod :
    ComputableInPolyTime
      (fun r : ℕ × (ℕ × ℕ) => if r.1 = 0 then 0 else (r.2.1 + r.2.2) % r.1)
      (encProd encNat (encProd encNat encNat)) encNat := by
  let E' := encProd encNat (encProd encNat encNat)
  have hr1 : ComputableInPolyTime (fun r : ℕ × ℕ × ℕ => r.1) E' encNat := by fun_prop
  have hr21 : ComputableInPolyTime (fun r : ℕ × ℕ × ℕ => r.2.1) E' encNat := by fun_prop
  have hr22 : ComputableInPolyTime (fun r : ℕ × ℕ × ℕ => r.2.2) E' encNat := by fun_prop
  exact ((ComputableInPolyTime.decide_eq' hr1 (.const 0)).ite_decide (.const 0)
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hr21 hr22) hr1)).of_enc_eq
    fun _ => rfl

@[fun_prop] theorem computableInPolyTime_wordLinearComb₀ (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → P.G₀.Desc} {scalars : α → List ℕ}
    {elems : α → List (List Bool)}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hs : ComputableInPolyTime scalars enc (encList encNat))
    (he : ComputableInPolyTime elems enc (encList encBits)) :
    ComputableInPolyTime (fun a => wordLinearComb₀ P (desc a) (scalars a) (elems a))
      enc encBits := by
  obtain ⟨c, k, hlen⟩ := P.G₀.exists_length_encode_le
  let inv (a : α) (acc : List Bool) : Prop := acc ∈ Set.range (P.G₀.encode (desc a))
  have hbase : ∀ a, inv a (P.G₀.encode (desc a) 0) := fun a => ⟨0, rfl⟩
  have hstep_inv : ∀ a acc (p : ℕ × List Bool), p ∈ (scalars a).zip (elems a) → inv a acc →
      inv a (P.G₀.add (desc a, acc, P.G₀.smul (desc a, p.1, elem₀OrZero P (desc a) p.2))) := by
    rintro a acc p _ ⟨x, rfl⟩
    rw [elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.add_encode]
    exact ⟨_, rfl⟩
  have hsize : PolyBounded (fun a => (enc a).length)
      (fun a => c * ((P.G₀.encDesc (desc a)).length + 1) ^ k) :=
    (PolyBounded.const c).mul ((hd.polyBounded_length.add (PolyBounded.const 1)).pow k)
  let EStep := encProd (encProd P.G₀.encDesc encBits) (encProd encNat encBits)
  have hstep : ComputableInPolyTime
      (fun q : (P.G₀.Desc × List Bool) × (ℕ × List Bool) =>
        P.G₀.add (q.1.1, q.1.2, P.G₀.smul (q.1.1, q.2.1, elem₀OrZero P q.1.1 q.2.2)))
      EStep encBits := by
    have hqd : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × (ℕ × List Bool) => q.1.1)
        EStep P.G₀.encDesc := by fun_prop
    have hqa : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × (ℕ × List Bool) => q.1.2)
        EStep encBits := by fun_prop
    have hqs : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × (ℕ × List Bool) => q.2.1)
        EStep encNat := by fun_prop
    have hqe : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × (ℕ × List Bool) => q.2.2)
        EStep encBits := by fun_prop
    have helem := computableInPolyTime_elem₀OrZero P hqd hqe
    have hsmul := P.G₀.computableInPolyTime_smul.comp (hqd.prod (hqs.prod helem))
    exact P.G₀.computableInPolyTime_add.comp (hqd.prod (hqa.prod hsmul))
  have hlist : ComputableInPolyTime (fun a => (scalars a).zip (elems a)) enc
      (encList (encProd encNat encBits)) :=
    (ComputableInPolyTime.zip encNat encBits).comp (hs.prod he)
  refine (ComputableInPolyTime.foldlWith_inv (par := desc)
    (list := fun a => (scalars a).zip (elems a)) (init := fun a => P.G₀.encode (desc a) 0)
    (step := fun d acc p => P.G₀.add (d, acc, P.G₀.smul (d, p.1, elem₀OrZero P d p.2)))
    hd hlist (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd) hstep inv hbase
    hstep_inv hsize ?_).of_enc_eq fun _ => rfl
  rintro a acc ⟨x, rfl⟩
  simpa only [encBits_apply] using hlen (desc a) x

private theorem computableInPolyTime_wordVecStep :
    ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × List ℕ) => wordVecStep z.1.1 z.1.2 z.2)
      (encProd (encProd encNat (encList encNat)) (encProd encNat (encList encNat)))
      (encList encNat) := by
  let E := encProd (encProd encNat (encList encNat)) (encProd encNat (encList encNat))
  have hq0 : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × List ℕ) => z.1.1) E encNat :=
    by fun_prop
  have hacc : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × List ℕ) => z.1.2) E
      (encList encNat) := by fun_prop
  have hscl : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × List ℕ) => z.2.1) E encNat :=
    by fun_prop
  have hvec : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × List ℕ) => z.2.2) E
      (encList encNat) := by fun_prop
  have hmul : ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × List ℕ) =>
      z.2.2.map fun x => z.2.1 * x) E (encList encNat) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.binary_mul'
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encNat encNat) encNat)
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encProd encNat encNat) encNat))
      hscl hvec
  have hzip : ComputableInPolyTime
      (fun z : (ℕ × List ℕ) × (ℕ × List ℕ) => z.1.2.zip (z.2.2.map fun x => z.2.1 * x))
      E (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (hacc.prod hmul)
  exact (ComputableInPolyTime.mapWith computableInPolyTime_addMod hq0 hzip).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_wordVecLinComb {α : Type} {enc : α ↪ List Bool}
    {q d : α → ℕ} {coeffs : α → List ℕ} {vecs : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hc : ComputableInPolyTime coeffs enc (encList encNat))
    (hv : ComputableInPolyTime vecs enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => wordVecLinComb (q a) (d a) (coeffs a) (vecs a))
      enc (encList encNat) := by
  let inv (a : α) (acc : List ℕ) : Prop :=
    acc.length ≤ d a ∧ ∀ y ∈ acc, y ≤ q a
  have hbase : ∀ a, inv a (List.replicate (d a) 0) := fun a =>
    ⟨by simp, fun y hy => by
      rw [List.mem_replicate] at hy
      obtain ⟨_, rfl⟩ := hy
      exact Nat.zero_le _⟩
  have hstep_inv : ∀ a acc p, p ∈ (coeffs a).zip (vecs a) → inv a acc →
      inv a (wordVecStep (q a) acc p) := by
    intro a acc p _ ⟨hlen, hle⟩
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [wordVecStep, List.length_map, List.length_zip]
      exact (Nat.min_le_left _ _).trans hlen
    · simp only [wordVecStep, List.mem_map] at hy
      obtain ⟨ab, -, rfl⟩ := hy
      split_ifs with hq0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)).le
  have hsize : PolyBounded (fun a => (enc a).length)
      (fun a => d a * (2 * (encNat (q a)).length + 1)) := by
    have hu : ComputableInPolyTime (fun a => d a * (2 * (encNat (q a)).length + 1))
        enc encUnary := by
      have hlen : ComputableInPolyTime (fun a => (encNat (q a)).length) enc encUnary :=
        (ComputableInPolyTime.encoding_length encNat).comp hq
      exact hd.unary_mul' (.unary_add' (.unary_mul' (.const 2) hlen) (.const 1))
    simpa only [encUnary_apply, List.length_replicate] using hu.polyBounded_length
  have hlist : ComputableInPolyTime (fun a => (coeffs a).zip (vecs a)) enc
      (encList (encProd encNat (encList encNat))) :=
    (ComputableInPolyTime.zip encNat (encList encNat)).comp (hc.prod hv)
  exact (ComputableInPolyTime.foldlWith_inv (step := wordVecStep) hq hlist
    (ComputableInPolyTime.replicate hd (.const 0)) computableInPolyTime_wordVecStep
    inv hbase hstep_inv hsize
    fun a acc ⟨hlen, hle⟩ =>
      length_encList_le_mul encNat hlen fun y hy => length_encNat_mono (hle y hy)).of_enc_eq
    fun _ => rfl

/-! ### Word-level algorithms: KeyGen, Sign, Combine, Verify -/

/-- Uniform strict-PPT word key generation: samples secret exponent `sk ← sampleExp n desc` and
`dataDim n` random data-coordinate generators `g_i ← r_i • g₀`, setting `pk := sk • g₁`. -/
@[expose] noncomputable def lhsWordKeyGen (P : DecodablePairingGroupFamily) (dataDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) : ProbComp (LHSWordKeyPair P.G₀) := do
  let sk ← P.G₀.sampleExp n desc
  let rs ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
  let g₀Enc := P.G₀.encode desc (P.G₀.generator desc)
  let gs := rs.map (fun r => P.G₀.smul (desc, r, g₀Enc))
  let pkElem := P.G₁.toFamily.smul (desc, sk, P.G₁.encode desc (P.G₁.generator desc))
  return ⟨⟨desc, gs, pkElem⟩, sk⟩

private def lhsKeyPairOfExps (P : DecodablePairingGroupFamily)
    (q : (ℕ × P.G₀.Desc) × (ℕ × List ℕ)) : LHSWordKeyPair P.G₀ :=
  let desc := q.1.2
  let sk := q.2.1
  let rs := q.2.2
  let gs := rs.map (fun r => P.G₀.smul (desc, r, P.G₀.encode desc (P.G₀.generator desc)))
  let pkElem := P.G₁.toFamily.smul (desc, sk, P.G₁.encode desc (P.G₁.generator desc))
  ⟨⟨desc, gs, pkElem⟩, sk⟩

private theorem computableInPolyTime_lhsKeyPairOfExps (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (lhsKeyPairOfExps P)
      (encProd (encProd encUnary P.G₀.encDesc) (encProd encNat (encList encNat)))
      (encLHSWordKeyPair P.G₀) := by
  let E := encProd encUnary P.G₀.encDesc
  let E' := encProd E (encProd encNat (encList encNat))
  have hdesc : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc) × (ℕ × List ℕ) => q.1.2) E'
      P.G₀.encDesc := by fun_prop
  have hsk : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc) × (ℕ × List ℕ) => q.2.1) E'
      encNat := by fun_prop
  have hrs : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc) × (ℕ × List ℕ) => q.2.2) E'
      (encList encNat) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun x : P.G₀.Desc × ℕ => P.G₀.smul (x.1, x.2, P.G₀.encode x.1 (P.G₀.generator x.1)))
      (encProd P.G₀.encDesc encNat) encBits :=
    P.G₀.computableInPolyTime_smul.comp
      ((ComputableInPolyTime.fst P.G₀.encDesc encNat).prod
        ((ComputableInPolyTime.snd P.G₀.encDesc encNat).prod
          (PrimeOrderGroupFamily.computableInPolyTime_encode_generator
            (ComputableInPolyTime.fst P.G₀.encDesc encNat))))
  have hgs : ComputableInPolyTime
      (fun q : (ℕ × P.G₀.Desc) × (ℕ × List ℕ) =>
        q.2.2.map fun r => P.G₀.smul (q.1.2, r, P.G₀.encode q.1.2 (P.G₀.generator q.1.2)))
      E' (encList encBits) :=
    ComputableInPolyTime.mapWith hstep hdesc hrs
  have hpk : ComputableInPolyTime
      (fun q : (ℕ × P.G₀.Desc) × (ℕ × List ℕ) =>
        P.G₁.toFamily.smul (q.1.2, q.2.1, P.G₁.encode q.1.2 (P.G₁.generator q.1.2)))
      E' encBits :=
    P.G₁.toFamily.computableInPolyTime_smul.comp
      (hdesc.prod (hsk.prod (P.G₁.computableInPolyTime_encode_generator hdesc)))
  have hpub : ComputableInPolyTime
      (fun q : (ℕ × P.G₀.Desc) × (ℕ × List ℕ) => (lhsKeyPairOfExps P q).publicKey)
      E' (encLHSWordPublicKey P.G₀) :=
    (encLHSWordPublicKey_mk_polyTime P.G₀ hdesc hgs hpk).of_enc_eq fun _ => rfl
  exact (encLHSWordKeyPair_mk_polyTime P.G₀ hpub hsk).of_enc_eq fun _ => rfl

theorem isPPTOn_lhsWordKeyGen (P : DecodablePairingGroupFamily) {dataDim : ℕ → ℕ}
    (hd : ComputableInPolyTime dataDim encUnary encUnary) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encLHSWordKeyPair P.G₀)
      (fun p => lhsWordKeyGen P dataDim p.1 p.2) := by
  let E := encProd encUnary P.G₀.encDesc
  have hn : ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => p.1) E encUnary := by fun_prop
  have hdesc : ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => p.2) E P.G₀.encDesc := by fun_prop
  have hsk : IsPPTOn E encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp hn hdesc
  have hrs : IsPPTOn E (encList encNat)
      (fun p => OracleComp.replicate (dataDim p.1) (P.G₀.sampleExp p.1 p.2)) :=
    IsPPTOn.replicate hsk (hd.comp hn)
  have hpair : IsPPTOn (encProd E encNat) (encProd encNat (encList encNat))
      (fun q : (ℕ × P.G₀.Desc) × ℕ =>
        Prod.mk q.2 <$> OracleComp.replicate (dataDim q.1.1) (P.G₀.sampleExp q.1.1 q.1.2)) := by
    have hrp := hrs.preprocess (ComputableInPolyTime.fst E encNat)
    refine hrp.map_with (f := fun (q : (ℕ × P.G₀.Desc) × ℕ) (rs : List ℕ) => (q.2, rs)) ?_
    have hq2 : ComputableInPolyTime
        (fun x : ((ℕ × P.G₀.Desc) × ℕ) × List ℕ => x.1.2)
        (encProd (encProd E encNat) (encList encNat)) encNat := by fun_prop
    have xrs : ComputableInPolyTime
        (fun x : ((ℕ × P.G₀.Desc) × ℕ) × List ℕ => x.2)
        (encProd (encProd E encNat) (encList encNat)) (encList encNat) := by fun_prop
    exact (hq2.prod xrs).of_enc_eq fun _ => rfl
  have hcomb : IsPPTOn E (encProd encNat (encList encNat))
      (fun p => P.G₀.sampleExp p.1 p.2 >>= fun sk =>
        Prod.mk sk <$> OracleComp.replicate (dataDim p.1) (P.G₀.sampleExp p.1 p.2)) :=
    hsk.bind_with hpair
  refine (hcomb.map_with (f := fun p r => lhsKeyPairOfExps P (p, r))
    (computableInPolyTime_lhsKeyPairOfExps P)).congr fun p => ?_
  dsimp only [lhsWordKeyGen, lhsKeyPairOfExps]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]

/-- Query the tag random oracle on `(fid, 0), ..., (fid, m - 1)` via channel `true` with word
requests `encProd encBits encUnary (fid, j)`, truncating each reply to `limit` bits. -/
@[expose] def lhsQueryTags (fid : List Bool) (m limit : ℕ) :
    WordOracleComp Bool (List (List Bool)) :=
  ((List.range m).map fun j => encProd encBits encUnary (fid, j)).mapM fun q =>
    List.take limit <$> ProbOracleComp.query (true, q)

theorem isOraclePPTOn_lhsQueryTags {α : Type} {enc : α ↪ List Bool}
    {fid : α → List Bool} {m limit : α → ℕ}
    (hfid : ComputableInPolyTime fid enc encBits)
    (hm : ComputableInPolyTime m enc encUnary)
    (hlim : ComputableInPolyTime limit enc encUnary) :
    IsOraclePPTOn enc (encList encBits) (fun a => lhsQueryTags (fid a) (m a) (limit a)) := by
  have hlist : ComputableInPolyTime
      (fun a => (List.range (m a)).map fun j => encProd encBits encUnary (fid a, j))
      enc (encList encBits) := by
    have hpair : ComputableInPolyTime
        (fun p : List Bool × ℕ => encProd encBits encUnary (p.1, p.2))
        (encProd encBits encUnary) encBits :=
      (ComputableInPolyTime.id' (encIn := encProd encBits encUnary)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWith hpair hfid (ComputableInPolyTime.range.comp hm)
  exact IsOraclePPTOn.mapM_query_take true hlist hlim

/-- Word-level vector signing: query the `tv.coeff.length` tag oracle points under `fid` and
compute `sk • ((∑ i, tv.data[i] • g_i) + ∑ j, tv.coeff[j] • H(fid, j))`. -/
@[expose] def lhsWordSign (P : DecodablePairingGroupFamily) (limit sk : ℕ)
    (pk : LHSWordPublicKey P.G₀) (fid : List Bool) (tv : LHSTaggedWord) :
    WordOracleComp Bool (List Bool) :=
  (fun hElems =>
    let desc := pk.groupParameters
    let hData := wordLinearComb₀ P desc tv.data pk.dataGenerators
    let hCoeff := wordLinearComb₀ P desc tv.coeff hElems
    P.G₀.smul (desc, sk, P.G₀.add (desc, hData, hCoeff))) <$>
      lhsQueryTags fid tv.coeff.length limit

theorem isOraclePPTOn_lhsWordSign (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd encUnary (encProd encNat
        (encProd (encLHSWordPublicKey P.G₀) (encProd encBits encLHSTaggedWord))))
      encBits
      (fun p : ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × LHSTaggedWord =>
        lhsWordSign P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let E := encProd encUnary (encProd encNat
    (encProd (encLHSWordPublicKey P.G₀) (encProd encBits encLHSTaggedWord)))
  have hlim : ComputableInPolyTime
      (fun p : ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × LHSTaggedWord => p.1) E encUnary :=
    by fun_prop
  have hfid : ComputableInPolyTime
      (fun p : ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × LHSTaggedWord => p.2.2.2.1) E
      encBits := by fun_prop
  have hclen : ComputableInPolyTime
      (fun p : ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × LHSTaggedWord => p.2.2.2.2.coeff.length)
      E encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (by fun_prop : ComputableInPolyTime (fun p : _ => p.2.2.2.2.coeff) E (encList encNat))
  have hq : IsOraclePPTOn E (encList encBits)
      (fun p : _ => lhsQueryTags p.2.2.2.1 p.2.2.2.2.coeff.length p.1) :=
    isOraclePPTOn_lhsQueryTags hfid hclen hlim
  let E' := encProd E (encList encBits)
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.2.1.groupParameters) E' P.G₀.encDesc := by
    fun_prop
  have hsk : ComputableInPolyTime (fun p : _ => p.1.2.1) E' encNat := by fun_prop
  have hdata := computableInPolyTime_wordLinearComb₀ P hd
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.data) E' (encList encNat))
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.2.1.dataGenerators) E'
      (encList encBits))
  have hcoeff := computableInPolyTime_wordLinearComb₀ P hd
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.coeff) E' (encList encNat))
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.2) E' (encList encBits))
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × LHSTaggedWord) × List (List Bool) =>
        let desc := p.1.2.2.1.groupParameters
        let hData := wordLinearComb₀ P desc p.1.2.2.2.2.data p.1.2.2.1.dataGenerators
        let hCoeff := wordLinearComb₀ P desc p.1.2.2.2.2.coeff p.2
        P.G₀.smul (desc, p.1.2.1, P.G₀.add (desc, hData, hCoeff)))
      E' encBits :=
    P.G₀.computableInPolyTime_smul.comp
      (hd.prod (hsk.prod (P.G₀.computableInPolyTime_add.comp (hd.prod (hdata.prod hcoeff)))))
  exact hq.map_with hpost

/-- Word-level basis signing: query `H(fid, 0), ..., H(fid, tagDim - 1)` and sign each augmented
basis vector `⟨basis[j], e_j⟩` with `sk`. -/
@[expose] def lhsWordSignBasis (P : DecodablePairingGroupFamily) (tagDim limit sk : ℕ)
    (pk : LHSWordPublicKey P.G₀) (fid : List Bool) (basis : List (List ℕ)) :
    WordOracleComp Bool LHSWordBasisSig :=
  (fun hElems =>
    let desc := pk.groupParameters
    let sigs := basis.zipIdx.map fun rowIdx =>
      let hRow := wordLinearComb₀ P desc rowIdx.1 pk.dataGenerators
      let hTag := elem₀OrZero P desc (hElems.getD rowIdx.2 [])
      P.G₀.smul (desc, sk, P.G₀.add (desc, hRow, hTag))
    ⟨fid, sigs⟩) <$> lhsQueryTags fid tagDim limit

private theorem computableInPolyTime_signBasisPost (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × List (List ℕ)) ×
          List (List Bool) =>
        let desc := p.1.2.2.2.1.groupParameters
        let sigs := p.1.2.2.2.2.2.zipIdx.map fun rowIdx =>
          let hRow := wordLinearComb₀ P desc rowIdx.1 p.1.2.2.2.1.dataGenerators
          let hTag := elem₀OrZero P desc (p.2.getD rowIdx.2 [])
          P.G₀.smul (desc, p.1.2.2.1, P.G₀.add (desc, hRow, hTag))
        (⟨p.1.2.2.2.2.1, sigs⟩ : LHSWordBasisSig))
      (encProd (encProd encUnary (encProd encUnary (encProd encNat
        (encProd (encLHSWordPublicKey P.G₀) (encProd encBits (encList (encList encNat)))))))
        (encList encBits))
      encLHSWordBasisSig := by
  let E := encProd encUnary (encProd encUnary (encProd encNat
    (encProd (encLHSWordPublicKey P.G₀) (encProd encBits (encList (encList encNat))))))
  let E' := encProd E (encList encBits)
  have hfid : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.1) E' encBits := by fun_prop
  have hzip : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.2.zipIdx)
      E' (encList (encProd (encList encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encNat)).comp
      (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.2) E'
        (encList (encList encNat)))
  let PEnc := encProd P.G₀.encDesc (encProd encNat (encProd (encList encBits) (encList encBits)))
  have hpar : ComputableInPolyTime
      (fun p : _ => (p.1.2.2.2.1.groupParameters, p.1.2.2.1,
        p.1.2.2.2.1.dataGenerators, p.2)) E' PEnc := by
    have hd : ComputableInPolyTime (fun p : _ => p.1.2.2.2.1.groupParameters) E' P.G₀.encDesc :=
      by fun_prop
    have hs : ComputableInPolyTime (fun p : _ => p.1.2.2.1) E' encNat := by fun_prop
    have hg : ComputableInPolyTime (fun p : _ => p.1.2.2.2.1.dataGenerators) E'
        (encList encBits) := by fun_prop
    have he : ComputableInPolyTime (fun p : _ => p.2) E' (encList encBits) := by fun_prop
    exact hd.prod (hs.prod (hg.prod he))
  have hsigs : ComputableInPolyTime
      (fun q : (P.G₀.Desc × ℕ × List (List Bool) × List (List Bool)) × (List ℕ × ℕ) =>
        let hRow := wordLinearComb₀ P q.1.1 q.2.1 q.1.2.2.1
        let hTag := elem₀OrZero P q.1.1 (q.1.2.2.2.getD q.2.2 [])
        P.G₀.smul (q.1.1, q.1.2.1, P.G₀.add (q.1.1, hRow, hTag)))
      (encProd PEnc (encProd (encList encNat) encUnary)) encBits := by
    let PE := encProd PEnc (encProd (encList encNat) encUnary)
    have hget : ComputableInPolyTime (fun q : _ => q.1.2.2.2.getD q.2.2 []) PE encBits :=
      ComputableInPolyTime.listGetDWithInput
        (by fun_prop : ComputableInPolyTime (fun q : _ => q.1.2.2.2) PE (encList encBits))
        (by fun_prop : ComputableInPolyTime (fun q : _ => q.2.2) PE encUnary) []
    have hd : ComputableInPolyTime (fun q : _ => q.1.1) PE P.G₀.encDesc := by fun_prop
    have htag := computableInPolyTime_elem₀OrZero P hd hget
    have hrow := computableInPolyTime_wordLinearComb₀ P hd
      (by fun_prop : ComputableInPolyTime (fun q : _ => q.2.1) PE (encList encNat))
      (by fun_prop : ComputableInPolyTime (fun q : _ => q.1.2.2.1) PE (encList encBits))
    exact P.G₀.computableInPolyTime_smul.comp
      (hd.prod ((by fun_prop : ComputableInPolyTime (fun q : _ => q.1.2.1) PE encNat).prod
        (P.G₀.computableInPolyTime_add.comp (hd.prod (hrow.prod htag)))))
  exact (encLHSWordBasisSig_mk_polyTime hfid
    (ComputableInPolyTime.mapWith hsigs hpar hzip)).of_enc_eq fun _ => rfl

theorem isOraclePPTOn_lhsWordSignBasis (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd encUnary (encProd encUnary (encProd encNat
        (encProd (encLHSWordPublicKey P.G₀) (encProd encBits (encList (encList encNat)))))))
      encLHSWordBasisSig
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × List (List ℕ) =>
        lhsWordSignBasis P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let E := encProd encUnary (encProd encUnary (encProd encNat
    (encProd (encLHSWordPublicKey P.G₀) (encProd encBits (encList (encList encNat))))))
  have hfid : ComputableInPolyTime (fun p : _ => p.2.2.2.2.1) E encBits := by fun_prop
  have hm : ComputableInPolyTime (fun p : _ => p.1) E encUnary := by fun_prop
  have hlim : ComputableInPolyTime (fun p : _ => p.2.1) E encUnary := by fun_prop
  have hq : IsOraclePPTOn E (encList encBits)
      (fun p : _ => lhsQueryTags p.2.2.2.2.1 p.1 p.2.1) :=
    isOraclePPTOn_lhsQueryTags hfid hm hlim
  exact hq.map_with (computableInPolyTime_signBasisPost P)

/-- Pure polynomial-time homomorphic combination of tagged vectors and `P.G₀` signatures. -/
@[expose] def lhsWordCombine (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ)
    (coeffs : List ℕ) (vecs : List LHSTaggedWord) (sigs : List (List Bool)) :
    LHSTaggedWord × List Bool :=
  let q := P.G₀.order desc
  let data := wordVecLinComb q d coeffs (vecs.map LHSTaggedWord.data)
  let coeff := wordVecLinComb q m coeffs (vecs.map LHSTaggedWord.coeff)
  (⟨data, coeff⟩, wordLinearComb₀ P desc coeffs sigs)

@[fun_prop] theorem computableInPolyTime_lhsWordCombine (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        lhsWordCombine P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encUnary (encProd encUnary
        (encProd (encList encNat) (encProd (encList encLHSTaggedWord) (encList encBits))))))
      (encProd encLHSTaggedWord encBits) := by
  let E := encProd P.G₀.encDesc (encProd encUnary (encProd encUnary
    (encProd (encList encNat) (encProd (encList encLHSTaggedWord) (encList encBits)))))
  have hdesc : ComputableInPolyTime (fun p : _ => p.1) E P.G₀.encDesc := by fun_prop
  have hord : ComputableInPolyTime (fun p : _ => P.G₀.order p.1) E encNat :=
    P.G₀.computableInPolyTime_order.comp hdesc
  have hdArg : ComputableInPolyTime (fun p : _ => p.2.1) E encUnary := by fun_prop
  have hmArg : ComputableInPolyTime (fun p : _ => p.2.2.1) E encUnary := by fun_prop
  have hcoArg : ComputableInPolyTime (fun p : _ => p.2.2.2.1) E (encList encNat) := by fun_prop
  have hvsArg : ComputableInPolyTime (fun p : _ => p.2.2.2.2.1) E (encList encLHSTaggedWord) :=
    by fun_prop
  have hsigsArg : ComputableInPolyTime (fun p : _ => p.2.2.2.2.2) E (encList encBits) :=
    by fun_prop
  have hdatas : ComputableInPolyTime (fun p : _ => p.2.2.2.2.1.map LHSTaggedWord.data)
      E (encList (encList encNat)) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : Unit × LHSTaggedWord => q.2.data)
        (encProd encUnit encLHSTaggedWord) (encList encNat))
      (ComputableInPolyTime.const ()) hvsArg
  have hcoeffs : ComputableInPolyTime (fun p : _ => p.2.2.2.2.1.map LHSTaggedWord.coeff)
      E (encList (encList encNat)) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun q : Unit × LHSTaggedWord => q.2.coeff)
        (encProd encUnit encLHSTaggedWord) (encList encNat))
      (ComputableInPolyTime.const ()) hvsArg
  have hdComb := computableInPolyTime_wordVecLinComb hord hdArg hcoArg hdatas
  have hcComb := computableInPolyTime_wordVecLinComb hord hmArg hcoArg hcoeffs
  have hsComb := computableInPolyTime_wordLinearComb₀ P hdesc hcoArg hsigsArg
  exact ((encLHSTaggedWord_mk_polyTime hdComb hcComb).prod hsComb).of_enc_eq fun _ => rfl

/-- Word-level verification algorithm: checks well-formedness of generators, vector dimensions, and
candidate signature word, queries `H(id, 0), ..., H(id, tagDim - 1)`, and checks the pairing
equation `e(σ, g₁) = e(hashVec id vec, pk)`. -/
@[expose] def lhsWordVerify (P : DecodablePairingGroupFamily) (dataDim tagDim limit : ℕ)
    (pk : LHSWordPublicKey P.G₀) (forgery : LHSWordForgery) : WordOracleComp Bool Bool :=
  (fun hElems =>
    let desc := pk.groupParameters
    let wellFormed := (pk.dataGenerators.length == dataDim) &&
      pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
      forgery.vec.isValid dataDim tagDim &&
      P.isElem₀ (desc, forgery.signature)
    let hData := wordLinearComb₀ P desc forgery.vec.data pk.dataGenerators
    let hCoeff := wordLinearComb₀ P desc forgery.vec.coeff hElems
    let hVec := P.G₀.add (desc, hData, hCoeff)
    let g₁Enc := P.G₁.encode desc (P.G₁.generator desc)
    wellFormed &&
      decide (P.pairEncoded (desc, forgery.signature, g₁Enc) =
        P.pairEncoded (desc, hVec, pk.pkElement))) <$> lhsQueryTags forgery.id tagDim limit

private theorem computableInPolyTime_lhsVerifyPost (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × LHSWordForgery) × List (List Bool) =>
        let desc := p.1.2.2.2.1.groupParameters
        let wellFormed := (p.1.2.2.2.1.dataGenerators.length == p.1.1) &&
          p.1.2.2.2.1.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
          p.1.2.2.2.2.vec.isValid p.1.1 p.1.2.1 &&
          P.isElem₀ (desc, p.1.2.2.2.2.signature)
        let hData := wordLinearComb₀ P desc p.1.2.2.2.2.vec.data p.1.2.2.2.1.dataGenerators
        let hCoeff := wordLinearComb₀ P desc p.1.2.2.2.2.vec.coeff p.2
        let hVec := P.G₀.add (desc, hData, hCoeff)
        let g₁Enc := P.G₁.encode desc (P.G₁.generator desc)
        wellFormed &&
          decide (P.pairEncoded (desc, p.1.2.2.2.2.signature, g₁Enc) =
            P.pairEncoded (desc, hVec, p.1.2.2.2.1.pkElement)))
      (encProd (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery)))) (encList encBits))
      encBool := by
  let E := encProd encUnary (encProd encUnary (encProd encUnary
    (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery)))
  let E' := encProd E (encList encBits)
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.2.2.1.groupParameters) E' P.G₀.encDesc := by
    fun_prop
  have hddim : ComputableInPolyTime (fun p : _ => p.1.1) E' encUnary := by fun_prop
  have htdim : ComputableInPolyTime (fun p : _ => p.1.2.1) E' encUnary := by fun_prop
  have hgens : ComputableInPolyTime (fun p : _ => p.1.2.2.2.1.dataGenerators) E'
      (encList encBits) := by fun_prop
  have hsig : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.signature) E' encBits := by
    fun_prop
  have hpk : ComputableInPolyTime (fun p : _ => p.1.2.2.2.1.pkElement) E' encBits := by fun_prop
  have hvdata : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.vec.data) E' (encList encNat) :=
    by fun_prop
  have hvcoeff : ComputableInPolyTime (fun p : _ => p.1.2.2.2.2.vec.coeff) E' (encList encNat) :=
    by fun_prop
  have hall : ComputableInPolyTime
      (fun p : _ => p.1.2.2.2.1.dataGenerators.all
        (fun w => P.isElem₀ (p.1.2.2.2.1.groupParameters, w))) E' encBool := by
    have hneg : ComputableInPolyTime
        (fun p : _ => p.1.2.2.2.1.dataGenerators.any
          (fun w => !P.isElem₀ (p.1.2.2.2.1.groupParameters, w))) E' encBool :=
      ComputableInPolyTime.anyWithInput hgens
        (ComputableInPolyTime.bool_not.comp
          (P.computableInPolyTime_isElem₀_app (hd.comp (by fun_prop))
            (by fun_prop : ComputableInPolyTime (fun q : _ × List Bool => q.2)
              (encProd E' encBits) encBits)))
    exact (ComputableInPolyTime.bool_not.comp hneg).of_enc_eq fun p => by
      simp [List.all_eq_not_any_not]
  have h1 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encBits).comp hgens) hddim
  have h2 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encNat).comp hvdata) hddim
  have h3 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encNat).comp hvcoeff) htdim
  have h4 := P.computableInPolyTime_isElem₀_app hd hsig
  have hwf : ComputableInPolyTime (fun p : _ =>
      (p.1.2.2.2.1.dataGenerators.length == p.1.1) &&
        p.1.2.2.2.1.dataGenerators.all (fun w => P.isElem₀ (p.1.2.2.2.1.groupParameters, w)) &&
        p.1.2.2.2.2.vec.isValid p.1.1 p.1.2.1 &&
        P.isElem₀ (p.1.2.2.2.1.groupParameters, p.1.2.2.2.2.signature)) E' encBool := by
    unfold LHSTaggedWord.isValid
    exact (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 hall)
          (ComputableInPolyTime.bool_and' h2 h3)) h4).of_enc_eq
      fun _ => by simp [Bool.and_assoc]
  have hData := computableInPolyTime_wordLinearComb₀ P hd hvdata hgens
  have hCoeff := computableInPolyTime_wordLinearComb₀ P hd hvcoeff
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.2) E' (encList encBits))
  have hp1 := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (hsig.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have hp2 := P.computableInPolyTime_pairEncoded.comp
    (hd.prod ((P.G₀.computableInPolyTime_add.comp (hd.prod (hData.prod hCoeff))).prod hpk))
  exact (ComputableInPolyTime.bool_and' hwf (ComputableInPolyTime.decide_eq' hp1 hp2)).of_enc_eq
    fun _ => rfl

theorem isOraclePPTOn_lhsWordVerify (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery))))
      encBool
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × LHSWordForgery =>
        lhsWordVerify P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let E := encProd encUnary (encProd encUnary (encProd encUnary
    (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery)))
  have hfid : ComputableInPolyTime (fun p : _ => p.2.2.2.2.id) E encBits := by fun_prop
  have hq : IsOraclePPTOn E (encList encBits)
      (fun p : _ => lhsQueryTags p.2.2.2.2.id p.2.1 p.2.2.1) :=
    isOraclePPTOn_lhsQueryTags hfid
      (by fun_prop : ComputableInPolyTime (fun p : _ => p.2.1) E encUnary)
      (by fun_prop : ComputableInPolyTime (fun p : _ => p.2.2.1) E encUnary)
  exact hq.map_with (computableInPolyTime_lhsVerifyPost P)

/-! ### Algebraic bridges and verification correctness -/

/-- Instantiate `LinearHomomorphicSig.Params` over a `DecodablePairingGroupFamily`. -/
@[expose] def lhsParams (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) {d m : ℕ}
    (gs : Fin d → P.G₀.Carrier desc) (H : List Bool → Fin m → P.G₀.Carrier desc) :
    Params (P.G₀.Carrier desc) (P.G₁.Carrier desc) (P.GT.Carrier desc)
      (P.G₀.order desc) d m (List Bool) where
  g := gs
  g₂ := P.G₁.generator desc
  pair := P.pair desc
  H := H

/-- Every `DecodablePairingGroupFamily` pairing is left-nondegenerate on `P.G₁.generator desc`. -/
theorem leftNondegenerate_lhsParams (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (a : P.G₀.Carrier desc) (ha : P.pair desc a (P.G₁.generator desc) = 0) : a = 0 := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  obtain ⟨γ, rfl⟩ := P.G₀.smul_generator_surjective desc a
  have hgt : γ • P.GT.generator desc = 0 := by
    rw [← P.pair_generator desc, ← LinearMap.map_smul₂, ha]
  have hγ : γ = 0 := (smul_eq_zero.mp hgt).resolve_right (P.GT.generator_ne_zero desc)
  simp [hγ]

/-- Decode `elems : List (List Bool)` into `Fin n → P.G₀.Carrier desc` with fallback `0`. -/
@[expose] def decode₀Fin (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (elems : List (List Bool)) (n : ℕ) : Fin n → P.G₀.Carrier desc :=
  fun i => (P.decode₀ desc (elems.getD i.val [])).getD 0

/-- Deterministic verification predicate parameterized by an explicit tag table `H`. -/
@[expose] def lhsVerifyPred (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (pk : LHSWordPublicKey P.G₀) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (forgery : LHSWordForgery) : Bool :=
  (pk.dataGenerators.length == d) &&
    pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
    forgery.vec.isValid d m &&
    P.isElem₀ (desc, forgery.signature) &&
    decide (P.pairEncoded (desc, forgery.signature, P.G₁.encode desc (P.G₁.generator desc)) =
      P.pairEncoded (desc, P.G₀.encode desc
        (hashVec (lhsParams P desc (decode₀Fin P desc pk.dataGenerators d) H)
          forgery.id (forgery.vec.toTaggedVec (P.G₀.order desc) d m)),
        pk.pkElement))

theorem lhsVerifyPred_eq_true_iff (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (forgery : LHSWordForgery) :
    lhsVerifyPred P desc d m ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
        P.G₁.encode desc pkElem⟩ H forgery = true ↔
      forgery.vec.isValid d m = true ∧
      ∃ σ : P.G₀.Carrier desc, P.decode₀ desc forgery.signature = some σ ∧
        Verify (lhsParams P desc gs H) pkElem forgery.id
          (forgery.vec.toTaggedVec (P.G₀.order desc) d m) σ := by
  have hlen : (List.ofFn (fun i : Fin d => P.G₀.encode desc (gs i))).length = d := by simp
  have hall : (List.ofFn (fun i : Fin d => P.G₀.encode desc (gs i))).all
      (fun w => P.isElem₀ (desc, w)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, DecodablePairingGroupFamily.isElem₀,
      DecodablePrimeOrderGroupFamily.isElem]
    rintro _ ⟨i, rfl⟩
    change (P.decode₀ desc (P.G₀.encode desc (gs i))).isSome = true
    rw [P.decode₀_encode desc (gs i), Option.isSome_some]
  have hdec : decode₀Fin P desc (List.ofFn (fun i => P.G₀.encode desc (gs i))) d = gs := by
    ext i
    simp [decode₀Fin, List.getD_eq_getElem?_getD, P.decode₀_encode desc (gs i)]
  simp only [lhsVerifyPred, hlen, beq_self_eq_true, hall, Bool.true_and, hdec, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hval, hsig⟩, hpair⟩
    obtain ⟨σ, hdecσ, hencσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hsig
    change P.G₀.encode desc σ = forgery.signature at hencσ
    have hpe₁ := P.pairEncoded_encode desc σ (P.G₁.generator desc)
    have hpe₂ := P.pairEncoded_encode desc
      (hashVec (lhsParams P desc gs H) forgery.id
        (forgery.vec.toTaggedVec (P.G₀.order desc) d m)) pkElem
    rw [← hencσ, hpe₁, hpe₂, (P.GT.encode_injective desc).eq_iff] at hpair
    exact ⟨hval, σ, hdecσ, hpair⟩
  · rintro ⟨hval, σ, hdecσ, hpair⟩
    have hencσ : P.G₀.encode desc σ = forgery.signature :=
      (P.encode_eq_of_decode₀_eq_some hdecσ).symm
    have hsig : P.isElem₀ (desc, forgery.signature) = true := by
      rw [← hencσ]
      change (P.decode₀ desc (P.G₀.encode desc σ)).isSome = true
      rw [P.decode₀_encode desc σ, Option.isSome_some]
    refine ⟨⟨hval, hsig⟩, ?_⟩
    rw [← hencσ, P.pairEncoded_encode, P.pairEncoded_encode]
    exact congrArg (P.GT.encode desc) hpair

/-- Word-level stateful handler wrapping a typed `(List Bool × ℕ)` tag random oracle `reply`. -/
@[expose] noncomputable def lhsTagOracleWordHandler {Store : Type}
    (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (reply : (List Bool × ℕ) → StateT Store PMF (P.G₀.Carrier desc)) :
    Bool × List Bool → StateT Store PMF (List Bool) :=
  fun q st =>
    if q.1 then
      match (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
          (PartialDecoder.ofDecoder Decoder.unary)).decode q.2 with
      | some p => (reply p st).map (Prod.map (P.G₀.encode desc) id)
      | none => pure ([], st)
    else pure ([], st)

theorem runWith_lhsQueryTags {Store : Type} (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (xs : List ℕ) (limit : ℕ)
    (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (reply : (List Bool × ℕ) → StateT Store PMF (P.G₀.Carrier desc))
    (fid : List Bool) (state : Store) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P desc reply)
        ((xs.map fun j => encProd encBits encUnary (fid, j)).mapM fun q =>
          List.take limit <$> ProbOracleComp.query (true, q)) state =
      (OracleComp.runWith reply (xs.mapM fun j => OracleComp.query (fid, j)) state).map
        (Prod.map (List.map (P.G₀.encode desc)) _root_.id) := by
  induction xs generalizing state with
  | nil => simp [ProbOracleComp.runWith_pure, OracleComp.runWith_pure]
  | cons j js ih =>
    have hdec : (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        (PartialDecoder.ofDecoder Decoder.unary)).decode (encProd encBits encUnary (fid, j)) =
        some (fid, j) :=
      PartialDecoder.decode_enc _ (fid, j)
    simp only [List.map_cons, List.mapM_cons, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, OracleComp.runWith_bind,
      OracleComp.runWith_query, lhsTagOracleWordHandler, ↓reduceIte, hdec, PMF.map_bind,
      PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨h, st'⟩ _ => ?_
    dsimp only [Prod.map, _root_.id]
    rw [List.take_of_length_le (hlim h), ih, PMF.bind_map]
    simp only [ProbOracleComp.runWith_pure, OracleComp.runWith_pure, PMF.pure_map,
      Function.comp_def, Prod.map_apply, _root_.id_eq, List.map_cons]
    refine congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl)

theorem runWith_lhsQueryTags_det (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (m limit : ℕ) (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (H : List Bool → ℕ → P.G₀.Carrier desc) (fid : List Bool) :
    ProbOracleComp.runWith
        (lhsTagOracleWordHandler P desc (fun p (_ : Unit) => pure (H p.1 p.2, ())))
        (lhsQueryTags fid m limit) () =
      PMF.pure ((List.range m).map fun j => P.G₀.encode desc (H fid j), ()) := by
  have hrun := runWith_lhsQueryTags P desc (List.range m) limit hlim
    (fun p (_ : Unit) => pure (H p.1 p.2, ())) fid ()
  have hdet : ∀ (xs : List ℕ),
      OracleComp.runWith (fun p (_ : Unit) => PMF.pure (H p.1 p.2, ()))
        (xs.mapM fun j => OracleComp.query (fid, j)) () =
      PMF.pure (xs.map (H fid), ()) := by
    intro xs
    induction xs with
    | nil => simp [OracleComp.runWith_pure]
    | cons a l ihl =>
      simp only [List.mapM_cons, OracleComp.runWith_bind, OracleComp.runWith_query, PMF.pure_bind,
        ihl, OracleComp.runWith_pure, List.map_cons]
  rw [lhsQueryTags, hrun]
  change (OracleComp.runWith (fun p (_ : Unit) => PMF.pure (H p.1 p.2, ()))
      ((List.range m).mapM fun j => OracleComp.query (fid, j)) ()).map
      (Prod.map (List.map (P.G₀.encode desc)) _root_.id) = _
  rw [hdet, PMF.pure_map]
  simp only [Prod.map_apply, List.map_map, Function.comp_def, _root_.id_eq]

/-- Exact evaluation of `lhsWordVerify` against a deterministic tag map `H` agrees with
`lhsVerifyPred`. -/
theorem runWith_lhsWordVerify_det (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m limit : ℕ) (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (pk : LHSWordPublicKey P.G₀)
    (hpk : pk.groupParameters = desc) (forgery : LHSWordForgery) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordVerify P d m limit pk forgery) () =
      PMF.pure (lhsVerifyPred P desc d m pk H forgery, ()) := by
  let H' : List Bool → ℕ → P.G₀.Carrier desc :=
    fun fid j => if hj : j < m then H fid ⟨j, hj⟩ else 0
  have hq := runWith_lhsQueryTags_det P desc m limit hlim H' forgery.id
  change ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
      (fun p (_ : Unit) => pure (H' p.1 p.2, ()))) (lhsWordVerify P d m limit pk forgery) () = _
  rw [lhsWordVerify, hpk, ProbOracleComp.runWith_map, hq, PMF.pure_map]
  have hlen : ((List.range m).map fun j => P.G₀.encode desc (H' forgery.id j)).length = m := by
    simp
  by_cases hwf : ((pk.dataGenerators.length == d) &&
      pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
      forgery.vec.isValid d m && P.isElem₀ (desc, forgery.signature)) = true
  · have hpkLen : pk.dataGenerators.length = d := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hwf; exact hwf.1.1.1
    have hvd : forgery.vec.data.length = d := by
      simp only [Bool.and_eq_true, LHSTaggedWord.isValid, beq_iff_eq] at hwf; exact hwf.1.2.1
    have hvc : forgery.vec.coeff.length = m := by
      simp only [Bool.and_eq_true, LHSTaggedWord.isValid, beq_iff_eq] at hwf; exact hwf.1.2.2
    have hdComb : wordLinearComb₀ P desc forgery.vec.data pk.dataGenerators =
        P.G₀.encode desc (∑ i : Fin d,
          (forgery.vec.toTaggedVec (P.G₀.order desc) d m).data i •
            decode₀Fin P desc pk.dataGenerators d i) :=
      wordLinearComb₀_eq P desc forgery.vec.data pk.dataGenerators hvd hpkLen
    have hcComb : wordLinearComb₀ P desc forgery.vec.coeff
          ((List.range m).map fun j => P.G₀.encode desc (H' forgery.id j)) =
        P.G₀.encode desc (∑ j : Fin m,
          (forgery.vec.toTaggedVec (P.G₀.order desc) d m).coeff j • H forgery.id j) := by
      rw [wordLinearComb₀_eq P desc forgery.vec.coeff _ hvc hlen]
      refine congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun j _ => ?_)
      simp [H', j.isLt, List.getD_eq_getElem?_getD, P.decode₀_encode,
        LHSTaggedWord.toTaggedVec]
    simp only [lhsVerifyPred, hwf, Prod.map_apply, _root_.id_eq]
    rw [hdComb]
    change PMF.pure (true &&
        decide (P.pairEncoded (desc, forgery.signature, P.G₁.encode desc (P.G₁.generator desc)) =
          P.pairEncoded (desc, P.G₀.add (desc, P.G₀.encode desc (∑ i : Fin d, _),
            wordLinearComb₀ P desc forgery.vec.coeff
              ((List.range m).map fun j => P.G₀.encode desc (H' forgery.id j))),
            pk.pkElement)), ()) = _
    rw [hcComb, P.G₀.add_encode]
    rfl
  · have hwfF : ((pk.dataGenerators.length == d) &&
        pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
        forgery.vec.isValid d m && P.isElem₀ (desc, forgery.signature)) = false :=
      Bool.eq_false_iff.mpr hwf
    simp [lhsVerifyPred, hwfF]

/-- Exact evaluation of `lhsWordSignBasis` against a deterministic tag map `H` agrees with
`LinearHomomorphicSig.signBasis`. -/
theorem runWith_lhsWordSignBasis_det (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m limit sk : ℕ) (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (fid : List Bool) (basis : List (List ℕ))
    (hbasis : isValidBasis d m basis = true) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis P m limit sk
          ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩
          fid basis) () =
      PMF.pure (⟨fid, List.ofFn fun j : Fin m =>
        P.G₀.encode desc (signBasis (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
          (toBasis d m basis) j)⟩, ()) := by
  let H' : List Bool → ℕ → P.G₀.Carrier desc :=
    fun id j => if hj : j < m then H id ⟨j, hj⟩ else 0
  have hq := runWith_lhsQueryTags_det P desc m limit hlim H' fid
  rw [lhsWordSignBasis, ProbOracleComp.runWith_map, hq, PMF.pure_map]
  have hblen : basis.length = m := by
    simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq] at hbasis; exact hbasis.1
  have hbrow : ∀ j (hj : j < basis.length), basis[j].length = d := by
    simp only [isValidBasis, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hbasis
    intro j hj; exact hbasis.2 basis[j] (List.getElem_mem hj)
  refine congrArg (fun l => PMF.pure ((⟨fid, l⟩ : LHSWordBasisSig), ())) ?_
  apply List.ext_getElem (by simp [hblen])
  intro j hj1 _
  have hjm : j < m := by simpa [hblen] using hj1
  have hjb : j < basis.length := hblen ▸ hjm
  have hgsLen : (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)).length = d := by simp
  have hrowLen : basis[j].length = d := hbrow j hjb
  have hrow :
      wordLinearComb₀ P desc basis[j] (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)) =
      P.G₀.encode desc (∑ i : Fin d, (basis[j].getD i.val 0 : ZMod (P.G₀.order desc)) • gs i) := by
    rw [wordLinearComb₀_eq P desc _ _ hrowLen hgsLen]
    refine congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun i _ => ?_)
    simp [List.getD_eq_getElem?_getD, P.decode₀_encode]
  have htag : elem₀OrZero P desc
        (((List.range m).map fun r => P.G₀.encode desc (H' fid r)).getD j []) =
      P.G₀.encode desc (H fid ⟨j, hjm⟩) := by
    simp [H', hjm, List.getD_eq_getElem?_getD, elem₀OrZero_encode]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn]
  have hrow' : wordLinearComb₀ P desc basis[j]
      (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)) =
      P.G₀.encode desc (∑ i : Fin d,
        (((basis[j].getD i.val 0 : ℕ) : ZMod (P.G₀.order desc))) • gs i) := hrow
  change P.G₀.smul (desc, sk, P.G₀.add (desc,
      wordLinearComb₀ P desc basis[j] (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)),
      elem₀OrZero P desc (((List.range m).map fun r => P.G₀.encode desc (H' fid r)).getD j []))) =
    P.G₀.encode desc (signBasis (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
      (toBasis d m basis) ⟨j, hjm⟩)
  rw [hrow', htag, P.G₀.add_encode, P.G₀.smul_encode]
  simp only [signBasis, sign, hashVec, lhsParams, toBasis, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some]

/-- **Completeness of `lhsWordSignBasis` under `lhsWordVerify`**: every signature produced by
`lhsWordSignBasis` for a valid basis verifies under `lhsWordVerify` against `⟨basis[j], e_j⟩`. -/
theorem lhsWordSignBasis_verifies (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m limit sk : ℕ) (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (gs : Fin d → P.G₀.Carrier desc) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (fid : List Bool) (basis : List (List ℕ)) (hbasis : isValidBasis d m basis = true)
    (res : LHSWordBasisSig)
    (hres : (res, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis P m limit sk
          ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
            P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩ fid basis)
        ()).support) :
    ∀ j : Fin m,
      let vec : LHSTaggedWord :=
        ⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩
      (true, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
          (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
          (lhsWordVerify P d m limit
            ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
              P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
            ⟨res.id, vec, res.sigs.getD j.val []⟩) ()).support := by
  have hsign := runWith_lhsWordSignBasis_det P desc d m limit sk hlim gs
    ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc) H fid basis hbasis
  simp only [hsign, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hres
  obtain ⟨rfl, -⟩ := hres
  intro j
  have hblen : basis.length = m := by
    simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq] at hbasis; exact hbasis.1
  have hbrow : (basis.getD j.val []).length = d := by
    simp only [isValidBasis, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hbasis
    have hj : j.val < basis.length := hblen ▸ j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hbasis.2 _ (List.getElem_mem hj)
  have hval : LHSTaggedWord.isValid d m
      ⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩ = true := by
    simp only [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq, List.length_ofFn, and_true]
    exact hbrow
  have hsigWord : (List.ofFn fun r : Fin m => P.G₀.encode desc (signBasis (lhsParams P desc gs H)
      (sk : ZMod (P.G₀.order desc)) fid (toBasis d m basis) r)).getD j.val [] =
      P.G₀.encode desc (signBasis (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
        (toBasis d m basis) j) := by
    simp [List.getD_eq_getElem?_getD]
  let pk : LHSWordPublicKey P.G₀ :=
    ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
      P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
  let vec : LHSTaggedWord :=
    ⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩
  let sigsList := List.ofFn fun r : Fin m => P.G₀.encode desc (signBasis (lhsParams P desc gs H)
    (sk : ZMod (P.G₀.order desc)) fid (toBasis d m basis) r)
  have hver := runWith_lhsWordVerify_det P desc d m limit hlim H pk rfl
    ⟨fid, vec, sigsList.getD j.val []⟩
  change (true, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
    (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
    (lhsWordVerify P d m limit pk ⟨fid, vec, sigsList.getD j.val []⟩) ()).support
  rw [hver, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨Eq.symm ?_, rfl⟩
  rw [lhsVerifyPred_eq_true_iff]
  refine ⟨hval, _, by rw [hsigWord, P.decode₀_encode], ?_⟩
  have htv : (⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩ :
      LHSTaggedWord).toTaggedVec (P.G₀.order desc) d m = ⟨toBasis d m basis j, Pi.single j 1⟩ := by
    ext r
    · simp [LHSTaggedWord.toTaggedVec, toBasis]
    · simp only [LHSTaggedWord.toTaggedVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        r.isLt, ↓reduceDIte, Option.getD_some, Pi.single_apply]
      by_cases hr : r = j <;> simp [hr]
  rw [htv]
  exact verify_sign (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
    ⟨toBasis d m basis j, Pi.single j 1⟩

/-- **Homomorphic verification correctness of `lhsWordCombine`**: combining any list of
verifying `(vec, sig)` pairs with arbitrary natural-number weights produces a pair that passes
`lhsVerifyPred` (and hence `lhsWordVerify`). -/
theorem lhsWordCombine_verifies (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m k : ℕ) (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (fid : List Bool) (coeffs : List ℕ)
    (vecs : List LHSTaggedWord) (sigs : List (List Bool))
    (hc : coeffs.length = k) (hv : vecs.length = k) (hs : sigs.length = k)
    (hver : ∀ j : Fin k,
      lhsVerifyPred P desc d m
        ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩ H
        ⟨fid, vecs.getD j.val ⟨[], []⟩, sigs.getD j.val []⟩ = true) :
    let comb := lhsWordCombine P desc d m coeffs vecs sigs
    lhsVerifyPred P desc d m
      ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩ H
      ⟨fid, comb.1, comb.2⟩ = true := by
  have hord : P.G₀.order desc ≠ 0 := (P.G₀.prime_order desc).ne_zero
  have hvalid : ∀ j : Fin k, (vecs.getD j.val ⟨[], []⟩).data.length = d ∧
      (vecs.getD j.val ⟨[], []⟩).coeff.length = m := fun j => by
    have hvj := (lhsVerifyPred_eq_true_iff P desc d m gs pkElem H _).mp (hver j) |>.1
    simpa only [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hvj
  have hvd : ∀ v ∈ vecs.map LHSTaggedWord.data, v.length = d := by
    rintro v hmv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    simpa [List.getD_eq_getElem?_getD, hj] using (hvalid ⟨j, hv ▸ hj⟩).1
  have hvc : ∀ v ∈ vecs.map LHSTaggedWord.coeff, v.length = m := by
    rintro v hmv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    simpa [List.getD_eq_getElem?_getD, hj] using (hvalid ⟨j, hv ▸ hj⟩).2
  rw [lhsVerifyPred_eq_true_iff]
  let αFin : Fin k → ZMod (P.G₀.order desc) := fun j => (coeffs.getD j.val 0 : ZMod _)
  let vecsFin : Fin k → TaggedVec (P.G₀.order desc) d m :=
    fun j => (vecs.getD j.val ⟨[], []⟩).toTaggedVec (P.G₀.order desc) d m
  let sigsFin : Fin k → P.G₀.Carrier desc :=
    fun j => (P.decode₀ desc (sigs.getD j.val [])).getD 0
  refine ⟨?_, combine αFin sigsFin, ?_, ?_⟩
  · simp [lhsWordCombine, LHSTaggedWord.isValid,
      length_wordVecLinComb_eq _ d coeffs _ hvd,
      length_wordVecLinComb_eq _ m coeffs _ hvc]
  · simp only [lhsWordCombine, wordLinearComb₀_eq P desc coeffs sigs hc hs, P.decode₀_encode]
    rfl
  · have htvComb : ((lhsWordCombine P desc d m coeffs vecs sigs).1.toTaggedVec
        (P.G₀.order desc) d m) = combineVec αFin vecsFin := by
      ext r
      · have hgd := wordVecLinComb_getD_cast (d := d) hord coeffs (vecs.map LHSTaggedWord.data)
          hc (by simp [hv]) hvd r.isLt
        simp only [lhsWordCombine, LHSTaggedWord.toTaggedVec, combineVec, hgd]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmd : (vecs.map LHSTaggedWord.data).getD j.val [] =
            (vecs.getD j.val ⟨[], []⟩).data := by
          simp [List.getD_eq_getElem?_getD, show j.val < vecs.length from hv ▸ j.isLt]
        rw [hmd]; rfl
      · have hgc := wordVecLinComb_getD_cast (d := m) hord coeffs (vecs.map LHSTaggedWord.coeff)
          hc (by simp [hv]) hvc r.isLt
        simp only [lhsWordCombine, LHSTaggedWord.toTaggedVec, combineVec, hgc]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmc : (vecs.map LHSTaggedWord.coeff).getD j.val [] =
            (vecs.getD j.val ⟨[], []⟩).coeff := by
          simp [List.getD_eq_getElem?_getD, show j.val < vecs.length from hv ▸ j.isLt]
        rw [hmc]; rfl
    rw [htvComb]
    refine verify_combine αFin vecsFin sigsFin fun j => ?_
    obtain ⟨_, σj, hdecj, hverj⟩ := (lhsVerifyPred_eq_true_iff P desc d m gs pkElem H _).mp
      (hver j)
    dsimp only [sigsFin, vecsFin]
    rw [hdecj]
    exact hverj

end Cslib.Crypto.LinearHomomorphicSig
