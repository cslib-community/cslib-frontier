/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level linearly homomorphic signatures over decodable pairing groups

Formalizes the executable word-level algorithms, polynomial-time / uniform strict-PPT
certificates, and algebraic correctness bridges for the BFKW09 linearly homomorphic signature
scheme instantiated over a `BiDecodablePairingGroupFamily` `P` (using
`DecodablePairingGroupFamily` where only `G₀` decoding is needed).

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.LHSTaggedWord`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSTaggedWord.isValid`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSTaggedWord.isNonzero`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordPublicKey`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordPublicKey.isValid`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordKeyPair`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordBasisSig`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordForgery`,
  `Cslib.Crypto.LinearHomomorphicSig.encLHSBasis`: word-level data structures, canonical
  validation predicates, and encoders.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordKeyGen`: uniform strict-PPT nonzero-exponent key
  generation drawing `sk` and data-generator exponents via `PrimeOrderGroupFamily.sampleNonzeroExp`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis`: uniform strict oracle-PPT basis signing
  algorithm validating key, scalar, basis, and oracle-reply canonicality before querying a
  word-level random oracle on channel `true`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordVerify`: fail-closed polynomial-time homomorphic
  signature combination and uniform strict oracle-PPT pairing verification.
* `Cslib.Crypto.LinearHomomorphicSig.lhsParams`: bridge from `DecodablePairingGroupFamily` to
  `LinearHomomorphicSig.Params`.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.isPPTOn_lhsWordKeyGen`,
  `Cslib.Crypto.LinearHomomorphicSig.isOraclePPTOn_lhsWordSignBasis`,
  `Cslib.Crypto.LinearHomomorphicSig.computableInPolyTime_lhsWordCombine`,
  `Cslib.Crypto.LinearHomomorphicSig.isOraclePPTOn_lhsWordVerify`: efficiency certificates.
* `Cslib.Crypto.LinearHomomorphicSig.LHSTaggedWord.toTaggedVec_injective_of_isValid`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSTaggedWord.isNonzero_eq_true_iff`: canonical
  representability and nonvanishing characterizations on valid tagged words.
* `Cslib.Crypto.LinearHomomorphicSig.mem_support_lhsWordKeyGen`,
  `Cslib.Crypto.LinearHomomorphicSig.isValid_publicKey_of_mem_lhsWordKeyGen`: honest key support
  guarantees excluding identity public keys and identity data generators.
* `Cslib.Crypto.LinearHomomorphicSig.leftNondegenerate_lhsParams`: left-nondegeneracy of the
  instantiated pairing on `P.G₀` and `P.G₁.generator`.
* `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordSignBasis`,
  `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordVerify`: exact joint realization against any
  stateful random oracle on `P.G₀.Carrier desc` whenever every canonical encoding fits within
  `limit` (`hlim`).
* `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordSignBasis_det`,
  `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordVerify_det`: deterministic (`Store := Unit`)
  realization corollaries against an explicit tag map `H`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine_eq_some`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis_verifies`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine_verifies`: positive combination evaluation,
  signing completeness, and homomorphic verification correctness.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordVerify_eq_pure_false_of_invalid`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordVerify_eq_pure_false_of_bad_tag_reply`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis_eq_pure_none_of_invalid`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine_eq_none_of_invalid`: fail-closed rejection
  guarantees on malformed, unreduced, non-subgroup, identity, zero-vector, and bad tag-reply
  inputs.

## Scope and model

* **Nonzero exponent sampling (`sampleNonzeroExp`):** `lhsWordKeyGen` draws `sk` and every
  data-generator exponent `r_i` from `{1, ..., q - 1}` via `P.G₀.sampleNonzeroExp n desc`,
  eliminating identity public keys (`sk = 0`) and identity data generators (`r_i = 0`) from honest
  key-generation support at an explicit `(1 + d) * (q⁻¹ + 2⁻ⁿ)` statistical distance from uniform
  `ZMod q` draws (accounted for in `LinearHomomorphicSig.Security.Game` and
  `LinearHomomorphicSig.Security`).
* **Fail-closed canonical validation:** `LHSTaggedWord.isValid` and `isValidBasis` require
  canonical `< q` natural-number entries; `LHSWordPublicKey.isValid` checks parameter equality
  (`pk.groupParameters = desc`), canonical non-identity `G₀` data generators, and canonical
  non-identity `G₁` public keys (`P.isElem₁`); `lhsWordVerify` and `lhsVerifyPred` reject zero
  tagged vectors; and `lhsWordSignBasis` / `lhsWordVerify` read `limit + 1` bits per tag-oracle
  reply and fail closed on `limit = 0`, replies longer than `limit`, or non-`G₀` replies.
* **Caller-supplied file identifiers:** `lhsWordSignBasis` takes `fid` explicitly and relies on
  callers (such as the adaptive ROM signing oracle in `LinearHomomorphicSig.Security.Game`) to
  sample a fresh identifier per subspace.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Sections 2 and 4.1 (`NCS_1`).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators

/-! ### Word-level structures and algebraic conversions -/

/-- Word-level tagged vector carrying natural-number payload and basis-coefficient lists. -/
structure LHSTaggedWord where
  /-- Payload coordinate list (canonical entries in `{0, ..., q - 1}`). -/
  data : List ℕ
  /-- Basis-coefficient coordinate list (canonical entries in `{0, ..., q - 1}`). -/
  coeff : List ℕ
  deriving DecidableEq

/-- Framed binary encoding of `LHSTaggedWord`. -/
enc_structure encLHSTaggedWord : LHSTaggedWord where
  data : (encList encNat),
  coeff : (encList encNat)

/-- Interpret `LHSTaggedWord` as an algebraic `TaggedVec q d m` by casting entries modulo `q`. -/
@[expose] def LHSTaggedWord.toTaggedVec (q d m : ℕ) (tv : LHSTaggedWord) : TaggedVec q d m :=
  ⟨fun i => (tv.data.getD i.val 0 : ZMod q), fun j => (tv.coeff.getD j.val 0 : ZMod q)⟩

/-- Structural dimension and canonical `< q` scalar range check on `LHSTaggedWord`. -/
@[expose] def LHSTaggedWord.isValid (q d m : ℕ) (tv : LHSTaggedWord) : Bool :=
  tv.data.length == d && tv.coeff.length == m &&
    tv.data.all (fun x => decide (x < q)) && tv.coeff.all (fun x => decide (x < q))

/-- Nonvanishing check on `LHSTaggedWord`: `true` iff at least one coordinate is nonzero. -/
@[expose] def LHSTaggedWord.isNonzero (tv : LHSTaggedWord) : Bool :=
  tv.data.any (· != 0) || tv.coeff.any (· != 0)

/-- Characterization of `LHSTaggedWord.isValid` by list lengths and `< q` entry bounds. -/
theorem LHSTaggedWord.isValid_eq_true_iff {q d m : ℕ} {tv : LHSTaggedWord} :
    tv.isValid q d m = true ↔
      tv.data.length = d ∧ tv.coeff.length = m ∧
        (∀ x ∈ tv.data, x < q) ∧ (∀ c ∈ tv.coeff, c < q) := by
  simp only [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, and_assoc]

/-- Canonical `< q` tagged words with equal `ZMod q` interpretations are identical. -/
theorem LHSTaggedWord.toTaggedVec_injective_of_isValid {q d m : ℕ} {u v : LHSTaggedWord}
    (hu : u.isValid q d m = true) (hv : v.isValid q d m = true)
    (heq : u.toTaggedVec q d m = v.toTaggedVec q d m) : u = v := by
  obtain ⟨hud, huc, huDlt, huClt⟩ := LHSTaggedWord.isValid_eq_true_iff.mp hu
  obtain ⟨hvd, hvc, hvDlt, hvClt⟩ := LHSTaggedWord.isValid_eq_true_iff.mp hv
  have hlist : ∀ {k : ℕ} {xs ys : List ℕ}, xs.length = k → ys.length = k →
      (∀ x ∈ xs, x < q) → (∀ y ∈ ys, y < q) →
      (∀ i : Fin k, (xs.getD i.val 0 : ZMod q) = (ys.getD i.val 0 : ZMod q)) → xs = ys := by
    intro k xs ys hxl hyl hxb hyb hfn
    refine List.ext_getElem (hxl.trans hyl.symm) fun i hi1 hi2 => ?_
    have hi : i < k := hxl ▸ hi1
    have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) (hxb xs[i] (List.getElem_mem hi1))
    have : NeZero q := ⟨hq.ne'⟩
    have hval := congrArg ZMod.val (hfn ⟨i, hi⟩)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some,
      ZMod.val_natCast_of_lt (hxb xs[i] (List.getElem_mem hi1)),
      ZMod.val_natCast_of_lt (hyb ys[i] (List.getElem_mem hi2))] at hval
    exact hval
  cases u
  cases v
  congr 1
  · exact hlist hud hvd huDlt hvDlt fun i => congrFun (congrArg TaggedVec.data heq) i
  · exact hlist huc hvc huClt hvClt fun j => congrFun (congrArg TaggedVec.coeff heq) j

/-- On canonical `< q` tagged words, `isNonzero = true` iff `toTaggedVec q d m ≠ ⟨0, 0⟩`. -/
theorem LHSTaggedWord.isNonzero_eq_true_iff {q d m : ℕ} {tv : LHSTaggedWord}
    (hval : tv.isValid q d m = true) :
    tv.isNonzero = true ↔ tv.toTaggedVec q d m ≠ ⟨0, 0⟩ := by
  obtain ⟨hd, hm, hDlt, hClt⟩ := LHSTaggedWord.isValid_eq_true_iff.mp hval
  have hcast {x : ℕ} (hx : x < q) : (x : ZMod q) = 0 ↔ x = 0 := by
    have : NeZero q := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le _) hx).ne'⟩
    rw [← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hx]
  have hlist : ∀ {k : ℕ} {xs : List ℕ}, xs.length = k → (∀ x ∈ xs, x < q) →
      (xs.any (· != 0) = true ↔ ∃ i : Fin k, (xs.getD i.val 0 : ZMod q) ≠ 0) := by
    intro k xs hxl hxb
    simp only [List.any_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨x, hx, hne⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨⟨i, hxl ▸ hi⟩, ?_⟩
      simpa [List.getD_eq_getElem?_getD, hi, hcast (hxb xs[i] (List.getElem_mem hi))] using hne
    · rintro ⟨i, hne⟩
      have hi : i.val < xs.length := hxl.symm ▸ i.isLt
      refine ⟨xs[i.val], List.getElem_mem hi, ?_⟩
      simpa [List.getD_eq_getElem?_getD, hi, hcast (hxb xs[i.val] (List.getElem_mem hi))] using hne
  simp only [LHSTaggedWord.isNonzero, Bool.or_eq_true, hlist hd hDlt, hlist hm hClt]
  constructor
  · intro h hor
    rcases h with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact hi (congrFun (congrArg TaggedVec.data hor) i)
    · exact hj (congrFun (congrArg TaggedVec.coeff hor) j)
  · intro hne
    by_contra h
    push Not at h
    exact hne (TaggedVec.ext (funext h.1) (funext h.2))

/-- Interpret an `m × d` natural-number basis matrix modulo `q`. -/
@[expose] def toBasis {q : ℕ} (d m : ℕ) (basis : List (List ℕ)) : Fin m → Fin d → ZMod q :=
  fun j i => ((basis.getD j.val []).getD i.val 0 : ZMod q)

/-- Structural dimension and canonical `< q` scalar range check on a basis matrix. -/
@[expose] def isValidBasis (q d m : ℕ) (basis : List (List ℕ)) : Bool :=
  basis.length == m &&
    basis.all (fun row => row.length == d && row.all (fun x => decide (x < q)))

/-- Framed binary encoding of a list of natural-number basis rows. -/
abbrev encLHSBasis : List (List ℕ) ↪ List Bool := encList (encList encNat)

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

/-- Canonical public-key well-formedness check over a `BiDecodablePairingGroupFamily`: verifies
parameter consistency `pk.groupParameters = desc` (via `P.G₀.encDesc`), data-generator count `d`,
canonical non-identity `P.G₀` data generators, and canonical non-identity `P.G₁` `pkElement`. -/
@[expose] def LHSWordPublicKey.isValid (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d : ℕ) (pk : LHSWordPublicKey P.G₀) : Bool :=
  (P.G₀.encDesc pk.groupParameters == P.G₀.encDesc desc) &&
    (pk.dataGenerators.length == d) &&
    pk.dataGenerators.all (fun w => P.isElem₀ (desc, w) && (w != P.G₀.encode desc 0)) &&
    P.isElem₁ (desc, pk.pkElement) &&
    (pk.pkElement != P.G₁.encode desc 0)

/-- Characterization of `LHSWordPublicKey.isValid` on canonically encoded `(gs, pkElem)`. -/
theorem LHSWordPublicKey.isValid_ofFn (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d : ℕ} (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc) :
    LHSWordPublicKey.isValid P desc d
        ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩ = true ↔
      (∀ i, gs i ≠ 0) ∧ pkElem ≠ 0 := by
  have hall : ((List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)).all
      (fun w => P.isElem₀ (desc, w) && (w != P.G₀.encode desc 0))) =
      decide (∀ i, gs i ≠ 0) := P.toDecodableG₀.list_ofFn_isNonzeroElem_all desc gs
  have hpk1 : P.isElem₁ (desc, P.G₁.encode desc pkElem) = true := P.G₁Dec.isElem_encode desc pkElem
  have hpkNe : (P.G₁.encode desc pkElem != P.G₁.encode desc 0) = decide (pkElem ≠ 0) :=
    P.G₁.toFamily.bne_encode_zero desc pkElem
  simp only [LHSWordPublicKey.isValid, beq_self_eq_true, List.length_ofFn, Bool.true_and, hall,
    hpk1, hpkNe, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]

/-- Word-level key pair containing the public key and scalar secret key `sk`. -/
structure LHSWordKeyPair (F : PrimeOrderGroupFamily) where
  /-- Public key. -/
  publicKey : LHSWordPublicKey F
  /-- Natural-number representative of the secret key in `{1, ..., F.order desc - 1}`. -/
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

/-- Word-level `P.G₀` linear combination `∑ i, scalars[i] • elems[i]`, guarding malformed inputs
to `0`. -/
def wordLinearComb₀ (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (scalars : List ℕ) (elems : List (List Bool)) : List Bool :=
  (scalars.zip elems).foldl
    (fun acc p => P.G₀.add (desc, acc, P.G₀.smul (desc, p.1, P.elem₀OrZero desc p.2)))
    (P.G₀.encode desc 0)

theorem wordLinearComb₀_eq_fold (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (scalars : List ℕ) (elems : List (List Bool)) :
    wordLinearComb₀ P desc scalars elems =
      P.G₀.encode desc ((scalars.zip elems).foldl
        (fun acc p => acc + (p.1 : ZMod (P.G₀.order desc)) •
          (P.decode₀ desc p.2).getD (0 : P.G₀.Carrier desc)) (0 : P.G₀.Carrier desc)) := by
  let stepW (ac : List Bool) (p : ℕ × List Bool) :=
    P.G₀.add (desc, ac, P.G₀.smul (desc, p.1, P.elem₀OrZero desc p.2))
  let stepA (ac : P.G₀.Carrier desc) (p : ℕ × List Bool) :=
    ac + (p.1 : ZMod (P.G₀.order desc)) • (P.decode₀ desc p.2).getD (0 : P.G₀.Carrier desc)
  have hgen : ∀ (pairs : List (ℕ × List Bool)) (acc : P.G₀.Carrier desc),
      pairs.foldl stepW (P.G₀.encode desc acc) = P.G₀.encode desc (pairs.foldl stepA acc) := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc
      rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, stepW]
      rw [DecodablePairingGroupFamily.elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.add_encode]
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
    | nil =>
      intro a
      simp
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  rw [hfold (scalars.zip elems) 0, zero_add]
  exact List.sum_map_zip_eq_sum_fin 0 [] hs he _

theorem wordLinearComb₀_eq (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) {k : ℕ}
    {scalars : List ℕ} {elems : List (List Bool)} (hs : scalars.length = k)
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
private def wordVecStep (q : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip (p.2.map fun x => p.1 * x)).map
    fun ab => if q = 0 then 0 else (ab.1 + ab.2) % q

/-- Word-level vector linear combination `∑ j, coeffs[j] * vecs[j]` modulo `q` (or `0` when
`q = 0`), padded/truncated to dimension `d`. -/
def wordVecLinComb (q d : ℕ) (coeffs : List ℕ) (vecs : List (List ℕ)) : List ℕ :=
  (coeffs.zip vecs).foldl (wordVecStep q) (List.replicate d 0)

theorem length_wordVecLinComb (q : ℕ) {d : ℕ} (coeffs : List ℕ) {vecs : List (List ℕ)}
    (hvecs : ∀ v ∈ vecs, v.length = d) :
    (wordVecLinComb q d coeffs vecs).length = d := by
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ p ∈ pairs, p.2.length = d) → acc.length = d →
      (pairs.foldl (wordVecStep q) acc).length = d := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc _ h
      exact h
    | cons hd tl ih =>
      intro acc hp ha
      refine ih _ (fun p mp => hp p (List.mem_cons_of_mem _ mp)) ?_
      simp [wordVecStep, ha, hp hd List.mem_cons_self]
  exact hgen (coeffs.zip vecs) (List.replicate d 0)
    (fun p hp => hvecs p.2 (List.of_mem_zip hp).2) (by simp)

/-- Every coordinate produced by `wordVecLinComb q d coeffs vecs` is strictly below `q` when
`0 < q`. -/
theorem lt_of_mem_wordVecLinComb {q : ℕ} (hq : 0 < q) (d : ℕ) (coeffs : List ℕ)
    (vecs : List (List ℕ)) {x : ℕ} (hx : x ∈ wordVecLinComb q d coeffs vecs) : x < q := by
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ y ∈ acc, y < q) → ∀ y ∈ pairs.foldl (wordVecStep q) acc, y < q := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc ha
      exact ha
    | cons hd tl ih =>
      intro acc _
      refine ih _ fun y hy => ?_
      simp only [wordVecStep, List.mem_map] at hy
      obtain ⟨ab, -, rfl⟩ := hy
      simp only [hq.ne', ↓reduceIte]
      exact Nat.mod_lt _ hq
  exact hgen (coeffs.zip vecs) (List.replicate d 0)
    (fun y hy => (List.mem_replicate.mp hy).2 ▸ hq) x hx

theorem natCast_getD_wordVecLinComb {q d k : ℕ} (hq : q ≠ 0) {coeffs : List ℕ}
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
    | nil =>
      intro acc _ _
      simp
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
  exact List.sum_map_zip_eq_sum_fin (0 : ℕ) ([] : List ℕ) hc hv _

/-! ### Polynomial-time certificates for word operations -/

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_smul
  PrimeOrderGroupFamily.computableInPolyTime_add
  PrimeOrderGroupFamily.computableInPolyTime_order
  PairingGroupFamily.computableInPolyTime_pairEncoded
  DecodablePairingGroupFamily.computableInPolyTime_isElem₀
  BiDecodablePairingGroupFamily.computableInPolyTime_isElem₁

@[fun_prop] theorem computableInPolyTime_isValidTaggedWord {α : Type} {enc : α ↪ List Bool}
    {q d m : α → ℕ} {tv : α → LHSTaggedWord}
    (hq : ComputableInPolyTime q enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (htv : ComputableInPolyTime tv enc encLHSTaggedWord) :
    ComputableInPolyTime (fun a => (tv a).isValid (q a) (d a) (m a)) enc encBool := by
  have hallD : ComputableInPolyTime (fun a => (tv a).data.all fun x => decide (x < q a))
      enc encBool :=
    ComputableInPolyTime.allWith (encP := encNat) (encA := encNat)
      (test := fun p : ℕ × ℕ => decide (p.2 < p.1)) (by realize_ppt) hq (by realize_ppt)
  have hallC : ComputableInPolyTime (fun a => (tv a).coeff.all fun x => decide (x < q a))
      enc encBool :=
    ComputableInPolyTime.allWith (encP := encNat) (encA := encNat)
      (test := fun p : ℕ × ℕ => decide (p.2 < p.1)) (by realize_ppt) hq (by realize_ppt)
  realize_ppt [LHSTaggedWord.isValid]

@[fun_prop] theorem computableInPolyTime_isNonzeroTaggedWord {α : Type} {enc : α ↪ List Bool}
    {tv : α → LHSTaggedWord} (htv : ComputableInPolyTime tv enc encLHSTaggedWord) :
    ComputableInPolyTime (fun a => (tv a).isNonzero) enc encBool := by
  realize_ppt [LHSTaggedWord.isNonzero, bne]

@[fun_prop] theorem computableInPolyTime_isValidBasis {α : Type} {enc : α ↪ List Bool}
    {q d m : α → ℕ} {basis : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime basis enc encLHSBasis) :
    ComputableInPolyTime (fun a => isValidBasis (q a) (d a) (m a) (basis a)) enc encBool := by
  have hrow : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => p.2.length == p.1.2 && p.2.all fun x => decide (x < p.1.1))
      (encProd (encProd encNat encUnary) (encList encNat)) encBool := by
    have hall : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List ℕ => p.2.all fun x => decide (x < p.1.1))
        (encProd (encProd encNat encUnary) (encList encNat)) encBool :=
      ComputableInPolyTime.allWith (encP := encNat) (encA := encNat)
        (test := fun r : ℕ × ℕ => decide (r.2 < r.1)) (by realize_ppt) (by realize_ppt)
        (by realize_ppt)
    realize_ppt
  have hallB : ComputableInPolyTime
      (fun a => (basis a).all fun row => row.length == d a && row.all fun x => decide (x < q a))
      enc encBool :=
    ComputableInPolyTime.allWith (encP := encProd encNat encUnary) (encA := encList encNat)
      (par := fun a => (q a, d a)) (list := basis) hrow (by realize_ppt) hb
  realize_ppt [isValidBasis]

@[fun_prop] theorem computableInPolyTime_isValidPublicKey (P : BiDecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → P.G₀.Desc} {d : α → ℕ}
    {pk : α → LHSWordPublicKey P.G₀}
    (hdesc : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hd : ComputableInPolyTime d enc encUnary)
    (hpk : ComputableInPolyTime pk enc (encLHSWordPublicKey P.G₀)) :
    ComputableInPolyTime (fun a => (pk a).isValid P (desc a) (d a)) enc encBool := by
  have hpar : ComputableInPolyTime
      (fun a => P.G₀.encDesc (pk a).groupParameters == P.G₀.encDesc (desc a)) enc encBool := by
    have h1 : ComputableInPolyTime (fun a => P.G₀.encDesc (pk a).groupParameters) enc encBits :=
      (ComputableInPolyTime.encoding_comp (f := fun a => (pk a).groupParameters)
        (by realize_ppt)).of_enc_eq fun _ => rfl
    have h2 : ComputableInPolyTime (fun a => P.G₀.encDesc (desc a)) enc encBits :=
      (ComputableInPolyTime.encoding_comp hdesc).of_enc_eq fun _ => rfl
    realize_ppt
  have hgens : ComputableInPolyTime
      (fun a => (pk a).dataGenerators.all fun w =>
        P.isElem₀ (desc a, w) && (w != P.G₀.encode (desc a) 0)) enc encBool := by
    have htest : ComputableInPolyTime
        (fun p : P.G₀.Desc × List Bool => P.isElem₀ (p.1, p.2) && (p.2 != P.G₀.encode p.1 0))
        (encProd P.G₀.encDesc encBits) encBool := by
      have _ := P.G₀.computableInPolyTime_encode_zero
        (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
      realize_ppt [bne]
    exact ComputableInPolyTime.allWith htest hdesc (by realize_ppt)
  have _ := P.G₁.toFamily.computableInPolyTime_encode_zero
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [LHSWordPublicKey.isValid, bne]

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
      inv a (P.G₀.add (desc a, acc, P.G₀.smul (desc a, p.1, P.elem₀OrZero (desc a) p.2))) := by
    rintro a acc p _ ⟨x, rfl⟩
    rw [DecodablePairingGroupFamily.elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.add_encode]
    exact ⟨_, rfl⟩
  have hstep : ComputableInPolyTime
      (fun q : (P.G₀.Desc × List Bool) × (ℕ × List Bool) =>
        P.G₀.add (q.1.1, q.1.2, P.G₀.smul (q.1.1, q.2.1, P.elem₀OrZero q.1.1 q.2.2)))
      (encProd (encProd P.G₀.encDesc encBits) (encProd encNat encBits)) encBits := by
    have := P.G₀.computableInPolyTime_add
    have := P.G₀.computableInPolyTime_smul
    realize_ppt
  refine ComputableInPolyTime.foldlWith_inv (par := desc)
    (list := fun a => (scalars a).zip (elems a)) (init := fun a => P.G₀.encode (desc a) 0)
    (step := fun d acc p => P.G₀.add (d, acc, P.G₀.smul (d, p.1, P.elem₀OrZero d p.2)))
    hd (by realize_ppt) (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd) hstep inv hbase
    hstep_inv (size := fun a => c * ((P.G₀.encDesc (desc a)).length + 1) ^ k) (by growth_poly) ?_
  rintro a acc ⟨x, rfl⟩
  simpa only [encBits_apply] using hlen (desc a) x

@[fun_prop] theorem computableInPolyTime_wordVecLinComb {α : Type} {enc : α ↪ List Bool}
    {q d : α → ℕ} {coeffs : α → List ℕ} {vecs : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hc : ComputableInPolyTime coeffs enc (encList encNat))
    (hv : ComputableInPolyTime vecs enc encLHSBasis) :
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
  exact ComputableInPolyTime.foldlWith_inv (encA := encProd encNat (encList encNat))
    (step := wordVecStep) hq (by realize_ppt) (ComputableInPolyTime.replicate hd (.const 0))
    (by realize_ppt [wordVecStep]) inv hbase hstep_inv
    (size := fun a => d a * (2 * (encNat (q a)).length + 1)) (by growth_poly)
    fun a acc ⟨hlen, hle⟩ =>
      length_encList_le_mul encNat hlen fun y hy => length_encNat_mono (hle y hy)

/-! ### Word-level algorithms: KeyGen, Sign, Combine, Verify -/

/-- Uniform strict-PPT word key generation: samples a canonical nonzero secret exponent
`sk ← P.G₀.sampleNonzeroExp n desc` in `{1, ..., q - 1}` and `dataDim n` nonzero data-coordinate
generator exponents `rs ← replicate (dataDim n) (P.G₀.sampleNonzeroExp n desc)`, setting
`g_i := r_i • g₀` and `pk := sk • g₁`. -/
@[expose] noncomputable def lhsWordKeyGen (P : DecodablePairingGroupFamily) (dataDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) : ProbComp (LHSWordKeyPair P.G₀) := do
  let sk ← P.G₀.sampleNonzeroExp n desc
  let rs ← OracleComp.replicate (dataDim n) (P.G₀.sampleNonzeroExp n desc)
  let g₀Enc := P.G₀.encode desc (P.G₀.generator desc)
  let gs := rs.map (fun r => P.G₀.smul (desc, r, g₀Enc))
  let pkElem := P.G₁.toFamily.smul (desc, sk, P.G₁.encode desc (P.G₁.generator desc))
  return ⟨⟨desc, gs, pkElem⟩, sk⟩

theorem isPPTOn_lhsWordKeyGen (P : DecodablePairingGroupFamily) {dataDim : ℕ → ℕ}
    (hd : ComputableInPolyTime dataDim encUnary encUnary) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encLHSWordKeyPair P.G₀)
      (fun p => lhsWordKeyGen P dataDim p.1 p.2) := by
  have _ : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      (fun p => P.G₀.sampleNonzeroExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleNonzeroExp (by realize_ppt) (by realize_ppt)
  have _ := P.G₀.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  have _ := P.G₁.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsWordKeyGen]

/-- Support characterization for `lhsWordKeyGen`: every honest key pair has a canonical nonzero
secret key `sk ∈ {1, ..., q - 1}`, a canonical non-identity public key `sk • g₁ ≠ 0`, and
`dataDim n` canonical non-identity data generators `r_i • g₀ ≠ 0`. -/
theorem mem_support_lhsWordKeyGen (P : DecodablePairingGroupFamily) (dataDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) {kp : LHSWordKeyPair P.G₀}
    (hmem : kp ∈ (ProbComp.eval (lhsWordKeyGen P dataDim n desc)).support) :
    kp.publicKey.groupParameters = desc ∧
      1 ≤ kp.secretKey ∧ kp.secretKey < P.G₀.order desc ∧
      kp.publicKey.pkElement =
        P.G₁.encode desc ((kp.secretKey : ZMod (P.G₀.order desc)) • P.G₁.generator desc) ∧
      kp.publicKey.pkElement ≠ P.G₁.encode desc 0 ∧
      ∃ rs : Fin (dataDim n) → ℕ,
        (∀ i, 1 ≤ rs i ∧ rs i < P.G₀.order desc) ∧
        kp.publicKey.dataGenerators = List.ofFn (fun i =>
          P.G₀.encode desc ((rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc)) ∧
        ∀ g ∈ kp.publicKey.dataGenerators, g ≠ P.G₀.encode desc 0 := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  supp_cases hmem [lhsWordKeyGen] with ⟨sk, hsk, rsL, hrsL, rfl⟩
  supp_cases hrsL [ProbComp.eval_replicate_iid] with ⟨rs, hrs, rfl⟩
  obtain ⟨hsk1, hskLt⟩ := P.G₀.mem_support_sampleNonzeroExp n desc hsk
  have hskNZ : (sk : ZMod (P.G₀.order desc)) ≠ 0 :=
    P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n desc hsk
  have hrsB : ∀ i : Fin (dataDim n), 1 ≤ rs i ∧ rs i < P.G₀.order desc := fun i =>
    P.G₀.mem_support_sampleNonzeroExp n desc ((PMF.mem_support_iid_iff _ _).mp hrs i)
  have hrsNZ : ∀ i : Fin (dataDim n), (rs i : ZMod (P.G₀.order desc)) ≠ 0 := fun i =>
    P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n desc ((PMF.mem_support_iid_iff _ _).mp hrs i)
  have hpkNe : P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc) ≠
      P.G₁.encode desc 0 :=
    (P.G₁.encode_injective desc).ne (smul_ne_zero hskNZ (P.G₁.generator_ne_zero desc))
  have hgs : (List.ofFn rs).map (fun r => P.G₀.smul (desc, r, P.G₀.encode desc
      (P.G₀.generator desc))) = List.ofFn fun i : Fin (dataDim n) =>
      P.G₀.encode desc ((rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc) := by
    simp only [List.map_ofFn, Function.comp_def, P.G₀.smul_encode]
  refine ⟨rfl, hsk1, hskLt, P.G₁.smul_encode desc sk (P.G₁.generator desc),
    (P.G₁.smul_encode desc sk (P.G₁.generator desc)).symm ▸ hpkNe, rs, hrsB, hgs, fun g hg => ?_⟩
  rw [hgs, List.mem_ofFn] at hg
  obtain ⟨i, rfl⟩ := hg
  exact (P.G₀.encode_injective desc).ne (smul_ne_zero (hrsNZ i) (P.G₀.generator_ne_zero desc))

/-- Every key pair in the support of `lhsWordKeyGen` produces a canonical valid public key under
`LHSWordPublicKey.isValid`. -/
theorem isValid_publicKey_of_mem_lhsWordKeyGen (P : BiDecodablePairingGroupFamily)
    (dataDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) {kp : LHSWordKeyPair P.G₀}
    (hmem : kp ∈ (ProbComp.eval
      (lhsWordKeyGen P.toDecodablePairingGroupFamily dataDim n desc)).support) :
    kp.publicKey.isValid P desc (dataDim n) = true := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  obtain ⟨hpar, hsk1, hskLt, hpk, _, rs, hrsB, hgs, _⟩ :=
    mem_support_lhsWordKeyGen P.toDecodablePairingGroupFamily dataDim n desc hmem
  rcases kp with ⟨⟨desc', gs', pkElem'⟩, sk⟩
  dsimp only at hpar hpk hgs hsk1 hskLt
  subst desc'
  rw [hgs, hpk, LHSWordPublicKey.isValid_ofFn]
  have hcastNZ : ∀ {r : ℕ}, 1 ≤ r → r < P.G₀.order desc → (r : ZMod (P.G₀.order desc)) ≠ 0 := by
    intro r h1 hlt h0
    have hdvd := (ZMod.natCast_eq_zero_iff r (P.G₀.order desc)).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  exact ⟨fun i => smul_ne_zero (hcastNZ (hrsB i).1 (hrsB i).2) (P.G₀.generator_ne_zero desc),
    smul_ne_zero (hcastNZ hsk1 hskLt) (P.G₁.generator_ne_zero desc)⟩

/-- Query the tag random oracle on `(fid, 0), ..., (fid, m - 1)` via channel `true` with word
requests `encProd encBits encUnary (fid, j)`, reading at most `limit + 1` bits per reply so
over-limit replies are detected and rejected rather than silently truncated. -/
private def lhsQueryTags (fid : List Bool) (m limit : ℕ) :
    FunctionOracleComp Bool (List (List Bool)) :=
  ((List.range m).map fun j => encProd encBits encUnary (fid, j)).mapM fun q =>
    List.take (limit + 1) <$> ProbOracleComp.query (true, q)

private theorem isOraclePPTOn_lhsQueryTags :
    IsOraclePPTOn (encProd encBits (encProd encUnary encUnary)) (encList encBits)
      (fun p : List Bool × ℕ × ℕ => lhsQueryTags p.1 p.2.1 p.2.2) :=
  IsOraclePPTOn.mapM_query_take true (by realize_ppt) (by realize_ppt)

/-- Check that every tag-oracle reply `w ∈ hElems` has length at most `limit` and is a canonical
`P.G₀` element, and that `hElems.length = tagDim`. -/
private def lhsValidTagReplies (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (tagDim limit : ℕ) (hElems : List (List Bool)) : Bool :=
  (hElems.length == tagDim) &&
    hElems.all (fun w => decide (w.length ≤ limit) && P.isElem₀ (desc, w))

@[fun_prop] private theorem computableInPolyTime_lhsValidTagReplies
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {desc : α → P.G₀.Desc} {tagDim limit : α → ℕ} {hElems : α → List (List Bool)}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hm : ComputableInPolyTime tagDim enc encUnary)
    (hlim : ComputableInPolyTime limit enc encUnary)
    (he : ComputableInPolyTime hElems enc (encList encBits)) :
    ComputableInPolyTime (fun a => lhsValidTagReplies P (desc a) (tagDim a) (limit a) (hElems a))
      enc encBool := by
  have hall : ComputableInPolyTime
      (fun a => (hElems a).all fun w => decide (w.length ≤ limit a) && P.isElem₀ (desc a, w))
      enc encBool :=
    ComputableInPolyTime.allWith (encP := encProd P.G₀.encDesc encUnary) (encA := encBits)
      (test := fun p : (P.G₀.Desc × ℕ) × List Bool =>
        decide (p.2.length ≤ p.1.2) && P.isElem₀ (p.1.1, p.2))
      (par := fun a => (desc a, limit a)) (list := hElems) (by realize_ppt) (by realize_ppt) he
  realize_ppt [lhsValidTagReplies]

/-- Word-level basis signing: validates `0 < limit`, canonical nonzero `sk ∈ {1, ..., q - 1}`
matching `pk.pkElement`, `pk.isValid`, and `isValidBasis`, then queries `H(fid, 0), ...,
H(fid, tagDim - 1)` (rejecting truncated or non-subgroup replies) and signs each augmented basis
vector `⟨basis[j], e_j⟩` with `sk`. Callers must supply a fresh `fid` per subspace and a reply
bound `limit` covering all canonical `P.G₀` encodings. -/
def lhsWordSignBasis (P : BiDecodablePairingGroupFamily) (tagDim limit sk : ℕ)
    (pk : LHSWordPublicKey P.G₀) (fid : List Bool) (basis : List (List ℕ)) :
    FunctionOracleComp Bool (Option LHSWordBasisSig) :=
  let desc := pk.groupParameters
  let q := P.G₀.order desc
  let d := pk.dataGenerators.length
  let pkMatch := P.G₁.toFamily.smul (desc, sk, P.G₁.encode desc (P.G₁.generator desc)) ==
    pk.pkElement
  if decide (0 < limit) && decide (0 < sk) && decide (sk < q) && pkMatch &&
      pk.isValid P desc d && isValidBasis q d tagDim basis then
    (fun hElems =>
      if lhsValidTagReplies P.toDecodablePairingGroupFamily desc tagDim limit hElems then
        let sigs := basis.zipIdx.map fun rowIdx =>
          let hRow := wordLinearComb₀ P.toDecodablePairingGroupFamily desc rowIdx.1
            pk.dataGenerators
          let hTag := P.elem₀OrZero desc (hElems.getD rowIdx.2 [])
          P.G₀.smul (desc, sk, P.G₀.add (desc, hRow, hTag))
        some ⟨fid, sigs⟩
      else
        none) <$> lhsQueryTags fid tagDim limit
  else
    pure none

theorem isOraclePPTOn_lhsWordSignBasis (P : BiDecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd encUnary (encProd encUnary (encProd encNat
        (encProd (encLHSWordPublicKey P.G₀) (encProd encBits encLHSBasis)))))
      (encOption encLHSWordBasisSig)
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × List (List ℕ) =>
        lhsWordSignBasis P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have _ := isOraclePPTOn_lhsQueryTags
  have _ := ComputableInPolyTime.zipIdx (encList encNat)
  have _ := P.G₁.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  have hcond : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × List (List ℕ) =>
        decide ((decide (0 < p.2.1) && decide (0 < p.2.2.1) &&
          decide (p.2.2.1 < P.G₀.order p.2.2.2.1.groupParameters) &&
          (P.G₁.toFamily.smul (p.2.2.2.1.groupParameters, p.2.2.1,
            P.G₁.encode p.2.2.2.1.groupParameters
              (P.G₁.generator p.2.2.2.1.groupParameters)) == p.2.2.2.1.pkElement) &&
          p.2.2.2.1.isValid P p.2.2.2.1.groupParameters p.2.2.2.1.dataGenerators.length &&
          isValidBasis (P.G₀.order p.2.2.2.1.groupParameters)
            p.2.2.2.1.dataGenerators.length p.1 p.2.2.2.2.2) = true))
      (encProd encUnary (encProd encUnary (encProd encNat
        (encProd (encLHSWordPublicKey P.G₀) (encProd encBits encLHSBasis)))))
      encBool := by
    have hraw : ComputableInPolyTime
        (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × List (List ℕ) =>
          decide (0 < p.2.1) && decide (0 < p.2.2.1) &&
          decide (p.2.2.1 < P.G₀.order p.2.2.2.1.groupParameters) &&
          (P.G₁.toFamily.smul (p.2.2.2.1.groupParameters, p.2.2.1,
            P.G₁.encode p.2.2.2.1.groupParameters
              (P.G₁.generator p.2.2.2.1.groupParameters)) == p.2.2.2.1.pkElement) &&
          p.2.2.2.1.isValid P p.2.2.2.1.groupParameters p.2.2.2.1.dataGenerators.length &&
          isValidBasis (P.G₀.order p.2.2.2.1.groupParameters)
            p.2.2.2.1.dataGenerators.length p.1 p.2.2.2.2.2)
        (encProd encUnary (encProd encUnary (encProd encNat
          (encProd (encLHSWordPublicKey P.G₀) (encProd encBits encLHSBasis)))))
        encBool := by realize_ppt
    exact hraw.of_enc_eq fun _ => congrArg encBool (by simp only [Bool.decide_eq_true])
  refine IsOraclePPTOn.ite hcond ?_ (ComputableInPolyTime.const none).isOraclePPTOn
  have _ : ComputableInPolyTime (fun x : LHSWordBasisSig => some x)
      encLHSWordBasisSig (encOption encLHSWordBasisSig) :=
    ComputableInPolyTime.optionSome encLHSWordBasisSig
  realize_ppt

/-- Pure polynomial-time homomorphic combination of tagged vectors and `P.G₀` signatures, failing
closed with `none` unless `coeffs` is nonempty, `coeffs`, `vecs`, and `sigs` have equal length,
all weights and vector coordinates are canonical (`< q`), every input vector is valid and nonzero,
every input signature is a canonical `P.G₀` element, and the combined tagged vector is nonzero. -/
def lhsWordCombine (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ)
    (coeffs : List ℕ) (vecs : List LHSTaggedWord) (sigs : List (List Bool)) :
    Option (LHSTaggedWord × List Bool) :=
  let q := P.G₀.order desc
  if !coeffs.isEmpty && (vecs.length == coeffs.length) && (sigs.length == coeffs.length) &&
      coeffs.all (fun c => decide (c < q)) &&
      vecs.all (fun v => v.isValid q d m && v.isNonzero) &&
      sigs.all (fun s => P.isElem₀ (desc, s)) then
    let data := wordVecLinComb q d coeffs (vecs.map LHSTaggedWord.data)
    let coeff := wordVecLinComb q m coeffs (vecs.map LHSTaggedWord.coeff)
    let combVec : LHSTaggedWord := ⟨data, coeff⟩
    if combVec.isNonzero then
      some (combVec, wordLinearComb₀ P desc coeffs sigs)
    else
      none
  else
    none

@[fun_prop] theorem computableInPolyTime_lhsWordCombine (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        lhsWordCombine P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encUnary (encProd encUnary
        (encProd (encList encNat) (encProd (encList encLHSTaggedWord) (encList encBits))))))
      (encOption (encProd encLHSTaggedWord encBits)) := by
  have hcAll : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        p.2.2.2.1.all fun c => decide (c < P.G₀.order p.1))
      (encProd P.G₀.encDesc (encProd encUnary (encProd encUnary
        (encProd (encList encNat) (encProd (encList encLHSTaggedWord) (encList encBits))))))
      encBool :=
    ComputableInPolyTime.allWith (encP := encNat) (encA := encNat)
      (test := fun r : ℕ × ℕ => decide (r.2 < r.1)) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
  have hvAll : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        p.2.2.2.2.1.all fun v => v.isValid (P.G₀.order p.1) p.2.1 p.2.2.1 && v.isNonzero)
      (encProd P.G₀.encDesc (encProd encUnary (encProd encUnary
        (encProd (encList encNat) (encProd (encList encLHSTaggedWord) (encList encBits))))))
      encBool :=
    ComputableInPolyTime.allWith
      (encP := encProd encNat (encProd encUnary encUnary)) (encA := encLHSTaggedWord)
      (test := fun r : (ℕ × ℕ × ℕ) × LHSTaggedWord =>
        r.2.isValid r.1.1 r.1.2.1 r.1.2.2 && r.2.isNonzero)
      (par := fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        (P.G₀.order p.1, p.2.1, p.2.2.1))
      (list := fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        p.2.2.2.2.1)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsAll : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        p.2.2.2.2.2.all fun s => P.isElem₀ (p.1, s))
      (encProd P.G₀.encDesc (encProd encUnary (encProd encUnary
        (encProd (encList encNat) (encProd (encList encLHSTaggedWord) (encList encBits))))))
      encBool :=
    ComputableInPolyTime.allWith (encP := P.G₀.encDesc) (encA := encBits)
      (test := fun r : P.G₀.Desc × List Bool => P.isElem₀ (r.1, r.2))
      (par := fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) => p.1)
      (list := fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        p.2.2.2.2.2)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime (fun x : LHSTaggedWord × List Bool => some x)
      (encProd encLHSTaggedWord encBits) (encOption (encProd encLHSTaggedWord encBits)) :=
    ComputableInPolyTime.optionSome (encProd encLHSTaggedWord encBits)
  realize_ppt [lhsWordCombine]

/-- Word-level verification algorithm over a `BiDecodablePairingGroupFamily`: rejects `limit = 0`,
invalid or identity public keys (`pk.isValid`), non-canonical (`≥ q`) or wrong-dimension or zero
tagged vectors, and non-canonical signatures upfront with zero oracle queries; otherwise queries
`H(id, 0), ..., H(id, tagDim - 1)` reading at most `limit + 1` bits per reply, rejects truncated
(`> limit`) or non-subgroup replies, and checks the pairing equation
`e(σ, g₁) = e(hashVec id vec, pk)`. -/
def lhsWordVerify (P : BiDecodablePairingGroupFamily) (dataDim tagDim limit : ℕ)
    (pk : LHSWordPublicKey P.G₀) (forgery : LHSWordForgery) : FunctionOracleComp Bool Bool :=
  let desc := pk.groupParameters
  let q := P.G₀.order desc
  if decide (0 < limit) &&
      pk.isValid P desc dataDim &&
      forgery.vec.isValid q dataDim tagDim &&
      forgery.vec.isNonzero &&
      P.isElem₀ (desc, forgery.signature) then
    (fun hElems =>
      if lhsValidTagReplies P.toDecodablePairingGroupFamily desc tagDim limit hElems then
        let hData := wordLinearComb₀ P.toDecodablePairingGroupFamily desc forgery.vec.data
          pk.dataGenerators
        let hCoeff := wordLinearComb₀ P.toDecodablePairingGroupFamily desc forgery.vec.coeff hElems
        let hVec := P.G₀.add (desc, hData, hCoeff)
        let g₁Enc := P.G₁.encode desc (P.G₁.generator desc)
        decide (P.pairEncoded (desc, forgery.signature, g₁Enc) =
          P.pairEncoded (desc, hVec, pk.pkElement))
      else
        false) <$> lhsQueryTags forgery.id tagDim limit
  else
    pure false

theorem isOraclePPTOn_lhsWordVerify (P : BiDecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery))))
      encBool
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × LHSWordForgery =>
        lhsWordVerify P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have _ := isOraclePPTOn_lhsQueryTags
  have _ := P.G₁.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  have hcond : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × LHSWordForgery =>
        decide ((decide (0 < p.2.2.1) &&
          p.2.2.2.1.isValid P p.2.2.2.1.groupParameters p.1 &&
          p.2.2.2.2.vec.isValid (P.G₀.order p.2.2.2.1.groupParameters) p.1 p.2.1 &&
          p.2.2.2.2.vec.isNonzero &&
          P.isElem₀ (p.2.2.2.1.groupParameters, p.2.2.2.2.signature)) = true))
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery))))
      encBool := by
    have hraw : ComputableInPolyTime
        (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × LHSWordForgery =>
          decide (0 < p.2.2.1) &&
          p.2.2.2.1.isValid P p.2.2.2.1.groupParameters p.1 &&
          p.2.2.2.2.vec.isValid (P.G₀.order p.2.2.2.1.groupParameters) p.1 p.2.1 &&
          p.2.2.2.2.vec.isNonzero &&
          P.isElem₀ (p.2.2.2.1.groupParameters, p.2.2.2.2.signature))
        (encProd encUnary (encProd encUnary (encProd encUnary
          (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery))))
        encBool := by realize_ppt
    exact hraw.of_enc_eq fun _ => congrArg encBool (by simp only [Bool.decide_eq_true])
  refine IsOraclePPTOn.ite hcond ?_ (ComputableInPolyTime.const false).isOraclePPTOn
  realize_ppt

/-! ### Algebraic bridges, fail-closed rejection, and verification correctness -/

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

/-- Deterministic verification predicate parameterized by an explicit tag table `H` over a
`BiDecodablePairingGroupFamily`: enforces canonical non-identity public-key validity (`pk.isValid`,
including `pk.groupParameters = desc`), canonical `< q` nonvanishing tagged vector, canonical
`P.G₀` signature, and the pairing verification equation. -/
@[expose] def lhsVerifyPred (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (pk : LHSWordPublicKey P.G₀) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (forgery : LHSWordForgery) : Bool :=
  pk.isValid P desc d &&
    forgery.vec.isValid (P.G₀.order desc) d m &&
    forgery.vec.isNonzero &&
    P.isElem₀ (desc, forgery.signature) &&
    decide (P.pairEncoded (desc, forgery.signature, P.G₁.encode desc (P.G₁.generator desc)) =
      P.pairEncoded (desc, P.G₀.encode desc
        (hashVec (lhsParams P.toDecodablePairingGroupFamily desc
            (decode₀Fin P.toDecodablePairingGroupFamily desc pk.dataGenerators d) H)
          forgery.id (forgery.vec.toTaggedVec (P.G₀.order desc) d m)),
        pk.pkElement))

/-- `lhsWordVerify` rejects invalid parameters (`limit = 0`, invalid `pk`, out-of-range or zero
`vec`, or non-canonical `signature`) upfront with zero oracle queries. -/
theorem lhsWordVerify_eq_pure_false_of_invalid (P : BiDecodablePairingGroupFamily)
    (d m limit : ℕ) (pk : LHSWordPublicKey P.G₀) (forgery : LHSWordForgery)
    (hbad : limit = 0 ∨
      pk.isValid P pk.groupParameters d = false ∨
      forgery.vec.isValid (P.G₀.order pk.groupParameters) d m = false ∨
      forgery.vec.isNonzero = false ∨
      P.isElem₀ (pk.groupParameters, forgery.signature) = false) :
    lhsWordVerify P d m limit pk forgery = pure false := by
  unfold lhsWordVerify
  have hcond : (decide (0 < limit) &&
      pk.isValid P pk.groupParameters d &&
      forgery.vec.isValid (P.G₀.order pk.groupParameters) d m &&
      forgery.vec.isNonzero &&
      P.isElem₀ (pk.groupParameters, forgery.signature)) = false := by
    rcases hbad with h | h | h | h | h <;> simp [h]
  simp [hcond]

/-- `lhsWordSignBasis` fails closed with `pure none` and zero oracle queries on invalid inputs
(`limit = 0`, out-of-range `sk`, mismatched/invalid `pk`, or invalid `basis`). -/
theorem lhsWordSignBasis_eq_pure_none_of_invalid (P : BiDecodablePairingGroupFamily)
    (tagDim limit sk : ℕ) (pk : LHSWordPublicKey P.G₀) (fid : List Bool) (basis : List (List ℕ))
    (hbad : limit = 0 ∨ sk = 0 ∨ P.G₀.order pk.groupParameters ≤ sk ∨
      P.G₁.toFamily.smul (pk.groupParameters, sk,
        P.G₁.encode pk.groupParameters (P.G₁.generator pk.groupParameters)) ≠ pk.pkElement ∨
      pk.isValid P pk.groupParameters pk.dataGenerators.length = false ∨
      isValidBasis (P.G₀.order pk.groupParameters) pk.dataGenerators.length tagDim basis = false) :
    lhsWordSignBasis P tagDim limit sk pk fid basis = pure none := by
  unfold lhsWordSignBasis
  have hcond : (decide (0 < limit) && decide (0 < sk) &&
      decide (sk < P.G₀.order pk.groupParameters) &&
      (P.G₁.toFamily.smul (pk.groupParameters, sk,
        P.G₁.encode pk.groupParameters (P.G₁.generator pk.groupParameters)) == pk.pkElement) &&
      pk.isValid P pk.groupParameters pk.dataGenerators.length &&
      isValidBasis (P.G₀.order pk.groupParameters) pk.dataGenerators.length tagDim basis) =
      false := by
    rcases hbad with rfl | rfl | hge | hne | hpk | hbas
    · simp
    · simp
    · simp [Nat.not_lt.mpr hge]
    · simp [hne]
    · simp [hpk]
    · simp [hbas]
  simp [hcond]

/-- `lhsWordCombine` fails closed with `none` on empty weights, length mismatches, non-canonical
inputs, or an all-zero combined vector. -/
theorem lhsWordCombine_eq_none_of_invalid (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (coeffs : List ℕ) (vecs : List LHSTaggedWord) (sigs : List (List Bool))
    (hbad : coeffs = [] ∨ vecs.length ≠ coeffs.length ∨ sigs.length ≠ coeffs.length ∨
      coeffs.all (fun c => decide (c < P.G₀.order desc)) = false ∨
      vecs.all (fun v => v.isValid (P.G₀.order desc) d m && v.isNonzero) = false ∨
      sigs.all (fun s => P.isElem₀ (desc, s)) = false ∨
      (⟨wordVecLinComb (P.G₀.order desc) d coeffs (vecs.map LHSTaggedWord.data),
        wordVecLinComb (P.G₀.order desc) m coeffs (vecs.map LHSTaggedWord.coeff)⟩ :
        LHSTaggedWord).isNonzero = false) :
    lhsWordCombine P desc d m coeffs vecs sigs = none := by
  dsimp only [lhsWordCombine]
  split_ifs with hcond hnz
  · rcases hbad with h | h | h | h | h | h | hzero
    · simp [h] at hcond
    · simp [h] at hcond
    · simp [h] at hcond
    · simp [h] at hcond
    · simp [h] at hcond
    · simp [h] at hcond
    · simp [hzero] at hnz
  · rfl
  · rfl

/-- Positive evaluation of `lhsWordCombine`: on equal-length, canonical inputs whose combined vector
is nonzero (hence `coeffs ≠ []`), `lhsWordCombine` returns `some (combVec, combSig)`. -/
theorem lhsWordCombine_eq_some (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (coeffs : List ℕ) (vecs : List LHSTaggedWord) (sigs : List (List Bool))
    (hv : vecs.length = coeffs.length) (hs : sigs.length = coeffs.length)
    (hc : ∀ c ∈ coeffs, c < P.G₀.order desc)
    (hvecs : ∀ v ∈ vecs, v.isValid (P.G₀.order desc) d m = true ∧ v.isNonzero = true)
    (hsigs : ∀ s ∈ sigs, P.isElem₀ (desc, s) = true)
    (hnz : (⟨wordVecLinComb (P.G₀.order desc) d coeffs (vecs.map LHSTaggedWord.data),
      wordVecLinComb (P.G₀.order desc) m coeffs (vecs.map LHSTaggedWord.coeff)⟩ :
      LHSTaggedWord).isNonzero = true) :
    lhsWordCombine P desc d m coeffs vecs sigs =
      some (⟨wordVecLinComb (P.G₀.order desc) d coeffs (vecs.map LHSTaggedWord.data),
        wordVecLinComb (P.G₀.order desc) m coeffs (vecs.map LHSTaggedWord.coeff)⟩,
        wordLinearComb₀ P desc coeffs sigs) := by
  have hne : coeffs ≠ [] := by
    rintro rfl
    simp [wordVecLinComb, LHSTaggedWord.isNonzero] at hnz
  have hcond : (!coeffs.isEmpty && (vecs.length == coeffs.length) &&
      (sigs.length == coeffs.length) &&
      coeffs.all (fun c => decide (c < P.G₀.order desc)) &&
      vecs.all (fun v => v.isValid (P.G₀.order desc) d m && v.isNonzero) &&
      sigs.all (fun s => P.isElem₀ (desc, s))) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
      List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hne, hv⟩, hs⟩, hc⟩, hvecs⟩, hsigs⟩
  dsimp only [lhsWordCombine]
  simp only [hcond, hnz, ↓reduceIte]

/-- `lhsWordVerify` fails closed with `false` whenever any tag-oracle reply for `(forgery.id, j)`
(`j < m`) exceeds `limit` bits or fails `P.isElem₀` after reading `limit + 1` bits. -/
theorem lhsWordVerify_eq_pure_false_of_bad_tag_reply (P : BiDecodablePairingGroupFamily)
    (d m limit : ℕ) (pk : LHSWordPublicKey P.G₀) (forgery : LHSWordForgery)
    (reply : List Bool → List Bool) {j : ℕ} (hj : j < m)
    (hbad : limit < (reply (encProd encBits encUnary (forgery.id, j))).length ∨
      P.isElem₀ (pk.groupParameters,
        (reply (encProd encBits encUnary (forgery.id, j))).take (limit + 1)) = false) :
    ProbOracleComp.runWith (fun q (_ : Unit) => pure (if q.1 then reply q.2 else [], ()))
        (lhsWordVerify P d m limit pk forgery) () =
      PMF.pure (false, ()) := by
  dsimp only [lhsWordVerify]
  split_ifs with hcond
  · have hrun : ∀ (xs : List ℕ),
        ProbOracleComp.runWith
            (fun (q : Bool × List Bool) (_ : Unit) => PMF.pure (if q.1 then reply q.2 else [], ()))
            ((xs.map fun k => encProd encBits encUnary (forgery.id, k)).mapM fun q =>
              List.take (limit + 1) <$> ProbOracleComp.query (true, q)) () =
          PMF.pure (xs.map fun k =>
            (reply (encProd encBits encUnary (forgery.id, k))).take (limit + 1), ()) := by
      intro xs
      induction xs with
      | nil => simp [ProbOracleComp.runWith_pure]
      | cons a l ih =>
        simp only [List.map_cons, List.mapM_cons, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          pmf_norm, ↓reduceIte, Prod.map_apply, _root_.id_eq, ih]
    simp only [ProbOracleComp.runWith_map, lhsQueryTags]
    change (ProbOracleComp.runWith
        (fun (q : Bool × List Bool) (_ : Unit) => PMF.pure (if q.1 then reply q.2 else [], ())) _
        ()).map _ = _
    rw [hrun, PMF.pure_map]
    refine congrArg (fun b => PMF.pure (b, ())) ?_
    have htagsF : lhsValidTagReplies P.toDecodablePairingGroupFamily pk.groupParameters m limit
        ((List.range m).map fun k =>
          (reply (encProd encBits encUnary (forgery.id, k))).take (limit + 1)) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [lhsValidTagReplies, Bool.and_eq_true, List.all_eq_true, List.mem_map,
        List.mem_range, decide_eq_true_eq] at ht
      obtain ⟨hlen, his⟩ := ht.2 _ ⟨j, hj, rfl⟩
      rcases hbad with hgt | hne
      · simp only [List.length_take] at hlen
        omega
      · rw [hne] at his
        cases his
    simp only [htagsF, Bool.false_eq_true, ↓reduceIte]
  · simp [runWith_norm]

/-- Algebraic characterization of `lhsVerifyPred` on canonically encoded `(gs, pkElem)`. -/
theorem lhsVerifyPred_eq_true_iff (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m : ℕ} (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (forgery : LHSWordForgery) :
    lhsVerifyPred P desc d m ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
        P.G₁.encode desc pkElem⟩ H forgery = true ↔
      (∀ i, gs i ≠ 0) ∧ pkElem ≠ 0 ∧
      forgery.vec.isValid (P.G₀.order desc) d m = true ∧
      forgery.vec.isNonzero = true ∧
      ∃ σ : P.G₀.Carrier desc, P.decode₀ desc forgery.signature = some σ ∧
        Verify (lhsParams P.toDecodablePairingGroupFamily desc gs H) pkElem forgery.id
          (forgery.vec.toTaggedVec (P.G₀.order desc) d m) σ := by
  have hdec : decode₀Fin P.toDecodablePairingGroupFamily desc
      (List.ofFn (fun i => P.G₀.encode desc (gs i))) d = gs := by
    ext i
    simp [decode₀Fin, List.getD_eq_getElem?_getD, P.decode₀_encode desc (gs i)]
  simp only [lhsVerifyPred, hdec, Bool.and_eq_true, decide_eq_true_eq,
    LHSWordPublicKey.isValid_ofFn]
  constructor
  · rintro ⟨⟨⟨⟨⟨hgs, hpkNe⟩, hval⟩, hnz⟩, hsig⟩, hpair⟩
    obtain ⟨(σ : P.G₀.Carrier desc), hdecσ, hencσ⟩ :=
      P.toDecodableG₀.exists_decode_eq_some_of_isElem hsig
    change P.G₀.encode desc σ = forgery.signature at hencσ
    rw [← hencσ, P.pairEncoded_encode, P.pairEncoded_encode,
      (P.GT.encode_injective desc).eq_iff] at hpair
    exact ⟨hgs, hpkNe, hval, hnz, σ, hdecσ, hpair⟩
  · rintro ⟨hgs, hpkNe, hval, hnz, σ, hdecσ, hpair⟩
    have hencσ : P.G₀.encode desc σ = forgery.signature :=
      (P.encode_eq_of_decode₀_eq_some hdecσ).symm
    have hsig : P.isElem₀ (desc, forgery.signature) = true :=
      hencσ ▸ P.toDecodableG₀.isElem_encode desc σ
    refine ⟨⟨⟨⟨⟨hgs, hpkNe⟩, hval⟩, hnz⟩, hsig⟩, ?_⟩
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

private theorem pos_of_length_encode_le (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {limit : ℕ} (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit) :
    0 < limit := by
  by_contra h0
  have hlim0 : limit = 0 := by omega
  have hgen :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlim0 ▸ hlim (P.G₀.generator desc)))
  have hzero := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlim0 ▸ hlim 0))
  exact P.G₀.generator_ne_zero desc (P.G₀.encode_injective desc (hgen.trans hzero.symm))

private theorem runWith_lhsQueryTags {Store : Type} (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (xs : List ℕ) (limit : ℕ)
    (reply : (List Bool × ℕ) → StateT Store PMF (P.G₀.Carrier desc))
    (fid : List Bool) (state : Store) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P desc reply)
        ((xs.map fun j => encProd encBits encUnary (fid, j)).mapM fun q =>
          List.take (limit + 1) <$> ProbOracleComp.query (true, q)) state =
      (OracleComp.runWith reply (xs.mapM fun j => OracleComp.query (fid, j)) state).map
        (Prod.map (List.map fun h => (P.G₀.encode desc h).take (limit + 1)) _root_.id) := by
  induction xs generalizing state with
  | nil => simp [runWith_norm]
  | cons j js ih =>
    have hdec : (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        (PartialDecoder.ofDecoder Decoder.unary)).decode (encProd encBits encUnary (fid, j)) =
        some (fid, j) :=
      PartialDecoder.decode_enc _ (fid, j)
    simp only [List.map_cons, List.mapM_cons, runWith_norm, pmf_norm, lhsTagOracleWordHandler,
      ↓reduceIte, hdec]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨h, st'⟩ _ => ?_
    rw [ih]
    simp only [runWith_norm, pmf_norm]

private theorem length_runWith_mapM_query {Store : Type} {α β γ : Type}
    (reply : α → StateT Store PMF β) (f : γ → α) (qs : List γ) (state : Store)
    {out : List β × Store}
    (hmem : out ∈ (OracleComp.runWith reply
      (qs.mapM fun x => OracleComp.query (f x)) state).support) :
    out.1.length = qs.length := by
  induction qs generalizing state out with
  | nil =>
    supp_cases hmem [List.mapM_nil, runWith_norm]
    rfl
  | cons q qs ih =>
    supp_cases hmem [List.mapM_cons, runWith_norm] with ⟨⟨b, st1⟩, -, ⟨bs, st2⟩, hrest, rfl⟩
    simp only [List.length_cons, ih st1 hrest]

private theorem lhsWordVerify_eval_encoded_tags (P : BiDecodablePairingGroupFamily)
    (desc : P.G₀.Desc) {d m limit : ℕ}
    (pk : LHSWordPublicKey P.G₀) (forgery : LHSWordForgery)
    (hwf : (pk.isValid P desc d && forgery.vec.isValid (P.G₀.order desc) d m &&
      forgery.vec.isNonzero && P.isElem₀ (desc, forgery.signature)) = true)
    (hs : List (P.G₀.Carrier desc))
    (hlim : ∀ h ∈ hs, (P.G₀.encode desc h).length ≤ limit) (hhsLen : hs.length = m) :
    let hElems := hs.map fun h => (P.G₀.encode desc h).take (limit + 1)
    (if lhsValidTagReplies P.toDecodablePairingGroupFamily desc m limit hElems then
        decide (P.pairEncoded (desc, forgery.signature, P.G₁.encode desc (P.G₁.generator desc)) =
          P.pairEncoded (desc, P.G₀.add (desc,
            wordLinearComb₀ P.toDecodablePairingGroupFamily desc forgery.vec.data pk.dataGenerators,
            wordLinearComb₀ P.toDecodablePairingGroupFamily desc forgery.vec.coeff hElems),
            pk.pkElement))
      else false) =
      lhsVerifyPred P desc d m pk (fun _ j => hs.getD j.val 0) forgery := by
  have hmap : (hs.map fun h => (P.G₀.encode desc h).take (limit + 1)) =
      hs.map (P.G₀.encode desc) :=
    List.map_congr_left fun h hh =>
      List.take_of_length_le ((hlim h hh).trans (Nat.le_succ limit))
  have hwf' := hwf
  simp only [Bool.and_eq_true, LHSWordPublicKey.isValid, LHSTaggedWord.isValid,
    beq_iff_eq] at hwf'
  have htagsOk : lhsValidTagReplies P.toDecodablePairingGroupFamily desc m limit
      (hs.map (P.G₀.encode desc)) = true := by
    simp only [lhsValidTagReplies, List.length_map, hhsLen, beq_self_eq_true, Bool.true_and,
      List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨hlim h hh, P.toDecodableG₀.isElem_encode desc h⟩
  have hdComb : wordLinearComb₀ P.toDecodablePairingGroupFamily desc forgery.vec.data
        pk.dataGenerators =
      P.G₀.encode desc (∑ i : Fin d,
        (forgery.vec.toTaggedVec (P.G₀.order desc) d m).data i •
          decode₀Fin P.toDecodablePairingGroupFamily desc pk.dataGenerators d i) :=
    wordLinearComb₀_eq P.toDecodablePairingGroupFamily desc hwf'.1.1.2.1.1.1 hwf'.1.1.1.1.1.1.2
  have hcComb : wordLinearComb₀ P.toDecodablePairingGroupFamily desc forgery.vec.coeff
        (hs.map (P.G₀.encode desc)) =
      P.G₀.encode desc (∑ j : Fin m,
        (forgery.vec.toTaggedVec (P.G₀.order desc) d m).coeff j • hs.getD j.val 0) := by
    rw [wordLinearComb₀_eq P.toDecodablePairingGroupFamily desc hwf'.1.1.2.1.1.2
      (by simp [hhsLen])]
    refine congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun j _ => ?_)
    have hj : j.val < hs.length := hhsLen.symm ▸ j.isLt
    simp [List.getD_eq_getElem?_getD, hj, P.decode₀_encode, LHSTaggedWord.toTaggedVec]
  dsimp only
  rw [hmap]
  simp only [htagsOk, ↓reduceIte]
  rw [hdComb, hcComb, P.G₀.add_encode]
  simp only [lhsVerifyPred, hwf, Bool.true_and]
  rfl

/-- Exact joint realization of `lhsWordVerify` against any stateful `P.G₀.Carrier desc` random
oracle `reply` whenever every canonical encoding fits within `limit` (`hlim`) and the upfront
input well-formedness check passes. -/
theorem runWith_lhsWordVerify {Store : Type} (P : BiDecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d : ℕ) {m limit : ℕ}
    (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (reply : (List Bool × ℕ) → StateT Store PMF (P.G₀.Carrier desc))
    (pk : LHSWordPublicKey P.G₀) (forgery : LHSWordForgery)
    (hwf : (pk.isValid P desc d && forgery.vec.isValid (P.G₀.order desc) d m &&
      forgery.vec.isNonzero && P.isElem₀ (desc, forgery.signature)) = true)
    (state : Store) :
    ProbOracleComp.runWith
        (lhsTagOracleWordHandler P.toDecodablePairingGroupFamily desc reply)
        (lhsWordVerify P d m limit pk forgery) state =
      (OracleComp.runWith reply
          ((List.range m).mapM fun j => OracleComp.query (forgery.id, j)) state).map
        (Prod.map (fun hs => lhsVerifyPred P desc d m pk (fun _ j => hs.getD j.val 0) forgery)
          _root_.id) := by
  have hpk : pk.groupParameters = desc := by
    have hwf' := hwf
    simp only [Bool.and_eq_true, LHSWordPublicKey.isValid, beq_iff_eq] at hwf'
    exact P.G₀.encDesc.injective hwf'.1.1.1.1.1.1.1
  have hpos : 0 < limit := pos_of_length_encode_le P.toDecodablePairingGroupFamily desc hlim
  have hcond : (decide (0 < limit) && pk.isValid P desc d &&
      forgery.vec.isValid (P.G₀.order desc) d m && forgery.vec.isNonzero &&
      P.isElem₀ (desc, forgery.signature)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨⟨⟨⟨hpos, hwf.1.1.1⟩, hwf.1.1.2⟩, hwf.1.2⟩, hwf.2⟩
  rw [lhsWordVerify, hpk]
  simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_map, lhsQueryTags]
  rw [runWith_lhsQueryTags P.toDecodablePairingGroupFamily desc (List.range m) limit reply
    forgery.id state, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun ⟨hs, st'⟩ hmem => ?_
  have hlen : hs.length = m := by
    simpa using length_runWith_mapM_query reply (fun j => (forgery.id, j)) (List.range m) state hmem
  exact Prod.ext
    (lhsWordVerify_eval_encoded_tags P desc pk forgery hwf hs (fun h _ => hlim h) hlen) rfl

private theorem runWith_mapM_det_tag {G : Type} [Zero G] {m : ℕ}
    (H : List Bool → Fin m → G) (fid : List Bool) (xs : List ℕ) :
    OracleComp.runWith
        (fun p (_ : Unit) =>
          pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ()))
        (xs.mapM fun j => OracleComp.query (fid, j)) () =
      PMF.pure (xs.map fun j => if hj : j < m then H fid ⟨j, hj⟩ else 0, ()) := by
  induction xs with
  | nil => simp [runWith_norm]
  | cons a l ihl =>
    simp only [List.mapM_cons, runWith_norm, List.map_cons]
    rw [show (pure _ : PMF _) = PMF.pure _ from rfl, PMF.pure_bind, ihl]
    simp only [pmf_norm]

/-- Deterministic (`Store := Unit`) corollary of `runWith_lhsWordVerify`: exact evaluation of
`lhsWordVerify` against a deterministic tag map `H` agrees with `lhsVerifyPred` on all inputs. -/
theorem runWith_lhsWordVerify_det (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d : ℕ) {m limit : ℕ} (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (pk : LHSWordPublicKey P.G₀)
    (hpk : pk.groupParameters = desc) (forgery : LHSWordForgery) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P.toDecodablePairingGroupFamily desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordVerify P d m limit pk forgery) () =
      PMF.pure (lhsVerifyPred P desc d m pk H forgery, ()) := by
  by_cases hwf : (pk.isValid P desc d && forgery.vec.isValid (P.G₀.order desc) d m &&
      forgery.vec.isNonzero && P.isElem₀ (desc, forgery.signature)) = true
  · rw [runWith_lhsWordVerify P desc d hlim _ pk forgery hwf ()]
    rw [runWith_mapM_det_tag, PMF.pure_map]
    refine congrArg (fun b => PMF.pure (b, ())) ?_
    simp only [lhsVerifyPred, hwf, Bool.true_and]
    have hhv :
        hashVec (lhsParams P.toDecodablePairingGroupFamily desc
            (decode₀Fin P.toDecodablePairingGroupFamily desc pk.dataGenerators d)
            (fun _ j => ((List.range m).map fun k =>
              if hk : k < m then H forgery.id ⟨k, hk⟩ else 0).getD j.val 0))
          forgery.id (forgery.vec.toTaggedVec (P.G₀.order desc) d m) =
        hashVec (lhsParams P.toDecodablePairingGroupFamily desc
            (decode₀Fin P.toDecodablePairingGroupFamily desc pk.dataGenerators d) H)
          forgery.id (forgery.vec.toTaggedVec (P.G₀.order desc) d m) := by
      simp only [hashVec, lhsParams]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hhv]
  · have hwfF : (pk.isValid P desc d && forgery.vec.isValid (P.G₀.order desc) d m &&
        forgery.vec.isNonzero && P.isElem₀ (desc, forgery.signature)) = false :=
      Bool.eq_false_iff.mpr hwf
    have hbad : limit = 0 ∨ pk.isValid P pk.groupParameters d = false ∨
        forgery.vec.isValid (P.G₀.order pk.groupParameters) d m = false ∨
        forgery.vec.isNonzero = false ∨
        P.isElem₀ (pk.groupParameters, forgery.signature) = false := by
      rw [hpk]
      simp only [Bool.and_eq_false_iff] at hwfF
      rcases hwfF with ((h1 | h2) | h3) | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    rw [lhsWordVerify_eq_pure_false_of_invalid P d m limit pk forgery hbad]
    simp [lhsVerifyPred, hwfF, runWith_norm]

private theorem lhsWordSignBasis_eval_encoded_tags (P : BiDecodablePairingGroupFamily)
    (desc : P.G₀.Desc) {d m limit : ℕ} (sk : ℕ)
    (gs : Fin d → P.G₀.Carrier desc) (fid : List Bool) {basis : List (List ℕ)}
    (hbasis : isValidBasis (P.G₀.order desc) d m basis = true)
    (hs : List (P.G₀.Carrier desc))
    (hlim : ∀ h ∈ hs, (P.G₀.encode desc h).length ≤ limit) (hhsLen : hs.length = m) :
    let pkElems := List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)
    let hElems := hs.map fun h => (P.G₀.encode desc h).take (limit + 1)
    (if lhsValidTagReplies P.toDecodablePairingGroupFamily desc m limit hElems then
        some (⟨fid, basis.zipIdx.map fun rowIdx =>
          let hRow := wordLinearComb₀ P.toDecodablePairingGroupFamily desc rowIdx.1 pkElems
          let hTag := P.elem₀OrZero desc (hElems.getD rowIdx.2 [])
          P.G₀.smul (desc, sk, P.G₀.add (desc, hRow, hTag))⟩ : LHSWordBasisSig)
      else none) =
      some (⟨fid, List.ofFn fun j : Fin m =>
        P.G₀.encode desc ((sk : ZMod (P.G₀.order desc)) •
          (∑ i : Fin d, toBasis (q := P.G₀.order desc) d m basis j i • gs i +
            hs.getD j.val 0))⟩ : LHSWordBasisSig) := by
  have hmap : (hs.map fun h => (P.G₀.encode desc h).take (limit + 1)) =
      hs.map (P.G₀.encode desc) :=
    List.map_congr_left fun h hh =>
      List.take_of_length_le ((hlim h hh).trans (Nat.le_succ limit))
  have hblen : basis.length = m := by
    simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq] at hbasis
    exact hbasis.1
  have hbrow : ∀ j (hj : j < basis.length), basis[j].length = d := by
    simp only [isValidBasis, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hbasis
    intro j hj
    exact (hbasis.2 basis[j] (List.getElem_mem hj)).1
  have htagsOk : lhsValidTagReplies P.toDecodablePairingGroupFamily desc m limit
      (hs.map (P.G₀.encode desc)) = true := by
    simp only [lhsValidTagReplies, List.length_map, hhsLen, beq_self_eq_true, Bool.true_and,
      List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨hlim h hh, P.toDecodableG₀.isElem_encode desc h⟩
  dsimp only
  rw [hmap]
  simp only [htagsOk, ↓reduceIte]
  refine congrArg (fun l => some (⟨fid, l⟩ : LHSWordBasisSig)) ?_
  apply List.ext_getElem (by simp [hblen])
  intro j hj1 _
  have hjm : j < m := by simpa [hblen] using hj1
  have hjb : j < basis.length := hblen ▸ hjm
  have hjh : j < hs.length := hhsLen.symm ▸ hjm
  have hrow : wordLinearComb₀ P.toDecodablePairingGroupFamily desc basis[j]
        (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)) =
      P.G₀.encode desc (∑ i : Fin d,
        (basis[j].getD i.val 0 : ZMod (P.G₀.order desc)) • gs i) := by
    rw [wordLinearComb₀_eq P.toDecodablePairingGroupFamily desc (hbrow j hjb) (by simp)]
    refine congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun i _ => ?_)
    simp [List.getD_eq_getElem?_getD, P.decode₀_encode]
  have htag : P.elem₀OrZero desc ((hs.map (P.G₀.encode desc)).getD j []) =
      P.G₀.encode desc (hs.getD j 0) := by
    simp [List.getD_eq_getElem?_getD, hjh, DecodablePairingGroupFamily.elem₀OrZero_encode]
  rw [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn, hrow, htag,
    P.G₀.add_encode, P.G₀.smul_encode]
  simp only [toBasis, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some]

/-- Exact joint realization of `lhsWordSignBasis` against any stateful `P.G₀.Carrier desc` random
oracle `reply` whenever every canonical encoding fits within `limit` (`hlim`), `gs` and `sk` are
canonical nonzero, and `basis` satisfies `isValidBasis`. -/
theorem runWith_lhsWordSignBasis {Store : Type} (P : BiDecodablePairingGroupFamily)
    (desc : P.G₀.Desc) {d m limit : ℕ} (sk : ℕ)
    (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (gs : Fin d → P.G₀.Carrier desc) (hgs : ∀ i, gs i ≠ 0)
    (hsk : 0 < sk ∧ sk < P.G₀.order desc)
    (reply : (List Bool × ℕ) → StateT Store PMF (P.G₀.Carrier desc))
    (fid : List Bool) {basis : List (List ℕ)}
    (hbasis : isValidBasis (P.G₀.order desc) d m basis = true) (state : Store) :
    ProbOracleComp.runWith
        (lhsTagOracleWordHandler P.toDecodablePairingGroupFamily desc reply)
        (lhsWordSignBasis P m limit sk
          ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
            P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
          fid basis) state =
      (OracleComp.runWith reply
          ((List.range m).mapM fun j => OracleComp.query (fid, j)) state).map
        (Prod.map (fun hs => some ⟨fid, List.ofFn fun j : Fin m =>
          P.G₀.encode desc ((sk : ZMod (P.G₀.order desc)) •
            (∑ i : Fin d, toBasis (q := P.G₀.order desc) d m basis j i • gs i +
              hs.getD j.val 0))⟩) _root_.id) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hpos : 0 < limit := pos_of_length_encode_le P.toDecodablePairingGroupFamily desc hlim
  have hskCast : (sk : ZMod (P.G₀.order desc)) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff sk (P.G₀.order desc)).mp h0
    exact absurd (Nat.le_of_dvd hsk.1 hdvd) (by omega)
  have hpkVal : LHSWordPublicKey.isValid P desc d
      ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
        P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩ = true :=
    (LHSWordPublicKey.isValid_ofFn P desc gs _).mpr
      ⟨hgs, smul_ne_zero hskCast (P.G₁.generator_ne_zero desc)⟩
  rw [lhsWordSignBasis]
  simp only [List.length_ofFn, hpos, hsk.1, hsk.2, P.G₁.smul_encode, beq_self_eq_true, hpkVal,
    hbasis, decide_true, Bool.and_self, ↓reduceIte, ProbOracleComp.runWith_map, lhsQueryTags]
  rw [runWith_lhsQueryTags P.toDecodablePairingGroupFamily desc (List.range m) limit reply
    fid state, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun ⟨hs, st'⟩ hmem => ?_
  have hlen : hs.length = m := by
    simpa using length_runWith_mapM_query reply (fun j => (fid, j)) (List.range m) state hmem
  exact Prod.ext
    (lhsWordSignBasis_eval_encoded_tags P desc sk gs fid hbasis hs (fun h _ => hlim h) hlen) rfl

/-- Deterministic (`Store := Unit`) corollary of `runWith_lhsWordSignBasis`: exact evaluation of
`lhsWordSignBasis` against a deterministic tag map `H` agrees with
`LinearHomomorphicSig.signBasis`. -/
theorem runWith_lhsWordSignBasis_det (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m limit : ℕ} (sk : ℕ)
    (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (gs : Fin d → P.G₀.Carrier desc) (hgs : ∀ i, gs i ≠ 0)
    (hsk : 0 < sk ∧ sk < P.G₀.order desc)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (fid : List Bool) {basis : List (List ℕ)}
    (hbasis : isValidBasis (P.G₀.order desc) d m basis = true) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P.toDecodablePairingGroupFamily desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis P m limit sk
          ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
            P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
          fid basis) () =
      PMF.pure (some ⟨fid, List.ofFn fun j : Fin m =>
        P.G₀.encode desc (signBasis (lhsParams P.toDecodablePairingGroupFamily desc gs H)
          (sk : ZMod (P.G₀.order desc)) fid (toBasis d m basis) j)⟩, ()) := by
  rw [runWith_lhsWordSignBasis P desc sk hlim gs hgs hsk _ fid hbasis ()]
  rw [runWith_mapM_det_tag, PMF.pure_map]
  refine congrArg (fun l => PMF.pure (some (⟨fid, l⟩ : LHSWordBasisSig), ())) ?_
  apply List.ext_getElem (by simp)
  intro j hj _
  have hjm : j < m := by simpa using hj
  simp only [List.getElem_ofFn, signBasis, sign, hashVec, lhsParams, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ↓reduceDIte,
    List.getD_eq_getElem?_getD, hjm, List.getElem?_map, List.getElem?_range, Option.map_some,
    Option.getD_some]

/-- **Completeness of `lhsWordSignBasis` under `lhsWordVerify`**: every signature produced by
`lhsWordSignBasis` verifies under `lhsWordVerify` against `⟨basis[j], e_j⟩`. -/
theorem lhsWordSignBasis_verifies (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m limit sk : ℕ}
    (gs : Fin d → P.G₀.Carrier desc) (H : List Bool → Fin m → P.G₀.Carrier desc)
    {fid : List Bool} {basis : List (List ℕ)} {res : LHSWordBasisSig}
    (hres : (some res, ()) ∈ (ProbOracleComp.runWith
        (lhsTagOracleWordHandler P.toDecodablePairingGroupFamily desc
          (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis P m limit sk
          ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
            P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩ fid basis)
        ()).support) :
    ∀ j : Fin m,
      let vec : LHSTaggedWord :=
        ⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩
      (true, ()) ∈ (ProbOracleComp.runWith
          (lhsTagOracleWordHandler P.toDecodablePairingGroupFamily desc
            (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
          (lhsWordVerify P d m limit
            ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
              P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
            ⟨res.id, vec, res.sigs.getD j.val []⟩) ()).support := by
  let pk : LHSWordPublicKey P.G₀ :=
    ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
      P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
  dsimp only [lhsWordSignBasis] at hres
  split_ifs at hres with hcond
  swap
  · simp [runWith_norm] at hres
  simp only [List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  obtain ⟨⟨⟨⟨⟨hpos, -⟩, -⟩, -⟩, hpkV⟩, hbasis⟩ := hcond
  obtain ⟨hgs, hpkNe⟩ := (LHSWordPublicKey.isValid_ofFn P desc gs _).mp hpkV
  rw [ProbOracleComp.runWith_map, lhsQueryTags, runWith_lhsQueryTags, runWith_mapM_det_tag,
    PMF.pure_map, PMF.pure_map] at hres
  simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.map_apply, id_eq, Prod.mk.injEq,
    and_true] at hres
  set hs := (List.range m).map fun j => if hj : j < m then H fid ⟨j, hj⟩ else 0
  have hlimHs : ∀ h ∈ hs, (P.G₀.encode desc h).length ≤ limit := fun h hh => by
    have htags : lhsValidTagReplies P.toDecodablePairingGroupFamily desc m limit
        (hs.map fun h => (P.G₀.encode desc h).take (limit + 1)) = true :=
      Bool.eq_true_of_not_eq_false fun hf => by
        simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hres
    simp only [lhsValidTagReplies, Bool.and_eq_true, List.all_eq_true, List.mem_map,
      decide_eq_true_eq] at htags
    have hlen := List.length_take ▸ (htags.2 _ ⟨h, hh, rfl⟩).1
    omega
  rw [lhsWordSignBasis_eval_encoded_tags P desc sk gs fid hbasis hs hlimHs (by simp [hs])] at hres
  rcases res with ⟨rfid, rsigs⟩
  obtain ⟨rfl, hrsigs⟩ := LHSWordBasisSig.mk.inj (Option.some.inj hres)
  intro j vec
  simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hbasis
  have hrow := hbasis.2 basis[j.val] (List.getElem_mem (hbasis.1.symm ▸ j.isLt))
  have hval : vec.isValid (P.G₀.order desc) d m = true := by
    simp only [LHSTaggedWord.isValid_eq_true_iff, vec, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j.val < basis.length), Option.getD_some]
    refine ⟨hrow.1, by simp, hrow.2, fun c hc => ?_⟩
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    split_ifs <;> linarith [(P.G₀.prime_order desc).two_le]
  have hnz : vec.isNonzero = true := by simp [vec, LHSTaggedWord.isNonzero]
  have hwf : (pk.isValid P desc d && vec.isValid (P.G₀.order desc) d m && vec.isNonzero &&
      P.isElem₀ (desc, rsigs.getD j.val [])) = true := by
    simp only [Bool.and_eq_true, pk, hpkV, hval, hnz, and_self, true_and, hrsigs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.getD_some]
    exact P.toDecodableG₀.isElem_encode desc _
  simp only [lhsWordVerify, pk, hpos, hwf, decide_true, Bool.true_and, ↓reduceIte,
    ProbOracleComp.runWith_map, lhsQueryTags, runWith_lhsQueryTags, runWith_mapM_det_tag,
    PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Prod.map_apply, id_eq, Prod.mk.injEq,
    and_true]
  rw [eq_comm, lhsWordVerify_eval_encoded_tags P desc pk ⟨rfid, vec, rsigs.getD j.val []⟩ hwf hs
      hlimHs (by simp [hs]), lhsVerifyPred_eq_true_iff]
  let p0 := lhsParams P.toDecodablePairingGroupFamily desc gs fun _ (k : Fin m) => hs.getD k.val 0
  refine ⟨hgs, hpkNe, hval, hnz,
    signBasis p0 (sk : ZMod (P.G₀.order desc)) rfid (toBasis d m basis) j,
    by simp [p0, hrsigs, signBasis, sign, hashVec, lhsParams, Pi.single_apply,
      List.getD_eq_getElem?_getD, P.decode₀_encode], ?_⟩
  rw [show vec.toTaggedVec (P.G₀.order desc) d m = ⟨toBasis d m basis j, Pi.single j 1⟩ by
    ext r
    · simp [vec, LHSTaggedWord.toTaggedVec, toBasis]
    · by_cases hr : r = j <;>
        simp [vec, LHSTaggedWord.toTaggedVec, List.getD_eq_getElem?_getD, hr]]
  exact verify_sign p0 (sk : ZMod (P.G₀.order desc)) rfid ⟨toBasis d m basis j, Pi.single j 1⟩

/-- **Homomorphic verification correctness of `lhsWordCombine`**: whenever `lhsWordCombine`
succeeds with `some comb` on verifying `(vec, sig)` pairs, the combined pair passes `lhsVerifyPred`
(and hence `lhsWordVerify`). -/
theorem lhsWordCombine_verifies (P : BiDecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m k : ℕ} (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    {H : List Bool → Fin m → P.G₀.Carrier desc} {fid : List Bool} (coeffs : List ℕ)
    (vecs : List LHSTaggedWord) (sigs : List (List Bool)) (hc : coeffs.length = k)
    (hver : ∀ j : Fin k,
      lhsVerifyPred P desc d m
        ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩ H
        ⟨fid, vecs.getD j.val ⟨[], []⟩, sigs.getD j.val []⟩ = true)
    {comb : LHSTaggedWord × List Bool}
    (hcomb : lhsWordCombine P.toDecodablePairingGroupFamily desc d m coeffs vecs sigs =
      some comb) :
    lhsVerifyPred P desc d m
      ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩ H
      ⟨fid, comb.1, comb.2⟩ = true := by
  have hordPos : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  dsimp only [lhsWordCombine] at hcomb
  split_ifs at hcomb with hcond hnz
  obtain rfl := Option.some.inj hcomb
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
    List.all_eq_true] at hcond
  have hv : vecs.length = k := hcond.1.1.1.1.2.trans hc
  have hs : sigs.length = k := hcond.1.1.1.2.trans hc
  have hkPos : 0 < k := hc ▸ List.length_pos_iff.mpr hcond.1.1.1.1.1
  have h0 := (lhsVerifyPred_eq_true_iff P desc gs pkElem H _).mp (hver ⟨0, hkPos⟩)
  have hvd : ∀ v ∈ vecs.map LHSTaggedWord.data, v.length = d := fun _ hmv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmv
    exact (LHSTaggedWord.isValid_eq_true_iff.mp (hcond.1.2 w hw).1).1
  have hvc : ∀ v ∈ vecs.map LHSTaggedWord.coeff, v.length = m := fun _ hmv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmv
    exact (LHSTaggedWord.isValid_eq_true_iff.mp (hcond.1.2 w hw).1).2.1
  rw [lhsVerifyPred_eq_true_iff]
  let αFin : Fin k → ZMod (P.G₀.order desc) := fun j => (coeffs.getD j.val 0 : ZMod _)
  let vecsFin : Fin k → TaggedVec (P.G₀.order desc) d m :=
    fun j => (vecs.getD j.val ⟨[], []⟩).toTaggedVec (P.G₀.order desc) d m
  let sigsFin : Fin k → P.G₀.Carrier desc :=
    fun j => (P.decode₀ desc (sigs.getD j.val [])).getD 0
  refine ⟨h0.1, h0.2.1, ?_, hnz, combine αFin sigsFin, ?_, ?_⟩
  · rw [LHSTaggedWord.isValid_eq_true_iff]
    exact ⟨length_wordVecLinComb _ coeffs hvd, length_wordVecLinComb _ coeffs hvc,
      fun _ hx => lt_of_mem_wordVecLinComb hordPos d coeffs _ hx,
      fun _ hx => lt_of_mem_wordVecLinComb hordPos m coeffs _ hx⟩
  · simp only [wordLinearComb₀_eq P.toDecodablePairingGroupFamily desc hc hs, P.decode₀_encode]
    rfl
  · have hcoord (dim : ℕ) (f : LHSTaggedWord → List ℕ)
        (hf : ∀ v ∈ vecs.map f, v.length = dim) (r : Fin dim) :
        ((wordVecLinComb (P.G₀.order desc) dim coeffs (vecs.map f)).getD r.val 0 :
          ZMod (P.G₀.order desc)) =
        ∑ j : Fin k, αFin j * (f (vecs.getD j.val ⟨[], []⟩) |>.getD r.val 0 :
          ZMod (P.G₀.order desc)) := by
      rw [natCast_getD_wordVecLinComb hordPos.ne' (vecs.map f) hc (by simp [hv]) hf r.isLt]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : (vecs.map f).getD j.val [] = f (vecs.getD j.val ⟨[], []⟩) := by
        simp [List.getD_eq_getElem?_getD, show j.val < vecs.length from hv ▸ j.isLt]
      rw [hm]
    have htvComb : ((⟨wordVecLinComb (P.G₀.order desc) d coeffs (vecs.map LHSTaggedWord.data),
        wordVecLinComb (P.G₀.order desc) m coeffs (vecs.map LHSTaggedWord.coeff)⟩ :
        LHSTaggedWord).toTaggedVec (P.G₀.order desc) d m) = combineVec αFin vecsFin := by
      ext r
      · exact hcoord d LHSTaggedWord.data hvd r
      · exact hcoord m LHSTaggedWord.coeff hvc r
    rw [htvComb]
    refine verify_combine αFin vecsFin sigsFin fun j => ?_
    obtain ⟨_, _, _, _, σj, hdecj, hverj⟩ :=
      (lhsVerifyPred_eq_true_iff P desc gs pkElem H _).mp (hver j)
    dsimp only [sigsFin, vecsFin]
    rw [hdecj]
    exact hverj

end Cslib.Crypto.LinearHomomorphicSig
