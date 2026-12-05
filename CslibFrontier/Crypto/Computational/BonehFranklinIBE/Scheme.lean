/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF

/-!
# Word-level Boneh–Franklin `BasicIdent` encryption over pairing group families

This module instantiates the algebraic `BasicIdent` core (`Cslib.Crypto.BonehFranklinIBE`) over an
arbitrary `Cslib.Crypto.PairingGroupFamily` `P` on binary words, with messages in the target group
`P.GT`:

* `toParams P d`: packages `(P.G₀.generator d, P.pair d)` as a `BonehFranklinIBE.Params`.
* `subGT P d v w`: computes `v - w` on encoded target-group elements via `v + (q - 1) • w`, in
  deterministic polynomial time (`computableInPolyTime_subGT`).
* `setup P setupGen n`: draws group parameters `d ← setupGen n`, samples master secret
  `s ← P.G₀.sampleExp n d`, and outputs `(⟨d, s • g₀⟩, ⟨d, s⟩)`.
* `extractFromPoint P d s qid`: computes the identity secret key `s • qid` on encoded `G₁` points.
* `encryptToPoint P n d pk qid m`: draws `r ← P.G₀.sampleExp n d` and outputs
  `⟨r • g₀, m + r • e(pk, qid)⟩`.
* `decryptWord P d sk ct`: recovers `ct.v - e(ct.u, sk)`.

All four algorithms are certified uniform strict PPT / polynomial time (`isPPTOn_setup`,
`computableInPolyTime_extractFromPoint`, `isPPTOn_encryptToPoint`,
`computableInPolyTime_decryptWord`), and `decryptWord_encryptToPoint` proves perfect decryption
correctness by reducing directly to `BonehFranklinIBE.Params.decrypt_encrypt`.

## Main definitions

* `Cslib.Crypto.BonehFranklinIBE.toParams`: `BonehFranklinIBE.Params` induced by a
  `PairingGroupFamily`.
* `Cslib.Crypto.BonehFranklinIBE.TargetMembership`: polynomial-time membership test for canonical
  target-group encodings `Set.range (P.GT.encode d)`.
* `Cslib.Crypto.BonehFranklinIBE.subGT`, `Cslib.Crypto.BonehFranklinIBE.setup`,
  `Cslib.Crypto.BonehFranklinIBE.extractFromPoint`,
  `Cslib.Crypto.BonehFranklinIBE.encryptToPoint`, `Cslib.Crypto.BonehFranklinIBE.decryptWord`:
  word-level `BasicIdent` operations over `P`.

## Main results

* `Cslib.Crypto.BonehFranklinIBE.subGT_encode`,
  `Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_subGT`: correctness and efficiency of
  encoded target-group subtraction.
* `Cslib.Crypto.BonehFranklinIBE.isPPTOn_setup`,
  `Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_extractFromPoint`,
  `Cslib.Crypto.BonehFranklinIBE.isPPTOn_encryptToPoint`,
  `Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_decryptWord`: strict-PPT and polynomial-time
  certificates for the word-level scheme.
* `Cslib.Crypto.BonehFranklinIBE.decryptWord_encryptToPoint`: perfect decryption correctness.

## References

* Dan Boneh and Matthew Franklin, *Identity-Based Encryption from the Weil Pairing*, CRYPTO 2001 /
  SIAM J. Comput., 2003.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6.
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Probability Turing.MultiTapeTM

/-! ### Pairing-group bridge and encoded target-group subtraction -/

/-- Package the generators and bilinear map of a `PairingGroupFamily` at parameters `d` as
`BonehFranklinIBE.Params`. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := P.G₀.generator d
  pair := P.pair d

/-- Polynomial-time membership predicate recognizing canonical target-group encodings
`Set.range (P.GT.encode d)`, used for challenge-message admissibility in `BasicIdent`. -/
structure TargetMembership (P : PairingGroupFamily) where
  /-- Test whether a bit string is the canonical encoding of an element of `P.GT.Carrier d`. -/
  isElemT : P.G₀.Desc → List Bool → Bool
  /-- `isElemT d w` holds iff `w` encodes some element of `P.GT.Carrier d`. -/
  isElemT_iff : ∀ d w, isElemT d w = true ↔ ∃ x : P.GT.Carrier d, w = P.GT.encode d x
  /-- `isElemT` is computable in polynomial time. -/
  computableInPolyTime_isElemT :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => isElemT p.1 p.2)
      (encProd P.G₀.encDesc encBits) encBool

/-- Subtraction on encoded target-group elements via `v + (q - 1) • w`. -/
@[expose] def subGT (P : PairingGroupFamily) (d : P.G₀.Desc) (v w : List Bool) : List Bool :=
  P.GT.add (d, v, P.GT.smul (d, P.G₀.order d - 1, w))

/-- On encoded target-group elements, `subGT` computes `x - y`. -/
theorem subGT_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (x y : P.GT.Carrier d) :
    subGT P d (P.GT.encode d x) (P.GT.encode d y) = P.GT.encode d (x - y) := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hneg : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
    have hadd : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) + (1 : ℕ) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hpos, ZMod.natCast_self]
    rw [Nat.cast_one] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  unfold subGT
  rw [P.GT.smul_encode, hneg, neg_one_smul, P.GT.add_encode, sub_eq_add_neg]

/-- `subGT` is computable in polynomial time. -/
theorem computableInPolyTime_subGT (P : PairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {v w : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hv : ComputableInPolyTime v enc encBits)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => subGT P (d a) (v a) (w a)) enc encBits := by
  unfold subGT
  have hqm1 : ComputableInPolyTime (fun a => P.G₀.order (d a) - 1) enc encNat :=
    ComputableInPolyTime.binary_sub' (P.G₀.computableInPolyTime_order.comp hd) (.const 1)
  have hnegw : ComputableInPolyTime (fun a => P.GT.smul (d a, P.G₀.order (d a) - 1, w a))
      enc encBits :=
    P.GT.computableInPolyTime_smul.comp (hd.prod (hqm1.prod hw))
  exact P.GT.computableInPolyTime_add.comp (hd.prod (hv.prod hnegw))

/-! ### Word-level `BasicIdent` algorithms -/

/-- **Boneh–Franklin `BasicIdent` master setup** over `P`: draw group parameters `d ← setupGen n`,
sample master secret `s ← P.G₀.sampleExp n d`, and return `(mpk, msk) = (⟨d, s • g₀⟩, ⟨d, s⟩)`. -/
@[expose] noncomputable def setup (P : PairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let d ← setupGen n
  let s ← P.G₀.sampleExp n d
  let pk := P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))
  return (encProd P.G₀.encDesc encBits (d, pk), encProd P.G₀.encDesc encNat (d, s))

/-- **Identity secret key extraction** on an encoded identity point `qid ∈ G₁`: compute
`s • qid`. -/
@[expose] def extractFromPoint (P : PairingGroupFamily) (d : P.G₀.Desc) (s : ℕ)
    (qid : List Bool) : List Bool :=
  P.G₁.smul (d, s, qid)

/-- On an encoded `G₁` point `Q`, `extractFromPoint` computes `extractKey s Q`. -/
theorem extractFromPoint_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (s : ℕ)
    (Q : P.G₁.Carrier d) :
    extractFromPoint P d s (P.G₁.encode d Q) =
      P.G₁.encode d (extractKey (s : ZMod (P.G₀.order d)) Q) := by
  exact P.G₁.smul_encode d s Q

/-- **`BasicIdent` encryption** of an encoded target-group message `m` to encoded master public key
`pk` and encoded identity point `qid`: sample `r ← P.G₀.sampleExp n d` and output
`⟨r • g₀, m + r • e(pk, qid)⟩`. -/
@[expose] noncomputable def encryptToPoint (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk qid m : List Bool) : ProbComp (List Bool) := do
  let r ← P.G₀.sampleExp n d
  let u := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
  let shared := P.GT.smul (d, r, P.pairEncoded (d, pk, qid))
  let v := P.GT.add (d, m, shared)
  return encProd encBits encBits (u, v)

/-- **`BasicIdent` decryption** of ciphertext `ct = ⟨u, v⟩` under encoded identity secret key
`sk`: output `v - e(u, sk)`. -/
@[expose] def decryptWord (P : PairingGroupFamily) (d : P.G₀.Desc) (sk ct : List Bool) :
    List Bool :=
  let u := undelimit ct
  let v := dropDelimited ct
  subGT P d v (P.pairEncoded (d, u, sk))

/-! ### Efficiency certificates -/

/-- `setup P setupGen` is uniform strict PPT whenever `setupGen` is. -/
theorem isPPTOn_setup (P : PairingGroupFamily) {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc setupGen) :
    IsPPTOn encUnary (encProd encBits encBits) (setup P setupGen) := by
  let E1 := encProd encUnary P.G₀.encDesc
  let E2 := encProd E1 encNat
  have h1_n := ComputableInPolyTime.fst encUnary P.G₀.encDesc
  have h1_d := ComputableInPolyTime.snd encUnary P.G₀.encDesc
  have h2_1 := ComputableInPolyTime.fst E1 encNat
  have h2_s := ComputableInPolyTime.snd E1 encNat
  have h2_d := h1_d.comp h2_1
  have h2_g0 := P.G₀.computableInPolyTime_generator.comp h2_d
  have h2_pk := P.G₀.computableInPolyTime_smul.comp (h2_d.prod (h2_s.prod h2_g0))
  have h2_mpk := (h2_d.prod h2_pk).encoding_comp
  have h2_msk := (h2_d.prod h2_s).encoding_comp
  unfold setup
  exact hgen.bind_with
    ((P.G₀.isPPTOn_sampleExp h1_n h1_d).bind_with (h2_mpk.prod h2_msk).isPPTOn)

/-- `extractFromPoint` is computable in polynomial time. -/
theorem computableInPolyTime_extractFromPoint (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × List Bool => extractFromPoint P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encNat encBits)) encBits :=
  P.G₁.computableInPolyTime_smul

/-- `encryptToPoint` is uniform strict PPT. -/
theorem isPPTOn_encryptToPoint (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBits (fun ⟨n, d, pk, qid, m⟩ => encryptToPoint P n d pk qid m) := by
  let E0 := encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))
  let E1 := encProd E0 encNat
  have hn0 := ComputableInPolyTime.fst encUnary
    (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))
  have hrest0 := ComputableInPolyTime.snd encUnary
    (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))
  have hd0 := (ComputableInPolyTime.fst P.G₀.encDesc
    (encProd encBits (encProd encBits encBits))).comp hrest0
  have htri0 := (ComputableInPolyTime.snd P.G₀.encDesc
    (encProd encBits (encProd encBits encBits))).comp hrest0
  have hpk0 := (ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp htri0
  have hqm0 := (ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp htri0
  have hqid0 := (ComputableInPolyTime.fst encBits encBits).comp hqm0
  have hm0 := (ComputableInPolyTime.snd encBits encBits).comp hqm0
  have h1_0 := ComputableInPolyTime.fst E0 encNat
  have h1_r := ComputableInPolyTime.snd E0 encNat
  have hd1 := hd0.comp h1_0
  have hpk1 := hpk0.comp h1_0
  have hqid1 := hqid0.comp h1_0
  have hm1 := hm0.comp h1_0
  have hg0 := P.G₀.computableInPolyTime_generator.comp hd1
  have hu := P.G₀.computableInPolyTime_smul.comp (hd1.prod (h1_r.prod hg0))
  have hpair := P.computableInPolyTime_pairEncoded.comp (hd1.prod (hpk1.prod hqid1))
  have hshared := P.GT.computableInPolyTime_smul.comp (hd1.prod (h1_r.prod hpair))
  have hv := P.GT.computableInPolyTime_add.comp (hd1.prod (hm1.prod hshared))
  have hout := (hu.prod hv).encoding_comp
  unfold encryptToPoint
  exact (P.G₀.isPPTOn_sampleExp hn0 hd0).bind_with hout.isPPTOn

/-- `decryptWord` is computable in polynomial time. -/
theorem computableInPolyTime_decryptWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => decryptWord P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBits encBits)) encBits := by
  let E := encProd P.G₀.encDesc (encProd encBits encBits)
  have hd := ComputableInPolyTime.fst P.G₀.encDesc (encProd encBits encBits)
  have hrest := ComputableInPolyTime.snd P.G₀.encDesc (encProd encBits encBits)
  have hsk := (ComputableInPolyTime.fst encBits encBits).comp hrest
  have hct := (ComputableInPolyTime.snd encBits encBits).comp hrest
  have hu : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => undelimit p.2.2)
      E encBits := ComputableInPolyTime.undelimit.comp hct
  have hv : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => dropDelimited p.2.2)
      E encBits := ComputableInPolyTime.dropDelimited.comp hct
  have hpair := P.computableInPolyTime_pairEncoded.comp (hd.prod (hu.prod hsk))
  exact computableInPolyTime_subGT P hd hv hpair

/-! ### Correctness -/

/-- **Perfect decryption correctness** of word-level `BasicIdent`: for every group parameter `d`,
master secret `s`, identity point `Q : P.G₁.Carrier d`, and target-group message
`M : P.GT.Carrier d`, every ciphertext in the support of `encryptToPoint` decrypts back to
`P.GT.encode d M`. -/
theorem decryptWord_encryptToPoint (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (s : ℕ)
    (Q : P.G₁.Carrier d) (M : P.GT.Carrier d) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptToPoint P n d
      (P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d))
      (P.G₁.encode d Q) (P.GT.encode d M))).support) :
    decryptWord P d (extractFromPoint P d s (P.G₁.encode d Q)) ct = P.GT.encode d M := by
  simp only [encryptToPoint, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  have hct_eq :
      encProd encBits encBits
        (P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d)),
         P.GT.add (d, P.GT.encode d M,
           P.GT.smul (d, r, P.pairEncoded (d,
             P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d), P.G₁.encode d Q)))) =
      encProd encBits encBits
        (P.G₀.encode d ((toParams P d).encrypt id ((toParams P d).mpk (s : ZMod (P.G₀.order d))) Q
          (r : ZMod (P.G₀.order d)) M).u,
         P.GT.encode d ((toParams P d).encrypt id ((toParams P d).mpk (s : ZMod (P.G₀.order d))) Q
          (r : ZMod (P.G₀.order d)) M).v) := by
    simp only [toParams, Params.encrypt, Params.mpk, id_eq, P.G₀.smul_encode,
      P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]
  rw [hct_eq]
  dsimp only [decryptWord]
  rw [undelimit_encProd, dropDelimited_encProd, encBits_apply, encBits_apply,
    extractFromPoint_encode, P.pairEncoded_encode, subGT_encode]
  exact congrArg (P.GT.encode d)
    ((toParams P d).decrypt_encrypt id (s : ZMod (P.G₀.order d)) Q (r : ZMod (P.G₀.order d)) M)

end Cslib.Crypto.BonehFranklinIBE
