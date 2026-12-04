/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.BGN.SubgroupDecision
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Boneh–Goh–Nissim encryption on binary words and IND-CPA security

This module defines the word-level Boneh–Goh–Nissim (BGN) public-key encryption scheme over a
composite-order pairing group family `F : Cslib.Crypto.BGN.GroupFamily`, proves strict-PPT and
polynomial-time certificates, establishes correctness and homomorphic evaluation on words, and
proves IND-CPA security (`Encryption.INDCPAOn`) by a direct uniform strict-PPT reduction to
`Cslib.Crypto.BGN.SubgroupDecisionHard`.

## Main definitions

* `Cslib.Crypto.BGN.encPK`, `Cslib.Crypto.BGN.pkDesc`, `Cslib.Crypto.BGN.pkH`: public-key word
  layout `(pub, encode pub h)` and projections.
* `Cslib.Crypto.BGN.validMessages`: message-pair admissibility `m₀ < order ∧ m₁ < order`.
* `Cslib.Crypto.BGN.keyGen`, `Cslib.Crypto.BGN.encrypt`, `Cslib.Crypto.BGN.decrypt`: word-level
  BGN key generation, encryption, and exhaustive-search decryption.
* `Cslib.Crypto.BGN.addCiphertexts`, `Cslib.Crypto.BGN.addTargetCiphertexts`,
  `Cslib.Crypto.BGN.mulCiphertexts`, `Cslib.Crypto.BGN.decryptT`: homomorphic addition in the
  source and target groups, re-randomized pairing multiplication, and target decryption.
* `Cslib.Crypto.BGN.sdDistinguisher`: explicit uniform strict-PPT reduction from IND-CPA
  distinguishing to Subgroup Decision.

## Main results

* `Cslib.Crypto.BGN.isPPTOn_keyGen`, `Cslib.Crypto.BGN.isPPTOn_encrypt`,
  `Cslib.Crypto.BGN.isPPTOn_mulCiphertexts`, `Cslib.Crypto.BGN.isPPT_sdDistinguisher`: strict-PPT
  certificates for key generation, encryption, homomorphic multiplication, and the reduction.
* `Cslib.Crypto.BGN.decrypt_encrypt`, `Cslib.Crypto.BGN.decrypt_addCiphertexts`,
  `Cslib.Crypto.BGN.decryptT_mulCiphertexts`: word-level decryption correctness and additive and
  single-multiplication homomorphisms.
* `Cslib.Crypto.BGN.advantage_gameOn_le`, `Cslib.Crypto.BGN.SubgroupDecisionHard.indcpaOn`,
  `Cslib.Crypto.BGN.SubgroupDecisionHard.indcpaOf`: quantitative advantage bound and IND-CPA
  security under `SubgroupDecisionHard` when both prime factors have at least `n` bits.
-/

public section

namespace Cslib.Crypto.BGN

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word-level encodings and public-key projections -/

/-- Encoding of a BGN public key `(pub, hWord)`: framed public group parameters followed by the
encoded blinding element `hWord`. -/
abbrev encPK (F : GroupFamily) : (F.G.Desc × List Bool) ↪ List Bool :=
  encProd F.G.encDesc encBits

/-- Input encoding `(n, pk, m)` for `encrypt`. -/
abbrev encEncryptInput : (ℕ × List Bool × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encBits encNat)

/-- Input encoding `(pk, ct₁, ct₂)` for `addCiphertexts` and `addTargetCiphertexts`. -/
abbrev encAddCiphertextsInput : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Input encoding `(n, pk, ct₁, ct₂)` for `mulCiphertexts`. -/
abbrev encMulCiphertextsInput : (ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBits))

/-- Public group parameters `d` extracted from a BGN public-key word `pk`. -/
@[expose] def pkDesc (F : GroupFamily) (pk : List Bool) : F.G.Desc :=
  F.decodeDesc (undelimit pk)

/-- Encoded blinding element `h` extracted from a BGN public-key word `pk`. -/
@[expose] def pkH (pk : List Bool) : List Bool :=
  dropDelimited pk

/-- Extracting the public group parameters from an encoded public key recovers `d`. -/
theorem pkDesc_encPK (F : GroupFamily) (d : F.G.Desc) (hWord : List Bool) :
    pkDesc F (encPK F (d, hWord)) = d := by
  simp only [pkDesc, encPK, encProd_apply, undelimit_delimit_append, F.decodeDesc_enc]

/-- Extracting the blinding element from an encoded public key recovers `hWord`. -/
theorem pkH_encPK (F : GroupFamily) (d : F.G.Desc) (hWord : List Bool) :
    pkH (encPK F (d, hWord)) = hWord := by
  simp only [pkH, encPK, encProd_apply, dropDelimited_delimit_append, encBits_apply]

/-- Extracting `pkDesc` from a public-key word is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pkDesc (F : GroupFamily) {α : Type}
    {enc : α ↪ List Bool} {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkDesc F (pk a)) enc F.G.encDesc :=
  F.computableInPolyTime_decodeDesc.comp (ComputableInPolyTime.undelimit.comp hpk)

/-- Extracting `pkH` from a public-key word is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pkH {α : Type}
    {enc : α ↪ List Bool} {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkH (pk a)) enc encBits :=
  ComputableInPolyTime.dropDelimited.comp hpk

private theorem encode_generator_pkDesc_encPK (F : GroupFamily) (d : F.G.Desc)
    (hWord : List Bool) :
    F.G.encode (pkDesc F (encPK F (d, hWord)))
        (F.G.generator (pkDesc F (encPK F (d, hWord)))) =
      F.G.encode d (F.G.generator d) := by
  rw [pkDesc_encPK]

/-! ### Word-level BGN scheme -/

/-- Challenge-pair admissibility predicate checking that both messages lie below the public group
order `F.G.order (pkDesc F pk)`. -/
@[expose] def validMessages (F : GroupFamily) (_ : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < F.G.order (pkDesc F pk) ∧ m₁ < F.G.order (pkDesc F pk))

/-- Word-level BGN key generation over a descriptor generator `gen`: draw `kd ← gen n`, sample
`a ← sampleModNat (n + |order|) order`, compute `h = (a * q₂) • g`, and output
`(encPK (pub, h), encKeyDesc kd)`. -/
@[expose] noncomputable def keyGen (F : GroupFamily) (gen : ℕ → ProbComp (KeyDesc F))
    (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let kd ← gen n
  let order := F.G.order kd.pub
  let a ← ProbComp.sampleModNat (n + (encNat order).length) order
  let hWord := F.G.smul (kd.pub, a * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))
  return (encPK F (kd.pub, hWord), encKeyDesc F kd)

/-- Word-level BGN encryption of `m` under public key `pk`: draw `r ← sampleModNat (n + |order|)
order` and output `m • g + r • h`. -/
@[expose] noncomputable def encrypt (F : GroupFamily) (n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp (List Bool) := do
  let d := pkDesc F pk
  let hWord := pkH pk
  let order := F.G.order d
  let r ← ProbComp.sampleModNat (n + (encNat order).length) order
  return F.G.add (d, F.G.smul (d, m, F.G.encode d (F.G.generator d)), F.G.smul (d, r, hWord))

/-- Word-level exhaustive discrete logarithm in the `q₂`-order base `q₁ • base` over `F.G`. -/
@[expose] def dlogWord (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ) (base ct : List Bool) :
    Option (Fin q₂) :=
  let lhs := F.G.smul (d, q₁, ct)
  let q₁Base := F.G.smul (d, q₁, base)
  (List.finRange q₂).find? fun m => decide (lhs = F.G.smul (d, m.val, q₁Base))

/-- Word-level exhaustive discrete logarithm in the `q₂`-order base `q₁ • base` over
`F.CarrierT`. -/
@[expose] def dlogTWord (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ) (base ct : List Bool) :
    Option (Fin q₂) :=
  let lhs := F.smulT (d, q₁, ct)
  let q₁Base := F.smulT (d, q₁, base)
  (List.finRange q₂).find? fun m => decide (lhs = F.smulT (d, m.val, q₁Base))

/-- Word-level BGN decryption given a key descriptor `kd`. -/
@[expose] def decryptDesc (F : GroupFamily) (kd : KeyDesc F) (ct : List Bool) :
    Option (Fin kd.q₂) :=
  dlogWord F kd.pub kd.q₁ kd.q₂ (F.G.encode kd.pub (F.G.generator kd.pub)) ct

/-- Word-level BGN decryption of source ciphertext `ct` under encoded secret key `sk`. -/
@[expose] def decrypt (F : GroupFamily) (sk ct : List Bool) : Option ℕ :=
  let (d, q₁, q₂) := decodeKeyTriple F sk
  (dlogWord F d q₁ q₂ (F.G.encode d (F.G.generator d)) ct).map Fin.val

/-- Word-level BGN target decryption given a key descriptor `kd`. -/
@[expose] def decryptTDesc (F : GroupFamily) (kd : KeyDesc F) (ctT : List Bool) :
    Option (Fin kd.q₂) :=
  dlogTWord F kd.pub kd.q₁ kd.q₂ (F.encodeT kd.pub (F.generatorT kd.pub)) ctT

/-- Word-level BGN decryption of target ciphertext `ctT` under encoded secret key `sk`. -/
@[expose] def decryptT (F : GroupFamily) (sk ctT : List Bool) : Option ℕ :=
  let (d, q₁, q₂) := decodeKeyTriple F sk
  (dlogTWord F d q₁ q₂ (F.encodeT d (F.generatorT d)) ctT).map Fin.val

/-- Word-level homomorphic addition of two source ciphertexts under `pk`. -/
@[expose] def addCiphertexts (F : GroupFamily) (pk ct₁ ct₂ : List Bool) : List Bool :=
  F.G.add (pkDesc F pk, ct₁, ct₂)

/-- Word-level homomorphic addition of two target ciphertexts under `pk`. -/
@[expose] def addTargetCiphertexts (F : GroupFamily) (pk ct₁ ct₂ : List Bool) : List Bool :=
  F.addT (pkDesc F pk, ct₁, ct₂)

/-- Word-level homomorphic multiplication of two source ciphertexts under `pk`, re-randomized by a
fresh `r • hT` in the target group. -/
@[expose] noncomputable def mulCiphertexts (F : GroupFamily) (n : ℕ) (pk ct₁ ct₂ : List Bool) :
    ProbComp (List Bool) := do
  let d := pkDesc F pk
  let hWord := pkH pk
  let order := F.G.order d
  let r ← ProbComp.sampleModNat (n + (encNat order).length) order
  let hT := F.pairEncoded (d, F.G.encode d (F.G.generator d), hWord)
  return F.addT (d, F.pairEncoded (d, ct₁, ct₂), F.smulT (d, r, hT))

/-! ### Efficiency certificates -/

/-- `validMessages F` is computable in polynomial time. -/
theorem computableInPolyTime_validMessages (F : GroupFamily) :
    ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => validMessages F n pk m₀ m₁)
      (Encryption.encChallengePairInput encNat) encBool := by
  have heq : (fun x : ℕ × List Bool × ℕ × ℕ => validMessages F x.1 x.2.1 x.2.2.1 x.2.2.2) =
      fun x => decide (x.2.2.1 < F.G.order (pkDesc F x.2.1)) &&
        decide (x.2.2.2 < F.G.order (pkDesc F x.2.1)) :=
    funext fun x => by simp only [validMessages, Bool.decide_and]
  rw [heq]
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits (encProd encNat encNat))
  have hpk := hrest.fst'
  have hmsgs := hrest.snd'
  have hord : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ × ℕ =>
      F.G.order (pkDesc F x.2.1)) (Encryption.encChallengePairInput encNat) encNat :=
    F.G.computableInPolyTime_order_comp (computableInPolyTime_pkDesc F hpk)
  exact (ComputableInPolyTime.binary_lt' hmsgs.fst' hord).bool_and'
    (ComputableInPolyTime.binary_lt' hmsgs.snd' hord)

/-- `keyGen F gen` is uniformly strict PPT whenever `gen` is uniformly strict PPT. -/
theorem isPPTOn_keyGen {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    (hgen : IsPPTOn encUnary (encKeyDesc F) gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen F gen) := by
  unfold keyGen
  let B := encProd encUnary (encKeyDesc F)
  have hkd := ComputableInPolyTime.snd encUnary (encKeyDesc F)
  have hpub : ComputableInPolyTime (fun x : ℕ × KeyDesc F => x.2.pub) B F.G.encDesc :=
    (computableInPolyTime_keyDesc_pub F).comp hkd
  have hq₂ : ComputableInPolyTime (fun x : ℕ × KeyDesc F => x.2.q₂) B encNat :=
    (computableInPolyTime_keyDesc_q₂ F).comp hkd
  have hord := F.G.computableInPolyTime_order_comp hpub
  have hwidth : ComputableInPolyTime
      (fun x : ℕ × KeyDesc F => x.1 + (encNat (F.G.order x.2.pub)).length) B encUnary :=
    (ComputableInPolyTime.fst encUnary (encKeyDesc F)).unary_add'
      ((ComputableInPolyTime.encoding_length encNat).comp hord)
  refine hgen.bind_with ((isPPTOn_sampleModNat hwidth hord).bind_with ?_)
  have hf := ComputableInPolyTime.fst (encProd encUnary (encKeyDesc F)) encNat
  have ha := ComputableInPolyTime.snd (encProd encUnary (encKeyDesc F)) encNat
  have hpub' := hpub.comp hf
  have hq₂' := hq₂.comp hf
  have hgenW := F.G.computableInPolyTime_encode_generator hpub'
  have hh := F.computableInPolyTime_smul_comp hpub' (ComputableInPolyTime.binary_mul' ha hq₂') hgenW
  have hpk := (hpub'.prod hh).encoding_comp
  have hsk := (hkd.comp hf).encoding_comp
  exact (hpk.prod hsk).isPPTOn

private theorem isPPTOn_bind_pkMod (F : GroupFamily) {α : Type} {encα : α ↪ List Bool}
    {post : (ℕ × List Bool × α) → ℕ → List Bool}
    (hpost : ComputableInPolyTime (fun p => post p.1 p.2)
      (encProd (encProd encUnary (encProd encBits encα)) encNat) encBits) :
    IsPPTOn (encProd encUnary (encProd encBits encα)) encBits (fun x => do
      let d := pkDesc F x.2.1
      let r ← ProbComp.sampleModNat (x.1 + (encNat (F.G.order d)).length) (F.G.order d)
      return post x r) := by
  have hn := ComputableInPolyTime.fst encUnary (encProd encBits encα)
  have hpk := (ComputableInPolyTime.snd encUnary (encProd encBits encα)).fst'
  have hord := F.G.computableInPolyTime_order_comp (computableInPolyTime_pkDesc F hpk)
  have hwidth := hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hord)
  exact (isPPTOn_sampleModNat hwidth hord).bind_with hpost.isPPTOn

/-- `encrypt F` is uniformly strict PPT. -/
theorem isPPTOn_encrypt (F : GroupFamily) :
    IsPPTOn encEncryptInput encBits (fun ⟨n, pk, m⟩ => encrypt F n pk m) := by
  refine isPPTOn_bind_pkMod F (encα := encNat) (post := fun x r =>
    let d := pkDesc F x.2.1
    F.G.add (d, F.G.smul (d, x.2.2, F.G.encode d (F.G.generator d)),
      F.G.smul (d, r, pkH x.2.1))) ?_
  have hf := ComputableInPolyTime.fst encEncryptInput encNat
  have hr := ComputableInPolyTime.snd encEncryptInput encNat
  have hpk := hf.snd'.fst'
  have hd' := computableInPolyTime_pkDesc F hpk
  exact F.computableInPolyTime_add_comp hd'
    (F.computableInPolyTime_smul_comp hd' hf.snd'.snd'
      (F.G.computableInPolyTime_encode_generator hd'))
    (F.computableInPolyTime_smul_comp hd' hr (computableInPolyTime_pkH hpk))

/-- `addCiphertexts F` is computable in polynomial time. -/
theorem computableInPolyTime_addCiphertexts (F : GroupFamily) :
    ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => addCiphertexts F pk ct₁ ct₂)
      encAddCiphertextsInput encBits := by
  have hp := ComputableInPolyTime.id' (encIn := encAddCiphertextsInput)
  exact F.computableInPolyTime_add_comp (computableInPolyTime_pkDesc F hp.fst')
    hp.snd'.fst' hp.snd'.snd'

/-- `addTargetCiphertexts F` is computable in polynomial time. -/
theorem computableInPolyTime_addTargetCiphertexts (F : GroupFamily) :
    ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => addTargetCiphertexts F pk ct₁ ct₂)
      encAddCiphertextsInput encBits := by
  have hp := ComputableInPolyTime.id' (encIn := encAddCiphertextsInput)
  exact F.computableInPolyTime_addT_comp (computableInPolyTime_pkDesc F hp.fst')
    hp.snd'.fst' hp.snd'.snd'

/-- `mulCiphertexts F` is uniformly strict PPT. -/
theorem isPPTOn_mulCiphertexts (F : GroupFamily) :
    IsPPTOn encMulCiphertextsInput encBits
      (fun ⟨n, pk, ct₁, ct₂⟩ => mulCiphertexts F n pk ct₁ ct₂) := by
  refine isPPTOn_bind_pkMod F (encα := encProd encBits encBits) (post := fun x r =>
    let d := pkDesc F x.2.1
    F.addT (d, F.pairEncoded (d, x.2.2.1, x.2.2.2),
      F.smulT (d, r, F.pairEncoded (d, F.G.encode d (F.G.generator d), pkH x.2.1)))) ?_
  have hf := ComputableInPolyTime.fst encMulCiphertextsInput encNat
  have hr := ComputableInPolyTime.snd encMulCiphertextsInput encNat
  have hpk := hf.snd'.fst'
  have hd' := computableInPolyTime_pkDesc F hpk
  have hhT := F.computableInPolyTime_pairEncoded_comp hd'
    (F.G.computableInPolyTime_encode_generator hd') (computableInPolyTime_pkH hpk)
  have hpair := F.computableInPolyTime_pairEncoded_comp hd' hf.snd'.snd'.fst' hf.snd'.snd'.snd'
  exact F.computableInPolyTime_addT_comp hd' hpair (F.computableInPolyTime_smulT_comp hd' hr hhT)

/-! ### Correctness and homomorphisms -/

/-- Key pairs in the support of `keyGen F gen n` come from a key descriptor `kd` and an exponent
`a` via `kd.toParams a`. -/
theorem exists_of_mem_support_keyGen {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support) :
    ∃ (kd : KeyDesc F) (a : ZMod (F.G.order kd.pub)),
      keys = (encPK F (kd.pub, F.G.encode kd.pub (kd.toParams a).h), encKeyDesc F kd) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨kd, _, a, _, rfl⟩ := hkeys
  refine ⟨kd, (a : ZMod (F.G.order kd.pub)), ?_⟩
  simp only [F.G.smul_encode, Params.h, KeyDesc.toParams, Nat.cast_mul]

/-- Ciphertexts in the support of `encrypt F n (encPK F (d, F.G.encode d h)) m` are encodings of
`m • g + r • h`. -/
theorem exists_of_mem_support_encrypt {F : GroupFamily} {n : ℕ} {d : F.G.Desc}
    {h : F.G.Carrier d} {m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt F n (encPK F (d, F.G.encode d h)) m)).support) :
    ∃ r : ZMod (F.G.order d),
      ct = F.G.encode d ((m : ZMod (F.G.order d)) • F.G.generator d + r • h) := by
  simp only [encrypt, pkDesc_encPK, pkH_encPK, encode_generator_pkDesc_encPK, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  exact ⟨(r : ZMod (F.G.order d)), by simp only [F.G.smul_encode, F.G.add_encode]⟩

/-- `dlogWord` on encoded elements equals `BGN.dlog`. -/
private theorem dlogWord_encode (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ)
    (base c : F.G.Carrier d) :
    dlogWord F d q₁ q₂ (F.G.encode d base) (F.G.encode d c) =
      dlog (n := F.G.order d) q₁ q₂ base c := by
  simp only [dlogWord, dlog, F.G.smul_encode, (F.G.encode_injective d).eq_iff]

/-- `dlogTWord` on encoded target elements equals `BGN.dlog`. -/
private theorem dlogTWord_encodeT (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ)
    (base c : F.CarrierT d) :
    dlogTWord F d q₁ q₂ (F.encodeT d base) (F.encodeT d c) =
      dlog (n := F.G.order d) q₁ q₂ base c := by
  simp only [dlogTWord, dlog, F.smulT_encode, (F.encodeT_injective d).eq_iff]

private theorem decrypt_encKeyDesc (F : GroupFamily) (kd : KeyDesc F) (ct : List Bool) :
    decrypt F (encKeyDesc F kd) ct = (decryptDesc F kd ct).map Fin.val := by
  dsimp only [decrypt, decryptDesc]
  rw [decodeKeyTriple_encKeyDesc]
  rfl

private theorem decryptT_encKeyDesc (F : GroupFamily) (kd : KeyDesc F) (ctT : List Bool) :
    decryptT F (encKeyDesc F kd) ctT = (decryptTDesc F kd ctT).map Fin.val := by
  dsimp only [decryptT, decryptTDesc]
  rw [decodeKeyTriple_encKeyDesc]
  rfl

/-- **Correctness of word-level BGN encryption**: for every key pair in the support of `keyGen`,
every message `m`, and every ciphertext `ct` in the support of `encrypt F n keys.1 m`, decryption
returns `some (m % q₂)` (and `some m` when `m < q₂`). -/
theorem decrypt_encrypt {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m : ℕ} {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt F n keys.1 m)).support) :
    ∃ kd : KeyDesc F, keys.2 = encKeyDesc F kd ∧ decrypt F keys.2 ct = some (m % kd.q₂) := by
  obtain ⟨kd, a, hk⟩ := exists_of_mem_support_keyGen hkeys
  rw [hk] at hct ⊢
  obtain ⟨r, rfl⟩ := exists_of_mem_support_encrypt hct
  refine ⟨kd, rfl, ?_⟩
  rw [decrypt_encKeyDesc, decryptDesc, dlogWord_encode]
  exact (kd.toParams a).decrypt_enc (F.G.smul_generator_injective kd.pub) m r

/-- **Additive homomorphism of word-level BGN encryption**: adding two ciphertexts of `m₁` and
`m₂` via `addCiphertexts` yields a ciphertext that decrypts to `(m₁ + m₂) % q₂`. -/
theorem decrypt_addCiphertexts {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt F n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt F n keys.1 m₂)).support) :
    ∃ kd : KeyDesc F, keys.2 = encKeyDesc F kd ∧
      decrypt F keys.2 (addCiphertexts F keys.1 ct₁ ct₂) = some ((m₁ + m₂) % kd.q₂) := by
  obtain ⟨kd, a, hk⟩ := exists_of_mem_support_keyGen hkeys
  rw [hk] at hct₁ hct₂ ⊢
  obtain ⟨r₁, rfl⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, rfl⟩ := exists_of_mem_support_encrypt hct₂
  refine ⟨kd, rfl, ?_⟩
  simp only [addCiphertexts, pkDesc_encPK, F.G.add_encode, decrypt_encKeyDesc, decryptDesc,
    dlogWord_encode]
  have hsum : ((m₁ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₁ • (kd.toParams a).h) +
      ((m₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₂ • (kd.toParams a).h) =
      (kd.toParams a).enc ((m₁ + m₂ : ℕ) : ZMod (F.G.order kd.pub)) (r₁ + r₂) := by
    rw [Nat.cast_add]
    exact (kd.toParams a).enc_add m₁ r₁ m₂ r₂
  rw [hsum]
  exact (kd.toParams a).decrypt_enc (F.G.smul_generator_injective kd.pub) (m₁ + m₂) (r₁ + r₂)

/-- **Multiplicative homomorphism of word-level BGN encryption**: any target ciphertext in the
support of `mulCiphertexts F n keys.1 ct₁ ct₂` decrypts to `(m₁ * m₂) % q₂`. -/
theorem decryptT_mulCiphertexts {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ ctProd : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt F n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt F n keys.1 m₂)).support)
    (hprod : ctProd ∈ (ProbComp.eval (mulCiphertexts F n keys.1 ct₁ ct₂)).support) :
    ∃ kd : KeyDesc F, keys.2 = encKeyDesc F kd ∧
      decryptT F keys.2 ctProd = some ((m₁ * m₂) % kd.q₂) := by
  obtain ⟨kd, a, hk⟩ := exists_of_mem_support_keyGen hkeys
  rw [hk] at hct₁ hct₂ hprod ⊢
  obtain ⟨r₁, rfl⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, rfl⟩ := exists_of_mem_support_encrypt hct₂
  simp only [mulCiphertexts, pkDesc_encPK, pkH_encPK, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hprod
  obtain ⟨r, _, rfl⟩ := hprod
  refine ⟨kd, rfl, ?_⟩
  simp only [encode_generator_pkDesc_encPK, F.pairEncoded_encode, F.smulT_encode,
    F.addT_encode, decryptT_encKeyDesc, decryptTDesc, dlogTWord_encodeT]
  have hmul : F.pair kd.pub
      ((m₁ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₁ • (kd.toParams a).h)
      ((m₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₂ • (kd.toParams a).h) +
      (r : ZMod (F.G.order kd.pub)) • F.pair kd.pub (F.G.generator kd.pub) (kd.toParams a).h =
      (kd.toParams a).mul ((kd.toParams a).enc m₁ r₁) ((kd.toParams a).enc m₂ r₂) r := rfl
  rw [hmul]
  have hgT : Function.Injective fun x : ZMod (F.G.order kd.pub) => x • (kd.toParams a).gT := by
    simpa only [Params.gT, KeyDesc.toParams, F.pair_generator] using
      F.smul_generatorT_injective kd.pub
  simpa only [Params.decryptT, Params.gT, KeyDesc.toParams, F.pair_generator] using
    (kd.toParams a).decryptT_mul_enc_enc hgT m₁ m₂ r₁ r₂ r

/-! ### Subgroup Decision reduction and IND-CPA security -/

/-- Direct uniform strict-PPT Subgroup Decision distinguisher constructed from an IND-CPA
adversary `adversary`, admissibility predicate `valid`, and challenge bit `bit`. -/
@[expose] noncomputable def sdDistinguisher (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool)
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) : SubgroupDecisionDistinguisher F :=
  fun n d x => do
    let pk := encPK F (d, F.G.encode d x)
    let choice ← adversary.choose n pk
    if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
      let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
      let ct ← encrypt F n pk m
      adversary.guess n (Encryption.ChoiceOut.state choice) ct
    else
      return false

/-- `sdDistinguisher` is uniform strict PPT whenever `valid` is computable in polynomial time
and `adversary` is uniform strict PPT over `encNat`. -/
theorem isPPT_sdDistinguisher {F : GroupFamily}
    {valid : ℕ → List Bool → ℕ → ℕ → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encNat) encBool)
    {adversary : Encryption.AdversaryOf ℕ} (hA : adversary.IsPPT encNat) (bit : Bool) :
    (sdDistinguisher F valid adversary bit).IsPPT := by
  unfold SubgroupDecisionDistinguisher.IsPPT sdDistinguisher
  have hid : ComputableInPolyTime id (encSubgroupDecisionInput F) (encSubgroupDecisionInput F) :=
    ComputableInPolyTime.id'
  have hn := encSubgroupDecisionInput_secParam_polyTime F hid
  have hd := encSubgroupDecisionInput_groupParameters_polyTime F hid
  have hx := encSubgroupDecisionInput_challenge_polyTime F hid
  have hpk : ComputableInPolyTime
      (fun a : SubgroupDecisionInput F => encPK F (a.groupParameters, F.G.encode _ a.challenge))
      (encSubgroupDecisionInput F) encBits :=
    (hd.prod hx).encoding_comp
  have hchoose := IsPPTOn.preprocess hA.choose.on (hn.prod hpk)
  refine hchoose.bind_with ?_
  let B := encProd (encSubgroupDecisionInput F) (Encryption.encChoiceOut encNat)
  have hf := ComputableInPolyTime.fst (encSubgroupDecisionInput F) (Encryption.encChoiceOut encNat)
  have hc := ComputableInPolyTime.snd (encSubgroupDecisionInput F) (Encryption.encChoiceOut encNat)
  have hn' := hn.comp hf
  have hpk' := hpk.comp hf
  have hm₀ := hc.fst'.fst'
  have hm₁ := hc.fst'.snd'
  have hm : ComputableInPolyTime
      (fun p : SubgroupDecisionInput F × Encryption.ChoiceOut ℕ =>
        if bit then p.2.1.2 else p.2.1.1) B encNat := by
    cases bit
    · exact hm₀
    · exact hm₁
  have hval : ComputableInPolyTime
      (fun p : SubgroupDecisionInput F × Encryption.ChoiceOut ℕ =>
        valid p.1.secParam (encPK F (p.1.groupParameters, F.G.encode _ p.1.challenge))
          (Encryption.ChoiceOut.msg₀ p.2) (Encryption.ChoiceOut.msg₁ p.2)) B encBool :=
    hvalid.comp (hn'.prod (hpk'.prod (hm₀.prod hm₁)))
  have henc := (isPPTOn_encrypt F).preprocess (hn'.prod (hpk'.prod hm))
  have hguess : IsPPTOn B encBool
      (fun p => do
        let ct ← encrypt F p.1.secParam
          (encPK F (p.1.groupParameters, F.G.encode _ p.1.challenge))
          (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)
        adversary.guess p.1.secParam (Encryption.ChoiceOut.state p.2) ct) :=
    henc.bind_with (hA.guess.preprocess ((hn'.comp (ComputableInPolyTime.fst B encBits)).prod
      ((hc.snd'.comp (ComputableInPolyTime.fst B encBits)).prod
        (ComputableInPolyTime.snd B encBits))))
  exact hguess.cond hval (ComputableInPolyTime.const false).isPPTOn

private theorem advantage_sampleModNat_zmod_le (n M : ℕ) [NeZero M] (k : ZMod M → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).bind
        fun a => k (a : ZMod M))
      ((PMF.uniformOfFintype (ZMod M)).bind k) ≤ 1 / 2 ^ n := by
  have h1 := Game.advantage_bind_sampleModNat_fin_le
    (n + (encNat M).length) M (fun a => k (a : ZMod M))
  rw [Probability.PMF.uniformOfFintype_fin_bind M (fun x : ℕ => k (x : ZMod M))] at h1
  simp only [ZMod.natCast_zmod_val] at h1
  refine h1.trans ?_
  rw [encNat_apply, Nat.size_eq_bits_len, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, pow_add, mul_comm ((2 : ℝ≥0) ^ n)]
  gcongr
  exact_mod_cast (Nat.lt_size_self M).le

private theorem advantage_gameOn_sdSubgroupExperiment_le (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (kd : KeyDesc F)
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (F.G.order kd.pub)).length)
          (F.G.order kd.pub))).bind fun a =>
        let hWord := F.G.smul (kd.pub, a * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))
        let pk := encPK F (kd.pub, hWord)
        ProbComp.eval (do
          let choice ← adversary.choose n pk
          if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
            let m := if bit then Encryption.ChoiceOut.msg₁ choice
              else Encryption.ChoiceOut.msg₀ choice
            let ct ← encrypt F n pk m
            adversary.guess n (Encryption.ChoiceOut.state choice) ct
          else return false))
      (ProbComp.eval (sdSubgroupExperiment F kd
        (sdDistinguisher F valid adversary bit n kd.pub))) ≤ 1 / 2 ^ n := by
  rw [eval_sdSubgroupExperiment_eq_zmod_order]
  let K : ZMod (F.G.order kd.pub) → Game := fun a =>
    let pk := encPK F (kd.pub,
      F.G.encode kd.pub ((a * (kd.q₂ : ZMod (F.G.order kd.pub))) • F.G.generator kd.pub))
    ProbComp.eval (do
      let choice ← adversary.choose n pk
      if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
        let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
        let ct ← encrypt F n pk m
        adversary.guess n (Encryption.ChoiceOut.state choice) ct
      else return false)
  have h1 : (fun a : ℕ =>
      let hWord := F.G.smul (kd.pub, a * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))
      let pk := encPK F (kd.pub, hWord)
      ProbComp.eval (do
        let choice ← adversary.choose n pk
        if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
          let m := if bit then Encryption.ChoiceOut.msg₁ choice
            else Encryption.ChoiceOut.msg₀ choice
          let ct ← encrypt F n pk m
          adversary.guess n (Encryption.ChoiceOut.state choice) ct
        else return false)) = fun a : ℕ => K (a : ZMod (F.G.order kd.pub)) := by
    funext a
    simp only [K, F.G.smul_encode, Nat.cast_mul]
  rw [h1]
  exact advantage_sampleModNat_zmod_le n (F.G.order kd.pub) K

/-- **Hop 1**: replacing `keyGen`'s `sampleModNat` draw for `a` by the exact uniform subgroup
challenge of `sdSubgroupGame` changes the advantage by at most `1 / 2 ^ n`. -/
theorem advantage_gameOn_sdSubgroupGame_le (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn valid (keyGen F gen) (encrypt F) adversary bit n))
      (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
        (sdDistinguisher F valid adversary bit) n) ≤ 1 / 2 ^ n := by
  simp only [Encryption.gameOn, keyGen, sdSubgroupGame, Game.withSetup, ProbComp.eval_bind,
    PMF.bind_bind]
  refine Game.advantage_bind_le_of_support _ _ _ fun kd _ => ?_
  have h := advantage_gameOn_sdSubgroupExperiment_le F valid kd adversary bit n
  simp only [ProbComp.eval_bind] at h
  simpa only [ProbComp.eval_pure, PMF.pure_bind] using h

/-- Ideal full-group game in which `u` is a uniform unit modulo `F.G.order kd.pub` and the
challenge ciphertext is an independent uniform group element `s • g`. -/
private noncomputable def idealFullGame (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun kd =>
    (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))ˣ).bind fun u =>
      let pk := encPK F (kd.pub, F.G.encode kd.pub
        ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))
      (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
        if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
          (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun s =>
            ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice)
              (F.G.encode kd.pub (s • F.G.generator kd.pub)))
        else
          PMF.pure false

private noncomputable def unitFullGame (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun kd =>
    (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))ˣ).bind fun u =>
      ProbComp.eval (sdDistinguisher F valid adversary bit n kd.pub
        ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))

private theorem advantage_sdFullGame_unitFullGame_le (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Game.advantage
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F valid adversary bit) n)
      (unitFullGame F valid gen adversary bit n) ≤ 4 / 2 ^ n := by
  simp only [sdFullGame, unitFullGame, Game.withSetup, sdFullExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine Game.advantage_bind_le_of_support _ _ _ fun kd hkd => ?_
  have ⟨hq₁, hq₂⟩ := hsize kd hkd
  have hlt := sub_totient_div_lt kd.prime_q₁ kd.prime_q₂ kd.q₁_ne_q₂ hq₁ hq₂
  rw [kd.mul_eq] at hlt
  exact (Game.advantage_bind_units_le (F.G.order kd.pub) _).trans hlt.le

private theorem unit_affine_relabel {M : ℕ} [NeZero M] (m : ZMod M) (u : (ZMod M)ˣ)
    {α : Type*} (f : ZMod M → PMF α) :
    ((PMF.uniformOfFintype (ZMod M)).bind fun r => f (m + r * (u : ZMod M))) =
      (PMF.uniformOfFintype (ZMod M)).bind f := by
  let e : ZMod M ≃ ZMod M :=
    { toFun := fun r => m + r * (u : ZMod M)
      invFun := fun s => (s - m) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)
      left_inv := fun r => by simp [mul_assoc]
      right_inv := fun s => by simp [mul_assoc] }
  exact PMF.uniformOfFintype_bind_equiv e f

private theorem advantage_unitFullGame_idealFullGame_le (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ) :
    Game.advantage
      (unitFullGame F valid gen adversary bit n)
      (idealFullGame F valid gen adversary n) ≤ 1 / 2 ^ n := by
  simp only [unitFullGame, idealFullGame]
  refine Game.advantage_bind_le_of_support _ _ _ fun kd _ => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun u => ?_
  simp only [sdDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure, apply_ite ProbComp.eval]
  refine Game.advantage_bind_le_nnreal _ _ _ fun choice => ?_
  by_cases hv : valid n
      (encPK F (kd.pub, F.G.encode kd.pub ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub)))
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte, encrypt, pkDesc_encPK, pkH_encPK, encode_generator_pkDesc_encPK,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    let m : ZMod (F.G.order kd.pub) :=
      ((if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice : ℕ) :
        ZMod (F.G.order kd.pub))
    let K : ZMod (F.G.order kd.pub) → Game := fun s =>
      ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice)
        (F.G.encode kd.pub (s • F.G.generator kd.pub)))
    have hrelabel :
        (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind (fun r => K (m + r * u)) =
          (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind K :=
      unit_affine_relabel m u K
    rw [← hrelabel]
    have hcongr : (fun r : ℕ =>
        ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice)
          (F.G.add (kd.pub, F.G.smul (kd.pub, if bit then Encryption.ChoiceOut.msg₁ choice
            else Encryption.ChoiceOut.msg₀ choice, F.G.encode kd.pub (F.G.generator kd.pub)),
            F.G.smul (kd.pub, r, F.G.encode kd.pub
              ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub)))))) =
        fun r : ℕ => K (m + (r : ZMod (F.G.order kd.pub)) * u) := by
      funext r
      simp only [K, m, F.G.smul_encode, F.G.add_encode, smul_smul, ← add_smul]
    rw [hcongr]
    exact advantage_sampleModNat_zmod_le n (F.G.order kd.pub) (fun r => K (m + r * u))
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

/-- **Hop 3**: in the full-group world, the distinguishing advantage between `bit = false` and
`bit = true` is at most `10 / 2 ^ n` when both prime factors have at least `n` bits. -/
theorem advantage_sdFullGame_false_true_le (F : GroupFamily)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Game.advantage
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F valid adversary false) n)
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F valid adversary true) n) ≤
      10 / 2 ^ n := by
  have hbit (b : Bool) : Game.advantage
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F valid adversary b) n)
      (idealFullGame F valid gen adversary n) ≤ 5 / 2 ^ n := by
    refine (Game.advantage_triangle _ (unitFullGame F valid gen adversary b n) _).trans ?_
    have h1 := advantage_sdFullGame_unitFullGame_le F valid gen adversary b n hsize
    have h2 := advantage_unitFullGame_idealFullGame_le F valid gen adversary b n
    calc _ ≤ (4 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n := add_le_add h1 h2
      _ = 5 / 2 ^ n := by ring
  refine (Game.advantage_triangle _ (idealFullGame F valid gen adversary n) _).trans ?_
  calc _ ≤ (5 : ℝ≥0) / 2 ^ n + 5 / 2 ^ n :=
        add_le_add (hbit false) ((Game.advantage_comm _ _).trans_le (hbit true))
    _ = 10 / 2 ^ n := by ring

/-- **Quantitative IND-CPA bound for BGN encryption**: when every descriptor in `(gen n).support`
has primes of at least `n` bits, the IND-CPA advantage of `adversary` is at most the sum of the two
Subgroup Decision advantages of `sdDistinguisher` plus `12 / 2 ^ n`. -/
theorem advantage_gameOn_le (F : GroupFamily) (valid : ℕ → List Bool → ℕ → ℕ → Bool)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.advantage (Encryption.gameOn valid (keyGen F gen) (encrypt F) adversary) n ≤
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary false) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary false) n) +
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary true) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary true) n) + 12 / 2 ^ n := by
  have h1 := advantage_gameOn_sdSubgroupGame_le F valid gen adversary false n
  have h2 := advantage_sdFullGame_false_true_le F valid gen adversary n hsize
  have h3 := advantage_gameOn_sdSubgroupGame_le F valid gen adversary true n
  have hmid : Game.advantage
      (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
        (sdDistinguisher F valid adversary false) n)
      (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
        (sdDistinguisher F valid adversary true) n) ≤
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary false) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary false) n) + 10 / 2 ^ n +
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary true) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F valid adversary true) n) := by
    game_trans
      [sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F valid adversary false) n,
       sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F valid adversary true) n]
      using [le_rfl, h2, le_rfl]
  have hbound :
      Encryption.advantage (Encryption.gameOn valid (keyGen F gen) (encrypt F) adversary) n ≤
      1 / 2 ^ n +
        (Game.advantage
          (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
            (sdDistinguisher F valid adversary false) n)
          (sdFullGame F (fun k => ProbComp.eval (gen k))
            (sdDistinguisher F valid adversary false) n) +
        10 / 2 ^ n +
        Game.advantage
          (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
            (sdDistinguisher F valid adversary true) n)
          (sdFullGame F (fun k => ProbComp.eval (gen k))
            (sdDistinguisher F valid adversary true) n)) +
      1 / 2 ^ n := by
    game_trans
      [sdSubgroupGame F (fun k => ProbComp.eval (gen k))
        (sdDistinguisher F valid adversary false) n,
       sdSubgroupGame F (fun k => ProbComp.eval (gen k))
        (sdDistinguisher F valid adversary true) n]
      using [h1, hmid, h3]
  calc _ ≤ _ := hbound
    _ = _ := by ring

/-- Step toward Boneh–Goh–Nissim semantic security under subgroup decision: for any
polynomial-time admissibility predicate `valid`, the word-level BGN encryption scheme
`(keyGen F gen, encrypt F)` satisfies `Encryption.INDCPAOn valid encNat` under
`SubgroupDecisionHard` whenever both prime factors eventually have at least `n` bits. -/
theorem SubgroupDecisionHard.indcpaOn {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    {valid : ℕ → List Bool → ℕ → ℕ → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encNat) encBool)
    (hsd : SubgroupDecisionHard F (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.INDCPAOn valid encNat (keyGen F gen) (encrypt F) := by
  intro adversary hA
  have h0 := hsd (sdDistinguisher F valid adversary false)
    (isPPT_sdDistinguisher hvalid hA false)
  have h1 := hsd (sdDistinguisher F valid adversary true)
    (isPPT_sdDistinguisher hvalid hA true)
  negligible eventually by
    filter_upwards [hsize] with n hn
    exact advantage_gameOn_le F valid gen adversary n hn

/-- Step toward Boneh–Goh–Nissim semantic security under subgroup decision: the word-level BGN
encryption scheme satisfies `Encryption.INDCPAOn (validMessages F) encNat` under
`SubgroupDecisionHard` when both prime factors eventually have at least `n` bits. -/
theorem SubgroupDecisionHard.indcpaOn_validMessages {F : GroupFamily}
    {gen : ℕ → ProbComp (KeyDesc F)}
    (hsd : SubgroupDecisionHard F (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.INDCPAOn (validMessages F) encNat (keyGen F gen) (encrypt F) :=
  SubgroupDecisionHard.indcpaOn (computableInPolyTime_validMessages F) hsd hsize

/-- Step toward Boneh–Goh–Nissim semantic security under subgroup decision: the word-level BGN
encryption scheme satisfies unrestricted `Encryption.INDCPAOf encNat` under `SubgroupDecisionHard`
when both prime factors eventually have at least `n` bits. -/
theorem SubgroupDecisionHard.indcpaOf {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    (hsd : SubgroupDecisionHard F (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.INDCPAOf encNat (keyGen F gen) (encrypt F) :=
  SubgroupDecisionHard.indcpaOn (ComputableInPolyTime.const true) hsd hsize

end Cslib.Crypto.BGN
