/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ChameleonHash
public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle Sanitizable Signatures: Scheme, Chameleon Hash, and Correctness

Core definitions and exact correctness theorems for a salted random-oracle sanitizable signature
scheme inspired by Ateniese-Chou-de Medeiros-Tsudik (ESORICS 2005) and Brzuska et al. (PKC 2009)
in the `BF-ROM` and `AI-ROM`.

A message `m : SanitMsg FixMsg MutMsg` consists of an immutable part `m.fixed` (encoding fixed
blocks and the admissibility specification) and an admissible mutable part `m.mutable`. Given a
keyed signer trapdoor permutation family `fSig : SigPK -> Equiv R R` and a keyed
additive-homomorphic sanitizer trapdoor permutation family `fSan : SanPK -> AddEquiv R R` on a
finite additive abelian group `R`, a public salt `a : Salt`, and a domain-separated random oracle
`H : Salt x SanitRoQuery SanPK FixMsg MutMsg Nonce R -> R`:

* **Salted-RO Chameleon Hash (`saltedRoChameleonHash`)**: instantiates `Cslib.Crypto.ChameleonHash`
  directly with `hash pkSan u r = H (a, .cham u) + fSan pkSan r` and trapdoor collision finder
  `forge pkSan u r u' = (fSan pkSan).symm (H (a, .cham u) - H (a, .cham u') + fSan pkSan r)`.
* **Signing (`saltedSanitSignDet`, `saltedSanitSign`)**: samples uniform `x : Nonce` and `r : R`,
  computes commitment `tagCom = H (a, .com x)`, signer accountability tag
  `tag = H (a, .tag x m.fixed m.mutable)`, chameleon digest
  `h = H (a, .cham { fixed := m.fixed, tagCom, mutable := m.mutable, tag }) + fSan pkSan r`, and
  salted-FDH signature `fdhPreimage = (fSig pkSig).symm (H (a, .sig pkSan m.fixed tagCom h))`.
* **Sanitizing (`saltedSanitSanitDet`, `saltedSanitSanit`)**: verifies `(m, sig)`, samples a fresh
  uniform accountability tag `t' : R`, adapts `r'` via `saltedRoChameleonHash.forge` to replace
  `m.mutable` with any admissible `mMut' : MutMsg` while preserving `m.fixed`, `tagCom`, and
  `fdhPreimage`.
* **Verification (`saltedSanitVerify`)**: uses only forward maps `fwdSig` and `fwdSan`.
* **Accountability (`saltedSanitProof`, `saltedSanitJudge`)**: `Proof` locates the matching signer
  log entry and outputs `(x, origMutable, origTag, origRand)`; `Judge` verifies `sig`, a nontrivial
  chameleon collision with `(origMutable, origTag, origRand)`, commitment binding
  `H (a, .com x) = sig.tagCom`, signer-tag origin `H (a, .tag x m.fixed origMutable) = origTag`,
  and sanitized-tag mismatch `H (a, .tag x m.fixed m.mutable) != sig.tag`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.SanitMsg`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.BlockFixedPart`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.AdmissibleBlockMod`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.toSanitMsg`: structured and block-indexed messages with
  admissible mutable-block modifications.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.ChamInput`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.SanitRoQuery`: domain-separated RO query types.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedRoChameleonHash`: `ChameleonHash` instantiation.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.SanitSig`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.SanitProof`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.AccountabilityVerdict`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.SanitLogEntry`: signature, proof, verdict, and log
  records.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitSignDet`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitSign`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitSanitDet`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitSanit`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitProof`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitJudge`: scheme algorithms.

## Main results

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.toSanitMsg_fixed_eq_iff`: fixed-part equality
  characterizes admissible block-indexed modifications.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_signDet`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_sanitDet`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_sanitDet_signDet`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitVerify_sanit_admissibleBlockMod`: exact
  verification correctness for freshly signed and validly sanitized messages.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitJudge_signDet_eq_signer`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.saltedSanitJudge_sanitDet_eq_sanitizer`: exact
  accountability verdict correctness on unmodified and sanitized messages.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.eval_sanit_sign_eq_signFreshTag`: exact `PMF`
  trapdoor-elimination identity via `ChameleonHash.eval_forge_pair_eq`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability
open scoped Probability

/-! ### Message Structure and Block-Level Admissibility -/

/-- A structured sanitizable message split into its immutable part `fixed` (binding fixed blocks
and the admissibility policy) and its admissible mutable part `mutable`. -/
public structure SanitMsg (FixMsg MutMsg : Type) where
  /-- Immutable portion of the message (fixed blocks and admissibility policy). -/
  fixed : FixMsg
  /-- Admissible mutable portion of the message. -/
  mutable : MutMsg
  deriving DecidableEq

/-- Equivalence between `SanitMsg FixMsg MutMsg` and `FixMsg x MutMsg`. -/
@[expose] public def sanitMsgEquiv (FixMsg MutMsg : Type) :
    SanitMsg FixMsg MutMsg ≃ FixMsg × MutMsg where
  toFun m := (m.fixed, m.mutable)
  invFun | (f, mu) => ⟨f, mu⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance instFintypeSanitMsg {FixMsg MutMsg : Type} [Fintype FixMsg] [Fintype MutMsg] :
    Fintype (SanitMsg FixMsg MutMsg) :=
  Fintype.ofEquiv (FixMsg × MutMsg) (sanitMsgEquiv FixMsg MutMsg).symm

/-- Fixed part of a block-indexed message: binds the admissibility subset `adm` and every
inadmissible block `i not in adm`. -/
public structure BlockFixedPart (BlockIdx Block : Type) where
  /-- Subset of block indices permitted to be modified by the sanitizer. -/
  adm : Finset BlockIdx
  /-- Map recording `some (m i)` on inadmissible indices `i not in adm` and `none` on `i in adm`.
  -/
  fixedBlocks : BlockIdx → Option Block

/-- Block-level admissibility predicate: `m'` agrees with `m` on every inadmissible block
`i not in adm`. -/
@[expose] public def AdmissibleBlockMod {BlockIdx Block : Type} (adm : Finset BlockIdx)
    (m m' : BlockIdx → Block) : Prop :=
  ∀ i, i ∉ adm → m' i = m i

/-- Extract the fixed part `(adm, fixedBlocks)` of a block-indexed message `m`. -/
@[expose] public def blockFixedPart {BlockIdx Block : Type} [DecidableEq BlockIdx]
    (adm : Finset BlockIdx) (m : BlockIdx → Block) : BlockFixedPart BlockIdx Block :=
  ⟨adm, fun i => if i ∈ adm then none else some (m i)⟩

/-- Extract the mutable projection of a block-indexed message `m` on `adm`. -/
@[expose] public def blockMutPart {BlockIdx Block : Type} [DecidableEq BlockIdx]
    (adm : Finset BlockIdx) (m : BlockIdx → Block) : BlockIdx → Option Block :=
  fun i => if i ∈ adm then some (m i) else none

/-- Embed a block-indexed message `m` with admissibility set `adm` into `SanitMsg`. -/
@[expose] public def toSanitMsg {BlockIdx Block : Type} [DecidableEq BlockIdx]
    (adm : Finset BlockIdx) (m : BlockIdx → Block) :
    SanitMsg (BlockFixedPart BlockIdx Block) (BlockIdx → Option Block) :=
  ⟨blockFixedPart adm m, blockMutPart adm m⟩

/-- Two block-indexed messages share the same fixed part iff they carry the same admissibility set
and differ only on admissible blocks (`AdmissibleBlockMod`). -/
public theorem toSanitMsg_fixed_eq_iff {BlockIdx Block : Type} [DecidableEq BlockIdx]
    (adm adm' : Finset BlockIdx) (m m' : BlockIdx → Block) :
    (toSanitMsg adm' m').fixed = (toSanitMsg adm m).fixed ↔
      adm' = adm ∧ AdmissibleBlockMod adm m m' := by
  constructor
  · intro h
    have hadm : adm' = adm := congrArg BlockFixedPart.adm h
    subst hadm
    refine ⟨rfl, fun i hi => ?_⟩
    have hfun := congrFun (congrArg BlockFixedPart.fixedBlocks h) i
    simpa only [toSanitMsg, blockFixedPart, hi, ↓reduceIte, Option.some.injEq] using hfun
  · rintro ⟨rfl, hmod⟩
    simp only [toSanitMsg, blockFixedPart, BlockFixedPart.mk.injEq, true_and]
    funext i
    by_cases hi : i ∈ adm'
    · simp [hi]
    · simp [hi, hmod i hi]

/-- `toSanitMsg adm` is injective on block-indexed messages. -/
public theorem toSanitMsg_injective {BlockIdx Block : Type} [DecidableEq BlockIdx]
    (adm : Finset BlockIdx) : Function.Injective (toSanitMsg (Block := Block) adm) := by
  intro m₁ m₂ h
  funext i
  by_cases hi : i ∈ adm
  · have hm := congrFun (congrArg SanitMsg.mutable h) i
    simpa only [toSanitMsg, blockMutPart, hi, ↓reduceIte, Option.some.injEq] using hm
  · have hf := congrFun (congrArg (BlockFixedPart.fixedBlocks ∘ SanitMsg.fixed) h) i
    simpa only [Function.comp_apply, toSanitMsg, blockFixedPart, hi, ↓reduceIte,
      Option.some.injEq] using hf

/-! ### Domain-Separated Random-Oracle Queries and Scheme Records -/

/-- Input tuple hashed by the salted random-oracle chameleon hash: binds `fixed`, `tagCom`,
`mutable`, and `tag`. -/
public structure ChamInput (FixMsg MutMsg R : Type) where
  /-- Immutable part of the signed message. -/
  fixed : FixMsg
  /-- Signer commitment `H (a, .com x)` to the per-signature nonce. -/
  tagCom : R
  /-- Mutable part of the signed message. -/
  mutable : MutMsg
  /-- Accountability tag (derived from `H (a, .tag ...)` by Sign, or uniform by Sanit). -/
  tag : R
  deriving DecidableEq

/-- Equivalence between `ChamInput FixMsg MutMsg R` and `FixMsg x R x MutMsg x R`. -/
@[expose] public def chamInputEquiv (FixMsg MutMsg R : Type) :
    ChamInput FixMsg MutMsg R ≃ FixMsg × R × MutMsg × R where
  toFun u := (u.fixed, u.tagCom, u.mutable, u.tag)
  invFun | (fm, tc, mm, t) => ⟨fm, tc, mm, t⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance instFintypeChamInput {FixMsg MutMsg R : Type}
    [Fintype FixMsg] [Fintype MutMsg] [Fintype R] : Fintype (ChamInput FixMsg MutMsg R) :=
  Fintype.ofEquiv (FixMsg × R × MutMsg × R) (chamInputEquiv FixMsg MutMsg R).symm

/-- Domain-separated query type for the salted random oracle `H : Salt x SanitRoQuery -> R`. -/
public inductive SanitRoQuery (SanPK FixMsg MutMsg Nonce R : Type) where
  /-- Full-domain hash query for the signer's FDH signature on
  `(pkSan, fixed, tagCom, chDigest)`. -/
  | sig (pkSan : SanPK) (fixed : FixMsg) (tagCom : R) (chDigest : R)
  /-- Chameleon-hash oracle query on `ChamInput`. -/
  | cham (input : ChamInput FixMsg MutMsg R)
  /-- Signer nonce-commitment query `H (a, .com x)`. -/
  | com (nonce : Nonce)
  /-- Signer accountability-tag query `H (a, .tag x fixed mutable)`. -/
  | tag (nonce : Nonce) (fixed : FixMsg) (mutable : MutMsg)
  deriving DecidableEq

/-- Equivalence between `SanitRoQuery` and a disjoint sum of finite product types. -/
@[expose] public def sanitRoQueryEquiv (SanPK FixMsg MutMsg Nonce R : Type) :
    SanitRoQuery SanPK FixMsg MutMsg Nonce R ≃
      (SanPK × FixMsg × R × R) ⊕ ChamInput FixMsg MutMsg R ⊕ Nonce ⊕ (Nonce × FixMsg × MutMsg) where
  toFun
    | .sig pkSan fm tc h => Sum.inl (pkSan, fm, tc, h)
    | .cham u => Sum.inr (Sum.inl u)
    | .com x => Sum.inr (Sum.inr (Sum.inl x))
    | .tag x fm mm => Sum.inr (Sum.inr (Sum.inr (x, fm, mm)))
  invFun
    | Sum.inl (pkSan, fm, tc, h) => .sig pkSan fm tc h
    | Sum.inr (Sum.inl u) => .cham u
    | Sum.inr (Sum.inr (Sum.inl x)) => .com x
    | Sum.inr (Sum.inr (Sum.inr (x, fm, mm))) => .tag x fm mm
  left_inv q := by cases q <;> rfl
  right_inv q := by rcases q with _ | _ | _ | _ <;> rfl

public instance instFintypeSanitRoQuery {SanPK FixMsg MutMsg Nonce R : Type}
    [Fintype SanPK] [Fintype FixMsg] [Fintype MutMsg] [Fintype Nonce] [Fintype R] :
    Fintype (SanitRoQuery SanPK FixMsg MutMsg Nonce R) :=
  Fintype.ofEquiv _ (sanitRoQueryEquiv SanPK FixMsg MutMsg Nonce R).symm

/-- A salted sanitizable signature carrying the public salt, signer nonce commitment `tagCom`,
accountability tag `tag`, chameleon randomness `rand`, and salted-FDH preimage `fdhPreimage`. -/
public structure SanitSig (Salt R : Type) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Commitment `H (a, .com x)` bound under the signer's FDH signature. -/
  tagCom : R
  /-- Accountability tag bound inside the chameleon hash. -/
  tag : R
  /-- Chameleon-hash randomness `r`. -/
  rand : R
  /-- Salted-FDH signature preimage `(fSig pkSig).symm (H (a, .sig pkSan fixed tagCom h))`. -/
  fdhPreimage : R
  deriving DecidableEq

/-- Accountability proof produced by the signer (`Proof`) to attribute a sanitized message to the
sanitizer. -/
public structure SanitProof (MutMsg Nonce R : Type) where
  /-- Per-signature secret nonce `x` opening `sig.tagCom = H (a, .com x)`. -/
  nonce : Nonce
  /-- Original mutable block signed by the signer. -/
  origMutable : MutMsg
  /-- Original accountability tag `H (a, .tag x fixed origMutable)` computed by the signer. -/
  origTag : R
  /-- Original chameleon randomness `r` used by the signer. -/
  origRand : R
  deriving DecidableEq

/-- Accountability attribution returned by `saltedSanitJudge`. -/
public inductive AccountabilityVerdict where
  /-- Signature attributed to the signer. -/
  | signer
  /-- Signature attributed to the sanitizer. -/
  | sanitizer
  deriving DecidableEq

/-- Signer log entry stored during signing so `saltedSanitProof` can answer accountability
disputes. -/
public structure SanitLogEntry (SanPK FixMsg MutMsg Nonce R : Type) where
  /-- Designated sanitizer public key for this signature. -/
  pkSan : SanPK
  /-- Originally signed message. -/
  msg : SanitMsg FixMsg MutMsg
  /-- Secret per-signature nonce `x`. -/
  nonce : Nonce
  /-- Nonce commitment `H (a, .com x)`. -/
  tagCom : R
  /-- Original accountability tag `H (a, .tag x msg.fixed msg.mutable)`. -/
  tag : R
  /-- Original chameleon randomness. -/
  rand : R
  /-- Chameleon digest `H (a, .cham { fixed, tagCom, mutable, tag }) + fSan pkSan rand`. -/
  chDigest : R
  deriving DecidableEq

/-! ### Salted Random-Oracle Chameleon Hash Instantiation -/

/-- Salted random-oracle chameleon hash instantiating `Cslib.Crypto.ChameleonHash` over any keyed
additive-homomorphic trapdoor permutation family `fSan : SanPK -> AddEquiv R R`:
`hash pkSan u r = H (a, .cham u) + fSan pkSan r` and
`forge pkSan u r u' = (fSan pkSan).symm (H (a, .cham u) - H (a, .cham u') + fSan pkSan r)`. -/
@[expose] public def saltedRoChameleonHash {SanPK Salt FixMsg MutMsg Nonce R : Type}
    [AddCommGroup R] (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) :
    ChameleonHash SanPK SanPK (ChamInput FixMsg MutMsg R) R R where
  hash pkSan u r := H (a, .cham u) + fSan pkSan r
  forge td u r u' := (fSan td).symm (H (a, .cham u) - H (a, .cham u') + fSan td r)
  ValidKey pkSan td := pkSan = td
  hash_forge := by
    intro pkSan td hvalid u r u'
    subst hvalid
    simp only [AddEquiv.apply_symm_apply]
    abel
  forge_self := by
    intro pkSan td hvalid u r
    subst hvalid
    simp only [sub_self, zero_add, AddEquiv.symm_apply_apply]
  forge_comp := by
    intro pkSan td hvalid u r u' u''
    subst hvalid
    simp only [AddEquiv.apply_symm_apply]
    congr 1
    abel

/-! ### Scheme Algorithms: Sign, Sanit, Verify, Proof, Judge -/

section Algorithms

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R : Type}

/-- Chameleon input extracted from a message `m` and signature `sig`. -/
@[expose] public def sigChamInput (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) :
    ChamInput FixMsg MutMsg R :=
  ⟨m.fixed, sig.tagCom, m.mutable, sig.tag⟩

/-- Deterministic salted sanitizable signing given coins `(x, r)`. -/
@[expose] public def saltedSanitSignDet [AddCommGroup R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (x : Nonce) (r : R) : SanitSig Salt R :=
  let tagCom := H (a, .com x)
  let tag := H (a, .tag x m.fixed m.mutable)
  let h := (saltedRoChameleonHash fSan H a).hash pkSan ⟨m.fixed, tagCom, m.mutable, tag⟩ r
  let pre := (fSig pkSig).symm (H (a, .sig pkSan m.fixed tagCom h))
  ⟨a, tagCom, tag, r, pre⟩

/-- Log entry recorded by the signer for `saltedSanitSignDet`. -/
@[expose] public def saltedSanitLogEntry [AddCommGroup R]
    (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (x : Nonce) (r : R) : SanitLogEntry SanPK FixMsg MutMsg Nonce R :=
  let tagCom := H (a, .com x)
  let tag := H (a, .tag x m.fixed m.mutable)
  let h := (saltedRoChameleonHash fSan H a).hash pkSan ⟨m.fixed, tagCom, m.mutable, tag⟩ r
  ⟨pkSan, m, x, tagCom, tag, r, h⟩

/-- Randomized salted sanitizable signing: samples uniform `x <- Nonce` and `r <- R` and returns
the signature paired with its signer log entry. -/
@[expose] public noncomputable def saltedSanitSign [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg) :
    ProbComp (SanitSig Salt R × SanitLogEntry SanPK FixMsg MutMsg Nonce R) := do
  let x ← $ᵗ Nonce
  let r ← $ᵗ R
  return (saltedSanitSignDet fSig fSan H pkSig pkSan a m x r,
    saltedSanitLogEntry fSan H pkSan a m x r)

/-- Deterministic sanitization given a fresh accountability tag `t' : R`: adapts `sig.rand` using
the sanitizer's chameleon trapdoor `fSan pkSan` to replace `m.mutable` with `mMut'` while leaving
`m.fixed`, `sig.tagCom`, and `sig.fdhPreimage` unchanged. -/
@[expose] public def saltedSanitSanitDet [AddCommGroup R]
    (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)
    (mMut' : MutMsg) (t' : R) : SanitSig Salt R :=
  let r' := (saltedRoChameleonHash fSan H a).forge pkSan
    (sigChamInput m sig) sig.rand ⟨m.fixed, sig.tagCom, mMut', t'⟩
  ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩

/-- Verification of a salted sanitizable signature using only the forward maps `fwdSig` and
`fwdSan`. -/
@[expose] public def saltedSanitVerify [Add R] [DecidableEq Salt] [DecidableEq R]
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) : Bool :=
  let h := H (a, .cham (sigChamInput m sig)) + fwdSan pkSan sig.rand
  decide (sig.salt = a ∧ fwdSig pkSig sig.fdhPreimage = H (a, .sig pkSan m.fixed sig.tagCom h))

/-- Randomized sanitization: verifies `sig` on `m`, samples a uniform tag `t' <- R`, and returns
`some (saltedSanitSanitDet ...)` when valid (or `none` on invalid input). -/
@[expose] public noncomputable def saltedSanitSanit [AddCommGroup R] [Fintype R]
    [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) (mMut' : MutMsg) : ProbComp (Option (SanitSig Salt R)) :=
  if saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig then do
    let t' ← $ᵗ R
    return some (saltedSanitSanitDet fSan H pkSan a m sig mMut' t')
  else
    return none

/-- Signer accountability `Proof` algorithm: searches `log` for a signing record matching
`(pkSan, m.fixed, sig.tagCom, chDigest)` and returns the opening proof
`(nonce, origMutable, origTag, origRand)`. -/
@[expose] public def saltedSanitProof [DecidableEq SanPK] [DecidableEq FixMsg] [DecidableEq R]
    (log : List (SanitLogEntry SanPK FixMsg MutMsg Nonce R))
    (pkSan : SanPK) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (chDigest : R) :
    Option (SanitProof MutMsg Nonce R) :=
  (log.find? fun e =>
    decide (e.pkSan = pkSan ∧ e.msg.fixed = m.fixed ∧ e.tagCom = sig.tagCom ∧
      e.chDigest = chDigest)).map fun e => ⟨e.nonce, e.msg.mutable, e.tag, e.rand⟩

/-- Public accountability `Judge` algorithm using only forward maps `fwdSig` and `fwdSan`. Returns
`.sanitizer` iff `sig` verifies on `m`, `proof = some p` exhibits a nontrivial chameleon collision
with `sigChamInput m sig`, opens `sig.tagCom = H (a, .com p.nonce)`, confirms
`H (a, .tag p.nonce m.fixed p.origMutable) = p.origTag`, and witnesses
`H (a, .tag p.nonce m.fixed m.mutable) != sig.tag`. -/
@[expose] public def saltedSanitJudge [Add R] [DecidableEq Salt] [DecidableEq MutMsg]
    [DecidableEq R] (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) (proof : Option (SanitProof MutMsg Nonce R)) :
    AccountabilityVerdict :=
  match proof with
  | none => .signer
  | some p =>
    let u0 : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩
    let u1 : ChamInput FixMsg MutMsg R := sigChamInput m sig
    let h0 := H (a, .cham u0) + fwdSan pkSan p.origRand
    let h1 := H (a, .cham u1) + fwdSan pkSan sig.rand
    if saltedSanitVerify fwdSig fwdSan H pkSig pkSan a m sig &&
        decide ((p.origMutable, p.origTag) ≠ (m.mutable, sig.tag) ∧
          h0 = h1 ∧ H (a, .com p.nonce) = sig.tagCom ∧
          H (a, .tag p.nonce m.fixed p.origMutable) = p.origTag ∧
          H (a, .tag p.nonce m.fixed m.mutable) ≠ sig.tag) then
      .sanitizer
    else
      .signer

/-! ### Exact Verification and Accountability Correctness -/

/-- **Exact Fresh-Signing Verification Correctness.** Every signature produced by
`saltedSanitSignDet` verifies with `true`. -/
@[simp] public theorem saltedSanitVerify_signDet [AddCommGroup R] [DecidableEq Salt]
    [DecidableEq R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (x : Nonce) (r : R) :
    saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m
      (saltedSanitSignDet fSig fSan H pkSig pkSan a m x r) = true := by
  simp [saltedSanitVerify, saltedSanitSignDet, sigChamInput, saltedRoChameleonHash]

/-- **Exact Sanitization Verification Correctness.** Sanitizing any verifying signature `(m, sig)`
to any admissible mutable block `mMut' : MutMsg` preserves `saltedSanitVerify = true`. -/
public theorem saltedSanitVerify_sanitDet [AddCommGroup R] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) (mMut' : MutMsg) (t' : R)
    (hver : saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig =
      true) :
    saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a
      ⟨m.fixed, mMut'⟩ (saltedSanitSanitDet fSan H pkSan a m sig mMut' t') = true := by
  have hforge := (saltedRoChameleonHash fSan H a).hash_forge (pk := pkSan) (sk := pkSan) rfl
    (sigChamInput m sig) sig.rand ⟨m.fixed, sig.tagCom, mMut', t'⟩
  unfold saltedSanitVerify at hver ⊢
  rw [decide_eq_true_eq] at hver ⊢
  exact ⟨rfl, hver.2.trans (congrArg (fun d => H (a, .sig pkSan m.fixed sig.tagCom d)) hforge.symm)⟩

/-- Composed correctness: freshly signing `m` and sanitizing to any `mMut'` verifies with `true`. -/
@[simp] public theorem saltedSanitVerify_sanitDet_signDet [AddCommGroup R] [DecidableEq Salt]
    [DecidableEq R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (x : Nonce) (r : R) (mMut' : MutMsg) (t' : R) :
    saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a
      ⟨m.fixed, mMut'⟩
      (saltedSanitSanitDet fSan H pkSan a m
        (saltedSanitSignDet fSig fSan H pkSig pkSan a m x r) mMut' t') = true :=
  saltedSanitVerify_sanitDet fSig fSan H pkSig pkSan a m _ mMut' t'
    (saltedSanitVerify_signDet fSig fSan H pkSig pkSan a m x r)

/-- **Block-Level Admissible Modification Correctness.** For any block-indexed message `m`,
admissibility set `adm`, and admissible modification `AdmissibleBlockMod adm m m'`, sanitizing a
verifying signature on `toSanitMsg adm m` to `blockMutPart adm m'` verifies on
`toSanitMsg adm m'`. -/
public theorem saltedSanitVerify_sanit_admissibleBlockMod {BlockIdx Block : Type}
    [DecidableEq BlockIdx] [AddCommGroup R] [DecidableEq Salt] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK (BlockFixedPart BlockIdx Block)
      (BlockIdx → Option Block) Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (adm : Finset BlockIdx)
    (m m' : BlockIdx → Block) (hmod : AdmissibleBlockMod adm m m')
    (sig : SanitSig Salt R) (t' : R)
    (hver : saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a
      (toSanitMsg adm m) sig = true) :
    saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a
      (toSanitMsg adm m')
      (saltedSanitSanitDet fSan H pkSan a (toSanitMsg adm m) sig
        (blockMutPart adm m') t') = true := by
  have hfix : (toSanitMsg adm m').fixed = (toSanitMsg adm m).fixed :=
    (toSanitMsg_fixed_eq_iff adm adm m m').mpr ⟨rfl, hmod⟩
  have hmsg : toSanitMsg adm m' = ⟨(toSanitMsg adm m).fixed, blockMutPart adm m'⟩ := by
    cases h : toSanitMsg adm m' with
    | mk f mu =>
      have hf : f = (toSanitMsg adm m).fixed := by
        simpa [h] using hfix
      have hmu : mu = blockMutPart adm m' := by
        simpa [toSanitMsg] using congrArg SanitMsg.mutable h.symm
      rw [hf, hmu]
  rw [hmsg]
  exact saltedSanitVerify_sanitDet fSig fSan H pkSig pkSan a (toSanitMsg adm m) sig
    (blockMutPart adm m') t' hver

/-- **Judge Correctness on Unmodified Signatures.** Running `saltedSanitJudge` on an unmodified
freshly signed message with the signer's own proof returns `.signer`. -/
public theorem saltedSanitJudge_signDet_eq_signer [AddCommGroup R] [DecidableEq Salt]
    [DecidableEq MutMsg] [DecidableEq R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (x : Nonce) (r : R) :
    let sig := saltedSanitSignDet fSig fSan H pkSig pkSan a m x r
    saltedSanitJudge (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m sig
      (some ⟨x, m.mutable, sig.tag, sig.rand⟩) = .signer := by
  simp [saltedSanitJudge, saltedSanitSignDet]

/-- **Judge Correctness on Sanitized Signatures.** When `Sanit` changes `m.mutable` to `mMut'` with
`t' != H (a, .tag x m.fixed mMut')` (which fails for only `1` of `|R|` tags), `saltedSanitProof` on
the signer's log and `saltedSanitJudge` attribute the sanitized signature to `.sanitizer`. -/
public theorem saltedSanitJudge_sanitDet_eq_sanitizer [AddCommGroup R] [DecidableEq SanPK]
    [DecidableEq FixMsg] [DecidableEq Salt] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (x : Nonce) (r : R) (mMut' : MutMsg) (t' : R)
    (hne : mMut' ≠ m.mutable) (ht' : H (a, .tag x m.fixed mMut') ≠ t') :
    let sig0 := saltedSanitSignDet fSig fSan H pkSig pkSan a m x r
    let entry := saltedSanitLogEntry fSan H pkSan a m x r
    let sig1 := saltedSanitSanitDet fSan H pkSan a m sig0 mMut' t'
    let m1 : SanitMsg FixMsg MutMsg := ⟨m.fixed, mMut'⟩
    let h1 := H (a, .cham (sigChamInput m1 sig1)) + fSan pkSan sig1.rand
    saltedSanitJudge (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m1 sig1
      (saltedSanitProof [entry] pkSan m1 sig1 h1) = .sanitizer := by
  intro sig0 entry sig1 m1 h1
  have hver := saltedSanitVerify_sanitDet_signDet fSig fSan H pkSig pkSan a m x r mMut' t'
  have hforge : h1 = entry.chDigest :=
    (saltedRoChameleonHash fSan H a).hash_forge (pk := pkSan) (sk := pkSan) rfl
      (sigChamInput m sig0) sig0.rand ⟨m.fixed, sig0.tagCom, mMut', t'⟩
  have hproof : saltedSanitProof [entry] pkSan m1 sig1 h1 =
      some ⟨x, m.mutable, sig0.tag, sig0.rand⟩ := by
    simp [saltedSanitProof, entry, saltedSanitLogEntry, sig0, sig1, m1, saltedSanitSignDet,
      saltedSanitSanitDet, hforge]
  rw [hproof, saltedSanitJudge]
  have hcond : (m.mutable, sig0.tag) ≠ (m1.mutable, sig1.tag) ∧
      H (a, .cham ⟨m1.fixed, sig1.tagCom, m.mutable, sig0.tag⟩) + fSan pkSan sig0.rand =
        H (a, .cham (sigChamInput m1 sig1)) + fSan pkSan sig1.rand ∧
      H (a, .com x) = sig1.tagCom ∧
      H (a, .tag x m1.fixed m.mutable) = sig0.tag ∧
      H (a, .tag x m1.fixed m1.mutable) ≠ sig1.tag :=
    ⟨fun h => hne (congrArg Prod.fst h).symm, hforge.symm, rfl, rfl, ht'⟩
  have hver' : saltedSanitVerify (fun pk => fSig pk) (fun pk => fSan pk) H pkSig pkSan a m1 sig1 =
      true := hver
  simp only [hver', Bool.true_and, decide_eq_true hcond, ↓reduceIte]

/-! ### Exact Chameleon-Trapdoor Elimination Identity for Transparency -/

/-- Fresh signing of `(mFix, mMut1)` with fixed nonce `x`, replacing the accountability tag by an
independent uniform `t' : R`. Used as the exact `PMF` normal form of `Sign(m0)` followed by
`Sanit(m0 -> m1)`. -/
@[expose] public noncomputable def saltedSanitFreshTag [AddCommGroup R] [Fintype R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (mFix : FixMsg) (mMut1 : MutMsg)
    (x : Nonce) : ProbComp (SanitSig Salt R) := do
  let t' ← $ᵗ R
  let r' ← $ᵗ R
  let tagCom := H (a, .com x)
  let h := H (a, .cham ⟨mFix, tagCom, mMut1, t'⟩) + fSan pkSan r'
  let pre := (fSig pkSig).symm (H (a, .sig pkSan mFix tagCom h))
  return ⟨a, tagCom, t', r', pre⟩

/-- **Exact Chameleon-Trapdoor Indistinguishability.** For every oracle table `H`, keys
`(pkSig, pkSan)`, salt `a`, fixed part `mFix`, mutable blocks `mMut0, mMut1`, and nonce `x`:
signing `(mFix, mMut0)` with uniform `r` and sanitizing to `mMut1` with uniform `t'` produces the
exact same `PMF` as `saltedSanitFreshTag` (directly applying `ChameleonHash.eval_forge_pair_eq`).
-/
public theorem eval_sanit_sign_eq_signFreshTag [AddCommGroup R] [Fintype R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (mFix : FixMsg) (mMut0 mMut1 : MutMsg)
    (x : Nonce) :
    ProbComp.eval (do
        let r ← $ᵗ R
        let t' ← $ᵗ R
        let sig0 := saltedSanitSignDet fSig fSan H pkSig pkSan a ⟨mFix, mMut0⟩ x r
        return saltedSanitSanitDet fSan H pkSan a ⟨mFix, mMut0⟩ sig0 mMut1 t') =
      ProbComp.eval (saltedSanitFreshTag fSig fSan H pkSig pkSan a mFix mMut1 x) := by
  let ch := saltedRoChameleonHash fSan H a
  let tagCom := H (a, .com x)
  let tag0 := H (a, .tag x mFix mMut0)
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, saltedSanitFreshTag]
  rw [PMF.bind_comm (PMF.uniformOfFintype R) (PMF.uniformOfFintype R)]
  refine congrArg (PMF.bind (PMF.uniformOfFintype R)) (funext fun t' => ?_)
  have hpair := ch.eval_forge_pair_eq (pk := pkSan) (sk := pkSan) rfl
    ⟨mFix, tagCom, mMut0, tag0⟩ ⟨mFix, tagCom, mMut1, t'⟩
  have hmap := congrArg
    (fun μ => μ.map fun p : R × R =>
      (⟨a, tagCom, t', p.2, (fSig pkSig).symm (H (a, .sig pkSan mFix tagCom p.1))⟩ :
        SanitSig Salt R))
    hpair
  simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    saltedSanitSignDet, saltedSanitSanitDet, sigChamInput, ch, saltedRoChameleonHash,
    tagCom, tag0] using hmap

end Algorithms

end Cslib.Crypto.AIROM.SaltedSanitizableSig
