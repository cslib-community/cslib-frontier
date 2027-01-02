/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.Interface
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level VOLE-IHAT Structures, Bundles, and Salted-UOV Forger Wrappers

Defines the word-level data structures (`WordRedeemInst`, `WordRedeemWitness`, `WordDef2Tuple`,
`WordRedeemReq`), uniform strict-PPT parameter/adversary/extractor bundles (`WordVoleIhatBundle`,
`WordRomDef2Adversary`, `WordVitHExtractor`, `WordVitHCandidateExtractor`), and the two word-level
salted-UOV forger wrappers (`def2SaltedForgerWord`, `def2SaltedForgerSharpWord`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.WordRedeemInst`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordRedeemWitness`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordDef2Tuple`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordRedeemReq`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.WordVoleIhatBundle`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordRomDef2Adversary`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordVitHExtractor`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordVitHCandidateExtractor`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.saltedForgerToWordQuery`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordSaltedForgerOut`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.encWordSaltedForgerOut`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForgerWord`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForgerSharpWord`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Cslib.OracleComp
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Bit-Width Normalization and Word Structures -/

/-- Normalize an arbitrary bit list `w` to exact length `k` by truncating or right-padding with
`false`, matching `encBitString k (BitString.ofList k w)` unconditionally. -/
def normalizeBits (k : ℕ) (w : List Bool) : List Bool :=
  w.take k ++ List.replicate (k - w.length) false

@[simp]
theorem normalizeBits_length (k : ℕ) (w : List Bool) : (normalizeBits k w).length = k := by
  simp only [normalizeBits, List.length_append, List.length_take, List.length_replicate]
  omega

theorem encBitString_ofList_eq_normalizeBits (k : ℕ) (w : List Bool) :
    encBitString k (BitString.ofList k w) = normalizeBits k w := by
  apply List.ext_getElem
  · simp [encBitString_apply]
  · intro i hi1 _
    simp only [encBitString_apply, List.getElem_ofFn, BitString.ofList, normalizeBits]
    have hi : i < k := by simpa [encBitString_apply] using hi1
    by_cases hlt : i < w.length
    · have htake : i < (w.take k).length := by
        simp only [List.length_take]
        omega
      rw [List.getElem_append_left htake, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt]
      rfl
    · have htake : ¬ i < (w.take k).length := by
        simp only [List.length_take]
        omega
      rw [List.getElem_append_right (Nat.le_of_not_lt htake), List.getElem_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rfl

theorem normalizeBits_of_length {k : ℕ} {w : List Bool} (hw : w.length = k) :
    normalizeBits k w = w := by
  simp [normalizeBits, hw]

@[fun_prop]
theorem computableInPolyTime_normalizeBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => normalizeBits p.1 p.2)
      (encProd encUnary encBits) encBits := by
  unfold normalizeBits
  fun_prop

/-- Word-level redemption instance `(policy, nf, ctxIss, ctxRed, chal, bound)`. -/
structure WordRedeemInst where
  /-- Policy list of public-key words. -/
  policy : List (List Bool)
  /-- Nullifier bit list. -/
  nf : List Bool
  /-- Issuance context word. -/
  ctxIss : List Bool
  /-- Redemption context word. -/
  ctxRed : List Bool
  /-- Challenge word. -/
  chal : List Bool
  /-- Show bound `B`. -/
  bound : ℕ
  deriving DecidableEq

/-- Framed word encoding and total decoder for `WordRedeemInst`. -/
dec_structure encWordRedeemInst wordRedeemInstDecoder : WordRedeemInst where
  policy : (Decoder.list Decoder.bits), nf : Decoder.bits, ctxIss : Decoder.bits,
  ctxRed : Decoder.bits, chal : Decoder.bits, bound : Decoder.nat

attribute [fun_prop] encWordRedeemInst_policy_polyTime encWordRedeemInst_nf_polyTime
  encWordRedeemInst_ctxIss_polyTime encWordRedeemInst_ctxRed_polyTime
  encWordRedeemInst_chal_polyTime encWordRedeemInst_bound_polyTime encWordRedeemInst_mk_polyTime

/-- Convert a typed `RedeemInstance` over `BitString nfLen` to a `WordRedeemInst`. -/
def WordRedeemInst.ofTyped (nfLen : ℕ)
    (x : RedeemInstance (List Bool) (List Bool) (List Bool) (BitString nfLen)) :
    WordRedeemInst :=
  ⟨x.policy, encBitString nfLen x.nf, x.ctxIss, x.ctxRed, x.chal, x.bound⟩

/-- Word-level redemption witness `(key, ctr, preimage, com, salt, anchorIdx)`. -/
structure WordRedeemWitness where
  /-- Secret client key word. -/
  key : List Bool
  /-- Show counter. -/
  ctr : ℕ
  /-- UOV preimage word. -/
  preimage : List Bool
  /-- Commitment digest bits. -/
  com : List Bool
  /-- Issuance salt bits. -/
  salt : List Bool
  /-- Anchor index in `policy`. -/
  anchorIdx : ℕ
  deriving DecidableEq

/-- Framed word encoding and total decoder for `WordRedeemWitness`. -/
dec_structure encWordRedeemWitness wordRedeemWitnessDecoder : WordRedeemWitness where
  key : Decoder.bits, ctr : Decoder.nat, preimage : Decoder.bits, com : Decoder.bits,
  salt : Decoder.bits, anchorIdx : Decoder.nat

attribute [fun_prop] encWordRedeemWitness_key_polyTime encWordRedeemWitness_ctr_polyTime
  encWordRedeemWitness_preimage_polyTime encWordRedeemWitness_com_polyTime
  encWordRedeemWitness_salt_polyTime encWordRedeemWitness_anchorIdx_polyTime
  encWordRedeemWitness_mk_polyTime

/-- Convert a `WordRedeemWitness` to a typed `RedeemWitness` over `BitString comLen`/`saltLen`. -/
def WordRedeemWitness.toTyped (comLen saltLen : ℕ) (w : WordRedeemWitness) :
    RedeemWitness (List Bool) (List Bool) (BitString comLen) (BitString saltLen) :=
  ⟨w.key, w.ctr, w.preimage, BitString.ofList comLen w.com, BitString.ofList saltLen w.salt,
    w.anchorIdx⟩

/-- Word-level output tuple matching `Def2Tuple` for VOLE-IHAT. -/
structure WordDef2Tuple where
  /-- Policy list of public-key words. -/
  policy : List (List Bool)
  /-- Issuance context word. -/
  ctxIss : List Bool
  /-- Redemption context word. -/
  ctxRed : List Bool
  /-- Challenge word. -/
  chal : List Bool
  /-- Show bound `B`. -/
  bound : ℕ
  /-- Claimed nullifier bits. -/
  nf : List Bool
  /-- Redemption proof word. -/
  pf : List Bool
  deriving DecidableEq

/-- Framed word encoding and total decoder for `WordDef2Tuple`. -/
dec_structure encWordDef2Tuple wordDef2TupleDecoder : WordDef2Tuple where
  policy : (Decoder.list Decoder.bits), ctxIss : Decoder.bits, ctxRed : Decoder.bits,
  chal : Decoder.bits, bound : Decoder.nat, nf : Decoder.bits, pf : Decoder.bits

attribute [fun_prop] encWordDef2Tuple_policy_polyTime encWordDef2Tuple_ctxIss_polyTime
  encWordDef2Tuple_ctxRed_polyTime encWordDef2Tuple_chal_polyTime encWordDef2Tuple_bound_polyTime
  encWordDef2Tuple_nf_polyTime encWordDef2Tuple_pf_polyTime encWordDef2Tuple_mk_polyTime

/-- Convert a `WordDef2Tuple` into a typed `Def2Tuple` over `BitString nfLen`. -/
def WordDef2Tuple.toTyped {comLen saltLen : ℕ} (nfLen : ℕ) (t : WordDef2Tuple) :
    Def2Tuple (voleIhatTypes (List Bool) (List Bool) (List Bool) (List Bool) (BitString comLen)
      (BitString saltLen) (List Bool) (List Bool) (BitString nfLen) (List Bool)) :=
  ⟨(BitString.ofList nfLen t.nf, t.pf), t.policy, t.ctxIss, t.ctxRed, t.chal, t.bound⟩

/-- Word-level `OHonestRedeem` request arguments. -/
structure WordRedeemReq where
  /-- Honest endorsement index `h`. -/
  honIdx : ℕ
  /-- Policy list `P`. -/
  policy : List (List Bool)
  /-- Redemption context `ctxRed`. -/
  ctxRed : List Bool
  /-- Challenge `chal`. -/
  chal : List Bool
  /-- Show bound `B`. -/
  bound : ℕ
  /-- Show counter `ctr`. -/
  ctr : ℕ
  deriving DecidableEq

/-- Framed word encoding and total decoder for `WordRedeemReq`. -/
dec_structure encWordRedeemReq wordRedeemReqDecoder : WordRedeemReq where
  honIdx : Decoder.nat, policy : (Decoder.list Decoder.bits), ctxRed : Decoder.bits,
  chal : Decoder.bits, bound : Decoder.nat, ctr : Decoder.nat

attribute [fun_prop] encWordRedeemReq_honIdx_polyTime encWordRedeemReq_policy_polyTime
  encWordRedeemReq_ctxRed_polyTime encWordRedeemReq_chal_polyTime encWordRedeemReq_bound_polyTime
  encWordRedeemReq_ctr_polyTime encWordRedeemReq_mk_polyTime

/-- Word-level `ExtQuery` sum type (`com | tag | derive`). -/
abbrev WordExtQuerySum :=
  List Bool ⊕ (List Bool × List Bool × List Bool) ⊕ (List Bool × List Bool × ℕ)

/-- Total polynomial-time decoder for `WordExtQuerySum`. -/
def wordExtQueryDecoder :
    Decoder (encSum encBits (encSum (encProd encBits (encProd encBits encBits))
      (encProd encBits (encProd encBits encNat)))) :=
  Decoder.sum Decoder.bits
    (Decoder.sum (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.nat)))

/-- Word-level `Tag`-free candidate-extractor query sum type (`com | derive`). -/
abbrev WordCandExtQuerySum := List Bool ⊕ (List Bool × List Bool × ℕ)

/-- Total polynomial-time decoder for `WordCandExtQuerySum`. -/
def wordCandExtQueryDecoder :
    Decoder (encSum encBits (encProd encBits (encProd encBits encNat))) :=
  Decoder.sum Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.nat))

/-- Word-level `HQ ⊕ RomDef2Query` sum type for single-channel word adversaries. -/
abbrev WordRomDef2QuerySum :=
  List Bool ⊕ WordExtQuerySum ⊕ Unit ⊕ (ℕ × List Bool × List Bool) ⊕ (ℕ × List Bool) ⊕
    WordRedeemReq

/-- Framed encoding for `WordRomDef2QuerySum`. -/
abbrev encWordRomDef2QuerySum : WordRomDef2QuerySum ↪ List Bool :=
  encSum encBits (encSum
    (encSum encBits (encSum (encProd encBits (encProd encBits encBits))
      (encProd encBits (encProd encBits encNat))))
    (encSum encUnit (encSum (encProd encNat (encProd encBits encBits))
      (encSum (encProd encNat encBits) encWordRedeemReq))))

/-- Total polynomial-time decoder for `WordRomDef2QuerySum`. -/
def wordRomDef2QueryDecoder : Decoder encWordRomDef2QuerySum :=
  Decoder.sum Decoder.bits
    (Decoder.sum wordExtQueryDecoder
      (Decoder.sum Decoder.unit
        (Decoder.sum (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.bits))
          (Decoder.sum (Decoder.pair Decoder.nat Decoder.bits) wordRedeemReqDecoder))))

/-! ### Uniform Word-Level VOLE-IHAT Parameter, Adversary, and Extractor Bundles -/

/-- Lift a deterministic word verifier `OracleComp (fun _ : List Bool => List Bool) Bool` into
`FunctionOracleComp Unit Bool` for uniform oracle-PPT certification. -/
def liftDetVerify (v : OracleComp (fun _ : List Bool => List Bool) Bool) :
    FunctionOracleComp Unit Bool :=
  OracleComp.interpret (fun q => ProbOracleComp.query ((), q)) v

/-- Input record `(n, x, pf)` for word-level verifier certification. -/
structure WordVerifyIn where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Redemption instance. -/
  inst : WordRedeemInst
  /-- Candidate proof word. -/
  pf : List Bool

/-- Framed word encoding and total decoder for `WordVerifyIn`. -/
dec_structure encWordVerifyIn wordVerifyInDecoder : WordVerifyIn where
  secParam : Decoder.unary, inst : wordRedeemInstDecoder, pf : Decoder.bits

attribute [fun_prop] encWordVerifyIn_secParam_polyTime encWordVerifyIn_inst_polyTime
  encWordVerifyIn_pf_polyTime encWordVerifyIn_mk_polyTime

/-- Input record `(n, simSt, x, pf)` for word-level extractor certification. -/
structure WordExtIn where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Simulator state word. -/
  simState : List Bool
  /-- Redemption instance. -/
  inst : WordRedeemInst
  /-- Candidate proof word. -/
  pf : List Bool

/-- Framed word encoding and total decoder for `WordExtIn`. -/
dec_structure encWordExtIn wordExtInDecoder : WordExtIn where
  secParam : Decoder.unary, simState : Decoder.bits, inst : wordRedeemInstDecoder, pf : Decoder.bits

attribute [fun_prop] encWordExtIn_secParam_polyTime encWordExtIn_simState_polyTime
  encWordExtIn_inst_polyTime encWordExtIn_pf_polyTime encWordExtIn_mk_polyTime

/-- Uniform strict-PPT word-level VOLE-IHAT parameter family for certifying `def2SaltedForger` and
`def2SaltedForgerSharp`. -/
structure WordVoleIhatBundle where
  /-- Underlying uniform PPT UOV trapdoor-preimage system. -/
  sys : UOV.HashAndSign.WordTrapdoorPreimageSystem
  /-- Commitment digest bit width `comLen n`. -/
  comLen : ℕ → ℕ
  /-- Salt bit width `saltLen n`. -/
  saltLen : ℕ → ℕ
  /-- Nullifier bit width `nfLen n`. -/
  nfLen : ℕ → ℕ
  /-- External signing-reply truncation cap `sigCap n`. -/
  sigCap : ℕ → ℕ
  /-- Maximum show counter bound `maxCtr n`. -/
  maxCtr : ℕ → ℕ
  /-- Target-anchor index range bound (`qKeyGen := dyadicSize (qKeyGenBound n)`). -/
  qKeyGenBound : ℕ → ℕ
  /-- Honest issuance budget `qHon n`. -/
  qHon : ℕ → ℕ
  /-- Public-key validity predicate. -/
  validPK : ℕ → List Bool → Bool
  /-- Optional anchor-count cap. -/
  maxAnchorsCap : ℕ → Option ℕ
  /-- Initial simulator state word. -/
  simInit : ℕ → List Bool
  /-- Executable proof simulator `simP`. -/
  simP : ℕ → WordRedeemInst → List Bool → ProbComp (Option (List Bool) × List Bool)
  /-- Executable internal RO simulator `simH`. -/
  simH : ℕ → List Bool → List Bool → ProbComp ((List Bool × Option (ℕ × List Bool)) × List Bool)
  /-- Deterministic `Pi_VitH` verifier oracle program. -/
  vithVerify : ℕ → WordRedeemInst → List Bool → OracleComp (fun _ : List Bool => List Bool) Bool
  /-- `comLen` is unary polynomial time. -/
  comLen_poly : ComputableInPolyTime comLen encUnary encUnary
  /-- `saltLen` is unary polynomial time. -/
  saltLen_poly : ComputableInPolyTime saltLen encUnary encUnary
  /-- `nfLen` is unary polynomial time. -/
  nfLen_poly : ComputableInPolyTime nfLen encUnary encUnary
  /-- `sigCap` is unary polynomial time. -/
  sigCap_poly : ComputableInPolyTime sigCap encUnary encUnary
  /-- `qKeyGenBound` is unary polynomial time. -/
  qKeyGenBound_poly : ComputableInPolyTime qKeyGenBound encUnary encUnary
  /-- `maxCtr` is binary polynomial time in unary `n`. -/
  maxCtr_poly : ComputableInPolyTime maxCtr encUnary encNat
  /-- `qHon` is binary polynomial time in unary `n`. -/
  qHon_poly : ComputableInPolyTime qHon encUnary encNat
  /-- `validPK` is polynomial time. -/
  validPK_poly : ComputableInPolyTime (fun p : ℕ × List Bool => validPK p.1 p.2)
    (encProd encUnary encBits) encBool
  /-- Honest keys satisfy `validPK`. -/
  keyGen_validPK : ∀ n, ∀ kp ∈ (ProbComp.eval (sys.keyGen n)).support, validPK n kp.1 = true
  /-- `maxAnchorsCap` is polynomial time. -/
  maxAnchorsCap_poly : ComputableInPolyTime maxAnchorsCap encUnary (encSilentOption encNat)
  /-- `simInit` is polynomial time. -/
  simInit_poly : ComputableInPolyTime simInit encUnary encBits
  /-- `simP` is uniform strict PPT. -/
  simP_ppt : IsPPTOn (encProd encUnary (encProd encWordRedeemInst encBits))
    (encProd (encSilentOption encBits) encBits) (fun p => simP p.1 p.2.1 p.2.2)
  /-- `simH` is uniform strict PPT. -/
  simH_ppt : IsPPTOn (encProd encUnary (encProd encBits encBits))
    (encProd (encProd encBits (encSilentOption (encProd encNat encBits))) encBits)
    (fun p => simH p.1 p.2.1 p.2.2)
  /-- `vithVerify` is uniform strict oracle PPT. -/
  vithVerify_ppt : IsOraclePPTOn encWordVerifyIn encBool
    (fun p => liftDetVerify (vithVerify p.secParam p.inst p.pf))
  /-- Additive polynomial state growth of `simH` per query. -/
  simH_growth : ∃ c d, ∀ n hq s res,
    res ∈ (ProbComp.eval (simH n hq s)).support →
    res.2.length ≤ s.length + c * (n + hq.length + 1) ^ d
  /-- Additive polynomial state growth and state-independent proof length bound of `simP`. -/
  simP_growth : ∃ c d, ∀ n x s res,
    res ∈ (ProbComp.eval (simP n x s)).support →
    res.2.length ≤ s.length + c * (n + (encWordRedeemInst x).length + 1) ^ d ∧
    (encSilentOption encBits res.1).length ≤ c * (n + (encWordRedeemInst x).length + 1) ^ d

namespace WordVoleIhatBundle

/-- Typed `VoleIhatParams` induced by `W` at parameter `n`. -/
def toParams (W : WordVoleIhatBundle) (n : ℕ) :
    VoleIhatParams (List Bool) (List Bool) (BitString (W.sys.targetLen n)) (List Bool) (List Bool)
      (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) (List Bool)
      (BitString (W.nfLen n)) (List Bool) (List Bool) (List Bool) where
  sys := W.sys.toTyped n
  validPK := W.validPK n
  keyGen_validPK := W.keyGen_validPK n
  maxAnchorsCap := W.maxAnchorsCap n
  maxShowsCap := some (W.maxCtr n)
  vith O :=
    { rel := RedeemRel (W.validPK n) (some (W.maxCtr n)) (W.maxAnchorsCap n)
        (W.sys.toTyped n).eval O
      prove := fun _ _ => pure none
      verify := fun x pf => W.vithVerify n (WordRedeemInst.ofTyped (W.nfLen n) x) pf }
  vith_rel _ _ _ := Iff.rfl

/-- Typed `ProbPrefixSim` induced by `W` at parameter `n`. -/
def toSim (W : WordVoleIhatBundle) (n : ℕ) :
    ProbPrefixSim (RedeemInstance (List Bool) (List Bool) (List Bool) (BitString (W.nfLen n)))
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  init := W.simInit n
  simP x s := W.simP n (WordRedeemInst.ofTyped (W.nfLen n) x) s
  simH q s := W.simH n q s

/-- Typed `vithVerify` induced by `W` at parameter `n`. -/
def toVithVerify (W : WordVoleIhatBundle) (n : ℕ)
    (x : RedeemInstance (List Bool) (List Bool) (List Bool) (BitString (W.nfLen n)))
    (pf : List Bool) : OracleComp (fun _ : List Bool => List Bool) Bool :=
  W.vithVerify n (WordRedeemInst.ofTyped (W.nfLen n) x) pf

/-- Budgets record with exact dyadic anchor-guess range `dyadicSize (W.qKeyGenBound n)`. -/
def toBudgets (W : WordVoleIhatBundle) (n : ℕ) : RomDef2Budgets :=
  ⟨0, 0, 0, 0, dyadicSize (W.qKeyGenBound n), 0, W.qHon n, 0, 0⟩

end WordVoleIhatBundle

/-- Translate a single-channel word `RomDef2` query into a typed `HQ ⊕ RomDef2Query` call,
encoding the typed reply back to `List Bool`. -/
def wordDef2QueryToTyped (W : WordVoleIhatBundle) (n : ℕ) :
    Unit × List Bool →
      ProbOracleComp ((fun _ : List Bool => List Bool) ⊕ₒ
        romDef2Reply (List Bool) (List Bool) (BitString (W.sys.targetLen n)) (List Bool)
          (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) (List Bool)
          (BitString (W.nfLen n)) (List Bool)) (List Bool)
  | (_, raw) =>
    let spec := (fun _ : List Bool => List Bool) ⊕ₒ
      romDef2Reply (List Bool) (List Bool) (BitString (W.sys.targetLen n)) (List Bool)
        (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) (List Bool)
        (BitString (W.nfLen n)) (List Bool)
    match wordRomDef2QueryDecoder.decode raw with
    | .inl hq => ProbOracleComp.query (spec := spec) (Sum.inl hq)
    | .inr (.inl (.inl k)) =>
      encBitString (W.comLen n) <$> ProbOracleComp.query (spec := spec) (Sum.inr (Sum.inl (.com k)))
    | .inr (.inl (.inr (.inl (c, salt, ctx)))) =>
      encBitString (W.sys.targetLen n) <$>
        ProbOracleComp.query (spec := spec)
          (Sum.inr (Sum.inl (.tag (BitString.ofList (W.comLen n) c)
            (BitString.ofList (W.saltLen n) salt) ctx)))
    | .inr (.inl (.inr (.inr (k, ctx, ctr)))) =>
      encBitString (W.nfLen n) <$>
        ProbOracleComp.query (spec := spec) (Sum.inr (Sum.inl (.derive k ctx ctr)))
    | .inr (.inr (.inl ())) => ProbOracleComp.query (spec := spec) (Sum.inr (Sum.inr .keyGen))
    | .inr (.inr (.inr (.inl (i, ctxIss, c)))) =>
      (fun (resp? : Option (BitString (W.saltLen n) × List Bool)) =>
        encSilentOption (encProd encBits encBits)
          (resp?.map fun (r, s) => (encBitString (W.saltLen n) r, s))) <$>
        ProbOracleComp.query (spec := spec)
          (Sum.inr (Sum.inr (.issue i ctxIss (BitString.ofList (W.comLen n) c))))
    | .inr (.inr (.inr (.inr (.inl (i, ctxIss))))) =>
      (fun _ => []) <$>
        ProbOracleComp.query (spec := spec) (Sum.inr (Sum.inr (.honestIssue i ctxIss)))
    | .inr (.inr (.inr (.inr (.inr req)))) =>
      (fun (resp? : Option (BitString (W.nfLen n) × List Bool)) =>
        encSilentOption (encProd encBits encBits)
          (resp?.map fun (nf, pf) => (encBitString (W.nfLen n) nf, pf))) <$>
        ProbOracleComp.query (spec := spec)
          (Sum.inr (Sum.inr (.honestRedeem req.honIdx req.policy req.ctxRed req.chal
            req.bound req.ctr)))

/-- Uniform oracle-PPT word-level Definition 2 adversary family. -/
structure WordRomDef2Adversary where
  /-- Single-channel word oracle program taking unary `n` and outputting word tuples. -/
  prog : ℕ → FunctionOracleComp Unit (List WordDef2Tuple)
  /-- Uniform strict oracle-PPT certificate. -/
  prog_ppt : IsOraclePPTOn encUnary (encList encWordDef2Tuple) prog

/-- Lift a `WordRomDef2Adversary` to a typed `RomDef2Adversary` at parameter `n`. -/
def WordRomDef2Adversary.toAdversary (W : WordVoleIhatBundle) (A : WordRomDef2Adversary)
    (n : ℕ) :
    RomDef2Adversary (List Bool) (List Bool) (BitString (W.sys.targetLen n)) (List Bool)
      (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) (List Bool)
      (BitString (W.nfLen n)) (List Bool) (List Bool) (List Bool) :=
  let p : ProbOracleComp
      ((fun _ : List Bool => List Bool) ⊕ₒ
        romDef2Reply (List Bool) (List Bool) (BitString (W.sys.targetLen n)) (List Bool)
          (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) (List Bool)
          (BitString (W.nfLen n)) (List Bool))
      (List WordDef2Tuple) :=
    ProbOracleComp.simulate (wordDef2QueryToTyped W n) (A.prog n)
  Functor.map (f := ProbOracleComp _)
    (List.map (WordDef2Tuple.toTyped (comLen := W.comLen n) (saltLen := W.saltLen n) (W.nfLen n))) p

/-- Translate a single-channel word `ExtQuery` into a typed `extReply` call. -/
def wordExtQueryToTyped (W : WordVoleIhatBundle) (n : ℕ) :
    Unit × List Bool →
      ProbOracleComp (extReply (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n))
        (List Bool) (BitString (W.sys.targetLen n)) (BitString (W.nfLen n))) (List Bool)
  | (_, raw) =>
    let spec := extReply (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n))
      (List Bool) (BitString (W.sys.targetLen n)) (BitString (W.nfLen n))
    match wordExtQueryDecoder.decode raw with
    | .inl k => encBitString (W.comLen n) <$> ProbOracleComp.query (spec := spec) (.com k)
    | .inr (.inl (c, salt, ctx)) =>
      encBitString (W.sys.targetLen n) <$>
        ProbOracleComp.query (spec := spec)
          (.tag (BitString.ofList (W.comLen n) c) (BitString.ofList (W.saltLen n) salt) ctx)
    | .inr (.inr (k, ctx, ctr)) =>
      encBitString (W.nfLen n) <$> ProbOracleComp.query (spec := spec) (.derive k ctx ctr)

/-- Translate a `Tag`-free single-channel word candidate-extractor query into a typed `extReply`
call (never issuing `.tag`). -/
def wordCandExtQueryToTyped (W : WordVoleIhatBundle) (n : ℕ) :
    Unit × List Bool →
      ProbOracleComp (extReply (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n))
        (List Bool) (BitString (W.sys.targetLen n)) (BitString (W.nfLen n))) (List Bool)
  | (_, raw) =>
    let spec := extReply (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n))
      (List Bool) (BitString (W.sys.targetLen n)) (BitString (W.nfLen n))
    match wordCandExtQueryDecoder.decode raw with
    | .inl k => encBitString (W.comLen n) <$> ProbOracleComp.query (spec := spec) (.com k)
    | .inr (k, ctx, ctr) =>
      encBitString (W.nfLen n) <$> ProbOracleComp.query (spec := spec) (.derive k ctx ctr)

/-- Uniform oracle-PPT word-level straight-line extractor family with per-parameter query bound. -/
structure WordVitHExtractor where
  /-- Single-channel word extractor program. -/
  extractProg : WordExtIn → FunctionOracleComp Unit (Option WordRedeemWitness)
  /-- Per-parameter oracle query bound `qExt n`. -/
  qExt : ℕ → ℕ
  /-- Uniform strict oracle-PPT certificate. -/
  extractProg_ppt : IsOraclePPTOn encWordExtIn (encSilentOption encWordRedeemWitness) extractProg
  /-- Every extractor invocation at parameter `n` makes at most `qExt n` oracle queries. -/
  extractProg_qBound : ∀ inp, (extractProg inp).IsQueryBounded (qExt inp.secParam)

/-- Uniform oracle-PPT `Tag`-free word-level candidate extractor family. -/
structure WordVitHCandidateExtractor where
  /-- Single-channel `Tag`-free candidate extractor program. -/
  candProg : WordExtIn → FunctionOracleComp Unit (List WordRedeemWitness)
  /-- Per-parameter candidate list length cap `qCand n`. -/
  qCand : ℕ → ℕ
  /-- Per-parameter oracle query bound `qExt n`. -/
  qExt : ℕ → ℕ
  /-- Uniform strict oracle-PPT certificate. -/
  candProg_ppt : IsOraclePPTOn encWordExtIn (encList encWordRedeemWitness) candProg
  /-- Every invocation at parameter `n` outputs at most `qCand n` candidates. -/
  candProg_candBound : ∀ inp,
    OutputSatisfies (fun ws => ws.length ≤ qCand inp.secParam) (candProg inp)
  /-- Every invocation at parameter `n` makes at most `qExt n` oracle queries. -/
  candProg_qBound : ∀ inp, (candProg inp).IsQueryBounded (qExt inp.secParam)

namespace Internal

lemma wordExtQuery_costBound (W : WordVoleIhatBundle) (n : ℕ)
    (c : ExtQuery (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) → ℕ)
    (hc : ∀ q, c q ≤ 1) :
    ∀ q, IsCostBounded (Sum.elim (fun _ => 0) c) (wordExtQueryToTyped W n q) 1 := by
  intro ⟨_, raw⟩
  dsimp only [wordExtQueryToTyped]
  rcases wordExtQueryDecoder.decode raw with k | ⟨c', salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
    exact ((isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query c _)).mono (hc _)

lemma wordCandExtQuery_costBound (W : WordVoleIhatBundle) (n : ℕ)
    (c : ExtQuery (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool) → ℕ)
    {k : ℕ} (hcom : c (.com default) ≤ k)
    (hc : ∀ q, (∀ a b d, q ≠ .tag a b d) → c q ≤ k) :
    ∀ q, IsCostBounded (Sum.elim (fun _ => 0) c) (wordCandExtQueryToTyped W n q) k := by
  have _ := hcom
  intro ⟨_, raw⟩
  dsimp only [wordCandExtQueryToTyped]
  rcases wordCandExtQueryDecoder.decode raw with key | ⟨key, ctx, ctr⟩
  · exact ((isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query c _)).mono
      (hc _ fun _ _ _ h => nomatch h)
  · exact ((isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query c _)).mono
      (hc _ fun _ _ _ h => nomatch h)

end Internal

/-- Lift a `WordVitHExtractor` to a typed `VitHExtractor` at parameter `n`. -/
def WordVitHExtractor.toExtractor (W : WordVoleIhatBundle) (Ext : WordVitHExtractor) (n : ℕ) :
    VitHExtractor (List Bool)
      (RedeemInstance (List Bool) (List Bool) (List Bool) (BitString (W.nfLen n)))
      (RedeemWitness (List Bool) (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)))
      (List Bool) (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool)
      (BitString (W.sys.targetLen n)) (BitString (W.nfLen n)) where
  extract st x pf :=
    Option.map (WordRedeemWitness.toTyped (W.comLen n) (W.saltLen n)) <$>
      ProbOracleComp.simulate (wordExtQueryToTyped W n)
        (Ext.extractProg ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)
  qComPerCall := Ext.qExt n
  qTagPerCall := Ext.qExt n
  qDerivePerCall := Ext.qExt n
  comBounded st x pf :=
    (isCostBounded_map_iff _ _ _).mpr <|
      isCostBounded_simulate (Internal.wordExtQuery_costBound W n extComCost fun
          | .com _ | .tag _ _ _ | .derive _ _ _ => by simp [extComCost])
        (Ext.extractProg_qBound ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)
  tagBounded st x pf :=
    (isCostBounded_map_iff _ _ _).mpr <|
      isCostBounded_simulate (Internal.wordExtQuery_costBound W n extTagCost fun
          | .com _ | .tag _ _ _ | .derive _ _ _ => by simp [extTagCost])
        (Ext.extractProg_qBound ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)
  deriveBounded st x pf :=
    (isCostBounded_map_iff _ _ _).mpr <|
      isCostBounded_simulate (Internal.wordExtQuery_costBound W n extDeriveCost fun
          | .com _ | .tag _ _ _ | .derive _ _ _ => by simp [extDeriveCost])
        (Ext.extractProg_qBound ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)

/-- Lift a `WordVitHCandidateExtractor` to a typed `VitHCandidateExtractor` at parameter `n`. -/
def WordVitHCandidateExtractor.toCandidateExtractor (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) (n : ℕ) :
    VitHCandidateExtractor (List Bool)
      (RedeemInstance (List Bool) (List Bool) (List Bool) (BitString (W.nfLen n)))
      (RedeemWitness (List Bool) (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)))
      (List Bool) (List Bool) (BitString (W.comLen n)) (BitString (W.saltLen n)) (List Bool)
      (BitString (W.sys.targetLen n)) (BitString (W.nfLen n)) where
  candidates st x pf :=
    List.map (WordRedeemWitness.toTyped (W.comLen n) (W.saltLen n)) <$>
      ProbOracleComp.simulate (wordCandExtQueryToTyped W n)
        (CExt.candProg ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)
  qCand := CExt.qCand n
  qComPerCall := CExt.qExt n
  qDerivePerCall := CExt.qExt n
  candBound st x pf :=
    outputSatisfies_map (fun ws h => by simpa [List.length_map] using h) <|
      outputSatisfies_simulate (wordCandExtQueryToTyped W n)
        (CExt.candProg_candBound ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)
  comBounded st x pf :=
    (isCostBounded_map_iff _ _ _).mpr <|
      isCostBounded_simulate
        (Internal.wordCandExtQuery_costBound W n extComCost (by simp [extComCost]) fun
          | .com _ | .derive _ _ _ => fun _ => by simp [extComCost]
          | .tag _ _ _ => fun h => (h _ _ _ rfl).elim)
        (CExt.candProg_qBound ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)
  tagFree st x pf :=
    (isCostBounded_map_iff _ _ _).mpr <|
      isCostBounded_simulate (c₁ := fun _ => 0)
        (Internal.wordCandExtQuery_costBound W n extTagCost (by simp [extTagCost]) fun
          | .com _ | .derive _ _ _ => fun _ => by simp [extTagCost]
          | .tag _ _ _ => fun h => (h _ _ _ rfl).elim)
        (IsCostBounded.of_forall_cost_eq_zero (fun | .inl _ | .inr _ => rfl) _)
  deriveBounded st x pf :=
    (isCostBounded_map_iff _ _ _).mpr <|
      isCostBounded_simulate
        (Internal.wordCandExtQuery_costBound W n extDeriveCost (by simp [extDeriveCost]) fun
          | .com _ | .derive _ _ _ => fun _ => by simp [extDeriveCost]
          | .tag _ _ _ => fun h => (h _ _ _ rfl).elim)
        (CExt.candProg_qBound ⟨n, st, WordRedeemInst.ofTyped (W.nfLen n) x, pf⟩)

/-- External salted-UOV oracle translation from `ROMSignature.ForgerSpec` to
`FunctionOracleComp Bool` (`false` for signing queries truncated to `W.sigCap n`, `true` for hash
queries truncated to `W.sys.targetLen n`). -/
def saltedForgerToWordQuery (W : WordVoleIhatBundle) (n : ℕ) :
    (q : (BitString (W.comLen n) × List Bool) ⊕
      ((BitString (W.comLen n) × List Bool) × BitString (W.saltLen n))) →
      FunctionOracleComp Bool
        (ROMSignature.ForgerSpec (BitString (W.comLen n) × List Bool)
          ((BitString (W.comLen n) × List Bool) × BitString (W.saltLen n))
          (BitString (W.saltLen n) × Option (List Bool)) (BitString (W.sys.targetLen n)) q)
  | .inl (c, ctxIss) =>
    (fun w => UOV.HashAndSign.decodeSaltedSig (W.saltLen n) (w.take (W.sigCap n))) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (false, encProd encBits encBits (encBitString (W.comLen n) c, ctxIss))
  | .inr ((c, ctxIss), salt) =>
    (fun w => BitString.ofList (W.sys.targetLen n) (w.take (W.sys.targetLen n))) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (true, encProd encBits encBits
          (encProd encBits encBits (encBitString (W.comLen n) c, ctxIss),
            encBitString (W.saltLen n) salt))

/-- Word-level salted-UOV forger output `((com, ctxIss), (salt, preimage?))`. -/
abbrev WordSaltedForgerOut :=
  (List Bool × List Bool) × (List Bool × Option (List Bool))

/-- Framed word encoding for `WordSaltedForgerOut`. -/
abbrev encWordSaltedForgerOut : WordSaltedForgerOut ↪ List Bool :=
  encProd (encProd encBits encBits) (encProd encBits (encSilentOption encBits))

/-- Word-level wrapper running `def2SaltedForger` over `W.toParams n`, `W.toSim n`,
`Ext.toExtractor W n`, and `A.toAdversary W n` against single-channel salted-UOV oracles
(`saltedForgerToWordQuery W n`). -/
noncomputable def def2SaltedForgerWord (W : WordVoleIhatBundle) (Ext : WordVitHExtractor)
    (A : WordRomDef2Adversary) (inp : ℕ × List Bool) :
    FunctionOracleComp Bool WordSaltedForgerOut :=
  let n := inp.1
  let pkStar := inp.2
  let prog : FunctionOracleComp Bool
      ((BitString (W.comLen n) × List Bool) × (BitString (W.saltLen n) × Option (List Bool))) :=
    ProbOracleComp.simulate (saltedForgerToWordQuery W n)
      (def2SaltedForger (W.toParams n) (W.maxCtr n) (W.toBudgets n) (W.toSim n)
        (W.toVithVerify n) (Ext.toExtractor W n) (A.toAdversary W n) pkStar)
  (fun out =>
    let ((c, ctx), (r, s?)) := out
    ((encBitString (W.comLen n) c, ctx), (encBitString (W.saltLen n) r, s?))) <$> prog

/-- Word-level wrapper running `def2SaltedForgerSharp` over `W.toParams n`, `W.toSim n`,
`CExt.toCandidateExtractor W n`, and `A.toAdversary W n` against single-channel salted-UOV oracles
(`saltedForgerToWordQuery W n`). -/
noncomputable def def2SaltedForgerSharpWord (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) (A : WordRomDef2Adversary) (inp : ℕ × List Bool) :
    FunctionOracleComp Bool WordSaltedForgerOut :=
  let n := inp.1
  let pkStar := inp.2
  let prog : FunctionOracleComp Bool
      ((BitString (W.comLen n) × List Bool) × (BitString (W.saltLen n) × Option (List Bool))) :=
    ProbOracleComp.simulate (saltedForgerToWordQuery W n)
      (def2SaltedForgerSharp (W.toParams n) (W.maxCtr n) (W.toBudgets n) (W.toSim n)
        (W.toVithVerify n) (CExt.toCandidateExtractor W n) (A.toAdversary W n) pkStar)
  (fun out =>
    let ((c, ctx), (r, s?)) := out
    ((encBitString (W.comLen n) c, ctx), (encBitString (W.saltLen n) r, s?))) <$> prog

end Cslib.Crypto.AnonymousToken.VoleIHAT
