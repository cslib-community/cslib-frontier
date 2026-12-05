/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SchnorrSignature.NativeROM
public import CslibFrontier.Crypto.Protocols.AdaptorSig
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Computational word-level Schnorr adaptor signatures

This module defines word-level Schnorr adaptor pre-signing, pre-verification, adaptation, and
witness extraction over an arbitrary `PrimeOrderGroupFamily`, certifies uniform strict-PPT and
polynomial-time bounds for all four algorithms, and proves their operational equivalence and
marginal unlinkability against `Cslib.Crypto.Protocols.AdaptorSig` and
`Cslib.Crypto.PrimeOrderGroupFamily.schnorrROMSign` / `schnorrROMVerify`.

* Pre-signing `schnorrPreSign` draws a fair-coin commitment exponent `r ← sampleExp n d`, maps it
  modulo `F.order d`, shifts the hashed commitment word by the statement word via
  `F.add (d, R, stmt)`, queries the `m`-bit random oracle at `(msg, F.add (d, R, stmt))`, and
  outputs `encProd encBits encBits (R, schnorrRespondBits (d, sk, nonce, c))`.
* Pre-verification `schnorrPreVerify` queries the same shifted commitment
  `(msg, F.add (d, R, stmt))` and checks `schnorrSigVerifyBits (d, pk, msg, (R, sHat), c)`.
* Adaptation `schnorrAdapt` adds `t • g` and `t mod q` to the decoded pre-signature.
* Extraction `schnorrExtractWit` subtracts `sHat` from `s` modulo `F.order d` via
  `F.order d - ofBits rs.2 % F.order d`, working for arbitrary non-canonical signature words.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrPreSign`: native word-level pre-signing.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrPreVerify`: native word-level pre-verification.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrAdapt`: deterministic polynomial-time adaptation.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrExtractWit`: deterministic polynomial-time witness
  extraction.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_schnorrPreSign`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_schnorrPreVerify`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_schnorrAdapt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_schnorrExtractWit`: uniform strict-PPT
  and polynomial-time certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.preVerify_schnorrPreSign_roOracle`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrROMVerify_schnorrAdapt_of_preVerify`: pre-signature
  correctness and adaptor completeness under the shared random oracle.
* `Cslib.Crypto.PrimeOrderGroupFamily.ofBits_schnorrExtractWit_eq_of_verify`: witness extraction
  soundness bridging directly to `Cslib.Crypto.Protocols.AdaptorSig.extract_eq_of_verify`.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_schnorrAdapt_schnorrROMSign`: `2 / 2 ^ n` marginal
  unlinkability under any stateful `m`-bit hash oracle, via
  `AdaptorSig.preSignAdaptProb_eq_schnorrSignProb`.

## References

This module formalizes an unregistered step; the adaptor-signature papers below are cited for
background context and are not yet registered in `references.bib`.

* L. Aumayr, O. Ersoy, A. Erwig, S. Faust, K. Hostáková, M. Maffei, P. Moreno-Sanchez, and
  S. Riahi, *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*,
  EUROCRYPT 2021.
* A. Poelstra, *Adaptor Signatures and Atomic Swaps from Scriptless Scripts*, 2017.
* [C.-P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991].
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.AdaptorSig Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Word-level adaptor algorithms and efficiency certificates -/

/-- Native word-level Schnorr adaptor pre-signing: draw a fair-coin exponent `r ← sampleExp n d`,
normalize modulo `F.order d`, hash `(msg, F.add (d, r • g, stmt))` truncated to `m` bits, and
compute the pre-signature `(r • g, r + c * sk)`. -/
noncomputable def schnorrPreSign (n : ℕ) (d : F.Desc) (m : ℕ) (sk stmt msg : List Bool) :
    WordOracleComp Unit (List Bool) := do
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let nonce := (r % F.order d).bits
  let rPoint := F.schnorrCommitBits (d, nonce)
  let rPlusT := F.add (d, rPoint, stmt)
  let c ← List.take m <$> ProbOracleComp.query ((), encProd encBits encBits (msg, rPlusT))
  return encProd encBits encBits (rPoint, F.schnorrRespondBits (d, sk, nonce, c))

/-- Native word-level Schnorr adaptor pre-verification: decode `(R, sHat)`, hash
`(msg, F.add (d, R, stmt))` truncated to `m` bits, and check `schnorrSigVerifyBits`. -/
def schnorrPreVerify (d : F.Desc) (m : ℕ) (pk stmt msg preSig : List Bool) :
    WordOracleComp Unit Bool := do
  let rs := (Decoder.bits.pair Decoder.bits).decode preSig
  let rPlusT := F.add (d, rs.1, stmt)
  let c ← List.take m <$> ProbOracleComp.query ((), encProd encBits encBits (msg, rPlusT))
  return F.schnorrSigVerifyBits (d, pk, msg, rs, c)

/-- Deterministic word-level adaptation: decode pre-signature `(R, sHat)` and add `wit • g` and
`wit mod F.order d` to obtain `(R + wit • g, (sHat + wit) mod F.order d)`. -/
def schnorrAdapt (d : F.Desc) (preSig wit : List Bool) : List Bool :=
  let rs := (Decoder.bits.pair Decoder.bits).decode preSig
  encProd encBits encBits
    (F.add (d, rs.1, F.schnorrCommitBits (d, wit)),
      ((ofBits rs.2 + ofBits wit) % F.order d).bits)

/-- Deterministic word-level witness extraction: decode pre-signature `(R, sHat)` and adapted
signature `(R', s)` and return `(s - sHat) mod F.order d` as a binary word. -/
def schnorrExtractWit (d : F.Desc) (preSig sig : List Bool) : List Bool :=
  let rs := (Decoder.bits.pair Decoder.bits).decode preSig
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  ((ofBits tz.2 + (F.order d - ofBits rs.2 % F.order d)) % F.order d).bits

/-- Pre-signing is uniformly strict oracle-PPT in the unary security parameter, description,
unary challenge width, secret key, statement word, and message. -/
theorem isOraclePPTOn_schnorrPreSign :
    IsOraclePPTOn
      (encProd encUnary
        (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits)))))
      encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.schnorrPreSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [PrimeOrderGroupFamily.schnorrPreSign]

/-- Pre-verification is uniformly strict oracle-PPT in the description, unary challenge width,
public key, statement word, message, and pre-signature word. -/
theorem isOraclePPTOn_schnorrPreVerify :
    IsOraclePPTOn
      (encProd F.encDesc
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))))
      encBool
      (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool × List Bool =>
        F.schnorrPreVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  ppt [PrimeOrderGroupFamily.schnorrPreVerify]

/-- Deterministic adaptation is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_schnorrAdapt :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.schnorrAdapt p.1 p.2.1 p.2.2)
      (encDescBitsPair F.encDesc) encBits := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  polytime [PrimeOrderGroupFamily.schnorrAdapt]

/-- Deterministic witness extraction is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_schnorrExtractWit :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.schnorrExtractWit p.1 p.2.1 p.2.2)
      (encDescBitsPair F.encDesc) encBits := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  dsimp only [PrimeOrderGroupFamily.schnorrExtractWit]
  refine ComputableInPolyTime.natBits.comp (ComputableInPolyTime.binary_mod' ?_ (by polytime))
  refine ComputableInPolyTime.binary_add' (by polytime) ?_
  exact ComputableInPolyTime.binary_sub' (by polytime)
    (ComputableInPolyTime.binary_mod' (by polytime) (by polytime))

/-! ### Algebraic realizations and bridges to `AdaptorSig` -/

/-- On canonical encoded pre-signatures and scalar witnesses, `schnorrAdapt` realizes
`AdaptorSig.adapt`. -/
theorem schnorrAdapt_encScalar (d : F.Desc)
    (ps : PreSig (F.Carrier d) (F.order d)) (t : ZMod (F.order d)) :
    F.schnorrAdapt d (encProd encBits encBits (F.encode d ps.R, F.encScalar d ps.sHat))
      (F.encScalar d t) =
      encProd encBits encBits
        (F.encode d (AdaptorSig.adapt (F.generator d) ps t).R,
          F.encScalar d (AdaptorSig.adapt (F.generator d) ps t).s) := by
  simp only [schnorrAdapt, Decoder.decode_enc, schnorrCommitBits_encScalar, F.add_encode,
    AdaptorSig.adapt]
  simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
  congr 2
  rw [← ZMod.val_natCast (F.order d), Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

/-- On any encoded pair words `(rWord, sHatWord)` and `(rSigWord, zWord)`, `schnorrExtractWit`
evaluates modulo `F.order d` to `zWord - sHatWord`, even when response words are non-canonical. -/
theorem ofBits_schnorrExtractWit (d : F.Desc)
    (rWord sHatWord rSigWord zWord : List Bool) :
    (ofBits (F.schnorrExtractWit d (encProd encBits encBits (rWord, sHatWord))
      (encProd encBits encBits (rSigWord, zWord))) : ZMod (F.order d)) =
      (ofBits zWord : ZMod (F.order d)) - (ofBits sHatWord : ZMod (F.order d)) := by
  simp only [schnorrExtractWit, Decoder.decode_enc, ofBits_bits, ZMod.natCast_mod,
    Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]

/-- On arbitrary word-decoded pre-signatures, `schnorrAdapt` places `F.add (d, rs.1, commit wit)`
in the first component and `(sHat + wit) mod q` in the second component. -/
@[simp] theorem decode_schnorrAdapt (d : F.Desc) (preSig wit : List Bool) :
    (Decoder.bits.pair Decoder.bits).decode (F.schnorrAdapt d preSig wit) =
      (F.add (d, ((Decoder.bits.pair Decoder.bits).decode preSig).1,
          F.schnorrCommitBits (d, wit)),
        ((ofBits ((Decoder.bits.pair Decoder.bits).decode preSig).2 + ofBits wit) %
          F.order d).bits) := by
  simp only [schnorrAdapt, Decoder.decode_enc]

/-- On any witness word `wit`, `schnorrCommitBits (d, wit)` encodes `(ofBits wit : ZMod q) • g`. -/
theorem schnorrCommitBits_eq_encode (d : F.Desc) (wit : List Bool) :
    F.schnorrCommitBits (d, wit) =
      F.encode d ((ofBits wit : ZMod (F.order d)) • F.generator d) := by
  simp only [schnorrCommitBits, F.smul_encode]

/-- `schnorrAdapt` depends on `wit` only through its residue modulo `F.order d`. -/
theorem schnorrAdapt_eq_encScalar_ofBits (d : F.Desc) (preSig wit : List Bool) :
    F.schnorrAdapt d preSig wit =
      F.schnorrAdapt d preSig (F.encScalar d (ofBits wit : ZMod (F.order d))) := by
  simp only [schnorrAdapt, schnorrCommitBits_eq_encode, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, ofBits_bits, ZMod.val_natCast, Nat.add_mod_mod, ZMod.natCast_mod]

/-- Joint law of `schnorrPreSign` under any stateful `m`-bit hash oracle, expressing the sampled
exponent modulo `F.order d` and matching `AdaptorSig.preSign` on canonical inputs. -/
theorem runWith_schnorrPreSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x : ZMod (F.order d)) (T : F.Carrier d) (msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.schnorrPreSign n d m (F.encScalar d x) (F.encode d T) msg) state =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d + T))) state).map
          fun (c, st') =>
            let ps := preSign (F.generator d)
              (fun _ _ _ => (ofBits (List.ofFn c) : ZMod (F.order d))) x msg T r
            (encProd encBits encBits (F.encode d ps.R, F.encScalar d ps.sHat), st') := by
  unfold schnorrPreSign
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
  congr 1 with r : 1
  have hnonce : (r % F.order d).bits = F.encScalar d (r : ZMod (F.order d)) := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
  simp only [Function.comp_def, hnonce, schnorrCommitBits_encScalar, F.add_encode,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
  have hc : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
  simp only [Function.comp_apply, hc, schnorrRespondBits_encScalar, preSign, Prod.map_apply,
    id_eq]

/-- Reverse adaptation on encoded `(pk, sig, wit)` words (`adaptEquiv.symm`), subtracting
`wit • g` and `wit mod F.order d`. -/
def schnorrReverseAdapt (d : F.Desc) (sig wit : List Bool) : List Bool :=
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  let negT := F.smul (d, F.order d - ofBits wit % F.order d, F.encode d (F.generator d))
  encProd encBits encBits
    (F.add (d, tz.1, negT), ((ofBits tz.2 + (F.order d - ofBits wit % F.order d)) % F.order d).bits)

/-- `schnorrReverseAdapt` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_schnorrReverseAdapt :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.schnorrReverseAdapt p.1 p.2.1 p.2.2)
      (encDescBitsPair F.encDesc) encBits := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hsub : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.order p.1 - ofBits p.2.2 % F.order p.1)
      (encDescBitsPair F.encDesc) encNat :=
    ComputableInPolyTime.binary_sub' (by polytime)
      (ComputableInPolyTime.binary_mod' (by polytime) (by polytime))
  have hs : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool =>
        ((ofBits ((Decoder.bits.pair Decoder.bits).decode p.2.1).2 +
            (F.order p.1 - ofBits p.2.2 % F.order p.1)) % F.order p.1).bits)
      (encDescBitsPair F.encDesc) encBits :=
    ComputableInPolyTime.natBits.comp
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' (by polytime) hsub)
        (by polytime))
  have hadd : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool =>
        F.add (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2.1).1,
          F.smul (p.1, F.order p.1 - ofBits p.2.2 % F.order p.1, F.encode p.1 (F.generator p.1))))
      (encProd F.encDesc (encProd encBits encBits)) encBits := by
    polytime
  dsimp only [PrimeOrderGroupFamily.schnorrReverseAdapt]
  exact ComputableInPolyTime.encoding_comp (hadd.prod hs)

/-- On canonical encoded signatures and scalar witnesses, `schnorrReverseAdapt` realizes
`(AdaptorSig.adaptEquiv (F.generator d) t).symm`. -/
theorem schnorrReverseAdapt_encScalar (d : F.Desc)
    (sig : SchnorrSig (F.Carrier d) (F.order d)) (t : ZMod (F.order d)) :
    F.schnorrReverseAdapt d (encProd encBits encBits (F.encode d sig.R, F.encScalar d sig.s))
      (F.encScalar d t) =
      encProd encBits encBits
        (F.encode d ((adaptEquiv (F.generator d) t).symm sig).R,
          F.encScalar d ((adaptEquiv (F.generator d) t).symm sig).sHat) := by
  simp only [schnorrReverseAdapt, Decoder.decode_enc, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, ofBits_bits, F.smul_encode, F.add_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul,
    ← sub_eq_add_neg, ZMod.natCast_zmod_val, adaptEquiv, Equiv.coe_fn_symm_mk]
  congr 2
  rw [← ZMod.val_natCast (F.order d), Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← sub_eq_add_neg]

/-- Joint law of `schnorrPreVerify` under any stateful `m`-bit hash oracle. -/
theorem runWith_schnorrPreVerify (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (pk stmt msg preSig : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.schnorrPreVerify d m pk stmt msg preSig) state =
      let rs := (Decoder.bits.pair Decoder.bits).decode preSig
      (reply (encProd encBits encBits (msg, F.add (d, rs.1, stmt))) state).map fun (c, st') =>
        (F.schnorrSigVerifyBits (d, pk, msg, rs, List.ofFn c), st') := by
  simp only [schnorrPreVerify, Function.comp_def, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.bind_map, PMF.map_comp]
  congr 1 with ⟨c, st'⟩
  have hc : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
  simp [hc, Prod.map_apply]

/-- Shared `m`-bit random-oracle reply handler lifting `ROMSignature.oracle (BitString m)` to
`WordOracleComp Unit` queries. -/
noncomputable def roWordReply (m : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
  fun q st => (oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)

/-- **Pre-signature correctness**: under the shared lazy random oracle `oracle (BitString m)`,
every pre-signature generated by `schnorrPreSign` is accepted by `schnorrPreVerify` with
probability `1`. -/
theorem preVerify_schnorrPreSign_roOracle (n : ℕ) (d : F.Desc) (m : ℕ)
    (x : ZMod (F.order d)) (stmt msg : List Bool) (cache : List (List Bool × BitString m))
    (res : Bool × List (List Bool × BitString m))
    (hres : res ∈ (ProbOracleComp.runWith (roWordReply m)
      (do
        let ps ← F.schnorrPreSign n d m (F.encScalar d x) stmt msg
        F.schnorrPreVerify d m (F.encode d (x • F.generator d)) stmt msg ps) cache).support) :
    res.1 = true := by
  rw [ProbOracleComp.runWith_bind] at hres
  rw [PMF.mem_support_bind_iff] at hres
  obtain ⟨⟨ps, cache₁⟩, hps, hv⟩ := hres
  simp only [schnorrPreSign, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    roWordReply, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hps
  obtain ⟨r, -, ⟨c, cSt⟩, hc, hps_eq⟩ := hps
  dsimp only [Prod.map_apply, id_eq] at hps_eq
  rcases Prod.mk.inj hps_eq with ⟨rfl, hcache⟩
  have hc_lookup := lookup_of_mem_support_oracle (q := encProd encBits encBits (msg,
    F.add (d, F.schnorrCommitBits (d, (r % F.order d).bits), stmt))) hc
  dsimp only at hc_lookup
  rw [hcache] at hv
  unfold roWordReply at hv
  rw [runWith_schnorrPreVerify] at hv
  simp only [Decoder.decode_enc] at hv
  change res ∈ (((oracle (BitString m) _).run cSt).map _).support at hv
  rw [run_oracle_of_lookup_eq_some hc_lookup, PMF.mem_support_map_iff] at hv
  obtain ⟨⟨c', cSt'⟩, hc', rfl⟩ := hv
  rw [PMF.mem_support_pure_iff] at hc'
  rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
  dsimp only
  have hc_take : (List.ofFn c').take m = List.ofFn c' := List.take_of_length_le (by simp)
  have hnonce : (r % F.order d).bits = F.encScalar d (r : ZMod (F.order d)) := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
  rw [hc_take, hnonce, schnorrCommitBits_encScalar, schnorrRespondBits_encScalar,
    schnorrSigVerifyBits_encode]
  simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
    ZMod.natCast_zmod_val, add_smul, mul_smul, decide_true]

/-- **Adaptor completeness under `ROMSignature.oracle`**: whenever `schnorrPreVerify` accepts an
arbitrary pre-signature word `ps` under canonical `pk = F.encode d u` and
`stmt = F.encode d (t • g)` and leaves cache `cache'`, `schnorrROMVerify` accepts
`schnorrAdapt d ps (F.encScalar d t)` deterministically at `cache'`. -/
theorem schnorrROMVerify_schnorrAdapt_of_preVerify (d : F.Desc) (m : ℕ) (u : F.Carrier d)
    (t : ZMod (F.order d)) (msg ps : List Bool)
    (cache cache' : List (List Bool × BitString m))
    (hpre : (true, cache') ∈ (ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u) (F.encode d (t • F.generator d)) msg ps)
      cache).support) :
    ProbOracleComp.runWith (roWordReply m)
      (F.schnorrROMVerify d m (F.encode d u) msg (F.schnorrAdapt d ps (F.encScalar d t)))
      cache' = PMF.pure (true, cache') := by
  unfold roWordReply at hpre
  rw [runWith_schnorrPreVerify] at hpre
  simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hpre
  obtain ⟨⟨c, cSt⟩, hc, htrue, rfl⟩ := hpre
  have hc_lookup := lookup_of_mem_support_oracle (q := encProd encBits encBits
    (msg, F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
      F.encode d (t • F.generator d)))) hc
  obtain ⟨R, hR⟩ := F.schnorrSigVerifyBits_commitment_mem_range d u msg
    ((Decoder.bits.pair Decoder.bits).decode ps).1
    ((Decoder.bits.pair Decoder.bits).decode ps).2 (List.ofFn c) htrue
  have hpreAlg : preVerify (F.generator d)
      (fun _ _ _ => (ofBits (List.ofFn c) : ZMod (F.order d))) u msg
      (t • F.generator d)
      ⟨R, (ofBits ((Decoder.bits.pair Decoder.bits).decode ps).2 : ZMod (F.order d))⟩ := by
    have hpair : (Decoder.bits.pair Decoder.bits).decode ps =
        (F.encode d R, ((Decoder.bits.pair Decoder.bits).decode ps).2) := Prod.ext hR.symm rfl
    rw [hpair, schnorrSigVerifyBits_encode, decide_eq_true_iff] at htrue
    exact htrue
  have hsigAlg := verify_adapt_of_preVerify hpreAlg (t := t)
  simp only [verify, AdaptorSig.adapt] at hsigAlg
  rw [schnorrROMVerify, ProbOracleComp.runWith_bind]
  rw [decode_schnorrAdapt, ← hR, schnorrCommitBits_encScalar, F.add_encode]
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    roWordReply, PMF.map_comp, PMF.bind_map]
  have hq : encProd encBits encBits (msg, F.encode d (R + t • F.generator d)) =
      encProd encBits encBits
        (msg, F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
          F.encode d (t • F.generator d))) := by
    rw [← hR, F.add_encode]
  rw [hq]
  dsimp only at hc_lookup
  change ((oracle (BitString m) _).run cSt).bind _ = _
  rw [run_oracle_of_lookup_eq_some hc_lookup, PMF.pure_bind]
  have hc_take : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
  simp only [Function.comp_def, hc_take, schnorrSigVerifyBits_encode, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_zmod_val, hsigAlg, decide_true, Prod.map_apply, id_eq]

/-- **Witness extraction soundness under `ROMSignature.oracle`**: for any canonical public key
`F.encode d u` and challenge statement `F.encode d (t • g)`, any valid pre-signature `ps` and valid
adapted signature `sig` whose decoded commitment equals `F.add (d, ps.R, stmt)` yield the exact
witness scalar `t` via `schnorrExtractWit`. -/
theorem ofBits_schnorrExtractWit_eq_of_verify (d : F.Desc) (m : ℕ) (u : F.Carrier d)
    (t : ZMod (F.order d)) (msg ps sig : List Bool)
    (cache cache₁ cache₂ : List (List Bool × BitString m))
    (hpre : (true, cache₁) ∈ (ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u) (F.encode d (t • F.generator d)) msg ps)
      cache).support)
    (hsig : (true, cache₂) ∈ (ProbOracleComp.runWith (roWordReply m)
      (F.schnorrROMVerify d m (F.encode d u) msg sig) cache₁).support)
    (hR : ((Decoder.bits.pair Decoder.bits).decode sig).1 =
      F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
        F.encode d (t • F.generator d))) :
    (ofBits (F.schnorrExtractWit d ps sig) : ZMod (F.order d)) = t := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  unfold roWordReply at hpre
  rw [runWith_schnorrPreVerify] at hpre
  simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hpre
  obtain ⟨⟨c₁, cSt₁⟩, hc₁, hv₁, rfl⟩ := hpre
  have hc₁_lookup := lookup_of_mem_support_oracle (q := encProd encBits encBits
    (msg, F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
      F.encode d (t • F.generator d)))) hc₁
  rw [schnorrROMVerify, ProbOracleComp.runWith_bind] at hsig
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    roWordReply, PMF.bind_map, Function.comp_def, Prod.map_fst, Prod.map_snd,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  obtain ⟨⟨c₂, cSt₂⟩, hc₂, hsig_eq⟩ := hsig
  dsimp only at hc₁_lookup
  rw [hR] at hc₂
  change (c₂, cSt₂) ∈ ((oracle (BitString m) _).run cSt₁).support at hc₂
  rw [run_oracle_of_lookup_eq_some hc₁_lookup, PMF.mem_support_pure_iff] at hc₂
  rcases Prod.mk.inj hc₂ with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hsig_eq with ⟨hv₂, rfl⟩
  have hv₂ : F.schnorrSigVerifyBits (d, F.encode d u, msg,
      (Decoder.bits.pair Decoder.bits).decode sig, (List.ofFn c₂).take m) = true := hv₂.symm
  have hc₂_take : (List.ofFn c₂).take m = List.ofFn c₂ := List.take_of_length_le (by simp)
  rw [hc₂_take] at hv₂
  obtain ⟨Rps, hRps⟩ := F.schnorrSigVerifyBits_commitment_mem_range d u msg _ _ _ hv₁
  obtain ⟨Rsig, hRsig⟩ := F.schnorrSigVerifyBits_commitment_mem_range d u msg _ _ _ hv₂
  have hR_carrier : Rsig = Rps + t • F.generator d := by
    apply F.encode_injective d
    calc F.encode d Rsig
        = ((Decoder.bits.pair Decoder.bits).decode sig).1 := hRsig
      _ = F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
            F.encode d (t • F.generator d)) := hR
      _ = F.add (d, F.encode d Rps, F.encode d (t • F.generator d)) := by
          change F.add (d, Decoder.bits.decode (undelimit ps),
            F.encode d (t • F.generator d)) = _
          rw [← hRps]
      _ = F.encode d (Rps + t • F.generator d) := F.add_encode d Rps _
  have hpsPair : (Decoder.bits.pair Decoder.bits).decode ps =
      (F.encode d Rps, ((Decoder.bits.pair Decoder.bits).decode ps).2) := Prod.ext hRps.symm rfl
  have hsigPair : (Decoder.bits.pair Decoder.bits).decode sig =
      (F.encode d Rsig, ((Decoder.bits.pair Decoder.bits).decode sig).2) := Prod.ext hRsig.symm rfl
  dsimp only at hv₁
  rw [hpsPair, schnorrSigVerifyBits_encode, decide_eq_true_iff] at hv₁
  rw [hsigPair, schnorrSigVerifyBits_encode, decide_eq_true_iff] at hv₂
  have hpreAlg : preVerify (F.generator d)
      (fun _ _ _ => (ofBits (List.ofFn c₂) : ZMod (F.order d))) u msg (t • F.generator d)
      ⟨Rps, (ofBits ((Decoder.bits.pair Decoder.bits).decode ps).2 : ZMod (F.order d))⟩ := hv₁
  have hsigAlg : verify (F.generator d)
      (fun _ _ _ => (ofBits (List.ofFn c₂) : ZMod (F.order d))) u msg
      ⟨Rsig, (ofBits ((Decoder.bits.pair Decoder.bits).decode sig).2 : ZMod (F.order d))⟩ := hv₂
  have hext := extract_eq_of_verify (F.generator_ne_zero d) hpreAlg hsigAlg hR_carrier
  simpa only [schnorrExtractWit, extract, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg] using hext

/-! ### Cross-chain atomic-swap transfer and marginal unlinkability -/

private theorem zmod_eq_cast {q₁ q₂ : ℕ} (h : q₁ = q₂) (a : ℕ) (t : ZMod q₂)
    (ha : (a : ZMod q₂) = t) : (a : ZMod q₁) = (h ▸ t : ZMod q₁) := by
  subst h; exact ha

/-- Two-party cross-chain atomic-swap transfer across two prime-order group families with matching
group order: given Bob's adapted signature `sigB` for `psB` on chain 2 under statement
`t • g₂`, `F₂.schnorrExtractWit` extracts the witness word so `F₁.schnorrAdapt` turns Alice's
valid pre-signature `psA` on chain 1 into a valid signature accepted by `F₁.schnorrROMVerify`. -/
theorem atomicSwap_extract_and_adapt_roOracle
    (F₁ F₂ : PrimeOrderGroupFamily) (d₁ : F₁.Desc) (d₂ : F₂.Desc)
    (hord : F₁.order d₁ = F₂.order d₂) (m₁ m₂ : ℕ)
    (u₁ : F₁.Carrier d₁) (u₂ : F₂.Carrier d₂) (t : ZMod (F₂.order d₂))
    (msg₁ msg₂ psA psB sigB : List Bool)
    (cA cA' : List (List Bool × BitString m₁))
    (cB cB₁ cB₂ : List (List Bool × BitString m₂))
    (hpreA : (true, cA') ∈ (ProbOracleComp.runWith (roWordReply m₁)
      (F₁.schnorrPreVerify d₁ m₁ (F₁.encode d₁ u₁)
        (F₁.encode d₁ ((hord ▸ t : ZMod (F₁.order d₁)) • F₁.generator d₁)) msg₁ psA) cA).support)
    (hpreB : (true, cB₁) ∈ (ProbOracleComp.runWith (roWordReply m₂)
      (F₂.schnorrPreVerify d₂ m₂ (F₂.encode d₂ u₂)
        (F₂.encode d₂ (t • F₂.generator d₂)) msg₂ psB) cB).support)
    (hsigB : (true, cB₂) ∈ (ProbOracleComp.runWith (roWordReply m₂)
      (F₂.schnorrROMVerify d₂ m₂ (F₂.encode d₂ u₂) msg₂ sigB) cB₁).support)
    (hRB : ((Decoder.bits.pair Decoder.bits).decode sigB).1 =
      F₂.add (d₂, ((Decoder.bits.pair Decoder.bits).decode psB).1,
        F₂.encode d₂ (t • F₂.generator d₂))) :
    ProbOracleComp.runWith (roWordReply m₁)
      (F₁.schnorrROMVerify d₁ m₁ (F₁.encode d₁ u₁) msg₁
        (F₁.schnorrAdapt d₁ psA (F₂.schnorrExtractWit d₂ psB sigB))) cA' =
      PMF.pure (true, cA') := by
  have hext : (ofBits (F₂.schnorrExtractWit d₂ psB sigB) : ZMod (F₂.order d₂)) = t :=
    F₂.ofBits_schnorrExtractWit_eq_of_verify d₂ m₂ u₂ t msg₂ psB sigB cB cB₁ cB₂ hpreB hsigB hRB
  have hlt : ofBits (F₂.schnorrExtractWit d₂ psB sigB) < F₂.order d₂ := by
    simp only [schnorrExtractWit, ofBits_bits]
    exact Nat.mod_lt _ (F₂.prime_order d₂).pos
  have henc₁ : F₂.schnorrExtractWit d₂ psB sigB =
      F₁.encScalar d₁ (hord ▸ t : ZMod (F₁.order d₁)) := by
    have hlt₁ : ofBits (F₂.schnorrExtractWit d₂ psB sigB) < F₁.order d₁ := hord ▸ hlt
    have hext₁ := zmod_eq_cast hord _ t hext
    rw [← hext₁, encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast_of_lt hlt₁]
    simp only [schnorrExtractWit, ofBits_bits]
  rw [henc₁]
  exact F₁.schnorrROMVerify_schnorrAdapt_of_preVerify d₁ m₁ u₁ (hord ▸ t) msg₁ psA cA cA' hpreA

private theorem runWith_schnorrAdapt_preSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x t : ZMod (F.order d)) (msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (do
        let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
        return F.schnorrAdapt d ps (F.encScalar d t)) state =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d ((r + t) • F.generator d),
              F.encScalar d (r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st') := by
  rw [ProbOracleComp.runWith_bind, F.runWith_schnorrPreSign n d reply x (t • F.generator d) msg
    state, PMF.bind_bind]
  congr 1 with r : 1
  rw [PMF.bind_map, add_smul]
  change (reply _ state).bind _ = (reply _ state).bind (PMF.pure ∘ _)
  refine congrArg (PMF.bind _) (funext fun ans : BitString m × Store => ?_)
  rcases ans with ⟨c, st'⟩
  have hs : (r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x) + t =
      r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x := by ring
  simp only [Function.comp_apply, ProbOracleComp.runWith_pure, preSign]
  rw [F.schnorrAdapt_encScalar d
    ⟨r • F.generator d, r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x⟩ t]
  simp only [AdaptorSig.adapt, hs]

private theorem runWith_schnorrROMSign_law (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x : ZMod (F.order d)) (msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.schnorrROMSign n d m (F.encScalar d x) msg) state =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d (r • F.generator d),
              F.encScalar d (r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st') := by
  unfold schnorrROMSign
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
  congr 1 with r : 1
  have hnonce : (r % F.order d).bits = F.encScalar d (r : ZMod (F.order d)) := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
  simp only [Function.comp_def, hnonce, schnorrCommitBits_encScalar, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.bind_map, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
  have hc : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
  simp only [Function.comp_apply, hc, schnorrRespondBits_encScalar, Prod.map_apply, id_eq]

/-- **Marginal unlinkability**: for every secret key `x`, witness `t`, message `msg`, and stateful
`m`-bit hash oracle `reply`, adapting an honest pre-signature is within statistical distance
`2 / 2 ^ n` of generating a fresh standard Schnorr signature (jointly with the final oracle state).
Here `1 / 2 ^ n` comes from `sampleExp` in `schnorrPreSign`, `0` from
`AdaptorSig.preSignAdaptProb_eq_schnorrSignProb`, and `1 / 2 ^ n` from `sampleExp` in
`schnorrROMSign`. -/
theorem closeTo_schnorrAdapt_schnorrROMSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x t : ZMod (F.order d)) (msg : List Bool) (state : Store) :
    CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (do
          let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
          return F.schnorrAdapt d ps (F.encScalar d t))
        state)
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.schnorrROMSign n d m (F.encScalar d x) msg)
        state)
      (2 / 2 ^ n : ℝ≥0) := by
  have hstep1 : CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (do
          let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
          return F.schnorrAdapt d ps (F.encScalar d t)) state)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d ((r + t) • F.generator d),
              F.encScalar d (r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st'))
      (1 / 2 ^ n : ℝ≥0) := by
    rw [runWith_schnorrAdapt_preSign]
    exact ((F.closeTo_uniform_sampleExp n d).symm).bind_left _
  have hideal :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d ((r + t) • F.generator d),
              F.encScalar d (r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st')) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d (r • F.generator d),
              F.encScalar d (r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st')) := by
    conv_rhs =>
      rw [← Probability.PMF.uniformOfFintype_map_add_right t, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    change (reply _ state).bind (PMF.pure ∘ _) = (reply _ state).bind (PMF.pure ∘ _)
    refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
    simp only [Function.comp_apply]
  have hstep2 : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d (r • F.generator d),
              F.encScalar d (r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st'))
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.schnorrROMSign n d m (F.encScalar d x) msg) state)
      (1 / 2 ^ n : ℝ≥0) := by
    rw [runWith_schnorrROMSign_law]
    exact (F.closeTo_uniform_sampleExp n d).bind_left _
  rw [hideal] at hstep1
  have hsum : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, show (1 / 2 ^ n : ℝ≥0) + 1 / 2 ^ n = 2 / 2 ^ n by ring]
  exact hsum ▸ hstep1.trans hstep2

private theorem runWith_schnorrReverseAdapt_roSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x t : ZMod (F.order d)) (msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      ((fun sig => F.schnorrReverseAdapt d sig (F.encScalar d t)) <$>
        F.schnorrROMSign n d m (F.encScalar d x) msg) state =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            let sig : SchnorrSig (F.Carrier d) (F.order d) :=
              ⟨r • F.generator d, r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x⟩
            (encProd encBits encBits
              (F.encode d ((adaptEquiv (F.generator d) t).symm sig).R,
                F.encScalar d ((adaptEquiv (F.generator d) t).symm sig).sHat), st') := by
  rw [ProbOracleComp.runWith_map, runWith_schnorrROMSign_law, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  rw [PMF.map_comp]
  change (reply _ state).bind (PMF.pure ∘ _) = (reply _ state).bind (PMF.pure ∘ _)
  refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  exact congrArg PMF.pure (Prod.ext (F.schnorrReverseAdapt_encScalar d
    ⟨r • F.generator d, r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x⟩ t) rfl)

/-- Statistical `2 / 2 ^ n` closeness between `schnorrPreSign` on `t • g` and reverse-adapting
`schnorrROMSign` by `t`, for every stateful `m`-bit hash oracle. -/
theorem closeTo_schnorrReverseAdapt_schnorrROMSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x t : ZMod (F.order d)) (msg : List Bool) (state : Store) :
    CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg) state)
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        ((fun sig => F.schnorrReverseAdapt d sig (F.encScalar d t)) <$>
          F.schnorrROMSign n d m (F.encScalar d x) msg) state)
      (2 / 2 ^ n : ℝ≥0) := by
  have hstep1 : CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg) state)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
          fun (c, st') =>
            let ps := preSign (F.generator d)
              (fun _ _ _ => (ofBits (List.ofFn c) : ZMod (F.order d))) x msg (t • F.generator d) r
            (encProd encBits encBits (F.encode d ps.R, F.encScalar d ps.sHat), st'))
      (1 / 2 ^ n : ℝ≥0) := by
    rw [runWith_schnorrPreSign]
    simp only [add_smul]
    exact ((F.closeTo_uniform_sampleExp n d).symm).bind_left _
  have hideal :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
          fun (c, st') =>
            let ps := preSign (F.generator d)
              (fun _ _ _ => (ofBits (List.ofFn c) : ZMod (F.order d))) x msg (t • F.generator d) r
            (encProd encBits encBits (F.encode d ps.R, F.encScalar d ps.sHat), st')) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            let sig : SchnorrSig (F.Carrier d) (F.order d) :=
              ⟨r • F.generator d, r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x⟩
            (encProd encBits encBits
              (F.encode d ((adaptEquiv (F.generator d) t).symm sig).R,
                F.encScalar d ((adaptEquiv (F.generator d) t).symm sig).sHat), st')) := by
    conv_rhs =>
      rw [← Probability.PMF.uniformOfFintype_map_add_right t, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
    have hs : r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x - t =
        r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x := by ring
    simp only [Function.comp_apply, preSign, adaptEquiv, Equiv.coe_fn_symm_mk, add_smul,
      add_sub_cancel_right, hs]
  have hstep2 : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            let sig : SchnorrSig (F.Carrier d) (F.order d) :=
              ⟨r • F.generator d, r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x⟩
            (encProd encBits encBits
              (F.encode d ((adaptEquiv (F.generator d) t).symm sig).R,
                F.encScalar d ((adaptEquiv (F.generator d) t).symm sig).sHat), st'))
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        ((fun sig => F.schnorrReverseAdapt d sig (F.encScalar d t)) <$>
          F.schnorrROMSign n d m (F.encScalar d x) msg) state)
      (1 / 2 ^ n : ℝ≥0) := by
    rw [runWith_schnorrReverseAdapt_roSign]
    exact (F.closeTo_uniform_sampleExp n d).bind_left _
  rw [hideal] at hstep1
  have hsum : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, show (1 / 2 ^ n : ℝ≥0) + 1 / 2 ^ n = 2 / 2 ^ n by ring]
  exact hsum ▸ hstep1.trans hstep2

end Cslib.Crypto.PrimeOrderGroupFamily
