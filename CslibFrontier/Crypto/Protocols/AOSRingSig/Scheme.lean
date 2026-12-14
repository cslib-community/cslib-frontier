/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.SchnorrSignature.WordROM
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Repeat
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Word-Level CDS-Style and Homogeneous Schnorr AOS Ring Signatures

This module lifts the fixed-group algebraic core in `CslibFrontier.Crypto.Protocols.AOSRingSig` to
uniform strict-PPT and oracle-PPT word algorithms over a `PrimeOrderGroupFamily`:

1. **Canonical word codecs (`enc_structure` + `Decoder`)**:
   * `CDSRingSigWord` (`encCDSRingSigWord`): CDS signature triple `(commits, chals, resps)`.
   * `AOSRingSigWord` (`encAOSRingSigWord`): Abe–Ohkubo–Suzuki cyclic signature `(c0, resps)`.
   * `RingSignQuery` (`encRingSignQuery`): signing query `(signer, msg)`.
   * `RingHashInput` (`encRingHashInput`): domain-separated hash point `(ring, msg, point)`.
   * `isCanonicalScalar`: canonical `ZMod q` representative check `(ofBits w % q).bits == w`.

2. **Word-level signing, verification, completeness bridges, and PPT certificates**:
   * `ringKeyGen`, `ringIdealKeyGen`: sampling an `m`-member ring via `schnorrSigKeyGen`
     (certified strict PPT and `m / 2 ^ n`-close to uniform `ringIdealKeyGen`).
   * `cdsRingSign`, `cdsRingVerify`: word-level CDS-style ring signatures
     ([CramerDamgardSchoenmakers1994]) with oracle-PPT certificates and completeness via
     `AOSRingSig.verify_sign`.
   * `aosRingSign`, `aosRingVerify`: word-level homogeneous Schnorr AOS cyclic-chain signatures
     (Abe–Ohkubo–Suzuki, ASIACRYPT 2002) with shared loop primitive `aosWalkStep`, oracle-PPT
     certificates, and completeness via `AOSRingSig.aosVerify_aosSign`.

## Scope

This module lifts only the fixed-group algebraic core in `CslibFrontier.Crypto.Protocols.AOSRingSig`
to canonical word codecs, strict-PPT / oracle-PPT algorithms, and exact completeness bridges over
any `PrimeOrderGroupFamily` with homogeneous Schnorr keys; heterogeneous-key AOS rings, linkability,
and asymptotic security reductions are in `AOSRingSig.Anonymity` and `AOSRingSig.Security` (still
for homogeneous Schnorr fixed rings). `RingAnonQuery` encodes fixed-ring challenge queries
`(i0, i1, msg)`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.CDSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.encCDSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.decoderCDSRingSigWord`: canonical CDS signature codec.
* `Cslib.Crypto.Protocols.AOSRingSig.AOSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.encAOSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.decoderAOSRingSigWord`: canonical AOS signature codec.
* `Cslib.Crypto.Protocols.AOSRingSig.RingSignQuery`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingAnonQuery`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingHashInput`: canonical signing, fixed-ring anonymity, and
  domain-separated RO query codecs.
* `Cslib.Crypto.Protocols.AOSRingSig.ringKeyGen`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringIdealKeyGen`: ring key generation and ideal law.
* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingSign`,
  `Cslib.Crypto.Protocols.AOSRingSig.cdsRingVerify`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosRingSign`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosRingVerify`: word-level signing and verification.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.closeTo_ringKeyGen`: total-variation closeness of `ringKeyGen`
  to `ringIdealKeyGen`.
* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingVerify_cdsRingSign_evalWith`: deterministic RO
  completeness of `cdsRingSign` / `cdsRingVerify`.
* `Cslib.Crypto.Protocols.AOSRingSig.aosRingVerify_aosSign_evalWith`: deterministic RO
  completeness of `aosRingSign` / `aosRingVerify`.

## References

* [R. Cramer, I. Damgård, B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design
  of Witness Hiding Protocols*][CramerDamgardSchoenmakers1994].
* M. Abe, M. Ohkubo, K. Suzuki, *1-out-of-n Signatures from a Variety of Keys*, ASIACRYPT 2002.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Probability Turing.MultiTapeTM Protocols.ROMSignature
open scoped ENNReal NNReal

/-! ### Canonical Codecs and Word Helpers -/

/-- Word-level CDS-style ring signature: commitment, challenge, and response word lists. -/
@[ext] structure CDSRingSigWord where
  /-- Commitment words for all ring positions. -/
  commits : List (List Bool)
  /-- Challenge words for all ring positions. -/
  chals : List (List Bool)
  /-- Response words for all ring positions. -/
  resps : List (List Bool)
  deriving DecidableEq

/-- Canonical encoding of `CDSRingSigWord`. -/
enc_structure encCDSRingSigWord : CDSRingSigWord where
  commits : (encList encBits), chals : (encList encBits), resps : (encList encBits)

/-- Total polynomial-time decoder for `CDSRingSigWord`. -/
def decoderCDSRingSigWord : Decoder encCDSRingSigWord :=
  (Decoder.bits.list.pair (Decoder.bits.list.pair Decoder.bits.list)).map
    (fun (c, z, s) => ⟨c, z, s⟩) (fun x => (x.commits, x.chals, x.resps))
    (fun _ => rfl) (fun _ => rfl)

/-- Word-level homogeneous Schnorr AOS cyclic ring signature: initial challenge and responses. -/
@[ext] structure AOSRingSigWord where
  /-- Initial challenge word `c₀` at ring index `0`. -/
  c0 : List Bool
  /-- Response words `sᵢ` for all ring positions. -/
  resps : List (List Bool)
  deriving DecidableEq

/-- Canonical encoding of `AOSRingSigWord`. -/
enc_structure encAOSRingSigWord : AOSRingSigWord where
  c0 : encBits, resps : (encList encBits)

/-- Total polynomial-time decoder for `AOSRingSigWord`. -/
def decoderAOSRingSigWord : Decoder encAOSRingSigWord :=
  (Decoder.bits.pair Decoder.bits.list).map
    (fun (c0, resps) => ⟨c0, resps⟩) (fun x => (x.c0, x.resps))
    (fun _ => rfl) (fun _ => rfl)

/-- Word-level ring signing oracle query: target ring slot and message word. -/
@[ext] structure RingSignQuery where
  /-- Ring member index in binary. -/
  signer : ℕ
  /-- Message bit word. -/
  msg : List Bool
  deriving DecidableEq

/-- Canonical encoding of `RingSignQuery`. -/
enc_structure encRingSignQuery : RingSignQuery where
  signer : encNat, msg : encBits

/-- Total polynomial-time decoder for `RingSignQuery`. -/
def decoderRingSignQuery : Decoder encRingSignQuery :=
  (Decoder.nat.pair Decoder.bits).map
    (fun (signer, msg) => ⟨signer, msg⟩) (fun x => (x.signer, x.msg))
    (fun _ => rfl) (fun _ => rfl)

/-- Domain-separated random-oracle query input for both CDS and AOS ring signatures. -/
@[ext] structure RingHashInput where
  /-- Encoded public-key ring. -/
  ring : List (List Bool)
  /-- Message bit word. -/
  msg : List Bool
  /-- Commitment tuple word (CDS) or single ephemeral point word `Rᵢ` (AOS). -/
  point : List Bool
  deriving DecidableEq

/-- Canonical encoding of `RingHashInput`. -/
enc_structure encRingHashInput : RingHashInput where
  ring : (encList encBits), msg : encBits, point : encBits

/-- Word-level fixed-ring anonymity challenge query: candidate signer slot indices `(i0, i1)`
within the game's ring and message word `msg`. -/
@[ext] structure RingAnonQuery where
  /-- First signer slot index (`b = false`). -/
  i0 : ℕ
  /-- Second signer slot index (`b = true`). -/
  i1 : ℕ
  /-- Message bit word. -/
  msg : List Bool
  deriving DecidableEq

/-- Canonical encoding of `RingAnonQuery`. -/
enc_structure encRingAnonQuery : RingAnonQuery where
  i0 : encNat, i1 : encNat, msg : encBits

/-- Total polynomial-time decoder for `RingAnonQuery`. -/
def decoderRingAnonQuery : Decoder encRingAnonQuery :=
  (Decoder.nat.pair (Decoder.nat.pair Decoder.bits)).map
    (fun (i0, i1, msg) => ⟨i0, i1, msg⟩)
    (fun x => (x.i0, x.i1, x.msg))
    (fun _ => rfl) (fun _ => rfl)

/-- Canonical scalar check modulo `q`: true iff `w = (x.val).bits` for some `x : ZMod q`. -/
def isCanonicalScalar (q : ℕ) (w : List Bool) : Bool :=
  (ofBits w % q).bits == w

/-- `isCanonicalScalar` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isCanonicalScalar {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → List Bool} (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => isCanonicalScalar (q a) (w a)) encIn encBool := by
  unfold isCanonicalScalar
  have h1 : ComputableInPolyTime (fun a => ofBits (w a)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp hw
  have h2 : ComputableInPolyTime (fun a => (ofBits (w a) % q a).bits) encIn encBits :=
    (ComputableInPolyTime.binary_mod' h1 hq).encoding_comp
  exact h2.beq hw

/-- Characterization of canonical scalar words modulo `q ≠ 0`. -/
theorem isCanonicalScalar_eq_true_iff {q : ℕ} [NeZero q] (w : List Bool) :
    isCanonicalScalar q w = true ↔ ∃ x : ZMod q, w = x.val.bits := by
  simp only [isCanonicalScalar, beq_iff_eq]
  refine ⟨fun h => ⟨(ofBits w : ZMod q), by simpa [ZMod.val_natCast] using h.symm⟩, ?_⟩
  rintro ⟨x, rfl⟩
  simp [Nat.mod_eq_of_lt x.val_lt]

@[simp] theorem isCanonicalScalar_zmod_val_bits {q : ℕ} [NeZero q] (x : ZMod q) :
    isCanonicalScalar q x.val.bits = true :=
  (isCanonicalScalar_eq_true_iff _).mpr ⟨x, rfl⟩

/-- Modular sum of binary-encoded scalar words modulo `q` (returning `0` when `q = 0`). -/
def sumMod (q : ℕ) (ws : List (List Bool)) : ℕ :=
  ws.foldl (fun acc w => if q == 0 then 0 else (acc + ofBits w) % q) 0

private theorem sumMod_foldl_eq {q : ℕ} [NeZero q] (ws : List (List Bool)) (init : ℕ) :
    ((ws.foldl (fun acc w => if q == 0 then 0 else (acc + ofBits w) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) + (ws.map (fun w => (ofBits w : ZMod q))).sum := by
  have hq : (q == 0) = false := beq_false_of_ne (NeZero.ne q)
  have hfn : (fun acc w => if (q == 0) = true then 0 else (acc + ofBits w) % q) =
      (fun acc w => (acc + ofBits w) % q) := by
    funext acc w; simp [hq]
  simp only [hfn]
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add, add_assoc]

/-- `sumMod q ws` reduces modulo `q` to the sum of interpreted `ZMod q` scalars. -/
theorem sumMod_cast {q : ℕ} [NeZero q] (ws : List (List Bool)) :
    ((sumMod q ws : ℕ) : ZMod q) = (ws.map (fun w => (ofBits w : ZMod q))).sum := by
  simpa only [sumMod, Nat.cast_zero, zero_add] using sumMod_foldl_eq ws 0

/-- `sumMod q ws` is strictly below `q` whenever `0 < q`. -/
theorem sumMod_lt {q : ℕ} (hq : 0 < q) (ws : List (List Bool)) : sumMod q ws < q := by
  unfold sumMod
  have hne : (q == 0) = false := beq_false_of_ne hq.ne'
  cases ws using List.reverseRecOn with
  | nil => simpa
  | append_singleton ws w =>
    rw [List.foldl_append]
    simpa [hne] using Nat.mod_lt _ hq

private theorem sumMod_foldl_le (q : ℕ) (ws : List (List Bool)) :
    ws.foldl (fun acc w => if q == 0 then 0 else (acc + ofBits w) % q) 0 ≤ q := by
  cases ws using List.reverseRecOn with
  | nil => simp
  | append_singleton ws w =>
    rw [List.foldl_append]
    by_cases hq : q = 0
    · subst hq; simp
    · have hne : (q == 0) = false := beq_false_of_ne hq
      simp only [List.foldl_cons, List.foldl_nil, hne, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le

/-- `sumMod` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sumMod {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {ws : γ → List (List Bool)} (hq : ComputableInPolyTime q encIn encNat)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun a => sumMod (q a) (ws a)) encIn encNat := by
  have hq' : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1)
      (encProd (encProd encNat encNat) encBits) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.fst (encProd encNat encNat) encBits)
  have hacc : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2)
      (encProd (encProd encNat encNat) encBits) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.fst (encProd encNat encNat) encBits)
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => ofBits p.2)
      (encProd (encProd encNat encNat) encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.snd (encProd encNat encNat) encBits)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        if p.1.1 == 0 then 0 else (p.1.2 + ofBits p.2) % p.1.1)
      (encProd (encProd encNat encNat) encBits) encNat :=
    (hq'.beq (ComputableInPolyTime.const 0)).ite' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hacc hw) hq')
  refine ComputableInPolyTime.foldlWith (encA := encBits) (encB := encNat)
    (encL := encList encBits) (encP := encNat)
    (step := fun q b w => if q == 0 then 0 else (b + ofBits w) % q)
    hq hws (ComputableInPolyTime.const 0) hstep hq.polyBounded_length fun a i _ => ?_
  simpa only using length_encNat_mono (sumMod_foldl_le (q a) ((ws a).take i))

/-! ### Ring Key Generation -/

section KeyGen

variable (F : PrimeOrderGroupFamily)

/-- Sample `m` independent Schnorr key pairs `(pk, sk)` at security parameter `n` and group `d`. -/
noncomputable def ringKeyGen (n : ℕ) (d : F.Desc) (m : ℕ) :
    ProbComp (List (List Bool) × List (List Bool)) := do
  let pairs ← OracleComp.replicate m (F.schnorrSigKeyGen n d)
  return (pairs.map Prod.fst, pairs.map Prod.snd)

/-- Ideal uniform ring key generation: `m` independent draws from `F.schnorrIdealKeyGen d`. -/
noncomputable def ringIdealKeyGen (d : F.Desc) (m : ℕ) :
    PMF (List (List Bool) × List (List Bool)) :=
  (PMF.iid (F.schnorrIdealKeyGen d) m).map fun pairs =>
    let l := List.ofFn pairs
    (l.map Prod.fst, l.map Prod.snd)

/-- Every supported key pair produced by `ringKeyGen` has `m` keys, all in `Set.range F.encode`. -/
theorem mem_support_ringKeyGen {n : ℕ} {d : F.Desc} {m : ℕ}
    {res : List (List Bool) × List (List Bool)}
    (h : res ∈ (ProbComp.eval (ringKeyGen F n d m)).support) :
    res.1.length = m ∧ res.2.length = m ∧
      ∀ i : Fin m, ∃ sk : ZMod (F.order d),
        res.1[i.val]? = some (F.encode d (sk • F.generator d)) ∧
        res.2[i.val]? = some (F.encScalar d sk) := by
  simp only [ringKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, ProbComp.mem_support_replicate_iff] at h
  obtain ⟨pairs, ⟨hlen, hpairs⟩, rfl⟩ := h
  refine ⟨by simp [hlen], by simp [hlen], fun i => ?_⟩
  have hmem : pairs[i.val] ∈ pairs := List.getElem_mem (by omega)
  have hfi := hpairs _ hmem
  rw [F.eval_schnorrSigKeyGen] at hfi
  obtain ⟨sk, -, hsk⟩ := (PMF.mem_support_map_iff _ _ _).mp hfi
  have hget : pairs[i.val]? = some pairs[i.val] := List.getElem?_eq_getElem (by omega)
  refine ⟨sk, ?_, ?_⟩
  · simp [List.getElem?_map, hget, ← hsk]
  · simp [List.getElem?_map, hget, ← hsk]

/-- `ringKeyGen` is uniformly strict PPT in `(n, d, m)` (with `n` and `m` unary). -/
@[fun_prop] theorem isPPTOn_ringKeyGen :
    IsPPTOn (encProd encUnary (encProd F.encDesc encUnary))
      (encProd (encList encBits) (encList encBits))
      (fun x : ℕ × F.Desc × ℕ => ringKeyGen F x.1 x.2.1 x.2.2) := by
  have hpair : IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) (encProd encBits encBits)
      (fun x : ℕ × F.Desc × ℕ => F.schnorrSigKeyGen x.1 x.2.1) :=
    (F.isPPTOn_schnorrSigKeyGen).preprocess
      (prepare := fun x : ℕ × F.Desc × ℕ => (x.1, x.2.1)) (by fun_prop)
  have hrep : IsPPTOn (encProd encUnary (encProd F.encDesc encUnary))
      (encList (encProd encBits encBits))
      (fun x : ℕ × F.Desc × ℕ => OracleComp.replicate x.2.2 (F.schnorrSigKeyGen x.1 x.2.1)) :=
    hpair.replicate (by fun_prop)
  have hfst : ComputableInPolyTime
      (fun l : List (List Bool × List Bool) => l.map Prod.fst)
      (encList (encProd encBits encBits)) (encList encBits) := by fun_prop
  have hsnd : ComputableInPolyTime
      (fun l : List (List Bool × List Bool) => l.map Prod.snd)
      (encList (encProd encBits encBits)) (encList encBits) := by fun_prop
  exact (hrep.map (output := encProd (encList encBits) (encList encBits))
    (hfst.prod hsnd)).congr fun x => by simp [ringKeyGen, bind_pure_comp]

/-- `ringKeyGen` is within `m / 2 ^ n` in statistical distance of `ringIdealKeyGen`. -/
theorem closeTo_ringKeyGen (n : ℕ) (d : F.Desc) (m : ℕ) :
    CloseTo (ringIdealKeyGen F d m) (ProbComp.eval (ringKeyGen F n d m))
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  unfold ringIdealKeyGen ringKeyGen
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hiid : CloseTo ((PMF.iid (F.schnorrIdealKeyGen d) m).map List.ofFn)
      ((PMF.iid (ProbComp.eval (F.schnorrSigKeyGen n d)) m).map List.ofFn)
      (((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [← PMF.piFin_const, ← PMF.piFin_const]
    exact (CloseTo.piFin fun _ : Fin m => F.closeTo_schnorrSigKeyGen n d).map List.ofFn
  rw [ProbComp.eval_replicate_iid]
  have hrhs : (PMF.map List.ofFn (PMF.iid (F.schnorrSigKeyGen n d).eval m)).bind
      (fun a => PMF.pure (List.map Prod.fst a, List.map Prod.snd a)) =
      (PMF.iid (F.schnorrSigKeyGen n d).eval m).map
        (fun x => (List.map Prod.fst (List.ofFn x), List.map Prod.snd (List.ofFn x))) := by
    simpa only [PMF.map_comp, Function.comp_def] using
      (PMF.bind_pure_comp (fun l : List (List Bool × List Bool) =>
        (l.map Prod.fst, l.map Prod.snd))
        (PMF.map List.ofFn (PMF.iid (F.schnorrSigKeyGen n d).eval m)))
  rw [hrhs]
  simpa only [PMF.map_comp, Function.comp_def, ENNReal.coe_mul] using
    hiid.map (fun l => (l.map Prod.fst, l.map Prod.snd))

end KeyGen

/-! ### CDS-Style Ring Signature Word Algorithms -/

section CDS

variable (F : PrimeOrderGroupFamily)

/-- Computes the list of commitment bitstrings for the CDS-style ring signature given signer index
`π`, real commitment randomness `r`, simulated challenges `cs`, and responses `ss`. -/
def cdsCommitList (d : F.Desc) (pkGen : List Bool) (ring : List (List Bool)) (π : ℕ)
    (r : ℕ) (cs ss : List ℕ) : List (List Bool) :=
  let q := F.order d
  (ring.zipIdx).map fun (pk, i) =>
    if i == π then F.smul (d, r, pkGen)
    else F.add (d, F.smul (d, ss.getD i 0, pkGen),
      F.smul (d, (q - cs.getD i 0 % q) % q, pk))

private theorem computableInPolyTime_cdsCommitList {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ring : γ → List (List Bool)} {π r : γ → ℕ}
    {cs ss : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hring : ComputableInPolyTime ring encIn (encList encBits))
    (hπ : ComputableInPolyTime π encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat)
    (hcs : ComputableInPolyTime cs encIn (encList encNat))
    (hss : ComputableInPolyTime ss encIn (encList encNat)) :
    ComputableInPolyTime (fun a => cdsCommitList F (d a)
      (F.encode (d a) (F.generator (d a))) (ring a) (π a) (r a) (cs a) (ss a))
      encIn (encList encBits) := by
  unfold cdsCommitList
  have hzip : ComputableInPolyTime (fun a => (ring a).zipIdx) encIn
      (encList (encProd encBits encUnary)) :=
    (ComputableInPolyTime.zipIdx encBits).comp hring
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hp1 : ComputableInPolyTime (fun p : γ × List Bool × ℕ => p.1)
      (encProd encIn (encProd encBits encUnary)) encIn := by fun_prop
  have hp2 : ComputableInPolyTime (fun p : γ × List Bool × ℕ => p.2.1)
      (encProd encIn (encProd encBits encUnary)) encBits := by fun_prop
  have hi : ComputableInPolyTime (fun p : γ × List Bool × ℕ => p.2.2)
      (encProd encIn (encProd encBits encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hiU : ComputableInPolyTime (fun p : γ × List Bool × ℕ => p.2.2)
      (encProd encIn (encProd encBits encUnary)) encUnary := by fun_prop
  have hcs_i : ComputableInPolyTime (fun p : γ × List Bool × ℕ => (cs p.1).getD p.2.2 0)
      (encProd encIn (encProd encBits encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput (hcs.comp hp1) hiU 0
  have hss_i : ComputableInPolyTime (fun p : γ × List Bool × ℕ => (ss p.1).getD p.2.2 0)
      (encProd encIn (encProd encBits encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput (hss.comp hp1) hiU 0
  have hd1 := hd.comp hp1
  have hgen := F.computableInPolyTime_encode_generator hd1
  have hq := F.computableInPolyTime_order_comp hd1
  have hr1 : ComputableInPolyTime (fun p : γ × List Bool × ℕ => r p.1)
      (encProd encIn (encProd encBits encUnary)) encNat := hr.comp hp1
  have hπ1 : ComputableInPolyTime (fun p : γ × List Bool × ℕ => π p.1)
      (encProd encIn (encProd encBits encUnary)) encNat := hπ.comp hp1
  have hcond : ComputableInPolyTime (fun p : γ × List Bool × ℕ => p.2.2 == π p.1)
      (encProd encIn (encProd encBits encUnary)) encBool :=
    hi.beq hπ1
  have hyes : ComputableInPolyTime
      (fun p : γ × List Bool × ℕ =>
        F.smul (d p.1, r p.1, F.encode (d p.1) (F.generator (d p.1))))
      (encProd encIn (encProd encBits encUnary)) encBits := by fun_prop
  have hno : ComputableInPolyTime
      (fun p : γ × List Bool × ℕ =>
        F.add (d p.1, F.smul (d p.1, (ss p.1).getD p.2.2 0,
          F.encode (d p.1) (F.generator (d p.1))),
          F.smul (d p.1, (F.order (d p.1) - (cs p.1).getD p.2.2 0 % F.order (d p.1)) %
            F.order (d p.1), p.2.1)))
      (encProd encIn (encProd encBits encUnary)) encBits := by
    have hmod1 : ComputableInPolyTime
        (fun p : γ × List Bool × ℕ => (cs p.1).getD p.2.2 0 % F.order (d p.1))
        (encProd encIn (encProd encBits encUnary)) encNat :=
      ComputableInPolyTime.binary_mod' hcs_i hq
    have hsub1 : ComputableInPolyTime
        (fun p : γ × List Bool × ℕ => F.order (d p.1) - (cs p.1).getD p.2.2 0 % F.order (d p.1))
        (encProd encIn (encProd encBits encUnary)) encNat :=
      ComputableInPolyTime.binary_sub' hq hmod1
    have hexp : ComputableInPolyTime
        (fun p : γ × List Bool × ℕ =>
          (F.order (d p.1) - (cs p.1).getD p.2.2 0 % F.order (d p.1)) % F.order (d p.1))
        (encProd encIn (encProd encBits encUnary)) encNat :=
      ComputableInPolyTime.binary_mod' hsub1 hq
    exact F.computableInPolyTime_add_comp hd1
      (F.computableInPolyTime_smul_comp hd1 hss_i hgen)
      (F.computableInPolyTime_smul_comp hd1 hexp hp2)
  exact hcond.ite' hyes hno

/-- Sums all challenge entries in `cs` modulo `q`, skipping index `π`. -/
def cdsOtherSum (q : ℕ) (π : ℕ) (cs : List ℕ) : ℕ :=
  ((cs.zipIdx).foldl (fun acc (c, i) =>
    if q == 0 then 0 else if i == π then acc % q else (acc + c) % q) 0) % q

@[fun_prop]
theorem computableInPolyTime_cdsOtherSum {γ : Type} {encIn : γ ↪ List Bool}
    {q π : γ → ℕ} {cs : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hπ : ComputableInPolyTime π encIn encNat)
    (hcs : ComputableInPolyTime cs encIn (encList encNat)) :
    ComputableInPolyTime (fun a => cdsOtherSum (q a) (π a) (cs a)) encIn encNat := by
  unfold cdsOtherSum
  have hpar := hq.prod hπ
  have hzip := (ComputableInPolyTime.zipIdx encNat).comp hcs
  have hparP : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.1)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary))
      (encProd encNat encNat) :=
    (ComputableInPolyTime.fst (encProd encNat encNat) encNat).comp
      (ComputableInPolyTime.fst (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary))
  have hq' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.1)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary)) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hparP
  have hπ' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary)) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hparP
  have hacc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary)) encNat :=
    (ComputableInPolyTime.snd (encProd encNat encNat) encNat).comp
      (ComputableInPolyTime.fst (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary))
  have hc' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.2.1)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary)) encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.snd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary))
  have hi' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.2.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd (encProd (encProd encNat encNat) encNat)
          (encProd encNat encUnary)))
  have hstep : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      if p.1.1.1 == 0 then 0
      else if p.2.2 == p.1.1.2 then p.1.2 % p.1.1.1
      else (p.1.2 + p.2.1) % p.1.1.1)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encUnary)) encNat :=
    (hq'.beq (ComputableInPolyTime.const 0)).ite' (ComputableInPolyTime.const 0)
      ((hi'.beq hπ').ite' (ComputableInPolyTime.binary_mod' hacc hq')
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hacc hc') hq'))
  have hfold := ComputableInPolyTime.foldlWith (encA := encProd encNat encUnary) (encB := encNat)
    (encL := encList (encProd encNat encUnary)) (encP := encProd encNat encNat)
    (step := fun qp acc x =>
      if qp.1 == 0 then 0 else if x.2 == qp.2 then acc % qp.1 else (acc + x.1) % qp.1)
    hpar hzip (ComputableInPolyTime.const 0) hstep hq.polyBounded_length fun a i _ => ?_
  · exact ComputableInPolyTime.binary_mod' hfold hq
  · suffices hle : ∀ l : List (ℕ × ℕ),
        l.foldl (fun acc x => if q a == 0 then 0 else if x.2 == π a then acc % q a
          else (acc + x.1) % q a) 0 ≤ q a from
      length_encNat_mono (hle _)
    intro l
    cases l using List.reverseRecOn with
    | nil => simp
    | append_singleton l x =>
      rw [List.foldl_append]
      by_cases hq0 : q a = 0
      · simp [hq0]
      · have hne : (q a == 0) = false := beq_false_of_ne hq0
        simp only [List.foldl_cons, List.foldl_nil, hne, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)).le

/-- Closes the CDS-style ring signature by setting signer `π`'s challenge and response from RO
output `hBits`, encoded into a `CDSRingSigWord` bitstring. -/
def cdsFinishSig (q : ℕ) (π : ℕ) (sk r : ℕ) (commits : List (List Bool))
    (cs ss : List ℕ) (hBits : List Bool) : List Bool :=
  let sumOther := cdsOtherSum q π cs
  let chalPi := (ofBits hBits + q - sumOther % q) % q
  let respPi := (r + chalPi * sk) % q
  let chals := (cs.zipIdx).map fun (c, i) => (if i == π then chalPi else c % q).bits
  let resps := (ss.zipIdx).map fun (s, i) => (if i == π then respPi else s % q).bits
  encCDSRingSigWord ⟨commits, chals, resps⟩

private theorem computableInPolyTime_cdsFinishChals {γ : Type} {encIn : γ ↪ List Bool}
    {q π : γ → ℕ} {cs : γ → List ℕ} {chalPi : γ → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hπ : ComputableInPolyTime π encIn encNat)
    (hcs : ComputableInPolyTime cs encIn (encList encNat))
    (hchalPi : ComputableInPolyTime chalPi encIn encNat) :
    ComputableInPolyTime
      (fun a => ((cs a).zipIdx).map fun (c, i) => (if i == π a then chalPi a else c % q a).bits)
      encIn (encList encBits) := by
  refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encNat).comp hcs) ?_
  have hp1 : ComputableInPolyTime (fun p : γ × ℕ × ℕ => p.1)
      (encProd encIn (encProd encNat encUnary)) encIn :=
    ComputableInPolyTime.fst encIn (encProd encNat encUnary)
  have hi : ComputableInPolyTime (fun p : γ × ℕ × ℕ => p.2.2)
      (encProd encIn (encProd encNat encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))
  have hc1 : ComputableInPolyTime (fun p : γ × ℕ × ℕ => p.2.1)
      (encProd encIn (encProd encNat encUnary)) encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)
  exact ((hi.beq (hπ.comp hp1)).ite' (hchalPi.comp hp1)
    (ComputableInPolyTime.binary_mod' hc1 (hq.comp hp1))).encoding_comp

private theorem computableInPolyTime_cdsFinishSig {γ : Type} {encIn : γ ↪ List Bool}
    {q π : γ → ℕ} {sk r : γ → ℕ} {commits : γ → List (List Bool)}
    {cs ss : γ → List ℕ} {hBits : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encNat)
    (hπ : ComputableInPolyTime π encIn encNat)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat)
    (hcommits : ComputableInPolyTime commits encIn (encList encBits))
    (hcs : ComputableInPolyTime cs encIn (encList encNat))
    (hss : ComputableInPolyTime ss encIn (encList encNat))
    (hhBits : ComputableInPolyTime hBits encIn encBits) :
    ComputableInPolyTime (fun a => cdsFinishSig (q a) (π a) (sk a) (r a) (commits a)
      (cs a) (ss a) (hBits a)) encIn encBits := by
  unfold cdsFinishSig
  have hother : ComputableInPolyTime (fun a => cdsOtherSum (q a) (π a) (cs a)) encIn encNat :=
    computableInPolyTime_cdsOtherSum hq hπ hcs
  have hofBits : ComputableInPolyTime (fun a => ofBits (hBits a)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp hhBits
  have hmodOther : ComputableInPolyTime (fun a => cdsOtherSum (q a) (π a) (cs a) % q a)
      encIn encNat := ComputableInPolyTime.binary_mod' hother hq
  have haddQ : ComputableInPolyTime (fun a => ofBits (hBits a) + q a) encIn encNat :=
    ComputableInPolyTime.binary_add' hofBits hq
  have hsubQ : ComputableInPolyTime
      (fun a => ofBits (hBits a) + q a - cdsOtherSum (q a) (π a) (cs a) % q a)
      encIn encNat := ComputableInPolyTime.binary_sub' haddQ hmodOther
  have hchalPi : ComputableInPolyTime
      (fun a => (ofBits (hBits a) + q a - cdsOtherSum (q a) (π a) (cs a) % q a) % q a)
      encIn encNat := ComputableInPolyTime.binary_mod' hsubQ hq
  have hmulSk : ComputableInPolyTime
      (fun a => (ofBits (hBits a) + q a - cdsOtherSum (q a) (π a) (cs a) % q a) % q a * sk a)
      encIn encNat := ComputableInPolyTime.binary_mul' hchalPi hsk
  have haddR : ComputableInPolyTime
      (fun a => r a + (ofBits (hBits a) + q a - cdsOtherSum (q a) (π a) (cs a) % q a) % q a *
        sk a) encIn encNat := ComputableInPolyTime.binary_add' hr hmulSk
  have hrespPi : ComputableInPolyTime
      (fun a => (r a + (ofBits (hBits a) + q a - cdsOtherSum (q a) (π a) (cs a) % q a) % q a *
        sk a) % q a) encIn encNat := ComputableInPolyTime.binary_mod' haddR hq
  have hchals := computableInPolyTime_cdsFinishChals hq hπ hcs hchalPi
  have hresps := computableInPolyTime_cdsFinishChals hq hπ hss hrespPi
  have hstruct : ComputableInPolyTime
      (fun a => CDSRingSigWord.mk (commits a)
        (((cs a).zipIdx).map fun (c, i) =>
          (if i == π a then (ofBits (hBits a) + q a - cdsOtherSum (q a) (π a) (cs a) % q a) % q a
          else c % q a).bits)
        (((ss a).zipIdx).map fun (s, i) =>
          (if i == π a then
            (r a + (ofBits (hBits a) + q a - cdsOtherSum (q a) (π a) (cs a) % q a) % q a *
              sk a) % q a
          else s % q a).bits))
      encIn encCDSRingSigWord := by fun_prop
  exact ComputableInPolyTime.encoding_comp hstruct

/-- Word-level CDS-style ring signing in the random-oracle model. Returns `[]` on invalid
inputs (`ring = []` or `ring.length ≤ π`). -/
noncomputable def cdsRingSign (n : ℕ) (d : F.Desc) (w : ℕ) (ring : List (List Bool))
    (π : ℕ) (sk msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  if ring.length == 0 || !(π < ring.length) then pure []
  else do
    let r ← ProbOracleComp.sample (F.sampleExp n d)
    let cs ← ProbOracleComp.sample (OracleComp.replicate ring.length (F.sampleExp n d))
    let ss ← ProbOracleComp.sample (OracleComp.replicate ring.length (F.sampleExp n d))
    let commits := cdsCommitList F d (F.encode d (F.generator d)) ring π r cs ss
    let hBits ← List.take w <$> ProbOracleComp.query
      ((), encRingHashInput ⟨ring, msg, encList encBits commits⟩)
    return cdsFinishSig (F.order d) π (ofBits sk) r commits cs ss hBits

private abbrev encRingSignArgs (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encUnary
    (encProd (encList encBits) (encProd encUnary (encProd encBits encBits)))))

private abbrev encRingVerifyArgs (F : PrimeOrderGroupFamily) :
    (F.Desc × ℕ × List (List Bool) × List Bool × List Bool) ↪ List Bool :=
  encProd F.encDesc (encProd encUnary
    (encProd (encList encBits) (encProd encBits encBits)))

private theorem computableInPolyTime_cdsRingSignFin :
    ComputableInPolyTime
      (fun p : ((((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ) × List ℕ) × List Bool =>
        cdsFinishSig (F.order p.1.1.1.1.2.1) p.1.1.1.1.2.2.2.2.1
          (ofBits p.1.1.1.1.2.2.2.2.2.1) p.1.1.1.2
          (cdsCommitList F p.1.1.1.1.2.1 (F.encode p.1.1.1.1.2.1 (F.generator p.1.1.1.1.2.1))
            p.1.1.1.1.2.2.2.1 p.1.1.1.1.2.2.2.2.1 p.1.1.1.2 p.1.1.2 p.1.2)
          p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat))
        (encList encNat)) encBits) encBits := by
  have hcommits : ComputableInPolyTime
      (fun p : ((((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ) × List ℕ) × List Bool =>
        cdsCommitList F p.1.1.1.1.2.1 (F.encode p.1.1.1.1.2.1 (F.generator p.1.1.1.1.2.1))
          p.1.1.1.1.2.2.2.1 p.1.1.1.1.2.2.2.2.1 p.1.1.1.2 p.1.1.2 p.1.2)
      (encProd (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat))
        (encList encNat)) encBits) (encList encBits) :=
    computableInPolyTime_cdsCommitList F (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) (by fun_prop) (by fun_prop)
      (by fun_prop)
  exact computableInPolyTime_cdsFinishSig (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) (by fun_prop) (by fun_prop)
    hcommits (by fun_prop) (by fun_prop) (by fun_prop)

private lemma isOraclePPTOn_cdsRingSignBody :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary
        (encProd (encList encBits) (encProd encUnary (encProd encBits encBits))))))
      encBits
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool => do
        let r ← ProbOracleComp.sample (F.sampleExp x.1 x.2.1)
        let cs ← ProbOracleComp.sample
          (OracleComp.replicate x.2.2.2.1.length (F.sampleExp x.1 x.2.1))
        let ss ← ProbOracleComp.sample
          (OracleComp.replicate x.2.2.2.1.length (F.sampleExp x.1 x.2.1))
        let commits := cdsCommitList F x.2.1 (F.encode x.2.1 (F.generator x.2.1))
          x.2.2.2.1 x.2.2.2.2.1 r cs ss
        let hBits ← List.take x.2.2.1 <$> ProbOracleComp.query
          ((), encRingHashInput ⟨x.2.2.2.1, x.2.2.2.2.2.2, encList encBits commits⟩)
        return cdsFinishSig (F.order x.2.1) x.2.2.2.2.1 (ofBits x.2.2.2.2.2.1)
          r commits cs ss hBits) := by
  have hexp : IsPPTOn (encRingSignArgs F) encNat
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        F.sampleExp x.1 x.2.1) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hrep : IsPPTOn (encRingSignArgs F) (encList encNat)
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        OracleComp.replicate x.2.2.2.1.length (F.sampleExp x.1 x.2.1)) :=
    hexp.replicate (by fun_prop)
  have _ : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ) × List ℕ =>
        cdsCommitList F p.1.1.1.2.1 (F.encode p.1.1.1.2.1 (F.generator p.1.1.1.2.1))
          p.1.1.1.2.2.2.1 p.1.1.1.2.2.2.2.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) (encList encNat))
      (encList encBits) :=
    computableInPolyTime_cdsCommitList F (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) (by fun_prop) (by fun_prop)
      (by fun_prop)
  have hpoint : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ) × List ℕ =>
        encRingHashInput ⟨p.1.1.1.2.2.2.1, p.1.1.1.2.2.2.2.2.2,
          encList encBits (cdsCommitList F p.1.1.1.2.1
            (F.encode p.1.1.1.2.1 (F.generator p.1.1.1.2.1))
            p.1.1.1.2.2.2.1 p.1.1.1.2.2.2.2.1 p.1.1.2 p.1.2 p.2)⟩)
      (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) (encList encNat))
      encBits :=
    ComputableInPolyTime.encoding_comp (by fun_prop)
  have hq : IsOraclePPTOn
      (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) (encList encNat))
      encBits
      (fun p => List.take p.1.1.1.2.2.1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encRingHashInput ⟨p.1.1.1.2.2.2.1, p.1.1.1.2.2.2.2.2.2,
            encList encBits (cdsCommitList F p.1.1.1.2.1
              (F.encode p.1.1.1.2.1 (F.generator p.1.1.1.2.1))
              p.1.1.1.2.2.2.1 p.1.1.1.2.2.2.2.1 p.1.1.2 p.1.2 p.2)⟩)) :=
    IsOraclePPTOn.query_take (Operation := Unit) () hpoint (by fun_prop)
  exact ((hexp.isOraclePPTOn (Operation := Unit)).bind_with
    ((hrep.preprocess (by fun_prop)).isOraclePPTOn.bind_with
      ((hrep.preprocess (by fun_prop)).isOraclePPTOn.bind_with
        (hq.map_with (computableInPolyTime_cdsRingSignFin F))))).congr
    (fun _ _ _ _ => rfl)

/-- `cdsRingSign` is uniformly oracle-PPT in all inputs. -/
@[fun_prop] theorem isOraclePPTOn_cdsRingSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary
        (encProd (encList encBits) (encProd encUnary (encProd encBits encBits))))))
      encBits
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        cdsRingSign F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
          x.2.2.2.2.2.2) := by
  have hcond : ComputableInPolyTime
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        x.2.2.2.1.length == 0 || !(x.2.2.2.2.1 < x.2.2.2.1.length))
      (encRingSignArgs F) encBool := by fun_prop
  exact (IsOraclePPTOn.cond hcond (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
    (isOraclePPTOn_cdsRingSignBody F)).congr fun x _ _ _ => rfl

/-- Precheck for word-level CDS verification. -/
def cdsVerifyPrecheck (d : F.Desc) (ring : List (List Bool)) (sigWord : List Bool) :
    Bool × List (List Bool) × List (List Bool) :=
  let sig := decoderCDSRingSigWord.decode sigWord
  let q := F.order d
  let ok := (encCDSRingSigWord sig == sigWord) && !ring.isEmpty &&
    (sig.commits.length == ring.length) && (sig.chals.length == ring.length) &&
    (sig.resps.length == ring.length) &&
    (ring.zip (sig.commits.zip (sig.chals.zip sig.resps))).all
      (fun (pk, t, c, z) =>
        isCanonicalScalar q c && isCanonicalScalar q z && F.encodeSchnorrVerify d pk t c z)
  (ok, sig.commits, sig.chals)

private theorem computableInPolyTime_cdsVerifyAll {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ring : γ → List (List Bool)} {sigWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hring : ComputableInPolyTime ring encIn (encList encBits))
    (hsig : ComputableInPolyTime sigWord encIn encBits) :
    ComputableInPolyTime
      (fun a => ((ring a).zip ((decoderCDSRingSigWord.decode (sigWord a)).commits.zip
        ((decoderCDSRingSigWord.decode (sigWord a)).chals.zip
          (decoderCDSRingSigWord.decode (sigWord a)).resps))).all
        fun (pk, t, c, z) =>
          isCanonicalScalar (F.order (d a)) c && isCanonicalScalar (F.order (d a)) z &&
          F.encodeSchnorrVerify (d a) pk t c z)
      encIn encBool := by
  have hdec : ComputableInPolyTime (fun a => decoderCDSRingSigWord.decode (sigWord a))
      encIn encCDSRingSigWord :=
    decoderCDSRingSigWord.computableInPolyTime.comp hsig
  have hzip : ComputableInPolyTime
      (fun a => (ring a).zip ((decoderCDSRingSigWord.decode (sigWord a)).commits.zip
        ((decoderCDSRingSigWord.decode (sigWord a)).chals.zip
          (decoderCDSRingSigWord.decode (sigWord a)).resps)))
      encIn (encList (encProd encBits (encProd encBits (encProd encBits encBits)))) := by
    fun_prop
  refine ComputableInPolyTime.allWithInput hzip ?_
  have hd1 := hd.comp (by fun_prop : ComputableInPolyTime
    (fun p : γ × List Bool × List Bool × List Bool × List Bool => p.1)
    (encProd encIn (encProd encBits (encProd encBits (encProd encBits encBits)))) encIn)
  have hq1 := F.computableInPolyTime_order_comp hd1
  have hpk : ComputableInPolyTime
      (fun p : γ × List Bool × List Bool × List Bool × List Bool => p.2.1)
      (encProd encIn (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits := by
    fun_prop
  have ht : ComputableInPolyTime
      (fun p : γ × List Bool × List Bool × List Bool × List Bool => p.2.2.1)
      (encProd encIn (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits := by
    fun_prop
  have hc : ComputableInPolyTime
      (fun p : γ × List Bool × List Bool × List Bool × List Bool => p.2.2.2.1)
      (encProd encIn (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits := by
    fun_prop
  have hz : ComputableInPolyTime
      (fun p : γ × List Bool × List Bool × List Bool × List Bool => p.2.2.2.2)
      (encProd encIn (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits := by
    fun_prop
  fun_prop

@[fun_prop] theorem computableInPolyTime_cdsVerifyPrecheck {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ring : γ → List (List Bool)} {sigWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hring : ComputableInPolyTime ring encIn (encList encBits))
    (hsig : ComputableInPolyTime sigWord encIn encBits) :
    ComputableInPolyTime (fun a => cdsVerifyPrecheck F (d a) (ring a) (sigWord a))
      encIn (encProd encBool (encProd (encList encBits) (encList encBits))) := by
  unfold cdsVerifyPrecheck
  have hdec : ComputableInPolyTime (fun a => decoderCDSRingSigWord.decode (sigWord a))
      encIn encCDSRingSigWord :=
    decoderCDSRingSigWord.computableInPolyTime.comp hsig
  have hencSig : ComputableInPolyTime
      (fun a => encCDSRingSigWord (decoderCDSRingSigWord.decode (sigWord a))) encIn encBits :=
    ComputableInPolyTime.encoding_comp hdec
  have hcommits : ComputableInPolyTime (fun a => (decoderCDSRingSigWord.decode (sigWord a)).commits)
      encIn (encList encBits) := by fun_prop
  have hchals : ComputableInPolyTime (fun a => (decoderCDSRingSigWord.decode (sigWord a)).chals)
      encIn (encList encBits) := by fun_prop
  have hresps : ComputableInPolyTime (fun a => (decoderCDSRingSigWord.decode (sigWord a)).resps)
      encIn (encList encBits) := by fun_prop
  have hall := computableInPolyTime_cdsVerifyAll F hd hring hsig
  have heqSig : ComputableInPolyTime
      (fun a => encCDSRingSigWord (decoderCDSRingSigWord.decode (sigWord a)) == sigWord a)
      encIn encBool := hencSig.beq hsig
  have hok : ComputableInPolyTime (fun a =>
      (encCDSRingSigWord (decoderCDSRingSigWord.decode (sigWord a)) == sigWord a) &&
        !(ring a).isEmpty &&
        ((decoderCDSRingSigWord.decode (sigWord a)).commits.length == (ring a).length) &&
        ((decoderCDSRingSigWord.decode (sigWord a)).chals.length == (ring a).length) &&
        ((decoderCDSRingSigWord.decode (sigWord a)).resps.length == (ring a).length) &&
        ((ring a).zip ((decoderCDSRingSigWord.decode (sigWord a)).commits.zip
          ((decoderCDSRingSigWord.decode (sigWord a)).chals.zip
            (decoderCDSRingSigWord.decode (sigWord a)).resps))).all
          fun (pk, t, c, z) =>
            isCanonicalScalar (F.order (d a)) c && isCanonicalScalar (F.order (d a)) z &&
            F.encodeSchnorrVerify (d a) pk t c z)
      encIn encBool := by fun_prop
  exact hok.prod (hcommits.prod hchals)

/-- Word-level CDS-style ring signature verification in the random-oracle model. -/
def cdsRingVerify (d : F.Desc) (w : ℕ) (ring : List (List Bool)) (msg sigWord : List Bool) :
    FunctionOracleComp Unit Bool :=
  let (ok, commits, chals) := cdsVerifyPrecheck F d ring sigWord
  if !ok then pure false
  else do
    let hBits ← List.take w <$> ProbOracleComp.query
      ((), encRingHashInput ⟨ring, msg, encList encBits commits⟩)
    return decide (sumMod (F.order d) chals == ofBits hBits % F.order d)

/-- `cdsRingVerify` is uniformly oracle-PPT in `(d, w, ring, msg, sigWord)`. -/
@[fun_prop] theorem isOraclePPTOn_cdsRingVerify :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary
        (encProd (encList encBits) (encProd encBits encBits))))
      encBool
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        cdsRingVerify F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hpre : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        cdsVerifyPrecheck F x.1 x.2.2.1 x.2.2.2.2)
      (encRingVerifyArgs F) (encProd encBool (encProd (encList encBits) (encList encBits))) := by
    fun_prop
  have hpoint : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        encRingHashInput ⟨x.2.2.1, x.2.2.2.1,
          encList encBits (cdsVerifyPrecheck F x.1 x.2.2.1 x.2.2.2.2).2.1⟩)
      (encRingVerifyArgs F) encBits :=
    ComputableInPolyTime.encoding_comp (by fun_prop)
  have hq : IsOraclePPTOn (encRingVerifyArgs F) encBits
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool => List.take x.2.1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encRingHashInput ⟨x.2.2.1, x.2.2.2.1,
            encList encBits (cdsVerifyPrecheck F x.1 x.2.2.1 x.2.2.2.2).2.1⟩)) :=
    IsOraclePPTOn.query_take (Operation := Unit) () hpoint (by fun_prop)
  have hfin : ComputableInPolyTime
      (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List Bool) × List Bool =>
        decide (sumMod (F.order p.1.1)
          (cdsVerifyPrecheck F p.1.1 p.1.2.2.1 p.1.2.2.2.2).2.2 ==
            ofBits p.2 % F.order p.1.1))
      (encProd (encRingVerifyArgs F) encBits) encBool := by
    have hs : ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List Bool) × List Bool =>
          sumMod (F.order p.1.1)
            (cdsVerifyPrecheck F p.1.1 p.1.2.2.1 p.1.2.2.2.2).2.2)
        (encProd (encRingVerifyArgs F) encBits) encNat :=
      computableInPolyTime_sumMod (by fun_prop) (by fun_prop)
    have hr : ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List Bool) × List Bool =>
          ofBits p.2 % F.order p.1.1)
        (encProd (encRingVerifyArgs F) encBits) encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp (by fun_prop))
        (by fun_prop)
    exact hs.beq hr
  have hcond : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        !(cdsVerifyPrecheck F x.1 x.2.2.1 x.2.2.2.2).1)
      (encRingVerifyArgs F) encBool := by fun_prop
  exact (IsOraclePPTOn.cond hcond (ComputableInPolyTime.const false).isOraclePPTOn
    (hq.map_with (f := fun x hBits =>
      decide (sumMod (F.order x.1)
        (cdsVerifyPrecheck F x.1 x.2.2.1 x.2.2.2.2).2.2 ==
          ofBits hBits % F.order x.1)) hfin)).congr fun x _ _ _ => rfl

end CDS

/-! ### Homogeneous Schnorr AOS Cyclic-Chain Word Algorithms -/

section AOS

variable (F : PrimeOrderGroupFamily)

/-- One chain step in word-level AOS signing/verification: given `(idx, curChal)`, compute
`R := s[idx] • g - curChal • ring[idx]` and query `H(ring, msg, R)`. -/
def aosWalkStep (d : F.Desc) (w : ℕ) (ring : List (List Bool)) (msg : List Bool)
    (resps : List (List Bool)) (st : ℕ × List Bool) : FunctionOracleComp Unit (ℕ × List Bool) := do
  let point := F.schnorrRecoverCommitBits
    (d, ring.getD st.1 [], st.2, resps.getD st.1 [])
  let nextChal ← List.take w <$> ProbOracleComp.query ((), encRingHashInput ⟨ring, msg, point⟩)
  return (st.1 + 1, nextChal)

private abbrev encAOSWalkStepIn (F : PrimeOrderGroupFamily) :
    ((F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool)) × (ℕ × List Bool)) ↪
      List Bool :=
  encProd (encProd F.encDesc (encProd encUnary
    (encProd (encList encBits) (encProd encBits (encList encBits)))))
    (encProd encUnary encBits)

@[fun_prop] theorem isOraclePPTOn_aosWalkStep :
    IsOraclePPTOn
      (encProd (encProd F.encDesc (encProd encUnary
        (encProd (encList encBits) (encProd encBits (encList encBits)))))
        (encProd encUnary encBits))
      (encProd encUnary encBits)
      (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool)) ×
          (ℕ × List Bool) =>
        aosWalkStep F p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  unfold aosWalkStep
  have hpoint : ComputableInPolyTime
      (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool)) ×
          (ℕ × List Bool) =>
        encRingHashInput ⟨p.1.2.2.1, p.1.2.2.2.1,
          F.schnorrRecoverCommitBits (p.1.1, p.1.2.2.1.getD p.2.1 [], p.2.2,
            p.1.2.2.2.2.getD p.2.1 [])⟩)
      (encAOSWalkStepIn F) encBits := by
    have hpk := ComputableInPolyTime.listGetDWithInput
      (show ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool)) ×
          (ℕ × List Bool) => p.1.2.2.1) (encAOSWalkStepIn F) (encList encBits) by fun_prop)
      (show ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool)) ×
          (ℕ × List Bool) => p.2.1) (encAOSWalkStepIn F) encUnary by fun_prop) []
    have hresp := ComputableInPolyTime.listGetDWithInput
      (show ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool)) ×
          (ℕ × List Bool) => p.1.2.2.2.2) (encAOSWalkStepIn F) (encList encBits) by fun_prop)
      (show ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool)) ×
          (ℕ × List Bool) => p.2.1) (encAOSWalkStepIn F) encUnary by fun_prop) []
    exact ComputableInPolyTime.encoding_comp (by fun_prop)
  have hq : IsOraclePPTOn (encAOSWalkStepIn F) encBits
      (fun p => List.take p.1.2.1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encRingHashInput ⟨p.1.2.2.1, p.1.2.2.2.1,
            F.schnorrRecoverCommitBits (p.1.1, p.1.2.2.1.getD p.2.1 [], p.2.2,
              p.1.2.2.2.2.getD p.2.1 [])⟩)) :=
    IsOraclePPTOn.query_take (Operation := Unit) () hpoint (by fun_prop)
  exact hq.map_with (by fun_prop)

private theorem isOraclePPTOn_aosWalkLoop {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {w : γ → ℕ} {ring : γ → List (List Bool)}
    {msg : γ → List Bool} {resps : γ → List (List Bool)}
    {count : γ → ℕ} {initial : γ → ℕ × List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hring : ComputableInPolyTime ring encIn (encList encBits))
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hresps : ComputableInPolyTime resps encIn (encList encBits))
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime initial encIn (encProd encUnary encBits)) :
    IsOraclePPTOn encIn (encProd encUnary encBits)
      (fun a => OracleComp.iterate (count a)
        (aosWalkStep F (d a) (w a) (ring a) (msg a) (resps a)) (initial a)) := by
  have hstep : IsOraclePPTOn (encProd encIn (encProd encUnary encBits)) (encProd encUnary encBits)
      (fun p : γ × (ℕ × List Bool) =>
        aosWalkStep F (d p.1) (w p.1) (ring p.1) (msg p.1) (resps p.1) p.2) :=
    (isOraclePPTOn_aosWalkStep F).preprocess
      (prepare := fun p : γ × (ℕ × List Bool) =>
        ((d p.1, w p.1, ring p.1, msg p.1, resps p.1), p.2))
      (by fun_prop)
  let inv := fun (a : γ) (i : ℕ) (st : ℕ × List Bool) =>
    st.1 = (initial a).1 + i ∧ st.2.length ≤ (initial a).2.length + w a
  have hsz : PolyBounded (fun a => (encIn a).length) (fun a =>
      2 * ((initial a).1 + count a) + 2 + ((initial a).2.length + w a)) := by
    have h1 := (ComputableInPolyTime.fst encUnary encBits |>.comp hinit).polyBounded
    have h2 := hcount.polyBounded
    have h3 : PolyBounded (fun a => (encIn a).length) (fun a => (initial a).2.length) := by
      have hh := (ComputableInPolyTime.snd encUnary encBits |>.comp hinit).polyBounded_length
      simpa only [Function.comp_def, encBits_apply] using hh
    have h4 := hw.polyBounded
    exact ((((PolyBounded.const 2).mul (h1.add h2)).add (PolyBounded.const 2)).add
      (h3.add h4))
  refine (IsOraclePPTOn.iterateWith_spec hcount hinit hstep inv
    (fun _ => ⟨rfl, Nat.le_add_right _ _⟩) ?_ hsz ?_).1
  · intro a i st _ hst next hnext
    simp only [aosWalkStep, OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_map_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
    rcases hnext with ⟨ans, ⟨a₁, -, rfl⟩, rfl⟩
    exact ⟨by simp [hst.1, Nat.add_assoc], by simp⟩
  · intro a i st hi hst
    have h1 : st.1 ≤ (initial a).1 + count a := by omega
    have h2 : st.2.length ≤ (initial a).2.length + w a := hst.2
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    omega

/-- Word-level homogeneous Schnorr AOS cyclic-chain signing in the random-oracle model. -/
noncomputable def aosRingSign (n : ℕ) (d : F.Desc) (w : ℕ) (ring : List (List Bool))
    (π : ℕ) (sk msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  if ring.length == 0 || !(π < ring.length) then pure []
  else do
    let r ← ProbOracleComp.sample (F.sampleExp n d)
    let ss ← ProbOracleComp.sample (OracleComp.replicate ring.length (F.sampleExp n d))
    let q := F.order d
    let resps0 := ss.map fun s => (s % q).bits
    let rPoint := F.schnorrCommitBits (d, (r % q).bits)
    let cSucc ← List.take w <$> ProbOracleComp.query ((), encRingHashInput ⟨ring, msg, rPoint⟩)
    let stTail ← OracleComp.iterate (ring.length - 1 - π)
      (aosWalkStep F d w ring msg resps0) (π + 1, cSucc)
    let c0 := stTail.2
    let stHead ← OracleComp.iterate π (aosWalkStep F d w ring msg resps0) (0, c0)
    let cPi := stHead.2
    let sPi := F.schnorrRespondBits (d, sk, (r % q).bits, cPi)
    let resps := resps0.zipIdx.map fun (s, i) => if i == π then sPi else s
    return encAOSRingSigWord ⟨c0, resps⟩

/-- Finish packaging a word-level AOS signature. -/
def aosFinishSig (d : F.Desc) (π : ℕ) (sk : List Bool) (r : ℕ)
    (resps0 : List (List Bool)) (c0 cPi : List Bool) : List Bool :=
  let sPi := F.schnorrRespondBits (d, sk, (r % F.order d).bits, cPi)
  encAOSRingSigWord ⟨c0, resps0.zipIdx.map fun (s, i) => if i == π then sPi else s⟩

private theorem computableInPolyTime_aosFinishSig {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {π : γ → ℕ} {sk c0 cPi : γ → List Bool} {r : γ → ℕ}
    {resps0 : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hπ : ComputableInPolyTime π encIn encUnary)
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hr : ComputableInPolyTime r encIn encNat)
    (hresps0 : ComputableInPolyTime resps0 encIn (encList encBits))
    (hc0 : ComputableInPolyTime c0 encIn encBits)
    (hcPi : ComputableInPolyTime cPi encIn encBits) :
    ComputableInPolyTime
      (fun a => aosFinishSig F (d a) (π a) (sk a) (r a) (resps0 a) (c0 a) (cPi a))
      encIn encBits := by
  unfold aosFinishSig
  have hzip := (ComputableInPolyTime.zipIdx encBits).comp hresps0
  have hresps : ComputableInPolyTime
      (fun a => (resps0 a).zipIdx.map fun (s, i) =>
        if i == π a then
          F.schnorrRespondBits (d a, sk a, (r a % F.order (d a)).bits, cPi a)
        else s) encIn (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput hzip ?_
    have hp1 : ComputableInPolyTime (fun q : γ × List Bool × ℕ => q.1)
        (encProd encIn (encProd encBits encUnary)) encIn :=
      ComputableInPolyTime.fst encIn (encProd encBits encUnary)
    have hi : ComputableInPolyTime (fun q : γ × List Bool × ℕ => q.2.2)
        (encProd encIn (encProd encBits encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encBits encUnary).comp
          (ComputableInPolyTime.snd encIn (encProd encBits encUnary)))
    have hπN : ComputableInPolyTime (fun q : γ × List Bool × ℕ => π q.1)
        (encProd encIn (encProd encBits encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hπ.comp hp1)
    have hrMod : ComputableInPolyTime
        (fun q : γ × List Bool × ℕ => (r q.1 % F.order (d q.1)).bits)
        (encProd encIn (encProd encBits encUnary)) encBits :=
      (ComputableInPolyTime.binary_mod' (hr.comp hp1)
        (F.computableInPolyTime_order_comp (hd.comp hp1))).encoding_comp
    have hsPi : ComputableInPolyTime
        (fun q : γ × List Bool × ℕ =>
          F.schnorrRespondBits
            (d q.1, sk q.1, (r q.1 % F.order (d q.1)).bits, cPi q.1))
        (encProd encIn (encProd encBits encUnary)) encBits := by fun_prop
    exact (hi.beq hπN).ite' hsPi (by fun_prop)
  have hstruct : ComputableInPolyTime
      (fun a => AOSRingSigWord.mk (c0 a) ((resps0 a).zipIdx.map fun (s, i) =>
        if i == π a then
          F.schnorrRespondBits (d a, sk a, (r a % F.order (d a)).bits, cPi a)
        else s)) encIn encAOSRingSigWord := by fun_prop
  exact ComputableInPolyTime.encoding_comp hstruct

private lemma isOraclePPTOn_aosRingSignHead :
    IsOraclePPTOn
      (encProd (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) encBits)
        (encProd encUnary encBits)) encBits
      (fun pair => do
        let stHead ← OracleComp.iterate pair.1.1.1.1.2.2.2.2.1
          (aosWalkStep F pair.1.1.1.1.2.1 pair.1.1.1.1.2.2.1 pair.1.1.1.1.2.2.2.1
            pair.1.1.1.1.2.2.2.2.2.2
            (pair.1.1.2.map fun s => (s % F.order pair.1.1.1.1.2.1).bits))
          (0, pair.2.2)
        return aosFinishSig F pair.1.1.1.1.2.1 pair.1.1.1.1.2.2.2.2.1
          pair.1.1.1.1.2.2.2.2.2.1 pair.1.1.1.2
          (pair.1.1.2.map fun s => (s % F.order pair.1.1.1.1.2.1).bits)
          pair.2.2 stHead.2) := by
  have hresps0 : ComputableInPolyTime
      (fun p : ((((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ) × List Bool) × ℕ × List Bool =>
        p.1.1.2.map fun s => (s % F.order p.1.1.1.1.2.1).bits)
      (encProd (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) encBits)
        (encProd encUnary encBits)) (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have h1 : ComputableInPolyTime
        (fun q : ((((((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
            List ℕ) × List Bool) × ℕ × List Bool) × ℕ) => q.2)
        (encProd (encProd (encProd (encProd (encProd (encRingSignArgs F) encNat)
          (encList encNat)) encBits) (encProd encUnary encBits)) encNat) encNat := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : ((((((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
            List ℕ) × List Bool) × ℕ × List Bool) × ℕ) => F.order q.1.1.1.1.1.2.1)
        (encProd (encProd (encProd (encProd (encProd (encRingSignArgs F) encNat)
          (encList encNat)) encBits) (encProd encUnary encBits)) encNat) encNat := by fun_prop
    exact (ComputableInPolyTime.binary_mod' h1 h2).encoding_comp
  have hhead := isOraclePPTOn_aosWalkLoop F
    (encIn := encProd (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat))
      encBits) (encProd encUnary encBits))
    (d := fun p => p.1.1.1.1.2.1) (w := fun p => p.1.1.1.1.2.2.1)
    (ring := fun p => p.1.1.1.1.2.2.2.1) (msg := fun p => p.1.1.1.1.2.2.2.2.2.2)
    (resps := fun p => p.1.1.2.map fun s => (s % F.order p.1.1.1.1.2.1).bits)
    (count := fun p => p.1.1.1.1.2.2.2.2.1)
    (initial := fun p => (0, p.2.2))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hresps0 (by fun_prop) (by fun_prop)
  have hfin : ComputableInPolyTime
      (fun p : (((((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ) × List Bool) × ℕ × List Bool) × ℕ × List Bool =>
        aosFinishSig F p.1.1.1.1.1.2.1 p.1.1.1.1.1.2.2.2.2.1 p.1.1.1.1.1.2.2.2.2.2.1
          p.1.1.1.1.2 (p.1.1.1.2.map fun s => (s % F.order p.1.1.1.1.1.2.1).bits)
          p.1.2.2 p.2.2)
      (encProd (encProd (encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat))
        encBits) (encProd encUnary encBits)) (encProd encUnary encBits)) encBits :=
    computableInPolyTime_aosFinishSig F (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (hresps0.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  exact (hhead.map_with (f := fun pair stHead =>
      aosFinishSig F pair.1.1.1.1.2.1 pair.1.1.1.1.2.2.2.2.1 pair.1.1.1.1.2.2.2.2.2.1
        pair.1.1.1.2 (pair.1.1.2.map fun s => (s % F.order pair.1.1.1.1.2.1).bits)
        pair.2.2 stHead.2) hfin).congr fun pair _ _ _ => by simp [bind_pure_comp]

private noncomputable def aosRingSignTail
    (x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) (r : ℕ) :
    FunctionOracleComp Unit (List Bool) := do
  let ss ← ProbOracleComp.sample
    (OracleComp.replicate x.2.2.2.1.length (F.sampleExp x.1 x.2.1))
  let resps0 := ss.map fun s => (s % F.order x.2.1).bits
  let rPoint := F.schnorrCommitBits (x.2.1, (r % F.order x.2.1).bits)
  let cSucc ← List.take x.2.2.1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encRingHashInput ⟨x.2.2.2.1, x.2.2.2.2.2.2, rPoint⟩)
  let stTail ← OracleComp.iterate (x.2.2.2.1.length - 1 - x.2.2.2.2.1)
    (aosWalkStep F x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2 resps0)
    (x.2.2.2.2.1 + 1, cSucc)
  let stHead ← OracleComp.iterate x.2.2.2.2.1
    (aosWalkStep F x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2 resps0) (0, stTail.2)
  return aosFinishSig F x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 r resps0 stTail.2 stHead.2

private lemma isOraclePPTOn_aosRingSignTail :
    IsOraclePPTOn (encProd (encRingSignArgs F) encNat) encBits
      (fun p => aosRingSignTail F p.1 p.2) := by
  have hexp : IsPPTOn (encRingSignArgs F) encNat
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        F.sampleExp x.1 x.2.1) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hrep : IsPPTOn (encRingSignArgs F) (encList encNat)
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        OracleComp.replicate x.2.2.2.1.length (F.sampleExp x.1 x.2.1)) :=
    hexp.replicate (by fun_prop)
  have hresps0 : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ => p.2.map fun s => (s % F.order p.1.1.2.1).bits)
      (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      ((ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop)).encoding_comp)
  have hpoint : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
          List ℕ =>
        encRingHashInput ⟨p.1.1.2.2.2.1, p.1.1.2.2.2.2.2.2,
          F.schnorrCommitBits (p.1.1.2.1, (p.1.2 % F.order p.1.1.2.1).bits)⟩)
      (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) encBits := by
    have _ : ComputableInPolyTime
        (fun p : ((ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ) ×
            List ℕ => (p.1.2 % F.order p.1.1.2.1).bits)
        (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) encBits :=
      (ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop)).encoding_comp
    exact ComputableInPolyTime.encoding_comp (by fun_prop)
  have hq : IsOraclePPTOn (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) encBits
      (fun p => List.take p.1.1.2.2.1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encRingHashInput ⟨p.1.1.2.2.2.1, p.1.1.2.2.2.2.2.2,
            F.schnorrCommitBits (p.1.1.2.1, (p.1.2 % F.order p.1.1.2.1).bits)⟩)) :=
    IsOraclePPTOn.query_take (Operation := Unit) () hpoint (by fun_prop)
  have htail := isOraclePPTOn_aosWalkLoop F
    (encIn := encProd (encProd (encProd (encRingSignArgs F) encNat) (encList encNat)) encBits)
    (d := fun p => p.1.1.1.2.1) (w := fun p => p.1.1.1.2.2.1)
    (ring := fun p => p.1.1.1.2.2.2.1) (msg := fun p => p.1.1.1.2.2.2.2.2.2)
    (resps := fun p => p.1.2.map fun s => (s % F.order p.1.1.1.2.1).bits)
    (count := fun p => p.1.1.1.2.2.2.1.length - 1 - p.1.1.1.2.2.2.2.1)
    (initial := fun p => (p.1.1.1.2.2.2.2.1 + 1, p.2))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (hresps0.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hrep1 := (hrep.preprocess
    (prepare := fun p : (ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool) × ℕ =>
      p.1)
    (ComputableInPolyTime.fst (encRingSignArgs F) encNat)).isOraclePPTOn (Operation := Unit)
  exact (hrep1.bind_with (hq.bind_with (htail.bind_with (isOraclePPTOn_aosRingSignHead F)))).congr
    (fun _ _ _ _ => rfl)

/-- `aosRingSign` is uniformly oracle-PPT in all inputs. -/
@[fun_prop] theorem isOraclePPTOn_aosRingSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary
        (encProd (encList encBits) (encProd encUnary (encProd encBits encBits))))))
      encBits
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        aosRingSign F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
          x.2.2.2.2.2.2) := by
  have hcond : ComputableInPolyTime
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        x.2.2.2.1.length == 0 || !(x.2.2.2.2.1 < x.2.2.2.1.length))
      (encRingSignArgs F) encBool := by fun_prop
  have hexp : IsPPTOn (encRingSignArgs F) encNat
      (fun x : ℕ × F.Desc × ℕ × List (List Bool) × ℕ × List Bool × List Bool =>
        F.sampleExp x.1 x.2.1) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hbody := ((hexp.isOraclePPTOn (Operation := Unit)).bind_with
    (isOraclePPTOn_aosRingSignTail F)).congr (fun _ _ _ _ => rfl)
  exact (IsOraclePPTOn.cond hcond (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
    hbody).congr fun x _ _ _ => by simp [aosRingSign, aosFinishSig, aosRingSignTail]

/-- Word-level homogeneous Schnorr AOS cyclic-chain verification in the random-oracle model. -/
def aosRingVerify (d : F.Desc) (w : ℕ) (ring : List (List Bool)) (msg sigWord : List Bool) :
    FunctionOracleComp Unit Bool :=
  let sig := decoderAOSRingSigWord.decode sigWord
  let q := F.order d
  let ok := (encAOSRingSigWord sig == sigWord) && !ring.isEmpty &&
    (sig.resps.length == ring.length) && (sig.c0.length == w) &&
    sig.resps.all (fun s => isCanonicalScalar q s)
  if !ok then pure false
  else do
    let stFinal ← OracleComp.iterate ring.length
      (aosWalkStep F d w ring msg sig.resps) (0, sig.c0)
    return decide (stFinal.2 == sig.c0)

private lemma computableInPolyTime_aosVerifyPrecheck :
    ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        (encAOSRingSigWord (decoderAOSRingSigWord.decode x.2.2.2.2) == x.2.2.2.2) &&
          !x.2.2.1.isEmpty &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).resps.length == x.2.2.1.length) &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).c0.length == x.2.1) &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).resps.all fun s =>
            isCanonicalScalar (F.order x.1) s))
      (encRingVerifyArgs F) encBool := by
  have hdec : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        decoderAOSRingSigWord.decode x.2.2.2.2)
      (encRingVerifyArgs F) encAOSRingSigWord :=
    decoderAOSRingSigWord.computableInPolyTime.comp (by fun_prop)
  have hencSig : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        encAOSRingSigWord (decoderAOSRingSigWord.decode x.2.2.2.2))
      (encRingVerifyArgs F) encBits :=
    ComputableInPolyTime.encoding_comp hdec
  have hresps : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        (decoderAOSRingSigWord.decode x.2.2.2.2).resps)
      (encRingVerifyArgs F) (encList encBits) := by fun_prop
  have hall : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        (decoderAOSRingSigWord.decode x.2.2.2.2).resps.all fun s =>
          isCanonicalScalar (F.order x.1) s)
      (encRingVerifyArgs F) encBool := by
    refine ComputableInPolyTime.allWithInput hresps ?_
    have hd1 : ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List Bool) × List Bool => p.1.1)
        (encProd (encRingVerifyArgs F) encBits) F.encDesc := by fun_prop
    have hq1 := F.computableInPolyTime_order_comp hd1
    have hs1 : ComputableInPolyTime
        (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List Bool) × List Bool => p.2)
        (encProd (encRingVerifyArgs F) encBits) encBits := by fun_prop
    fun_prop
  have heqSig : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        encAOSRingSigWord (decoderAOSRingSigWord.decode x.2.2.2.2) == x.2.2.2.2)
      (encRingVerifyArgs F) encBool := hencSig.beq (by fun_prop)
  fun_prop

/-- `aosRingVerify` is uniformly oracle-PPT in `(d, w, ring, msg, sigWord)`. -/
@[fun_prop] theorem isOraclePPTOn_aosRingVerify :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary
        (encProd (encList encBits) (encProd encBits encBits))))
      encBool
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        aosRingVerify F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hdec : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        decoderAOSRingSigWord.decode x.2.2.2.2)
      (encRingVerifyArgs F) encAOSRingSigWord :=
    decoderAOSRingSigWord.computableInPolyTime.comp (by fun_prop)
  have hresps : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        (decoderAOSRingSigWord.decode x.2.2.2.2).resps)
      (encRingVerifyArgs F) (encList encBits) := by fun_prop
  have hloop := isOraclePPTOn_aosWalkLoop F (encIn := encRingVerifyArgs F)
    (d := fun x => x.1) (w := fun x => x.2.1) (ring := fun x => x.2.2.1)
    (msg := fun x => x.2.2.2.1)
    (resps := fun x => (decoderAOSRingSigWord.decode x.2.2.2.2).resps)
    (count := fun x => x.2.2.1.length)
    (initial := fun x => (0, (decoderAOSRingSigWord.decode x.2.2.2.2).c0))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hresps (by fun_prop) (by fun_prop)
  have hfin : ComputableInPolyTime
      (fun p : (F.Desc × ℕ × List (List Bool) × List Bool × List Bool) × ℕ × List Bool =>
        decide (p.2.2 == (decoderAOSRingSigWord.decode p.1.2.2.2.2).c0))
      (encProd (encRingVerifyArgs F) (encProd encUnary encBits)) encBool := by fun_prop
  have hnot : ComputableInPolyTime
      (fun x : F.Desc × ℕ × List (List Bool) × List Bool × List Bool =>
        !((encAOSRingSigWord (decoderAOSRingSigWord.decode x.2.2.2.2) == x.2.2.2.2) &&
          !x.2.2.1.isEmpty &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).resps.length == x.2.2.1.length) &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).c0.length == x.2.1) &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).resps.all fun s =>
            isCanonicalScalar (F.order x.1) s)))
      (encRingVerifyArgs F) encBool :=
    ((computableInPolyTime_aosVerifyPrecheck F).beq (ComputableInPolyTime.const false)).of_enc_eq
      fun x => by
        cases ((encAOSRingSigWord (decoderAOSRingSigWord.decode x.2.2.2.2) == x.2.2.2.2) &&
          !x.2.2.1.isEmpty &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).resps.length == x.2.2.1.length) &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).c0.length == x.2.1) &&
          ((decoderAOSRingSigWord.decode x.2.2.2.2).resps.all fun s =>
            isCanonicalScalar (F.order x.1) s)) <;> rfl
  exact (IsOraclePPTOn.cond hnot (ComputableInPolyTime.const false).isOraclePPTOn
    (hloop.map_with (f := fun x stFinal =>
      decide (stFinal.2 == (decoderAOSRingSigWord.decode x.2.2.2.2).c0)) hfin)).congr
    fun x _ _ _ => by simp [aosRingVerify, bind_pure_comp]

end AOS

/-! ### Completeness and Algebraic Bridges -/

section Bridges

variable (F : PrimeOrderGroupFamily)

/-- Typed CDS random oracle induced by a word-level table `ro : List Bool → List Bool`. -/
def cdsTypedHash (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool) {m : ℕ}
    (ring : Fin m → F.Carrier d) (msg : List Bool) (commits : Fin m → F.Carrier d) :
    ZMod (F.order d) :=
  (ofBits (List.take w (ro (encRingHashInput
    ⟨List.ofFn fun i => F.encode d (ring i), msg,
      encList encBits (List.ofFn fun i => F.encode d (commits i))⟩))) : ZMod (F.order d))

/-- Typed AOS random oracle induced by a word-level table `ro : List Bool → List Bool`. -/
def aosTypedHash (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool) {m : ℕ}
    (ring : Fin m → F.Carrier d) (msg : List Bool) (point : F.Carrier d) : ZMod (F.order d) :=
  (ofBits (List.take w (ro (encRingHashInput
    ⟨List.ofFn fun i => F.encode d (ring i), msg, F.encode d point⟩))) : ZMod (F.order d))

/-- Deterministic oracle handler answering random-oracle queries via `ro : List Bool → List Bool`
and internal coin draws via `ProbComp.unifOracle`. -/
noncomputable def tableOracle (ro : List Bool → List Bool) :
    (q : ℕ ⊕ Unit × List Bool) →
      PMF (probOracleSpec (fun _ : Unit × List Bool => List Bool) q) :=
  OracleComp.sumHandler ProbComp.unifOracle (fun p => PMF.pure (ro p.2))

@[simp] private lemma evalWith_tableOracle_sample {α : Type} (ro : List Bool → List Bool)
    (p : ProbComp α) :
    OracleComp.evalWith (tableOracle ro) (ProbOracleComp.sample p) = ProbComp.eval p := by
  rw [ProbOracleComp.sample_eq_liftLeft, OracleComp.evalWith_eq_interpret, tableOracle,
    OracleComp.interpret_sumHandler_liftLeft, ← OracleComp.evalWith_eq_interpret]
  rfl

@[simp] private lemma evalWith_tableOracle_query (ro : List Bool → List Bool) (q : List Bool) :
    OracleComp.evalWith (tableOracle ro)
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)) =
      PMF.pure (ro q) := by
  rw [ProbOracleComp.query, OracleComp.evalWith_query]
  rfl

@[simp] private lemma pmf_pure_eq_pure_iff {α : Type*} {a b : α} :
    PMF.pure a = PMF.pure b ↔ a = b :=
  ⟨fun h => by
    have h0 := congrArg (fun p : PMF α => p a) h
    simp only [PMF.pure_apply, ↓reduceIte] at h0
    split_ifs at h0 with heq
    · exact heq
    · simp at h0,
   fun h => h ▸ rfl⟩

private lemma list_all_zip_fin {α β : Type} {l₁ : List α} {l₂ : List β}
    (hl : l₁.length = l₂.length) (p : α → β → Bool) :
    (l₁.zip l₂).all (fun x => p x.1 x.2) = true ↔
      ∀ i : Fin l₁.length, p l₁[i.val] (l₂[i.val]'(i.isLt.trans_eq hl)) = true := by
  simp only [List.all_eq_true, List.mem_iff_getElem]
  constructor
  · intro h i
    have hi : i.val < (l₁.zip l₂).length := by simp [← hl, i.isLt]
    have hi2 : i.val < l₂.length := i.isLt.trans_eq hl
    have hz : (l₁.zip l₂)[i.val]'hi = (l₁[i.val]'i.isLt, l₂[i.val]'hi2) := List.getElem_zip
    exact h _ ⟨i.val, hi, hz⟩
  · rintro h _ ⟨k, hk, rfl⟩
    have hk₁ : k < l₁.length := by simp at hk; omega
    have hk₂ : k < l₂.length := hk₁.trans_eq hl
    simpa [List.getElem_zip, hk₂] using h ⟨k, hk₁⟩

private lemma exists_fin_fn_of_canonical {q m : ℕ} [NeZero q] (ws : List (List Bool))
    (hlen : ws.length = m) (hcan : ∀ i : Fin m, isCanonicalScalar q ws[i.val] = true) :
    ∃ f : Fin m → ZMod q, ws = List.ofFn fun i => (f i).val.bits := by
  choose f hf using fun i : Fin m => (isCanonicalScalar_eq_true_iff _).mp (hcan i)
  refine ⟨f, List.ext_getElem (by simp [hlen]) fun k hk _ => ?_⟩
  simpa using hf ⟨k, hk.trans_eq hlen⟩

private lemma exists_fin_commits_of_encode {d : F.Desc} {m : ℕ}
    {ring commits chals resps : Fin m → List Bool}
    (u : Fin m → F.Carrier d) (hpk : ∀ i, ring i = F.encode d (u i))
    (hver : ∀ i, F.encodeSchnorrVerify d (ring i) (commits i) (chals i) (resps i) = true) :
    ∃ t : Fin m → F.Carrier d, ∀ i, commits i = F.encode d (t i) := by
  refine ⟨fun i => (ofBits (resps i) : ZMod (F.order d)) • F.generator d -
    (ofBits (chals i) : ZMod (F.order d)) • u i, fun i => ?_⟩
  have hi := hver i
  rw [hpk i, F.encodeSchnorrVerify_eq_true_iff] at hi
  exact hi

/-- Word-level CDS precheck acceptance characterizes canonical CDS transcripts with valid
per-index Schnorr verification equations. -/
theorem cdsVerifyPrecheck_eq_true_iff {d : F.Desc} {m : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sigWord : List Bool) :
    (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sigWord).1 = true ↔
      ∃ commits : Fin m → F.Carrier d, ∃ chals resps : Fin m → ZMod (F.order d),
        sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits i),
          List.ofFn fun i => F.encScalar d (chals i),
          List.ofFn fun i => F.encScalar d (resps i)⟩ ∧
        ∀ i, resps i • F.generator d = commits i + chals i • ring i := by
  unfold cdsVerifyPrecheck
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_ofFn] at h
    rcases h with ⟨⟨⟨⟨⟨hsig, -⟩, hcL⟩, hzL⟩, hsL⟩, hall⟩
    have hlenAll : (List.ofFn fun i => F.encode d (ring i)).length =
        ((decoderCDSRingSigWord.decode sigWord).commits.zip
          ((decoderCDSRingSigWord.decode sigWord).chals.zip
            (decoderCDSRingSigWord.decode sigWord).resps)).length := by
      simp [hcL, hzL, hsL]
    have hfin := (list_all_zip_fin hlenAll
      (fun r v => isCanonicalScalar (F.order d) v.2.1 &&
        isCanonicalScalar (F.order d) v.2.2 && F.encodeSchnorrVerify d r v.1 v.2.1 v.2.2)).mp
      (by simpa using hall)
    simp only [Bool.and_eq_true] at hfin
    have hchals : ∀ i : Fin m, isCanonicalScalar (F.order d)
        ((decoderCDSRingSigWord.decode sigWord).chals[i.val]'(hzL ▸ i.isLt)) = true :=
      fun i => by simpa [List.getElem_zip] using (hfin ⟨i.val, by simp⟩).1.1
    have hresps : ∀ i : Fin m, isCanonicalScalar (F.order d)
        ((decoderCDSRingSigWord.decode sigWord).resps[i.val]'(hsL ▸ i.isLt)) = true :=
      fun i => by simpa [List.getElem_zip] using (hfin ⟨i.val, by simp⟩).1.2
    obtain ⟨chals, hchalsEq⟩ := exists_fin_fn_of_canonical _ hzL hchals
    obtain ⟨resps, hrespsEq⟩ := exists_fin_fn_of_canonical _ hsL hresps
    obtain ⟨commits, hcomEq⟩ := exists_fin_commits_of_encode F ring (fun _ => rfl) fun i => by
      have hh := (hfin ⟨i.val, by simp⟩).2
      simpa only [List.getElem_zip, List.getElem_ofFn] using hh
    refine ⟨commits, chals, resps, ?_, fun i => ?_⟩
    · rw [← hsig]
      refine congrArg encCDSRingSigWord (CDSRingSigWord.ext ?_ hchalsEq hrespsEq)
      exact List.ext_getElem (by simp [hcL]) fun k hk _ => by
        simpa [hcL] using hcomEq ⟨k, hcL ▸ hk⟩
    · have hv := (hfin ⟨i.val, by simp⟩).2
      simp only [List.getElem_zip, List.getElem_ofFn, hcomEq i, hchalsEq, hrespsEq,
        F.encodeSchnorrVerify_eq_true_iff, (F.encode_injective d).eq_iff, ofBits_bits,
        ZMod.natCast_zmod_val] at hv
      exact sub_eq_iff_eq_add.mp hv.symm
  · rintro ⟨commits, chals, resps, hsig, hrel⟩
    rw [hsig, decoderCDSRingSigWord.decode_enc]
    have hne : (List.ofFn fun i => F.encode d (ring i)).isEmpty = false := by
      simp [hmpos.ne']
    simp only [Bool.and_eq_true, Bool.not_eq_true', hne, beq_self_eq_true,
      List.length_ofFn, true_and, and_true]
    refine (list_all_zip_fin (by simp) (fun (r : List Bool)
        (v : List Bool × List Bool × List Bool) => isCanonicalScalar (F.order d) v.2.1 &&
          isCanonicalScalar (F.order d) v.2.2 && F.encodeSchnorrVerify d r v.1 v.2.1 v.2.2)).mpr ?_
    intro i
    have hiLt : i.val < m := by simpa using i.isLt
    have hsub : commits ⟨i.val, hiLt⟩ =
        resps ⟨i.val, hiLt⟩ • F.generator d - chals ⟨i.val, hiLt⟩ • ring ⟨i.val, hiLt⟩ := by
      rw [hrel ⟨i.val, hiLt⟩, add_sub_cancel_right]
    simp only [List.getElem_zip, List.getElem_ofFn, Bool.and_eq_true,
      isCanonicalScalar_zmod_val_bits, F.encodeSchnorrVerify_eq_true_iff,
      PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val, hsub, and_self]

private lemma cdsRingVerify_evalWith_mpr {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg sigWord : List Bool)
    (commits commits' : Fin m → F.Carrier d) (chals chals' resps' : Fin m → ZMod (F.order d))
    (hsigEq : sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits i),
      List.ofFn fun i => F.encScalar d (chals i),
      List.ofFn fun i => F.encScalar d (resps' i)⟩)
    (hsigEq' : sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits' i),
      List.ofFn fun i => F.encScalar d (chals' i),
      List.ofFn fun i => F.encScalar d (resps' i)⟩)
    (hsum' : ∑ i, chals' i = cdsTypedHash F d w ro ring msg commits') :
    sumMod (F.order d) (List.ofFn fun i => F.encScalar d (chals i)) =
      ofBits (List.take w (ro (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg, encList encBits (List.ofFn fun i => F.encode d (commits i))⟩))) % F.order d := by
  have henc := congrArg decoderCDSRingSigWord.decode (hsigEq.symm.trans hsigEq')
  simp only [decoderCDSRingSigWord.decode_enc] at henc
  have hchEq : chals' = chals := funext fun i => by
    have := congrArg (fun s => s.chals[i.val]?) henc
    have h1 : F.encScalar d (chals i) = F.encScalar d (chals' i) := by simpa using this
    exact ((F.encScalar d).injective h1).symm
  have hcoEq : commits' = commits := funext fun i => by
    have := congrArg (fun s => s.commits[i.val]?) henc
    have h1 : F.encode d (commits i) = F.encode d (commits' i) := by simpa using this
    exact ((F.encode_injective d) h1).symm
  rcases hchEq.symm with rfl
  rcases hcoEq.symm with rfl
  have hsumMod : ((sumMod (F.order d)
        (List.ofFn fun i => F.encScalar d (chals i)) : ℕ) : ZMod (F.order d)) =
      ∑ i, chals i := by
    rw [sumMod_cast, List.ofFn_eq_map, List.map_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [PrimeOrderGroupFamily.encScalar, ofBits_bits]
  have hval : ((sumMod (F.order d)
        (List.ofFn fun i => F.encScalar d (chals i)) : ℕ) : ZMod (F.order d)) =
      ((ofBits (List.take w (ro (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg, encList encBits (List.ofFn fun i => F.encode d (commits i))⟩))) : ℕ) :
        ZMod (F.order d)) := by
    rw [hsumMod, hsum']; rfl
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (sumMod_lt (F.prime_order d).pos _)] using
    congrArg ZMod.val hval

/-- Against any deterministic oracle table `ro`, `cdsRingVerify` accepts iff the signature word
canonically encodes an accepting `AOSRingSig.verify` transcript under `cdsTypedHash`. -/
theorem cdsRingVerify_evalWith_eq_true_iff {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg sigWord : List Bool) :
    OracleComp.evalWith (tableOracle ro)
        (cdsRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true ↔
      ∃ commits : Fin m → F.Carrier d, ∃ chals resps : Fin m → ZMod (F.order d),
        sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits i),
          List.ofFn fun i => F.encScalar d (chals i),
          List.ofFn fun i => F.encScalar d (resps i)⟩ ∧
        AOSRingSig.verify (F.generator d) (cdsTypedHash F d w ro) ring msg
          ⟨commits, chals, resps⟩ := by
  unfold cdsRingVerify
  dsimp only
  by_cases hok : (cdsVerifyPrecheck F d
      (List.ofFn fun i => F.encode d (ring i)) sigWord).1 = true
  · obtain ⟨commits, chals, resps, hsigEq, hrel⟩ :=
      (cdsVerifyPrecheck_eq_true_iff F ring sigWord).mp hok
    have hpreEq : cdsVerifyPrecheck F d
        (List.ofFn fun i => F.encode d (ring i)) sigWord =
        (true, List.ofFn fun i => F.encode d (commits i),
          List.ofFn fun i => F.encScalar d (chals i)) := by
      have hdec : decoderCDSRingSigWord.decode sigWord =
          ⟨List.ofFn fun i => F.encode d (commits i),
            List.ofFn fun i => F.encScalar d (chals i),
            List.ofFn fun i => F.encScalar d (resps i)⟩ := by
        rw [hsigEq, decoderCDSRingSigWord.decode_enc]
      exact Prod.ext hok (by simp [cdsVerifyPrecheck, hdec])
    rw [hpreEq]
    dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      OracleComp.evalWith_bind, OracleComp.evalWith_map, evalWith_tableOracle_query,
      OracleComp.evalWith_pure, PMF.pure_map, PMF.pure_bind, pmf_pure_eq_pure_iff,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro hsum
      refine ⟨commits, chals, resps, hsigEq, hrel, ?_⟩
      have hcast := congrArg (fun k : ℕ => (k : ZMod (F.order d))) hsum
      rw [ZMod.natCast_mod, sumMod_cast, List.ofFn_eq_map, List.map_map] at hcast
      have hsumL : (List.map ((fun w => (ofBits w : ZMod (F.order d))) ∘
          fun i => F.encScalar d (chals i)) (List.finRange m)).sum = ∑ i, chals i := by
        rw [Fin.sum_univ_def]
        exact congrArg List.sum (List.map_congr_left fun i _ => by
          simp [PrimeOrderGroupFamily.encScalar, ofBits_bits])
      rw [hsumL] at hcast
      exact hcast
    · rintro ⟨commits', chals', resps', hsigEq', _, hsum'⟩
      have henc := congrArg decoderCDSRingSigWord.decode (hsigEq.symm.trans hsigEq')
      simp only [decoderCDSRingSigWord.decode_enc] at henc
      have hre : resps' = resps := funext fun i => by
        have := congrArg (fun s => s.resps[i.val]?) henc
        have h1 : F.encScalar d (resps i) = F.encScalar d (resps' i) := by simpa using this
        exact ((F.encScalar d).injective h1).symm
      rcases hre.symm with rfl
      exact cdsRingVerify_evalWith_mpr F ro ring msg sigWord commits commits' chals chals'
        resps hsigEq hsigEq' hsum'
  · rcases hpre : cdsVerifyPrecheck F d
        (List.ofFn fun i => F.encode d (ring i)) sigWord with ⟨ok, commits, chals⟩
    have hokf : ok = false := by cases ok <;> simp_all
    dsimp only
    simp only [hokf, Bool.not_false, ↓reduceIte, OracleComp.evalWith_pure, pmf_pure_eq_pure_iff,
      Bool.false_eq_true, false_iff]
    rintro ⟨commits', chals', resps', hsigEq, hrel, _⟩
    exact hok ((cdsVerifyPrecheck_eq_true_iff F ring sigWord).mpr
      ⟨commits', chals', resps', hsigEq, hrel⟩)

private lemma cdsCommitList_eq_ofFn {d : F.Desc} {m : ℕ} (ring : Fin m → F.Carrier d)
    (π : Fin m) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    cdsCommitList F d (F.encode d (F.generator d)) (List.ofFn fun i => F.encode d (ring i))
      π.val r cs ss =
      List.ofFn fun i => F.encode d (AOSRingSig.signCommit (F.generator d) ring π
        (r : ZMod (F.order d))
        (fun j => (cs[j.val.val]'(by omega) : ZMod (F.order d)))
        (fun j => (ss[j.val.val]'(by omega) : ZMod (F.order d))) i) := by
  refine List.ext_getElem (by simp [cdsCommitList]) fun k hk _ => ?_
  have hkm : k < m := by simpa [cdsCommitList] using hk
  simp only [cdsCommitList, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add,
    AOSRingSig.signCommit]
  by_cases hkpi : k = π.val
  · simp [hkpi, F.smul_encode]
  · have hNe : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
    have hgetC : cs.getD k 0 = cs[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hcs, hkm]
    have hgetS : ss.getD k 0 = ss[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hss, hkm]
    simp only [beq_iff_eq, hkpi, ↓reduceIte, hNe, ↓reduceDIte, hgetC, hgetS, F.smul_encode,
      F.add_encode]
    congr 2
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, neg_smul, ← sub_eq_add_neg]

private lemma cdsOtherSum_cast {q m : ℕ} [NeZero q] (π : Fin m) (cs : List ℕ)
    (hcs : cs.length = m) :
    ((cdsOtherSum q π.val cs : ℕ) : ZMod q) =
      ∑ i : {i : Fin m // i ≠ π}, (cs[i.val.val]'(by omega) : ZMod q) := by
  have hne0 : (q == 0) = false := beq_false_of_ne (NeZero.ne q)
  have hfn : (fun acc (x : ℕ × ℕ) =>
      if (q == 0) = true then 0 else if x.2 == π.val then acc % q else (acc + x.1) % q) =
      (fun acc (x : ℕ × ℕ) => if x.2 == π.val then acc % q else (acc + x.1) % q) := by
    funext acc x; simp [hne0]
  have hfold : ∀ k ≤ m, ((List.foldl (fun acc (x : ℕ × ℕ) =>
      if q == 0 then 0 else if x.2 == π.val then acc % q else (acc + x.1) % q) 0
      ((cs.take k).zipIdx) : ℕ) : ZMod q) =
      ∑ i : Fin m, if i.val < k ∧ i ≠ π then (cs[i.val]'(by omega) : ZMod q) else 0 := by
    simp only [hfn]
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < m := hk
      have hklt : k < cs.length := by omega
      have hzip : ((cs.take (k + 1)).zipIdx) = (cs.take k).zipIdx ++ [(cs[k]'hklt, k)] := by
        rw [List.take_succ_eq_append_getElem hklt, List.zipIdx_append]
        simp [List.length_take, hklt.le]
      rw [hzip, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hkpi : k = π.val
      · have hstepEq : (if (k == π.val) = true then
            (List.foldl (fun acc x => if (x.2 == π.val) = true then acc % q else (acc + x.1) % q)
              0 (cs.take k).zipIdx) % q
          else
            (List.foldl (fun acc x => if (x.2 == π.val) = true then acc % q else (acc + x.1) % q)
              0 (cs.take k).zipIdx + cs[k]'hklt) % q) =
            (List.foldl (fun acc x => if (x.2 == π.val) = true then acc % q else (acc + x.1) % q)
              0 (cs.take k).zipIdx) % q := by
          simp [hkpi]
        rw [hstepEq, ZMod.natCast_mod, ih hk'.le, hkpi]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = π
        · subst hi; simp
        · have hneVal : i.val ≠ π.val := fun h => hi (Fin.ext h)
          by_cases hlt : i.val < π.val
          · simp [hi, hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬(i.val < π.val + 1) := fun h =>
              absurd (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)) (by tauto)
            simp [hi, hlt, hnot]
      · have hkNe : (⟨k, hk'⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
        have hbeq : (k == π.val) = false := beq_false_of_ne hkpi
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add]
        have hsingle : (cs[k]'hklt : ZMod q) =
            ∑ i : Fin m, if i = ⟨k, hk'⟩ then (cs[k]'hklt : ZMod q) else 0 := by simp
        rw [ih hk'.le, hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hik : i = ⟨k, hk'⟩
        · subst hik; simp [hkNe]
        · have hik' : i.val ≠ k := fun h => hik (Fin.ext h)
          simp [hik, le_iff_lt_or_eq, hik']
  have hmain := hfold m le_rfl
  rw [List.take_of_length_le hcs.le] at hmain
  rw [cdsOtherSum, ZMod.natCast_mod, hmain]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin m => i ≠ π)
    (by intro i; simp) (fun i => (cs[i.val]'(by omega) : ZMod q)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]

private lemma cdsFinishSig_chal_eq {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    (sk : ZMod (F.order d)) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
    let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
    let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
      (r : ZMod (F.order d)) cSim sSim
    let commits := cdsCommitList F d (F.encode d (F.generator d))
      (List.ofFn fun i => F.encode d (ring i)) π.val r cs ss
    let hBits := List.take w (ro (encRingHashInput
      ⟨List.ofFn fun i => F.encode d (ring i), msg, encList encBits commits⟩))
    (List.ofFn fun i => F.encScalar d (sig.chal i)) =
      (cs.zipIdx).map (fun (c, i) => (if i == π.val then
        (ofBits hBits + F.order d - cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d
      else c % F.order d).bits) := by
  intro cSim sSim sig commits hBits
  have hcom := cdsCommitList_eq_ofFn F ring π r cs ss hcs hss
  refine List.ext_getElem (by simp [hcs]) fun k hk _ => ?_
  have hkm : k < m := by simpa using hk
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, zero_add,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, sig,
    AOSRingSig.sign]
  by_cases hkpi : k = π.val
  · have hEq : (⟨k, hkm⟩ : Fin m) = π := Fin.ext hkpi
    simp only [↓reduceDIte, hkpi, beq_self_eq_true, ↓reduceIte, AOSRingSig.signChalPi,
      cdsTypedHash]
    congr 1
    have hcast : (((ofBits hBits + F.order d -
          cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d : ℕ) : ZMod (F.order d)) =
        (ofBits hBits : ZMod (F.order d)) - ∑ i : {i : Fin m // i ≠ π}, cSim i := by
      have hsubLe : cdsOtherSum (F.order d) π.val cs % F.order d ≤ ofBits hBits + F.order d :=
        (Nat.mod_lt _ (F.prime_order d).pos).le.trans (Nat.le_add_left _ _)
      rw [ZMod.natCast_mod, Nat.cast_sub hsubLe, Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_mod, cdsOtherSum_cast π cs hcs]
    have hBitsEq : hBits = List.take w (ro (encRingHashInput
        ⟨List.ofFn fun i => F.encode d (ring i), msg,
          encList encBits (List.ofFn fun i =>
            F.encode d (AOSRingSig.signCommit (F.generator d) ring π (r : ZMod (F.order d))
              cSim sSim i))⟩)) := by
      dsimp only [hBits, commits]
      rw [hcom]
    rw [← hBitsEq, ← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  · have hNe : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
    simp [hNe, hkpi, ZMod.val_natCast, cSim]

private lemma cdsFinishSig_resp_eq {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    (sk : ZMod (F.order d)) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
    let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
    let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
      (r : ZMod (F.order d)) cSim sSim
    let commits := cdsCommitList F d (F.encode d (F.generator d))
      (List.ofFn fun i => F.encode d (ring i)) π.val r cs ss
    let hBits := List.take w (ro (encRingHashInput
      ⟨List.ofFn fun i => F.encode d (ring i), msg, encList encBits commits⟩))
    (List.ofFn fun i => F.encScalar d (sig.resp i)) =
      (ss.zipIdx).map (fun (s, i) => (if i == π.val then
        (r + (ofBits hBits + F.order d -
          cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d *
          ofBits (F.encScalar d sk)) % F.order d
      else s % F.order d).bits) := by
  intro cSim sSim sig commits hBits
  have hchal := cdsFinishSig_chal_eq F (w := w) ro ring π msg sk r cs ss hcs hss
  refine List.ext_getElem (by simp [hss]) fun k hk _ => ?_
  have hkm : k < m := by simpa using hk
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, zero_add,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, sig,
    AOSRingSig.sign]
  by_cases hkpi : k = π.val
  · simp only [↓reduceDIte, hkpi, beq_self_eq_true, ↓reduceIte, ofBits_bits]
    have hchalAt : AOSRingSig.signChalPi (F.generator d) (cdsTypedHash F d w ro) ring msg π
          (r : ZMod (F.order d)) cSim sSim =
        (((ofBits hBits + F.order d -
          cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d : ℕ) :
          ZMod (F.order d)) := by
      have hc : cs[k]? = some (cs[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hof : (List.ofFn fun i => F.encScalar d (sig.chal i))[k]? =
          some (F.encScalar d (sig.chal ⟨k, hkm⟩)) := by
        simp [hkm]
      have h0 := congrArg (fun x => (ofBits x : ZMod (F.order d)))
        (congrArg (fun l => l.getD k []) hchal)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        hof, List.getElem?_map, List.getElem?_zipIdx, hc] at h0
      have h0' := h0
      simp only [Option.map_some, zero_add, hkpi, beq_self_eq_true, ↓reduceIte,
        Option.getD_some, sig, AOSRingSig.sign, ↓reduceDIte,
        PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ofBits_bits, ZMod.natCast_zmod_val] at h0'
      exact h0'
    rw [hchalAt]
    exact congrArg Nat.bits (by
      rw [← ZMod.val_natCast (n := F.order d)
        (r + (ofBits hBits + F.order d - cdsOtherSum (F.order d) π.val cs % F.order d) %
          F.order d * sk.val)]
      congr 1; push_cast; simp [ZMod.natCast_mod])
  · have hNe : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
    simp [hNe, hkpi, ZMod.val_natCast, sSim]

private lemma cdsFinishSig_eq_enc_sign {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    (sk : ZMod (F.order d)) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
    let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
    let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
      (r : ZMod (F.order d)) cSim sSim
    let commits := cdsCommitList F d (F.encode d (F.generator d))
      (List.ofFn fun i => F.encode d (ring i)) π.val r cs ss
    let hBits := List.take w (ro (encRingHashInput
      ⟨List.ofFn fun i => F.encode d (ring i), msg, encList encBits commits⟩))
    cdsFinishSig (F.order d) π.val (ofBits (F.encScalar d sk)) r commits cs ss hBits =
      encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (sig.commit i),
        List.ofFn fun i => F.encScalar d (sig.chal i),
        List.ofFn fun i => F.encScalar d (sig.resp i)⟩ := by
  intro cSim sSim sig commits hBits
  have hcom := cdsCommitList_eq_ofFn F ring π r cs ss hcs hss
  have hchal := cdsFinishSig_chal_eq F (w := w) ro ring π msg sk r cs ss hcs hss
  have hresp := cdsFinishSig_resp_eq F (w := w) ro ring π msg sk r cs ss hcs hss
  simp only [cdsFinishSig, sig, AOSRingSig.sign]
  rw [← hcom, ← hchal, ← hresp]
  rfl

/-- **CDS Ring Completeness (deterministic RO):** every signature word emitted by `cdsRingSign` for
an honest member `ring π = sk • g` verifies with probability `1`. -/
theorem cdsRingVerify_cdsRingSign_evalWith {n : ℕ} {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m)
    {sk : ZMod (F.order d)} (hsk : ring π = sk • F.generator d) (msg sigWord : List Bool)
    (hsig : sigWord ∈ (OracleComp.evalWith (tableOracle ro)
      (cdsRingSign F n d w (List.ofFn fun i => F.encode d (ring i)) π
        (F.encScalar d sk) msg)).support) :
    OracleComp.evalWith (tableOracle ro)
      (cdsRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true := by
  have hmpos : (m == 0) = false := beq_false_of_ne (NeZero.ne m)
  simp only [cdsRingSign, List.length_ofFn, hmpos, π.isLt, decide_true, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
    evalWith_tableOracle_sample, OracleComp.evalWith_map, evalWith_tableOracle_query,
    OracleComp.evalWith_pure, PMF.pure_map, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, ProbComp.mem_support_replicate_iff] at hsig
  rcases hsig with ⟨r, -, cs, ⟨hcsLen, -⟩, ss, ⟨hssLen, -⟩, rfl⟩
  rw [cdsRingVerify_evalWith_eq_true_iff]
  let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
    fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
  let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
    fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
  let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
    (r : ZMod (F.order d)) cSim sSim
  refine ⟨sig.commit, sig.chal, sig.resp,
    cdsFinishSig_eq_enc_sign F ro ring π msg sk r cs ss hcsLen hssLen,
    AOSRingSig.verify_sign (F.generator d) (cdsTypedHash F d w ro) ring msg π hsk
      (r : ZMod (F.order d)) cSim sSim⟩

/-- Deterministic single-step transition of `aosWalkStep` against an oracle function `ro`. -/
def aosWalkPureStep (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (st : ℕ × List Bool) : ℕ × List Bool :=
  (st.1 + 1, List.take w (ro (encRingHashInput ⟨ring, msg,
    F.schnorrRecoverCommitBits (d, ring.getD st.1 [], st.2, resps.getD st.1 [])⟩)))

private lemma aosWalkStep_evalWith (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool)) (st : ℕ × List Bool) :
    OracleComp.evalWith (tableOracle ro) (aosWalkStep F d w ring msg resps st) =
      PMF.pure (aosWalkPureStep F d w ro ring msg resps st) := by
  simp [aosWalkStep, aosWalkPureStep]

private lemma iterate_aosWalkStep_evalWith (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (count : ℕ) (st : ℕ × List Bool) :
    OracleComp.evalWith (tableOracle ro)
        (OracleComp.iterate count (aosWalkStep F d w ring msg resps) st) =
      PMF.pure ((aosWalkPureStep F d w ro ring msg resps)^[count] st) := by
  induction count generalizing st with
  | zero => simp
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.evalWith_bind, aosWalkStep_evalWith,
      PMF.pure_bind, ih, Function.iterate_succ_apply]

private lemma iterate_aosWalkPureStep_fst (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (count : ℕ) (st : ℕ × List Bool) :
    ((aosWalkPureStep F d w ro ring msg resps)^[count] st).1 = st.1 + count := by
  induction count generalizing st with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [aosWalkPureStep]; omega

private lemma iterate_aosWalkPureStep_eq_aosWalk {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg : List Bool)
    (resps : Fin m → ZMod (F.order d)) :
    ∀ (count start : ℕ) (_hst : start + count ≤ m) (c0 : List Bool),
      (ofBits ((aosWalkPureStep F d w ro (List.ofFn fun i => F.encode d (ring i)) msg
          (List.ofFn fun i => F.encScalar d (resps i)))^[count] (start, c0)).2 :
          ZMod (F.order d)) =
        AOSRingSig.aosWalk (F.generator d) (aosTypedHash F d w ro) ring msg resps
          (ofBits c0 : ZMod (F.order d)) (((List.finRange m).drop start).take count) := by
  intro count
  induction count with
  | zero =>
    intro start _ c0
    simp [AOSRingSig.aosWalk]
  | succ count ih =>
    intro start hst c0
    have hlt : start < (List.finRange m).length := by simp; omega
    have htake : ((List.finRange m).drop start).take (count + 1) =
        ⟨start, by omega⟩ :: ((List.finRange m).drop (start + 1)).take count := by
      simp [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    rw [htake, AOSRingSig.aosWalk, List.foldl_cons, Function.iterate_succ_apply]
    dsimp only [aosWalkPureStep]
    have ih' := ih (start + 1) (by omega)
      (List.take w (ro (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i), msg,
        F.schnorrRecoverCommitBits (d, (List.ofFn fun i => F.encode d (ring i)).getD start [],
          c0, (List.ofFn fun i => F.encScalar d (resps i)).getD start [])⟩)))
    rw [ih']
    congr 1
    simp only [AOSRingSig.aosStep, aosTypedHash, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp; omega :
        start < (List.ofFn fun i => F.encode d (ring i)).length),
      List.getElem?_eq_getElem (by simp; omega :
        start < (List.ofFn fun i => F.encScalar d (resps i)).length),
      Option.getD_some, List.getElem_ofFn, List.getElem_ofFn,
      PrimeOrderGroupFamily.schnorrRecoverCommitBits_encode]
    simp [PrimeOrderGroupFamily.encScalar, ofBits_bits]

private lemma aosVerifyPrecheck_eq_true_iff {d : F.Desc} {w m : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sigWord : List Bool) :
    ((encAOSRingSigWord (decoderAOSRingSigWord.decode sigWord) == sigWord) &&
      !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
      ((decoderAOSRingSigWord.decode sigWord).resps.length == m) &&
      ((decoderAOSRingSigWord.decode sigWord).c0.length == w) &&
      (decoderAOSRingSigWord.decode sigWord).resps.all
        (fun s => isCanonicalScalar (F.order d) s)) = true ↔
      ∃ c0Word : List Bool, ∃ resps : Fin m → ZMod (F.order d),
        c0Word.length = w ∧
        sigWord = encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_iff_getElem] at h
    rcases h with ⟨⟨⟨⟨hsig, -⟩, hsL⟩, hcL⟩, hcan⟩
    obtain ⟨resps, hrespsEq⟩ := exists_fin_fn_of_canonical _ hsL fun i =>
      hcan _ ⟨i.val, hsL ▸ i.isLt, rfl⟩
    have hdec : decoderAOSRingSigWord.decode sigWord =
        ⟨(decoderAOSRingSigWord.decode sigWord).c0, List.ofFn fun i => F.encScalar d (resps i)⟩ :=
      AOSRingSigWord.ext rfl hrespsEq
    refine ⟨(decoderAOSRingSigWord.decode sigWord).c0, resps, hcL, ?_⟩
    exact hsig.symm.trans (congrArg encAOSRingSigWord hdec)
  · rintro ⟨c0Word, resps, hcL, hsig⟩
    rw [hsig, decoderAOSRingSigWord.decode_enc]
    simp [hmpos.ne', hcL, List.all_eq_true, List.mem_ofFn,
      PrimeOrderGroupFamily.encScalar, isCanonicalScalar_zmod_val_bits]

/-- Against any deterministic oracle table `ro`, acceptance of `aosRingVerify` extracts a canonical
`AOSRingSigWord` encoding a cyclic transcript `(c0Word, resps)` satisfying `AOSRingSig.aosVerify`
under `aosTypedHash`. -/
theorem aosRingVerify_evalWith_implies_aosVerify {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg sigWord : List Bool)
    (hver : OracleComp.evalWith (tableOracle ro)
      (aosRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true) :
    ∃ c0Word : List Bool, ∃ resps : Fin m → ZMod (F.order d),
      c0Word.length = w ∧
      sigWord = encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ ∧
      AOSRingSig.aosVerify (F.generator d) (aosTypedHash F d w ro) ring msg
        ⟨(ofBits c0Word : ZMod (F.order d)), resps⟩ := by
  unfold aosRingVerify at hver
  dsimp only at hver
  by_cases hok : ((encAOSRingSigWord (decoderAOSRingSigWord.decode sigWord) == sigWord) &&
      !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
      ((decoderAOSRingSigWord.decode sigWord).resps.length ==
        (List.ofFn fun i => F.encode d (ring i)).length) &&
      ((decoderAOSRingSigWord.decode sigWord).c0.length == w) &&
      (decoderAOSRingSigWord.decode sigWord).resps.all
        (fun s => isCanonicalScalar (F.order d) s)) = true
  · have hok' : ((encAOSRingSigWord (decoderAOSRingSigWord.decode sigWord) == sigWord) &&
        !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
        ((decoderAOSRingSigWord.decode sigWord).resps.length == m) &&
        ((decoderAOSRingSigWord.decode sigWord).c0.length == w) &&
        (decoderAOSRingSigWord.decode sigWord).resps.all
          (fun s => isCanonicalScalar (F.order d) s)) = true := by
      simpa [List.length_ofFn] using hok
    obtain ⟨c0Word, resps, hcL, hsigEq⟩ := (aosVerifyPrecheck_eq_true_iff F ring sigWord).mp hok'
    have hok'' : (encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ ==
          encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ &&
        !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
        (List.ofFn fun i => F.encScalar d (resps i)).length ==
          (List.ofFn fun i => F.encode d (ring i)).length &&
        c0Word.length == w &&
        (List.ofFn fun i => F.encScalar d (resps i)).all fun s =>
          isCanonicalScalar (F.order d) s) = true := by
      rw [hsigEq, decoderAOSRingSigWord.decode_enc] at hok
      exact hok
    rw [hsigEq, decoderAOSRingSigWord.decode_enc] at hver
    rw [show (!(encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ ==
          encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ &&
        !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
        (List.ofFn fun i => F.encScalar d (resps i)).length ==
          (List.ofFn fun i => F.encode d (ring i)).length &&
        c0Word.length == w &&
        (List.ofFn fun i => F.encScalar d (resps i)).all fun s =>
          isCanonicalScalar (F.order d) s)) = false from congrArg Bool.not hok''] at hver
    simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
      iterate_aosWalkStep_evalWith, OracleComp.evalWith_pure, PMF.pure_bind,
      pmf_pure_eq_pure_iff, decide_eq_true_eq, beq_iff_eq, List.length_ofFn] at hver
    refine ⟨c0Word, resps, hcL, hsigEq, ?_⟩
    unfold AOSRingSig.aosVerify
    have htake : ((List.finRange m).drop 0).take m = List.finRange m := by simp
    have hwalk :=
      iterate_aosWalkPureStep_eq_aosWalk (w := w) F ro ring msg resps m 0 (by omega) c0Word
    rw [htake] at hwalk
    rw [hver] at hwalk
    exact hwalk.symm
  · simp only [hok, Bool.not_false, ↓reduceIte, OracleComp.evalWith_pure, pmf_pure_eq_pure_iff,
      Bool.false_eq_true] at hver

private lemma iterate_aosWalkPureStep_congr {d : F.Desc} {w : ℕ} (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (r₁ r₂ : List (List Bool)) :
    ∀ (count start : ℕ) (c : List Bool),
      (∀ i, start ≤ i → i < start + count → r₁.getD i [] = r₂.getD i []) →
      (aosWalkPureStep F d w ro ring msg r₁)^[count] (start, c) =
        (aosWalkPureStep F d w ro ring msg r₂)^[count] (start, c) := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ count ih =>
    intro start c hagree
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hget := hagree start (le_refl _) (by omega)
    have hhead : aosWalkPureStep F d w ro ring msg r₁ (start, c) =
        aosWalkPureStep F d w ro ring msg r₂ (start, c) := by
      simp only [aosWalkPureStep, hget]
    rw [hhead]
    exact ih (start + 1) _ fun i hi1 hi2 => hagree i (by omega) (by omega)

private lemma aosRingSign_resps_canonical {d : F.Desc} {m : ℕ} (π : Fin m)
    (sk : ZMod (F.order d)) (r : ℕ) (ss : List ℕ) (hss : ss.length = m) (cPi : List Bool) :
    let resps0 := ss.map fun s => (s % F.order d).bits
    let sPi := F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, cPi)
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    resps.length = m ∧ ∀ s ∈ resps, isCanonicalScalar (F.order d) s = true := by
  intro resps0 sPi resps
  refine ⟨by simp [resps, resps0, hss], fun s hs => ?_⟩
  rw [List.mem_map] at hs
  rcases hs with ⟨⟨s₀, i⟩, hmem, rfl⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨k, hk, hget⟩
  rw [List.length_zipIdx, List.length_map, hss] at hk
  rw [List.getElem_zipIdx, zero_add] at hget
  have hpi : i = k := (congrArg Prod.snd hget).symm
  subst hpi
  have hs0 : s₀ = (ss[i]'(by omega) % F.order d).bits := by
    have := congrArg Prod.fst hget
    simpa [resps0] using this.symm
  dsimp only
  split_ifs
  · have hsPi : sPi = F.encScalar d ((r : ZMod (F.order d)) +
        (ofBits cPi : ZMod (F.order d)) * sk) := by
      simp only [sPi, PrimeOrderGroupFamily.schnorrRespondBits, PrimeOrderGroupFamily.encScalar,
        Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
      congr 1; rw [← ZMod.val_natCast (n := F.order d)]; simp [ZMod.natCast_mod]
    rw [hsPi]; exact isCanonicalScalar_zmod_val_bits _
  · rw [hs0]
    exact (isCanonicalScalar_eq_true_iff _).mpr ⟨(ss[i]'(by omega) : ZMod (F.order d)),
      by simp [ZMod.val_natCast]⟩

private lemma aosRingVerify_aosSign_step {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    {sk : ZMod (F.order d)} (hsk : ring π = sk • F.generator d)
    (r : ℕ) (resps0 resps : List (List Bool)) (c0 cHead : List Bool)
    (_hrespsLen : resps.length = m) (hst1 : ((aosWalkPureStep F d w ro
      (List.ofFn fun i => F.encode d (ring i)) msg resps0)^[π.val] (0, c0)).1 = π.val)
    (hcHead : cHead = ((aosWalkPureStep F d w ro
      (List.ofFn fun i => F.encode d (ring i)) msg resps0)^[π.val] (0, c0)).2)
    (hrespsPi : resps[π.val]? = some (F.schnorrRespondBits
      (d, F.encScalar d sk, (r % F.order d).bits, cHead))) :
    aosWalkPureStep F d w ro (List.ofFn fun i => F.encode d (ring i)) msg resps
      ((aosWalkPureStep F d w ro (List.ofFn fun i => F.encode d (ring i)) msg resps0)^[π.val]
        (0, c0)) =
      (π.val + 1, List.take w (ro (encRingHashInput
        ⟨List.ofFn fun i => F.encode d (ring i), msg,
          F.schnorrCommitBits (d, (r % F.order d).bits)⟩))) := by
  let ringW := List.ofFn fun i => F.encode d (ring i)
  let sPi := F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, cHead)
  have hpiW : π.val < ringW.length := by simp [ringW, π.isLt]
  have hrec : F.schnorrRecoverCommitBits (d, ringW.getD π.val [],
      ((aosWalkPureStep F d w ro ringW msg resps0)^[π.val] (0, c0)).2,
      resps.getD π.val []) = F.schnorrCommitBits (d, (r % F.order d).bits) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hpiW, hrespsPi, ← hcHead]
    simp only [ringW, Option.getD_some, List.getElem_ofFn, hsk, F.schnorrRecoverCommitBits_encode]
    have hsPiVal : (ofBits sPi : ZMod (F.order d)) =
        (r : ZMod (F.order d)) + (ofBits cHead : ZMod (F.order d)) * sk := by
      simp [sPi, PrimeOrderGroupFamily.schnorrRespondBits, PrimeOrderGroupFamily.encScalar,
        ofBits_bits, ZMod.natCast_mod]
    rw [show ofBits (F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, cHead)) =
        ofBits sPi from rfl, hsPiVal, add_smul, mul_smul, add_sub_cancel_right]
    simp [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode]
  dsimp only [aosWalkPureStep]
  rw [hst1, hrec]

/-- **AOS Ring Completeness (deterministic RO):** every signature word emitted by `aosRingSign` for
an honest member `ring π = sk • g` verifies with probability `1` whenever the oracle returns words
of length at least `w`. -/
theorem aosRingVerify_aosSign_evalWith {n : ℕ} {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (hro : ∀ q, w ≤ (ro q).length)
    (ring : Fin m → F.Carrier d) (π : Fin m) {sk : ZMod (F.order d)}
    (hsk : ring π = sk • F.generator d) (msg sigWord : List Bool)
    (hsig : sigWord ∈ (OracleComp.evalWith (tableOracle ro)
      (aosRingSign F n d w (List.ofFn fun i => F.encode d (ring i)) π
        (F.encScalar d sk) msg)).support) :
    OracleComp.evalWith (tableOracle ro)
      (aosRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true := by
  have hmpos : (m == 0) = false := beq_false_of_ne (NeZero.ne m)
  simp only [aosRingSign, List.length_ofFn, hmpos, π.isLt, decide_true, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
    evalWith_tableOracle_sample, OracleComp.evalWith_map, evalWith_tableOracle_query,
    iterate_aosWalkStep_evalWith, OracleComp.evalWith_pure, PMF.pure_map, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, ProbComp.mem_support_replicate_iff] at hsig
  rcases hsig with ⟨r, -, ss, ⟨hssLen, -⟩, rfl⟩
  let ringW := List.ofFn fun i => F.encode d (ring i)
  let resps0 := ss.map fun s => (s % F.order d).bits
  let rPoint := F.schnorrCommitBits (d, (r % F.order d).bits)
  let cSucc := List.take w (ro (encRingHashInput ⟨ringW, msg, rPoint⟩))
  let stTail := (aosWalkPureStep F d w ro ringW msg resps0)^[m - 1 - π.val] (π.val + 1, cSucc)
  let stHead := (aosWalkPureStep F d w ro ringW msg resps0)^[π.val] (0, stTail.2)
  let sPi := F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, stHead.2)
  let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
  obtain ⟨hrespsLen, hcan⟩ := aosRingSign_resps_canonical F π sk r ss hssLen stHead.2
  have hc0Len : stTail.2.length = w := by
    rcases Nat.eq_zero_or_pos (m - 1 - π.val) with h0 | hpos
    · simp [stTail, h0, cSucc, List.length_take_of_le (hro _)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [stTail, hk, Function.iterate_succ_apply', aosWalkPureStep,
        List.length_take_of_le (hro _)]
  have hok : (!ringW.isEmpty && (resps.length == ringW.length) && (stTail.2.length == w) &&
      resps.all (fun s => isCanonicalScalar (F.order d) s)) = true := by
    have hrL : resps.length = ringW.length := by rw [hrespsLen]; simp [ringW]
    have hca : resps.all (fun s => isCanonicalScalar (F.order d) s) = true :=
      List.all_eq_true.mpr fun s hs => hcan s hs
    simp [ringW, NeZero.ne m, hrL, hc0Len, hca]
  unfold aosRingVerify; dsimp only
  simp only [decoderAOSRingSigWord.decode_enc]
  rw [show (!(encAOSRingSigWord ⟨stTail.2, resps⟩ == encAOSRingSigWord ⟨stTail.2, resps⟩ &&
      !ringW.isEmpty && resps.length == ringW.length && stTail.2.length == w &&
      resps.all (fun s => isCanonicalScalar (F.order d) s))) = false by
        simpa using congrArg Bool.not hok]
  simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
    iterate_aosWalkStep_evalWith, OracleComp.evalWith_pure, PMF.pure_bind,
    pmf_pure_eq_pure_iff, decide_eq_true_eq, List.length_ofFn]
  rw [beq_iff_eq]
  have hresps0Len : resps0.length = m := by simp [resps0, hssLen]
  rw [show (aosWalkPureStep F d w ro ringW msg resps)^[m] (0, stTail.2) =
      (aosWalkPureStep F d w ro ringW msg resps)^[(m - 1 - π.val) + (1 + π.val)] (0, stTail.2) from
      congrArg (fun k => (aosWalkPureStep F d w ro ringW msg resps)^[k] (0, stTail.2)) (by omega)]
  rw [Function.iterate_add_apply, Function.iterate_add_apply,
    iterate_aosWalkPureStep_congr F ro ringW msg resps resps0 π.val 0 stTail.2 fun i _ hi => by
      simp [resps, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < resps0.length by omega), show i ≠ π.val by omega]]
  have h2 := aosRingVerify_aosSign_step F ro ring π msg hsk r resps0 resps stTail.2 stHead.2
    hrespsLen (by simp [iterate_aosWalkPureStep_fst]) rfl (by
      simp only [resps, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem
        (show π.val < resps0.length by rw [hresps0Len]; exact π.isLt), zero_add,
        beq_self_eq_true, ↓reduceIte, Option.map_some]
      rfl)
  rw [Function.iterate_one, h2]
  exact congrArg Prod.snd (iterate_aosWalkPureStep_congr F ro ringW msg resps resps0
    (m - 1 - π.val) (π.val + 1) cSucc fun i hi _ => by
      simp [resps, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < resps0.length by omega), show i ≠ π.val by omega])

end Bridges

end Cslib.Crypto.Protocols.AOSRingSig
