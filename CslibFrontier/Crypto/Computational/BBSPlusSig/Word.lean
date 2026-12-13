/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.BBSPlusSig
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level BBS+ Vector Signatures and Strict PPT Certificates

This module wraps the algebraic BBS+ signature scheme in
`CslibFrontier.Crypto.Computational.BBSPlusSig` at the bit-string word level over any
`DecodablePairingGroupFamily`:

* Group elements in `P.G₀.Carrier d` carry canonical bit-string encodings `P.decode₀` and
  polynomial-time membership tests `P.isElem₀`, while public keys also include `x • g₁` in
  `P.G₁.Carrier d`.
* `bbsVectorKeyGen`, `bbsVectorSign`, and `bbsVectorVerify` operate on canonical `encList encNat`
  message vectors encoding `Fin r → ZMod q`.
* Strict-PPT and plain polynomial-time certificates (`isPPTOn_bbsVectorKeyGen`,
  `isPPTOn_bbsVectorSign`, `computableInPolyTime_bbsVectorVerify`) are proved alongside verification
  characterization (`bbsVectorVerify_encode_iff`) and completeness (`bbsVectorVerify_sign`).

## Main definitions

* `Cslib.Crypto.BBSPlusSig.toBBSParams`: pairing adapter to `Params`.
* `Cslib.Crypto.BBSPlusSig.bbsVectorKeyGen`, `Cslib.Crypto.BBSPlusSig.bbsVectorSign`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify`: word-level BBS+ algorithms.

## Main results

* `Cslib.Crypto.BBSPlusSig.isPPTOn_bbsVectorKeyGen`,
  `Cslib.Crypto.BBSPlusSig.isPPTOn_bbsVectorSign`,
  `Cslib.Crypto.BBSPlusSig.computableInPolyTime_bbsVectorVerify`: efficiency certificates.
* `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_encode_iff`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_sign`: verification equivalence and completeness.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Pairing adapter and nonzero modular helper -/

/-- View a `PairingGroupFamily` at parameters `d` with `G₀` generators `(g₀, h₀, h)` as
`BBSPlusSig.Params`. -/
@[expose] def toBBSParams (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r where
  g₀ := g₀
  h₀ := h₀
  h := h
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- A pairing family is nondegenerate at `P.G₁.generator d` in its first argument. -/
theorem toBBSParams_nondegenerate (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ u : P.G₀.Carrier d, P.pair d u (P.G₁.generator d) = 0 → u = 0 := by
  intro u hu
  exact P.pair_right_generator_injective d (by simpa using hu)

/-- Nonzero modular representative: maps `a` with `a % q = 0` to `1`, keeping all nonzero
residues modulo prime `q`. -/
@[expose] def nonzeroModOrOne (q a : ℕ) : ℕ :=
  if a % q == 0 then 1 else a % q

@[fun_prop] theorem computableInPolyTime_nonzeroModOrOne {α : Type} {enc : α ↪ List Bool}
    {q a : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => nonzeroModOrOne (q x) (a x)) enc encNat := by
  unfold nonzeroModOrOne
  have hmod := ComputableInPolyTime.binary_mod' ha hq
  exact ComputableInPolyTime.ite_decide (hmod.beq (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 1) hmod

theorem nonzeroModOrOne_ne_zero (q a : ℕ) [hq : Fact q.Prime] :
    ((nonzeroModOrOne q a : ℕ) : ZMod q) ≠ 0 := by
  have hlt : 1 < q := hq.elim.one_lt
  unfold nonzeroModOrOne
  split_ifs with h
  · intro hzero
    have := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 q).mp hzero)
    omega
  · intro hzero
    have hdvd : q ∣ a % q := (ZMod.natCast_eq_zero_iff (a % q) q).mp hzero
    have ha0 : a % q = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt a (Nat.pos_of_ne_zero hq.elim.ne_zero))
    exact h (beq_iff_eq.mpr ha0)

theorem nonzeroModOrOne_lt {q a : ℕ} (hq : 1 < q) : nonzeroModOrOne q a < q := by
  unfold nonzeroModOrOne
  split_ifs
  · exact hq
  · exact Nat.mod_lt a (by omega)

/-! ### Canonical word encodings and partial decoders -/

/-- Canonical encoding for a list of natural numbers. -/
abbrev encNatList : List ℕ ↪ List Bool :=
  encList encNat

/-- Canonical encoding for a pair of natural numbers. -/
abbrev encNatPair : ℕ × ℕ ↪ List Bool :=
  encProd encNat encNat

/-- Canonical encoding for the three `G₀` parameter slots `(g₀Word, h₀Word, hWords)`. -/
abbrev encGroupTriple : List Bool × List Bool × List (List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits (encList encBits))

/-- Canonical encoding for a BBS+ public-key payload `((g₀Word, h₀Word, hWords), xWord)`. -/
abbrev encPKPayload : (List Bool × List Bool × List (List Bool)) × List Bool ↪ List Bool :=
  encProd encGroupTriple encBits

/-- Canonical encoding for a BBS+ secret-key payload `((g₀Word, h₀Word, hWords), xNat)`. -/
abbrev encSKPayload : (List Bool × List Bool × List (List Bool)) × ℕ ↪ List Bool :=
  encProd encGroupTriple encNat

/-- Canonical encoding for a BBS+ word signature `(aWord, eNat, sNat)`. -/
abbrev encSigPayload : List Bool × ℕ × ℕ ↪ List Bool :=
  encProd encBits encNatPair

@[local fun_prop]
private theorem computableInPolyTime_partialDecoder_decode {α β : Type}
    {encIn : α ↪ List Bool} {enc : β ↪ List Bool} (D : PartialDecoder enc) {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => D.decode (w x)) encIn (encSilentOption enc) :=
  D.computable.comp hw

/-- Canonical strict partial decoder for `List ℕ`. -/
@[expose] def natListDecoder : PartialDecoder encNatList :=
  PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)

/-- Canonical strict partial decoder for `(g₀Word, h₀Word, hWords)`. -/
@[expose] def groupTripleDecoder : PartialDecoder encGroupTriple :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits)))

/-- Canonical strict partial decoder for BBS+ public-key payloads. -/
@[expose] def pkPayloadDecoder : PartialDecoder encPKPayload :=
  PartialDecoder.pair groupTripleDecoder (PartialDecoder.ofDecoder Decoder.bits)

/-- Canonical strict partial decoder for BBS+ secret-key payloads. -/
@[expose] def skPayloadDecoder : PartialDecoder encSKPayload :=
  PartialDecoder.pair groupTripleDecoder (PartialDecoder.ofDecoder Decoder.nat)

/-- Canonical strict partial decoder for BBS+ signature payloads `(aWord, (eNat, sNat))`. -/
@[expose] def sigPayloadDecoder : PartialDecoder encSigPayload :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.nat)
      (PartialDecoder.ofDecoder Decoder.nat))

/-- Canonical strict partial decoder for a scalar residue modulo `q` encoded via `encNat`. -/
@[expose] def scalarModDecoder (q : ℕ) (w : List Bool) : Option (ZMod q) :=
  if w == encNat (ofBits w % q) then some (ofBits w : ZMod q) else none

@[fun_prop] theorem computableInPolyTime_scalarModDecoder_isSome {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {w : α → List Bool} (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => (scalarModDecoder (q x) (w x)).isSome) enc encBool := by
  have hmod : ComputableInPolyTime (fun x => encNat (ofBits (w x) % q x)) enc encBits :=
    ((Decoder.nat.computableInPolyTime.comp hw).binary_mod' hq).encoding_comp
  refine (hw.beq hmod).of_enc_eq fun x => ?_
  dsimp only [scalarModDecoder]
  cases h : w x == encNat (ofBits (w x) % q x) <;> simp

theorem scalarModDecoder_encNat {q : ℕ} [Fact q.Prime] (s : ZMod q) :
    scalarModDecoder q (encNat s.val) = some s := by
  have hs : s.val < q := ZMod.val_lt s
  simp only [scalarModDecoder, ofBits_encNat, Nat.mod_eq_of_lt hs, beq_self_eq_true, ↓reduceIte,
    ZMod.natCast_zmod_val]

theorem encNat_val_of_scalarModDecoder_eq_some {q : ℕ} {w : List Bool} {s : ZMod q}
    (h : scalarModDecoder q w = some s) : w = encNat s.val := by
  simp only [scalarModDecoder] at h
  split_ifs at h with heq
  · rw [Option.some.injEq] at h
    have hw := beq_iff_eq.mp heq
    have hs : s.val = ofBits w % q := by rw [← h, ZMod.val_natCast]
    simpa only [hs] using hw

/-- Encode a block of `r` field scalars `m : Fin r → ZMod q` canonically as `encNatList`. -/
@[expose] def encodeMsgVector {q r : ℕ} (m : Fin r → ZMod q) : List Bool :=
  encNatList (List.ofFn fun i => (m i).val)

/-- Boolean recognizer for canonical encoded `r`-message vectors modulo `q`. -/
@[expose] def isMsgVector (q r : ℕ) (w : List Bool) : Bool :=
  match natListDecoder.decode w with
  | none => false
  | some xs => (xs.length == r) && xs.all (· < q)

@[fun_prop] theorem computableInPolyTime_isMsgVector {α : Type} {enc : α ↪ List Bool}
    {q r : α → ℕ} {w : α → List Bool} (hq : ComputableInPolyTime q enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => isMsgVector (q x) (r x) (w x)) enc encBool := by
  have _ := natListDecoder.computable.comp hw
  realize_ppt [isMsgVector]

/-- Decode a canonical `r`-message vector modulo `q`. -/
@[expose] def decodeMsgVector (q r : ℕ) (w : List Bool) : Option (Fin r → ZMod q) :=
  match natListDecoder.decode w with
  | none => none
  | some xs =>
    if hlen : xs.length = r then
      if xs.all (· < q) then
        some (fun i => (xs[i.val]'(by omega) : ZMod q))
      else none
    else none

theorem isMsgVector_eq_isSome_decodeMsgVector (q r : ℕ) (w : List Bool) :
    isMsgVector q r w = (decodeMsgVector q r w).isSome := by
  dsimp only [isMsgVector, decodeMsgVector]
  cases natListDecoder.decode w with
  | none => rfl
  | some xs =>
    by_cases hlen : xs.length = r
    · cases hall : xs.all (· < q) <;> simp [hlen, hall]
    · simp [hlen]

theorem decodeMsgVector_encode {q r : ℕ} [Fact q.Prime] (m : Fin r → ZMod q) :
    decodeMsgVector q r (encodeMsgVector m) = some m := by
  have hdec : natListDecoder.decode (encodeMsgVector m) = some (List.ofFn fun i => (m i).val) :=
    natListDecoder.decode_enc _
  have hall : (List.ofFn fun i : Fin r => (m i).val).all (· < q) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩
    exact ZMod.val_lt (m i)
  simp only [decodeMsgVector, hdec, List.length_ofFn, ↓reduceDIte, hall, ↓reduceIte]
  congr 1
  ext i
  simp

theorem encodeMsgVector_eq_of_decode_eq_some {q r : ℕ} {w : List Bool}
    {m : Fin r → ZMod q} (h : decodeMsgVector q r w = some m) :
    w = encodeMsgVector m := by
  simp only [decodeMsgVector] at h
  match hdec : natListDecoder.decode w with
  | none => simp [hdec] at h
  | some xs =>
    simp only [hdec] at h
    split_ifs at h with hlen hall
    · have hm := Option.some.inj h
      have hxs : xs = List.ofFn fun i : Fin r => (m i).val := by
        apply List.ext_getElem (by simp [hlen])
        intro j hj1 hj2
        have hlt : xs[j] < q := by
          rw [List.all_eq_true] at hall
          simpa using hall xs[j] (List.getElem_mem hj1)
        have hmi := congrFun hm ⟨j, by omega⟩
        dsimp only at hmi
        rw [List.getElem_ofFn, ← hmi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      unfold encodeMsgVector
      rw [← hxs]
      exact ((natListDecoder.decode_eq_some_iff w xs).mp hdec).symm

theorem isMsgVector_encodeMsgVector {q r : ℕ} [Fact q.Prime] (m : Fin r → ZMod q) :
    isMsgVector q r (encodeMsgVector m) = true := by
  rw [isMsgVector_eq_isSome_decodeMsgVector, decodeMsgVector_encode]
  rfl

/-! ### Bounded `G₀` linear combination helper -/

/-- Encoded `G₀` linear combination `acc + ∑ i < k, ms[i] • hs[i]`. -/
@[expose] def addScaledList₀ (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ℕ → List Bool → List ℕ → List (List Bool) → List Bool
  | 0, acc, _, _ => acc
  | k + 1, acc, ms, hs =>
    let term := P.G₀.smul (d, ms.headD 0, hs.headD [])
    addScaledList₀ P d k (P.G₀.add (d, acc, term)) ms.tail hs.tail

@[fun_prop] theorem computableInPolyTime_addScaledList₀ (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {acc : α → List Bool} {ms : α → List ℕ}
    {hs : α → List (List Bool)} :
    ∀ k : ℕ,
      ComputableInPolyTime d enc P.G₀.encDesc →
      ComputableInPolyTime acc enc encBits →
      ComputableInPolyTime ms enc encNatList →
      ComputableInPolyTime hs enc (encList encBits) →
      ComputableInPolyTime (fun x => addScaledList₀ P (d x) k (acc x) (ms x) (hs x)) enc encBits
  | 0, _, hacc, _, _ => by simpa [addScaledList₀] using hacc
  | k + 1, hd, hacc, hms, hhs => by
    unfold addScaledList₀
    exact computableInPolyTime_addScaledList₀ P k hd (by realize_ppt) (by realize_ppt)
      (by realize_ppt)

theorem addScaledList₀_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ (k : ℕ) (acc : P.G₀.Carrier d) (m : Fin k → ZMod (P.G₀.order d))
      (h : Fin k → P.G₀.Carrier d),
      addScaledList₀ P d k (P.G₀.encode d acc)
          (List.ofFn fun i => (m i).val) (List.ofFn fun i => P.G₀.encode d (h i)) =
        P.G₀.encode d (acc + ∑ i : Fin k, m i • h i)
  | 0, acc, _, _ => by simp [addScaledList₀]
  | k + 1, acc, m, h => by
    have hhead_m : (List.ofFn fun i : Fin (k + 1) => (m i).val).headD 0 = (m 0).val := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have hhead_h :
        (List.ofFn fun i : Fin (k + 1) => P.G₀.encode d (h i)).headD [] =
          P.G₀.encode d (h 0) := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have htail_m :
        (List.ofFn fun i : Fin (k + 1) => (m i).val).tail =
          List.ofFn fun i : Fin k => (m i.succ).val := by
      rw [List.ofFn_succ, List.tail_cons]
    have htail_h :
        (List.ofFn fun i : Fin (k + 1) => P.G₀.encode d (h i)).tail =
          List.ofFn fun i : Fin k => P.G₀.encode d (h i.succ) := by
      rw [List.ofFn_succ, List.tail_cons]
    have hstep :
        P.G₀.add (d, P.G₀.encode d acc, P.G₀.smul (d, (m 0).val, P.G₀.encode d (h 0))) =
          P.G₀.encode d (acc + m 0 • h 0) := by
      rw [P.G₀.smul_encode, ZMod.natCast_zmod_val, P.G₀.add_encode]
    simp only [addScaledList₀, hhead_m, hhead_h, htail_m, htail_h, hstep]
    rw [addScaledList₀_ofFn P d k (acc + m 0 • h 0) (fun i => m i.succ) (fun i => h i.succ),
      Fin.sum_univ_succ, add_assoc]

theorem addScaledList₀_msgCommit (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (s : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    addScaledList₀ P d (r + 1) (P.G₀.encode d g₀)
        (s.val :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i)) =
      P.G₀.encode d (msgCommit (toBBSParams P d r g₀ h₀ h) s m) := by
  have hstep :
      P.G₀.add (d, P.G₀.encode d g₀, P.G₀.smul (d, s.val, P.G₀.encode d h₀)) =
        P.G₀.encode d (g₀ + s • h₀) := by
    rw [P.G₀.smul_encode, ZMod.natCast_zmod_val, P.G₀.add_encode]
  simp only [addScaledList₀, List.headD_cons, List.tail_cons, hstep]
  exact addScaledList₀_ofFn P d r (g₀ + s • h₀) m h

/-! ### Word-level BBS+ key generation, signing, and verification -/

/-- Map scalar exponents `cs` into encoded `P.G₀` elements `c • g₀`. -/
@[expose] def mkG₀WordsFromList (P : PairingGroupFamily) (d : P.G₀.Desc) (cs : List ℕ) :
    List (List Bool) :=
  cs.map fun c => P.G₀.smul (d, c, P.G₀.encode d (P.G₀.generator d))

@[local fun_prop]
private theorem computableInPolyTime_mkG₀WordsFromList (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {cs : α → List ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hcs : ComputableInPolyTime cs enc encNatList) :
    ComputableInPolyTime (fun x => mkG₀WordsFromList P (d x) (cs x)) enc (encList encBits) := by
  realize_ppt [mkG₀WordsFromList]

/-- Deterministic postprocessing turning sampled key-generation exponents `zs` into `(pkWord,
skWord)`. -/
@[expose] def bbsKeyGenFinish (P : PairingGroupFamily) (d : P.G₀.Desc)
    (zs : List ℕ) : List Bool × List Bool :=
  let q := P.G₀.order d
  let g₀Gen := P.G₀.encode d (P.G₀.generator d)
  let a₀ := zs.headD 0
  let b₀ := zs.tail.headD 0
  let x := zs.tail.tail.headD 0
  let cs := zs.tail.tail.tail
  let triple := (P.G₀.smul (d, a₀, g₀Gen), P.G₀.smul (d, b₀, g₀Gen), mkG₀WordsFromList P d cs)
  let xWord := P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))
  (encPKPayload (triple, xWord), encSKPayload (triple, x % q))

/-- Sample BBS+ public parameters `(g₀, h₀, h)` in `P.G₀` and secret key `x` (`pk = x • g₁`),
then encode `(pkWord, skWord)`. -/
@[expose] noncomputable def bbsVectorKeyGen (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n : ℕ) : ProbComp (List Bool × List Bool) :=
  (fun zs : Fin (r + 3) → ℕ => bbsKeyGenFinish P.toPairingGroupFamily d (List.ofFn zs)) <$>
    OracleComp.replicateFin (r + 3) (P.G₀.sampleExp n d)

private theorem computableInPolyTime_bbsKeyGenFinish (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List ℕ => bbsKeyGenFinish P p.1 p.2)
      (encProd P.G₀.encDesc encNatList) (encProd encBits encBits) := by
  realize_ppt [bbsKeyGenFinish]

private theorem bbsKeyGenFinish_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (zs : Fin (r + 3) → ℕ) :
    bbsKeyGenFinish P d (List.ofFn zs) =
      let q := P.G₀.order d
      let triple :=
        (P.G₀.encode d ((zs 0 : ZMod q) • P.G₀.generator d),
         P.G₀.encode d ((zs 1 : ZMod q) • P.G₀.generator d),
         List.ofFn fun i : Fin r =>
           P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d))
      (encPKPayload (triple, P.G₁.encode d ((zs 2 : ZMod q) • P.G₁.generator d)),
        encSKPayload (triple, zs 2 % q)) := by
  have h0 : (List.ofFn zs).headD 0 = zs 0 := by rw [List.ofFn_succ]; rfl
  have ht1 : (List.ofFn zs).tail = List.ofFn fun i : Fin (r + 2) => zs i.succ := by
    rw [List.ofFn_succ, List.tail_cons]
  have h1 : (List.ofFn zs).tail.headD 0 = zs 1 := by
    rw [ht1, List.ofFn_succ]; rfl
  have ht2 : (List.ofFn zs).tail.tail = List.ofFn fun i : Fin (r + 1) => zs i.succ.succ := by
    rw [ht1, List.ofFn_succ, List.tail_cons]
  have h2 : (List.ofFn zs).tail.tail.headD 0 = zs 2 := by
    rw [ht2, List.ofFn_succ]; rfl
  have ht3 : (List.ofFn zs).tail.tail.tail =
      List.ofFn fun i : Fin r => zs ⟨i.val + 3, by omega⟩ := by
    rw [ht2, List.ofFn_succ, List.tail_cons]
    congr 1
  simp only [bbsKeyGenFinish, mkG₀WordsFromList, h0, h1, h2, ht3, List.map_ofFn,
    P.G₀.smul_encode, P.G₁.smul_encode, Function.comp_def]

private theorem isPPTOn_bbsKeyGenTuple (P : PairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)
      (fun p : ℕ × P.G₀.Desc => OracleComp.replicateFin (r + 3) (P.G₀.sampleExp p.1 p.2)) :=
  IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleExp
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)) (r + 3)

private theorem computableInPolyTime_bbsKeyGenWrap (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) =>
        bbsKeyGenFinish P pair.1.2 (List.ofFn pair.2))
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat))
      (encProd encBits encBits) := by
  have hl : ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) => List.ofFn pair.2)
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)) encNatList :=
    (ComputableInPolyTime.snd (encProd encUnary P.G₀.encDesc)
      (encFinFn (r + 3) encNat)).of_enc_eq fun _ => rfl
  have hpair : ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) => (pair.1.2, List.ofFn pair.2))
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat))
      (encProd P.G₀.encDesc encNatList) := by
    realize_ppt
  exact (computableInPolyTime_bbsKeyGenFinish P).comp hpair

private theorem isPPTOn_bbsKeyGenAux (P : PairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc =>
        (fun zs : Fin (r + 3) → ℕ => bbsKeyGenFinish P p.2 (List.ofFn zs)) <$>
          OracleComp.replicateFin (r + 3) (P.G₀.sampleExp p.1 p.2)) := by
  have hcomp : IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits) fun p => do
      let zs ← OracleComp.replicateFin (r + 3) (P.G₀.sampleExp p.1 p.2)
      return bbsKeyGenFinish P p.2 (List.ofFn zs) :=
    (isPPTOn_bbsKeyGenTuple P r).bind_with (computableInPolyTime_bbsKeyGenWrap P r).isPPTOn
  exact hcomp.congr fun p => by simp [bind_pure_comp]

@[program_certificate] theorem isPPTOn_bbsVectorKeyGen (P : DecodablePairingGroupFamily)
    (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc => bbsVectorKeyGen P p.2 r p.1) :=
  isPPTOn_bbsKeyGenAux P.toPairingGroupFamily r

/-- Word-level BBS+ signing on canonical `r`-message vectors. Returns `[]` on malformed secret keys
or messages. -/
@[expose] noncomputable def bbsVectorSign (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (skWord msgWord : List Bool) : ProbComp (List Bool) := do
  match skPayloadDecoder.decode skWord, natListDecoder.decode msgWord with
  | some ((g₀Word, h₀Word, hWords), xNat), some mNats =>
    let q := P.G₀.order d
    if P.isElem₀ (d, g₀Word) && P.isElem₀ (d, h₀Word) && (hWords.length == r) &&
        hWords.all (fun w => P.isElem₀ (d, w)) && (mNats.length == r) &&
        mNats.all (· < q) then
      let eRaw ← P.G₀.sampleExp n d
      let sRaw ← P.G₀.sampleExp n d
      let eNat := (nonzeroModOrOne q (xNat + eRaw) + (q - xNat % q)) % q
      let sNat := sRaw % q
      let commitWord := addScaledList₀ P.toPairingGroupFamily d (r + 1) g₀Word
        (sNat :: mNats) (h₀Word :: hWords)
      let invExp := BinaryGcd.modInv ((xNat + eNat) % q) q
      let aWord := P.G₀.smul (d, invExp, commitWord)
      return encSigPayload (aWord, eNat, sNat)
    else
      return []
  | _, _ => return []

@[program_certificate] theorem isPPTOn_bbsVectorSign (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun p : ℕ × P.G₀.Desc × List Bool × List Bool =>
        bbsVectorSign P p.1 p.2.1 r p.2.2.1 p.2.2.2) := by
  realize_ppt [bbsVectorSign]

/-- Deterministic word-level BBS+ verification on canonical `r`-message vectors. -/
@[expose] def bbsVectorVerify (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool) : Bool :=
  match pkPayloadDecoder.decode pkWord, natListDecoder.decode msgWord,
      sigPayloadDecoder.decode sigWord with
  | some ((g₀Word, h₀Word, hWords), xWord), some mNats, some (aWord, eNat, sNat) =>
    let q := P.G₀.order d
    if P.isElem₀ (d, g₀Word) && P.isElem₀ (d, h₀Word) && (hWords.length == r) &&
        hWords.all (fun w => P.isElem₀ (d, w)) && (mNats.length == r) &&
        mNats.all (· < q) && P.isElem₀ (d, aWord) && (eNat < q) && (sNat < q) then
      let commitWord := addScaledList₀ P.toPairingGroupFamily d (r + 1) g₀Word
        (sNat :: mNats) (h₀Word :: hWords)
      let g₁Word := P.G₁.encode d (P.G₁.generator d)
      let rhsPK := P.G₁.add (d, xWord, P.G₁.smul (d, eNat, g₁Word))
      P.pairEncoded (d, aWord, rhsPK) == P.pairEncoded (d, commitWord, g₁Word)
    else false
  | _, _, _ => false

@[program_certificate] theorem computableInPolyTime_bbsVectorVerify
    (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool =>
        bbsVectorVerify P p.1 r p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  realize_ppt [bbsVectorVerify]

/-! ### Completeness and verification equivalence -/

theorem bbsVectorVerify_encode_iff (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (m : Fin r → ZMod (P.G₀.order d)) (sig : Sig (P.G₀.Carrier d) (P.G₀.order d)) :
    let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d pk)
    let sigWord := encSigPayload (P.G₀.encode d sig.A, sig.e.val, sig.s.val)
    bbsVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true ↔
      Verify (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) pk m sig := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pkWord sigWord
  have hpkDec : pkPayloadDecoder.decode pkWord =
      some ((P.G₀.encode d g₀, P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)),
        P.G₁.encode d pk) := pkPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) := natListDecoder.decode_enc _
  have hsigDec : sigPayloadDecoder.decode sigWord =
      some (P.G₀.encode d sig.A, sig.e.val, sig.s.val) := sigPayloadDecoder.decode_enc _
  have hallM : (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩
    exact ZMod.val_lt (m i)
  have his : ∀ x : P.G₀.Carrier d, P.isElem₀ (d, P.G₀.encode d x) = true :=
    fun x => P.toDecodableG₀.isElem_encode d x
  have hallH : (List.ofFn fun i : Fin r => P.G₀.encode d (h i)).all
      (fun w => P.isElem₀ (d, w)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact his (h i)
  have hcomm := addScaledList₀_msgCommit P.toPairingGroupFamily d r g₀ h₀ h sig.s m
  have hrhs : P.G₁.add (d, P.G₁.encode d pk,
      P.G₁.smul (d, sig.e.val, P.G₁.encode d (P.G₁.generator d))) =
      P.G₁.encode d (pk + sig.e • P.G₁.generator d) := by
    rw [P.G₁.smul_encode, ZMod.natCast_zmod_val, P.G₁.add_encode]
  simp only [bbsVectorVerify, hpkDec, hmDec, hsigDec, his, List.length_ofFn, beq_self_eq_true,
    hallH, hallM, ZMod.val_lt, decide_true, Bool.true_and, ↓reduceIte, hcomm, hrhs,
    P.pairEncoded_encode, beq_iff_eq, (P.GT.encode_injective d).eq_iff]
  rfl

private theorem bbsVectorSign_canonical_mem_raw (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (xNat : ℕ) (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈ (ProbComp.eval (bbsVectorSign P n d r
      (encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)), xNat % P.G₀.order d))
      (encodeMsgVector m))).support) :
    ∃ eRaw sRaw : ℕ,
      let q := P.G₀.order d
      let eNat := (nonzeroModOrOne q (xNat % q + eRaw) + (q - (xNat % q) % q)) % q
      let sNat := sRaw % q
      let commitWord := addScaledList₀ P.toPairingGroupFamily d (r + 1) (P.G₀.encode d g₀)
        (sNat :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i))
      sigWord = encSigPayload
        (P.G₀.smul (d, BinaryGcd.modInv ((xNat % q + eNat) % q) q, commitWord), eNat, sNat) := by
  let q := P.G₀.order d
  have hskDec : skPayloadDecoder.decode (encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), xNat % q)) =
      some ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)), xNat % q) := skPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) := natListDecoder.decode_enc _
  have hallM : (List.ofFn fun i : Fin r => (m i).val).all (· < q) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩
    exact ZMod.val_lt (m i)
  have his : ∀ y : P.G₀.Carrier d, P.isElem₀ (d, P.G₀.encode d y) = true :=
    fun y => P.toDecodableG₀.isElem_encode d y
  have hallH : (List.ofFn fun i : Fin r => P.G₀.encode d (h i)).all
      (fun w => P.isElem₀ (d, w)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact his (h i)
  dsimp only [bbsVectorSign] at hsig
  rw [hskDec, hmDec] at hsig
  have hcond : (P.isElem₀ (d, P.G₀.encode d g₀) && P.isElem₀ (d, P.G₀.encode d h₀) &&
      ((List.ofFn fun i => P.G₀.encode d (h i)).length == r) &&
      (List.ofFn fun i => P.G₀.encode d (h i)).all (fun w => P.isElem₀ (d, w)) &&
      ((List.ofFn fun i => (m i).val).length == r) &&
      (List.ofFn fun i => (m i).val).all (· < q)) = true := by
    rw [his g₀, his h₀, List.length_ofFn, List.length_ofFn, beq_self_eq_true, hallH, hallM]
    rfl
  change sigWord ∈ (ProbComp.eval (if _ then _ else _)).support at hsig
  rw [hcond, ite_eq_left rfl] at hsig
  supp_cases hsig with ⟨eRaw, -, sRaw, -, rfl⟩
  exact ⟨eRaw, sRaw, rfl⟩

private theorem bbsVectorSign_canonical_extract (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (xNat : ℕ) (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈ (ProbComp.eval (bbsVectorSign P n d r
      (encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)), xNat % P.G₀.order d))
      (encodeMsgVector m))).support) :
    ∃ e s : ZMod (P.G₀.order d), (xNat : ZMod (P.G₀.order d)) + e ≠ 0 ∧
      let sig := signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h)
        (xNat : ZMod (P.G₀.order d)) m e s
      sigWord = encSigPayload (P.G₀.encode d sig.A, sig.e.val, sig.s.val) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  obtain ⟨eRaw, sRaw, rfl⟩ := bbsVectorSign_canonical_mem_raw P n d r g₀ h₀ h xNat m hsig
  let e : ZMod q := ((nonzeroModOrOne q (xNat % q + eRaw) + (q - (xNat % q) % q)) % q : ℕ)
  let s : ZMod q := (sRaw % q : ℕ)
  have hxe : (xNat : ZMod q) + e ≠ 0 := by
    have hlt : xNat % q % q < q := Nat.mod_lt _ hprime.elim.pos
    have hsum : (xNat : ZMod q) + e = ((nonzeroModOrOne q (xNat % q + eRaw) : ℕ) : ZMod q) := by
      dsimp only [e]
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt.le, ZMod.natCast_mod,
        ZMod.natCast_mod, ZMod.natCast_self]
      ring
    rw [hsum]
    exact nonzeroModOrOne_ne_zero q _
  have hcop : Nat.Coprime ((xNat % q + e.val) % q) q := by
    have hne : (((xNat % q + e.val) % q : ℕ) : ZMod q) ≠ 0 := by
      simpa only [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val] using hxe
    exact ((Nat.Prime.coprime_iff_not_dvd hprime.elim).mpr fun hdvd =>
      hne ((ZMod.natCast_eq_zero_iff _ q).mpr hdvd)).symm
  have hinv : (BinaryGcd.modInv ((xNat % q + e.val) % q) q : ZMod q) = ((xNat : ZMod q) + e)⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hprime.elim.pos hcop, ZMod.natCast_zmod_val,
      ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_zmod_val]
  have heVal : e.val = (nonzeroModOrOne q (xNat % q + eRaw) + (q - (xNat % q) % q)) % q :=
    ZMod.val_natCast_of_lt (Nat.mod_lt _ hprime.elim.pos)
  have hsVal : s.val = sRaw % q := ZMod.val_natCast_of_lt (Nat.mod_lt _ hprime.elim.pos)
  have haW : P.G₀.smul (d, BinaryGcd.modInv ((xNat % q + e.val) % q) q,
      addScaledList₀ P.toPairingGroupFamily d (r + 1) (P.G₀.encode d g₀)
        (s.val :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i))) =
      P.G₀.encode d
        (signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) (xNat : ZMod q) m e s).A := by
    rw [addScaledList₀_msgCommit, P.G₀.smul_encode, hinv]
    rfl
  refine ⟨e, s, hxe, ?_⟩
  rw [← heVal, ← hsVal, haW]
  rfl

theorem bbsVectorVerify_sign (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    {pkWord skWord : List Bool}
    (hkeys : (pkWord, skWord) ∈ (ProbComp.eval (bbsVectorKeyGen P d r n)).support)
    (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈ (ProbComp.eval (bbsVectorSign P n d r skWord (encodeMsgVector m))).support) :
    bbsVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true := by
  simp only [bbsVectorKeyGen, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨zs, _, hpairEq⟩ := hkeys
  rw [bbsKeyGenFinish_ofFn] at hpairEq
  rcases hpairEq with ⟨rfl, rfl⟩
  let q := P.G₀.order d
  let g₀ := (zs 0 : ZMod q) • P.G₀.generator d
  let h₀ := (zs 1 : ZMod q) • P.G₀.generator d
  let h : Fin r → P.G₀.Carrier d :=
    fun i => (zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d
  obtain ⟨e, s, hxe, hsigEq⟩ := bbsVectorSign_canonical_extract P n d r g₀ h₀ h (zs 2) m hsig
  rw [hsigEq]
  exact (bbsVectorVerify_encode_iff P d r g₀ h₀ h ((zs 2 : ZMod q) • P.G₁.generator d) m
    (signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) (zs 2 : ZMod q) m e s)).mpr
    (verify_signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) (zs 2 : ZMod q) m e s hxe)

end Cslib.Crypto.BBSPlusSig
