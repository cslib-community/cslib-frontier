/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Word-Level Pointcheval–Sanders Signatures and Strict PPT Certificates

This module wraps the fixed-group algebraic scheme in
`CslibFrontier.Crypto.Computational.PointchevalSandersSig` at the bit-string word level over any
`DecodablePairingGroupFamily`:

* Signatures live in `P.G₀.Carrier d` (with canonical bit decoding `P.decode₀` and membership check
  `P.isElem₀`), and public keys live in `P.G₁.Carrier d`.
* `psVectorKeyGen`, `psVectorSign`, `psVectorVerify`, and `psVectorRerand` operate on canonical
  `encList encNat` message vectors encoding `Fin r → ZMod q`.
* `psVectorVerify_sign` establishes verification completeness and `psVectorVerify_rerand` proves
  that rerandomization preserves verification.

## Main definitions

* `Cslib.Crypto.PointchevalSandersSig.toPSParams`: pairing adapter to `Params`.
* `Cslib.Crypto.PointchevalSandersSig.psVectorKeyGen`, `.psVectorSign`, `.psVectorVerify`,
  `.psVectorRerand`: word-level algorithms with strict-PPT and polynomial-time certificates.

## Main results

* `Cslib.Crypto.PointchevalSandersSig.isPPTOn_psVectorKeyGen`, `.isPPTOn_psVectorSign`,
  `.computableInPolyTime_psVectorVerify`, `.isPPTOn_psVectorRerand`: efficiency certificates.
* `Cslib.Crypto.PointchevalSandersSig.psVectorVerify_sign`, `.psVectorVerify_rerand`:
  completeness and rerandomization invariance.
-/

public section

namespace Cslib.Crypto.PointchevalSandersSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Pairing adapter and algebraic helpers -/

/-- View a `PairingGroupFamily` at group parameters `d` as `PointchevalSandersSig.Params`, with
signatures in `P.G₀.Carrier d` and public keys in `P.G₁.Carrier d`. -/
@[expose] def toPSParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- A pairing family is nondegenerate at the generator `P.G₁.generator d` in its first
argument. -/
theorem toPSParams_nondegenerate (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ u : P.G₀.Carrier d, P.pair d u (P.G₁.generator d) = 0 → u = 0 := by
  intro u hu
  apply P.pair_right_generator_injective d
  simpa using hu

/-- Nonzero modular representative: maps `a` with `a % q = 0` to `1`, preserving all nonzero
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
    have hq0 : q ≠ 0 := hq.elim.ne_zero
    have hdvd : q ∣ a % q := (ZMod.natCast_eq_zero_iff (a % q) q).mp hzero
    have ha0 : a % q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt a (Nat.pos_of_ne_zero hq0))
    exact h (beq_iff_eq.mpr ha0)

/-- Nonzero cast in `(ZMod q)ˣ` corresponding to `nonzeroModOrOne q a`. -/
@[expose] noncomputable def nonzeroUnitOrOne (q : ℕ) [Fact q.Prime] (a : ℕ) : (ZMod q)ˣ :=
  Units.mk0 ((nonzeroModOrOne q a : ℕ) : ZMod q) (nonzeroModOrOne_ne_zero q a)

@[simp] theorem nonzeroUnitOrOne_coe (q : ℕ) [Fact q.Prime] (a : ℕ) :
    ((nonzeroUnitOrOne q a : (ZMod q)ˣ) : ZMod q) = ((nonzeroModOrOne q a : ℕ) : ZMod q) :=
  rfl

/-! ### Canonical word encodings and partial decoders -/

/-- Canonical strict partial decoder for pairs of raw bit strings (`encProd encBits encBits`). -/
@[expose] def bitsPairDecoder : PartialDecoder (encProd encBits encBits) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.ofDecoder Decoder.bits)

/-- Canonical strict partial decoder for `List ℕ` (`encList encNat`). -/
@[expose] def natListDecoder : PartialDecoder (encList encNat) :=
  PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)

/-- Canonical encoding for a Pointcheval–Sanders public-key payload `(XWord, YWords)`. -/
abbrev encPKPayload : List Bool × List (List Bool) ↪ List Bool :=
  encProd encBits (encList encBits)

/-- Canonical strict partial decoder for public-key payloads `(XWord, YWords)`. -/
@[expose] def pkPayloadDecoder : PartialDecoder encPKPayload :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))

/-- Canonical strict partial decoder for secret-key payloads `(xNat, yNats)`. -/
@[expose] def skPayloadDecoder : PartialDecoder (encProd encNat (encList encNat)) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.nat) natListDecoder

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

/-- Encode a block of `r` field scalars `m : Fin r → ZMod q` canonically as `encList encNat`. -/
@[expose] def encodeMsgVector {q r : ℕ} (m : Fin r → ZMod q) : List Bool :=
  encList encNat (List.ofFn fun i => (m i).val)

/-- Boolean recognizer for canonical encoded `r`-message vectors modulo `q`. -/
@[expose] def isMsgVector (q r : ℕ) (w : List Bool) : Bool :=
  match natListDecoder.decode w with
  | none => false
  | some xs => (xs.length == r) && xs.all (· < q)

@[fun_prop] theorem computableInPolyTime_isMsgVector {α : Type} {enc : α ↪ List Bool}
    {q r : α → ℕ} {w : α → List Bool} (hq : ComputableInPolyTime q enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => isMsgVector (q x) (r x) (w x)) enc encBool := by
  have hdec : ComputableInPolyTime (fun x => natListDecoder.decode (w x))
      enc (encSilentOption (encList encNat)) :=
    natListDecoder.computable.comp hw
  have hsome : ComputableInPolyTime (fun x => (natListDecoder.decode (w x)).isSome)
      enc encBool :=
    hdec.optionIsSome
  have hxs : ComputableInPolyTime (fun x => (natListDecoder.decode (w x)).getD [])
      enc (encList encNat) :=
    hdec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
  have hlen : ComputableInPolyTime
      (fun x => ((natListDecoder.decode (w x)).getD []).length == r x) enc encBool :=
    (ComputableInPolyTime.length_list' hxs).beq hr
  have htest : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 < q p.1))
      (encProd enc encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (hq.comp (ComputableInPolyTime.fst enc encNat))
  have hall : ComputableInPolyTime
      (fun x => ((natListDecoder.decode (w x)).getD []).all fun a => decide (a < q x))
      enc encBool :=
    ComputableInPolyTime.allWith htest (ComputableInPolyTime.id') hxs
  refine (hsome.bool_and' (hlen.bool_and' hall)).of_enc_eq fun x => ?_
  dsimp only [isMsgVector]
  cases natListDecoder.decode (w x) <;> simp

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

theorem isMsgVector_encode {q r : ℕ} [Fact q.Prime] (m : Fin r → ZMod q) :
    isMsgVector q r (encodeMsgVector m) = true := by
  rw [isMsgVector_eq_isSome_decodeMsgVector, decodeMsgVector_encode]
  rfl

/-! ### Bounded list arithmetic helpers -/

/-- Left-aligned modular dot product offset by `acc`: evaluates to
`(acc + ∑ i : Fin k, ms[i] * ys[i]) % q` on canonical length-`k` lists. -/
@[expose] def addScaledNat (q : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, acc, _, _ => acc % q
  | k + 1, acc, ms, ys =>
    addScaledNat q k ((acc + ms.headD 0 * ys.headD 0) % q) ms.tail ys.tail

@[fun_prop] theorem computableInPolyTime_addScaledNat {α : Type} {enc : α ↪ List Bool}
    {q acc : α → ℕ} {ms ys : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime q enc encNat →
      ComputableInPolyTime acc enc encNat →
      ComputableInPolyTime ms enc (encList encNat) →
      ComputableInPolyTime ys enc (encList encNat) →
      ComputableInPolyTime (fun x => addScaledNat (q x) k (acc x) (ms x) (ys x)) enc encNat
  | 0, hq, hacc, _, _ => by
    simpa [addScaledNat] using ComputableInPolyTime.binary_mod' hacc hq
  | k + 1, hq, hacc, hms, hys => by
    have hm : ComputableInPolyTime (fun x => (ms x).headD 0) enc encNat :=
      ComputableInPolyTime.listHeadDWithInput hms (ComputableInPolyTime.const 0)
    have hy : ComputableInPolyTime (fun x => (ys x).headD 0) enc encNat :=
      ComputableInPolyTime.listHeadDWithInput hys (ComputableInPolyTime.const 0)
    have hacc' :
        ComputableInPolyTime (fun x => (acc x + (ms x).headD 0 * (ys x).headD 0) % q x) enc
          encNat :=
      ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_add' hacc (ComputableInPolyTime.binary_mul' hm hy)) hq
    have hms' : ComputableInPolyTime (fun x => (ms x).tail) enc (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp hms
    have hys' : ComputableInPolyTime (fun x => (ys x).tail) enc (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp hys
    simpa only [addScaledNat] using computableInPolyTime_addScaledNat k hq hacc' hms' hys'

theorem addScaledNat_ofFn (q : ℕ) [NeZero q] :
    ∀ (k : ℕ) (acc : ZMod q) (m y : Fin k → ZMod q),
      addScaledNat q k acc.val (List.ofFn fun i => (m i).val)
          (List.ofFn fun i => (y i).val) =
        (acc + ∑ i : Fin k, m i * y i).val
  | 0, acc, _, _ => by
    simp [addScaledNat, Nat.mod_eq_of_lt (ZMod.val_lt acc)]
  | k + 1, acc, m, y => by
    have hhead_m : (List.ofFn fun i : Fin (k + 1) => (m i).val).headD 0 = (m 0).val := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have hhead_y : (List.ofFn fun i : Fin (k + 1) => (y i).val).headD 0 = (y 0).val := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have htail_m :
        (List.ofFn fun i : Fin (k + 1) => (m i).val).tail =
          List.ofFn fun i : Fin k => (m i.succ).val := by
      rw [List.ofFn_succ, List.tail_cons]
    have htail_y :
        (List.ofFn fun i : Fin (k + 1) => (y i).val).tail =
          List.ofFn fun i : Fin k => (y i.succ).val := by
      rw [List.ofFn_succ, List.tail_cons]
    have hstep :
        (acc.val + (m 0).val * (y 0).val) % q = (acc + m 0 * y 0).val := by
      rw [ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]
    simp only [addScaledNat, hhead_m, hhead_y, htail_m, htail_y, hstep]
    rw [addScaledNat_ofFn q k (acc + m 0 * y 0) (fun i => m i.succ) (fun i => y i.succ),
      Fin.sum_univ_succ, add_assoc]

/-- Encoded `G₁` linear combination `acc + ∑ i, ms[i] • ys[i]`. -/
@[expose] def addScaledList (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ℕ → List Bool → List ℕ → List (List Bool) → List Bool
  | 0, acc, _, _ => acc
  | k + 1, acc, ms, ys =>
    let term := P.G₁.smul (d, ms.headD 0, ys.headD [])
    addScaledList P d k (P.G₁.add (d, acc, term)) ms.tail ys.tail

@[fun_prop] theorem computableInPolyTime_addScaledList (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {acc : α → List Bool} {ms : α → List ℕ}
    {ys : α → List (List Bool)} :
    ∀ k : ℕ,
      ComputableInPolyTime d enc P.G₀.encDesc →
      ComputableInPolyTime acc enc encBits →
      ComputableInPolyTime ms enc (encList encNat) →
      ComputableInPolyTime ys enc (encList encBits) →
      ComputableInPolyTime (fun x => addScaledList P (d x) k (acc x) (ms x) (ys x)) enc encBits
  | 0, _, hacc, _, _ => by simpa [addScaledList] using hacc
  | k + 1, hd, hacc, hms, hys => by
    have hm : ComputableInPolyTime (fun x => (ms x).headD 0) enc encNat :=
      ComputableInPolyTime.listHeadDWithInput hms (ComputableInPolyTime.const 0)
    have hy : ComputableInPolyTime (fun x => (ys x).headD []) enc encBits :=
      ComputableInPolyTime.listHeadDWithInput hys (ComputableInPolyTime.const ([] : List Bool))
    have hterm : ComputableInPolyTime (fun x => P.G₁.smul (d x, (ms x).headD 0, (ys x).headD []))
        enc encBits :=
      (P.G₁.toFamily.computableInPolyTime_smul.comp (hd.prod (hm.prod hy))).of_enc_eq fun _ => rfl
    have hacc' : ComputableInPolyTime
        (fun x => P.G₁.add (d x, acc x, P.G₁.smul (d x, (ms x).headD 0, (ys x).headD [])))
        enc encBits :=
      (P.G₁.toFamily.computableInPolyTime_add.comp (hd.prod (hacc.prod hterm))).of_enc_eq fun _ =>
        rfl
    have hms' : ComputableInPolyTime (fun x => (ms x).tail) enc (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp hms
    have hys' : ComputableInPolyTime (fun x => (ys x).tail) enc (encList encBits) :=
      (ComputableInPolyTime.listTail encBits).comp hys
    simpa only [addScaledList] using computableInPolyTime_addScaledList P k hd hacc' hms' hys'

theorem addScaledList_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ (k : ℕ) (acc : P.G₁.Carrier d) (m : Fin k → ZMod (P.G₀.order d))
      (Y : Fin k → P.G₁.Carrier d),
      addScaledList P d k (P.G₁.encode d acc)
          (List.ofFn fun i => (m i).val) (List.ofFn fun i => P.G₁.encode d (Y i)) =
        P.G₁.encode d (acc + ∑ i : Fin k, m i • Y i)
  | 0, acc, _, _ => by simp [addScaledList]
  | k + 1, acc, m, Y => by
    have hhead_m : (List.ofFn fun i : Fin (k + 1) => (m i).val).headD 0 = (m 0).val := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have hhead_y :
        (List.ofFn fun i : Fin (k + 1) => P.G₁.encode d (Y i)).headD [] =
          P.G₁.encode d (Y 0) := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have htail_m :
        (List.ofFn fun i : Fin (k + 1) => (m i).val).tail =
          List.ofFn fun i : Fin k => (m i.succ).val := by
      rw [List.ofFn_succ, List.tail_cons]
    have htail_y :
        (List.ofFn fun i : Fin (k + 1) => P.G₁.encode d (Y i)).tail =
          List.ofFn fun i : Fin k => P.G₁.encode d (Y i.succ) := by
      rw [List.ofFn_succ, List.tail_cons]
    have hstep :
        P.G₁.add (d, P.G₁.encode d acc, P.G₁.smul (d, (m 0).val, P.G₁.encode d (Y 0))) =
          P.G₁.encode d (acc + m 0 • Y 0) := by
      rw [P.G₁.smul_encode, ZMod.natCast_zmod_val, P.G₁.add_encode]
    simp only [addScaledList, hhead_m, hhead_y, htail_m, htail_y, hstep]
    rw [addScaledList_ofFn P d k (acc + m 0 • Y 0) (fun i => m i.succ) (fun i => Y i.succ),
      Fin.sum_univ_succ, add_assoc]

/-! ### Word-level PS key generation, signing, verification, and rerandomization -/

/-- Sample a secret key `(x, ys)` as natural numbers `(x : ℕ, ys : Fin r → ℕ)` at security
parameter `n` and group parameters `d`, then encode the public and secret key payloads. -/
@[expose] noncomputable def psVectorKeyGen (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n : ℕ) : ProbComp (List Bool × List Bool) := do
  let x ← P.G₀.sampleExp n d
  let ys ← OracleComp.replicateFin r (P.G₀.sampleExp n d)
  let q := P.G₀.order d
  let xMod : ZMod q := x
  let yMods : Fin r → ZMod q := fun i => ys i
  let xWord := P.G₁.encode d (xMod • P.G₁.generator d)
  let yWords := List.ofFn fun i => P.G₁.encode d (yMods i • P.G₁.generator d)
  let pkWord := encProd encBits (encList encBits) (xWord, yWords)
  let skWord := encProd encNat (encList encNat) (x % q, List.ofFn fun i => ys i % q)
  return (pkWord, skWord)

private def mkYWordsFromNat (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (ys : Fin r → ℕ) : List (List Bool) :=
  List.ofFn fun i => P.G₁.smul (d, ys i, P.G₁.encode d (P.G₁.generator d))

@[fun_prop] private theorem computableInPolyTime_mkYWordsFromNat (P : PairingGroupFamily)
    {r : ℕ} {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {ys : α → Fin r → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hys : ComputableInPolyTime ys enc (encFinFn r encNat)) :
    ComputableInPolyTime (fun x => mkYWordsFromNat P (d x) r (ys x)) enc (encList encBits) := by
  have hg₁ : ComputableInPolyTime (fun x => P.G₁.encode (d x) (P.G₁.generator (d x))) enc
      encBits :=
    P.G₁.computableInPolyTime_encode_generator hd
  have hlist : ComputableInPolyTime (fun x => List.ofFn (ys x)) enc (encList encNat) :=
    hys.of_enc_eq fun _ => rfl
  have hmap : ComputableInPolyTime
      (fun p : α × ℕ => P.G₁.smul (d p.1, p.2, P.G₁.encode (d p.1) (P.G₁.generator (d p.1))))
      (encProd enc encNat) encBits := by
    have hp1 := ComputableInPolyTime.fst enc encNat
    have hp2 := ComputableInPolyTime.snd enc encNat
    exact (P.G₁.toFamily.computableInPolyTime_smul.comp
      ((hd.comp hp1).prod (hp2.prod (hg₁.comp hp1)))).of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.mapWithInput (f := fun a n =>
      P.G₁.smul (d a, n, P.G₁.encode (d a) (P.G₁.generator (d a)))) hlist hmap).of_enc_eq
    fun x => ?_
  simp only [mkYWordsFromNat, List.map_ofFn]
  rfl

private structure KeyGenPost (P : PairingGroupFamily) (r : ℕ) where
  secParam : ℕ
  desc : P.G₀.Desc
  xExp : ℕ
  yExps : Fin r → ℕ

private enc_structure encKeyGenPost (P : PairingGroupFamily) (r : ℕ) : KeyGenPost P r where
  secParam : encUnary,
  desc : (P.G₀.encDesc),
  xExp : encNat,
  yExps : (encFinFn r encNat)

@[program_certificate] theorem isPPTOn_psVectorKeyGen (P : DecodablePairingGroupFamily)
    (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc => psVectorKeyGen P p.2 r p.1) := by
  let encStep := encProd (encProd encUnary P.G₀.encDesc) encNat
  have hx : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      fun p : ℕ × P.G₀.Desc => P.G₀.sampleExp p.1 p.2 :=
    P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hys : IsPPTOn encStep (encFinFn r encNat)
      fun p : (ℕ × P.G₀.Desc) × ℕ => OracleComp.replicateFin r (P.G₀.sampleExp p.1.1 p.1.2) :=
    IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)) r
  let finish (k : KeyGenPost P.toPairingGroupFamily r) : List Bool × List Bool :=
    let q := P.G₀.order k.desc
    let xWord := P.G₁.smul (k.desc, k.xExp, P.G₁.encode k.desc (P.G₁.generator k.desc))
    let yWords := mkYWordsFromNat P.toPairingGroupFamily k.desc r k.yExps
    (encProd encBits (encList encBits) (xWord, yWords),
      encProd encNat (encList encNat) (k.xExp % q, List.ofFn fun i => (k.yExps i) % q))
  have hfinish : ComputableInPolyTime finish (encKeyGenPost P.toPairingGroupFamily r)
      (encProd encBits encBits) := by
    have hd : ComputableInPolyTime (fun k : KeyGenPost P.toPairingGroupFamily r => k.desc)
        (encKeyGenPost P.toPairingGroupFamily r) P.G₀.encDesc := by fun_prop
    have hx' : ComputableInPolyTime (fun k : KeyGenPost P.toPairingGroupFamily r => k.xExp)
        (encKeyGenPost P.toPairingGroupFamily r) encNat := by fun_prop
    have hys' : ComputableInPolyTime (fun k : KeyGenPost P.toPairingGroupFamily r => k.yExps)
        (encKeyGenPost P.toPairingGroupFamily r) (encFinFn r encNat) := by fun_prop
    have hq :
        ComputableInPolyTime (fun k : KeyGenPost P.toPairingGroupFamily r => P.G₀.order k.desc)
        (encKeyGenPost P.toPairingGroupFamily r) encNat :=
      P.G₀.computableInPolyTime_order.comp hd
    have hg₁ : ComputableInPolyTime
        (fun k : KeyGenPost P.toPairingGroupFamily r =>
          P.G₁.encode k.desc (P.G₁.generator k.desc))
        (encKeyGenPost P.toPairingGroupFamily r) encBits :=
      P.G₁.computableInPolyTime_encode_generator hd
    have hxWord : ComputableInPolyTime
        (fun k : KeyGenPost P.toPairingGroupFamily r =>
          P.G₁.smul (k.desc, k.xExp, P.G₁.encode k.desc (P.G₁.generator k.desc)))
        (encKeyGenPost P.toPairingGroupFamily r) encBits :=
      (P.G₁.toFamily.computableInPolyTime_smul.comp (hd.prod (hx'.prod hg₁))).of_enc_eq fun _ => rfl
    have hyWords := computableInPolyTime_mkYWordsFromNat P.toPairingGroupFamily hd hys'
    have hpk := (hxWord.prod hyWords).encoding_comp
    have hxMod := ComputableInPolyTime.binary_mod' hx' hq
    have hysList : ComputableInPolyTime
        (fun k : KeyGenPost P.toPairingGroupFamily r => List.ofFn k.yExps)
        (encKeyGenPost P.toPairingGroupFamily r) (encList encNat) :=
      hys'.of_enc_eq fun _ => rfl
    have hstep : ComputableInPolyTime
        (fun p : KeyGenPost P.toPairingGroupFamily r × ℕ => p.2 % P.G₀.order p.1.desc)
        (encProd (encKeyGenPost P.toPairingGroupFamily r) encNat) encNat :=
      ComputableInPolyTime.binary_mod' (by fun_prop) (hq.comp (ComputableInPolyTime.fst _ _))
    have hysModList : ComputableInPolyTime
        (fun k : KeyGenPost P.toPairingGroupFamily r =>
          List.ofFn fun i => (k.yExps i) % P.G₀.order k.desc)
        (encKeyGenPost P.toPairingGroupFamily r) (encList encNat) :=
      (ComputableInPolyTime.mapWithInput
        (f := fun k y => y % P.G₀.order k.desc) hysList hstep).of_enc_eq fun k => by
        simp only [List.map_ofFn]
        rfl
    exact hpk.prod (hxMod.prod hysModList).encoding_comp
  have hwrap : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × (Fin r → ℕ) =>
        finish ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩)
      (encProd encStep (encFinFn r encNat)) (encProd encBits encBits) :=
    hfinish.comp (encKeyGenPost_mk_polyTime P.toPairingGroupFamily r
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hcomp : IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits) fun p => do
      let x ← P.G₀.sampleExp p.1 p.2
      let ys ← OracleComp.replicateFin r (P.G₀.sampleExp p.1 p.2)
      return finish ⟨p.1, p.2, x, ys⟩ :=
    hx.bind_with (hys.bind_with hwrap.isPPTOn)
  refine hcomp.congr fun p => ?_
  dsimp only [psVectorKeyGen, finish, mkYWordsFromNat]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1 with x
  congr 1 with ys
  simp only [P.G₁.smul_encode]

/-- Word-level randomized PS signing on canonical `r`-message vectors. Returns `[]` on
malformed keys or malformed message vectors. -/
@[expose] noncomputable def psVectorSign (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (skWord msgWord : List Bool) : ProbComp (List Bool) :=
  match skPayloadDecoder.decode skWord, natListDecoder.decode msgWord with
  | some (xNat, yNats), some mNats =>
    let q := P.G₀.order d
    if yNats.length == r && mNats.length == r && mNats.all (· < q) then do
      let u ← P.G₀.sampleExp n d
      let unz := nonzeroModOrOne q u
      let exp := addScaledNat q r (xNat % q) mNats yNats
      let hWord := P.G₀.smul (d, unz, P.G₀.encode d (P.G₀.generator d))
      let s2Word := P.G₀.smul (d, exp, hWord)
      return encProd encBits encBits (hWord, s2Word)
    else pure []
  | _, _ => pure []

private structure SignInput (P : PairingGroupFamily) where
  secParam : ℕ
  desc : P.G₀.Desc
  skWord : List Bool
  msgWord : List Bool

private enc_structure encSignInput (P : PairingGroupFamily) : SignInput P where
  secParam : encUnary,
  desc : (P.G₀.encDesc),
  skWord : encBits,
  msgWord : encBits

private structure SignParsed (P : PairingGroupFamily) where
  secParam : ℕ
  desc : P.G₀.Desc
  xNat : ℕ
  yNats : List ℕ
  mNats : List ℕ

private enc_structure encSignParsed (P : PairingGroupFamily) : SignParsed P where
  secParam : encUnary,
  desc : (P.G₀.encDesc),
  xNat : encNat,
  yNats : (encList encNat),
  mNats : (encList encNat)

private theorem isPPTOn_psVectorSign_parsed (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encSignParsed P.toPairingGroupFamily) encBits
      fun s : SignParsed P.toPairingGroupFamily =>
        if s.yNats.length == r && s.mNats.length == r &&
            s.mNats.all (· < P.G₀.order s.desc) then do
          let u ← P.G₀.sampleExp s.secParam s.desc
          let unz := nonzeroModOrOne (P.G₀.order s.desc) u
          let exp := addScaledNat (P.G₀.order s.desc) r
            (s.xNat % P.G₀.order s.desc) s.mNats s.yNats
          let hWord := P.G₀.smul (s.desc, unz, P.G₀.encode s.desc (P.G₀.generator s.desc))
          let s2Word := P.G₀.smul (s.desc, exp, hWord)
          return encProd encBits encBits (hWord, s2Word)
        else pure [] := by
  have hq : ComputableInPolyTime
      (fun s : SignParsed P.toPairingGroupFamily => P.G₀.order s.desc)
      (encSignParsed P.toPairingGroupFamily) encNat :=
    P.G₀.computableInPolyTime_order.comp (by fun_prop)
  have hm : ComputableInPolyTime (fun s : SignParsed P.toPairingGroupFamily => s.mNats)
      (encSignParsed P.toPairingGroupFamily) (encList encNat) := by fun_prop
  have hy : ComputableInPolyTime (fun s : SignParsed P.toPairingGroupFamily => s.yNats)
      (encSignParsed P.toPairingGroupFamily) (encList encNat) := by fun_prop
  have hyl := (ComputableInPolyTime.length_list' hy).beq (ComputableInPolyTime.const r)
  have hml := (ComputableInPolyTime.length_list' hm).beq (ComputableInPolyTime.const r)
  have hlt : ComputableInPolyTime
      (fun p : SignParsed P.toPairingGroupFamily × ℕ => decide (p.2 < P.G₀.order p.1.desc))
      (encProd (encSignParsed P.toPairingGroupFamily) encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (hq.comp (ComputableInPolyTime.fst _ _))
  have hall : ComputableInPolyTime
      (fun s : SignParsed P.toPairingGroupFamily => s.mNats.all (· < P.G₀.order s.desc))
      (encSignParsed P.toPairingGroupFamily) encBool :=
    ComputableInPolyTime.allWith hlt (ComputableInPolyTime.id') hm
  have hsamp : IsPPTOn (encSignParsed P.toPairingGroupFamily) encNat
      fun s : SignParsed P.toPairingGroupFamily => P.G₀.sampleExp s.secParam s.desc :=
    P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun pair : SignParsed P.toPairingGroupFamily × ℕ =>
        let s := pair.1
        let q := P.G₀.order s.desc
        let unz := nonzeroModOrOne q pair.2
        let exp := addScaledNat q r (s.xNat % q) s.mNats s.yNats
        let hWord := P.G₀.smul (s.desc, unz, P.G₀.encode s.desc (P.G₀.generator s.desc))
        let s2Word := P.G₀.smul (s.desc, exp, hWord)
        encProd encBits encBits (hWord, s2Word))
      (encProd (encSignParsed P.toPairingGroupFamily) encNat) encBits := by
    let EP := encProd (encSignParsed P.toPairingGroupFamily) encNat
    have hs : ComputableInPolyTime
        (fun pair : SignParsed P.toPairingGroupFamily × ℕ => pair.1)
        EP (encSignParsed P.toPairingGroupFamily) := ComputableInPolyTime.fst _ _
    have hd : ComputableInPolyTime (fun pair : SignParsed P.toPairingGroupFamily × ℕ => pair.1.desc)
        EP P.G₀.encDesc := (by fun_prop : ComputableInPolyTime
          (fun s : SignParsed P.toPairingGroupFamily => s.desc)
          (encSignParsed P.toPairingGroupFamily) P.G₀.encDesc).comp hs
    have hxNat : ComputableInPolyTime
        (fun pair : SignParsed P.toPairingGroupFamily × ℕ => pair.1.xNat) EP encNat :=
      (by fun_prop : ComputableInPolyTime
        (fun s : SignParsed P.toPairingGroupFamily => s.xNat)
        (encSignParsed P.toPairingGroupFamily) encNat).comp hs
    have hmNats : ComputableInPolyTime
        (fun pair : SignParsed P.toPairingGroupFamily × ℕ => pair.1.mNats) EP (encList encNat) :=
      (by fun_prop : ComputableInPolyTime
        (fun s : SignParsed P.toPairingGroupFamily => s.mNats)
        (encSignParsed P.toPairingGroupFamily) (encList encNat)).comp hs
    have hyNats : ComputableInPolyTime
        (fun pair : SignParsed P.toPairingGroupFamily × ℕ => pair.1.yNats) EP (encList encNat) :=
      (by fun_prop : ComputableInPolyTime
        (fun s : SignParsed P.toPairingGroupFamily => s.yNats)
        (encSignParsed P.toPairingGroupFamily) (encList encNat)).comp hs
    have hq := P.G₀.computableInPolyTime_order.comp hd
    have hunz := computableInPolyTime_nonzeroModOrOne hq
      (ComputableInPolyTime.snd (encSignParsed P.toPairingGroupFamily) encNat)
    have hexp := computableInPolyTime_addScaledNat r hq
      (ComputableInPolyTime.binary_mod' hxNat hq) hmNats hyNats
    have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
    have hhWord : ComputableInPolyTime
        (fun pair : SignParsed P.toPairingGroupFamily × ℕ =>
          P.G₀.smul (pair.1.desc, nonzeroModOrOne (P.G₀.order pair.1.desc) pair.2,
            P.G₀.encode pair.1.desc (P.G₀.generator pair.1.desc)))
        EP encBits :=
      (P.G₀.computableInPolyTime_smul.comp (hd.prod (hunz.prod hg₀))).of_enc_eq fun _ => rfl
    have hs2Word : ComputableInPolyTime
        (fun pair : SignParsed P.toPairingGroupFamily × ℕ =>
          P.G₀.smul (pair.1.desc,
            addScaledNat (P.G₀.order pair.1.desc) r
              (pair.1.xNat % P.G₀.order pair.1.desc) pair.1.mNats pair.1.yNats,
            P.G₀.smul (pair.1.desc, nonzeroModOrOne (P.G₀.order pair.1.desc) pair.2,
              P.G₀.encode pair.1.desc (P.G₀.generator pair.1.desc))))
        EP encBits :=
      (P.G₀.computableInPolyTime_smul.comp (hd.prod (hexp.prod hhWord))).of_enc_eq fun _ => rfl
    exact (hhWord.prod hs2Word).encoding_comp
  exact IsPPTOn.cond ((hyl.bool_and' hml).bool_and' hall) (hsamp.bind_with hpost.isPPTOn)
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

@[program_certificate] theorem isPPTOn_psVectorSign (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun p : ℕ × P.G₀.Desc × List Bool × List Bool =>
        psVectorSign P p.1 p.2.1 r p.2.2.1 p.2.2.2) := by
  let ESIn := encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))
  have hskDec : ComputableInPolyTime (fun s : SignInput P.toPairingGroupFamily =>
      skPayloadDecoder.decode s.skWord)
      (encSignInput P.toPairingGroupFamily) (encSilentOption (encProd encNat (encList encNat))) :=
    skPayloadDecoder.computable.comp (by fun_prop)
  have hmDec : ComputableInPolyTime (fun s : SignInput P.toPairingGroupFamily =>
      natListDecoder.decode s.msgWord)
      (encSignInput P.toPairingGroupFamily) (encSilentOption (encList encNat)) :=
    natListDecoder.computable.comp (by fun_prop)
  have hboth : ComputableInPolyTime
      (fun s : SignInput P.toPairingGroupFamily =>
        (skPayloadDecoder.decode s.skWord).isSome && (natListDecoder.decode s.msgWord).isSome)
      (encSignInput P.toPairingGroupFamily) encBool :=
    hskDec.optionIsSome.bool_and' hmDec.optionIsSome
  have hparse : ComputableInPolyTime
      (fun s : SignInput P.toPairingGroupFamily =>
        let sk := (skPayloadDecoder.decode s.skWord).getD (0, [])
        let ms := (natListDecoder.decode s.msgWord).getD []
        (⟨s.secParam, s.desc, sk.1, sk.2, ms⟩ : SignParsed P.toPairingGroupFamily))
      (encSignInput P.toPairingGroupFamily) (encSignParsed P.toPairingGroupFamily) := by
    have hsk := hskDec.optionGetDWithInput (ComputableInPolyTime.const (0, []))
    have hms := hmDec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
    exact encSignParsed_mk_polyTime P.toPairingGroupFamily
      (by fun_prop) (by fun_prop) (hsk.fst') (hsk.snd') hms
  have hrun := (isPPTOn_psVectorSign_parsed P r).preprocess hparse
  have hid := ComputableInPolyTime.id' (encIn := ESIn)
  have hwrap : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × List Bool × List Bool =>
        (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : SignInput P.toPairingGroupFamily))
      ESIn (encSignInput P.toPairingGroupFamily) :=
    encSignInput_mk_polyTime P.toPairingGroupFamily
      hid.fst' hid.snd'.fst' hid.snd'.snd'.fst' hid.snd'.snd'.snd'
  have hstruct := (IsPPTOn.cond hboth hrun
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn).preprocess hwrap
  refine hstruct.congr fun p => ?_
  dsimp only [psVectorSign]
  cases hsk : skPayloadDecoder.decode p.2.2.1 <;> cases hm : natListDecoder.decode p.2.2.2 <;> simp

/-- Deterministic word-level PS signature verification on canonical `r`-message vectors. -/
@[expose] def psVectorVerify (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool) : Bool :=
  match pkPayloadDecoder.decode pkWord, natListDecoder.decode msgWord,
      bitsPairDecoder.decode sigWord with
  | some (xWord, yWords), some mNats, some (s1Word, s2Word) =>
    let q := P.G₀.order d
    let zero₀ := P.G₀.encode d 0
    if yWords.length == r && mNats.length == r && mNats.all (· < q) &&
        P.isElem₀ (d, s1Word) && P.isElem₀ (d, s2Word) && (s1Word != zero₀) then
      let aggPK := addScaledList P.toPairingGroupFamily d r xWord mNats yWords
      let g₁Word := P.G₁.encode d (P.G₁.generator d)
      P.pairEncoded (d, s1Word, aggPK) == P.pairEncoded (d, s2Word, g₁Word)
    else false
  | _, _, _ => false

private structure VerifyParsed (P : PairingGroupFamily) where
  desc : P.G₀.Desc
  xWord : List Bool
  yWords : List (List Bool)
  mNats : List ℕ
  s1Word : List Bool
  s2Word : List Bool

private enc_structure encVerifyParsed (P : PairingGroupFamily) : VerifyParsed P where
  desc : (P.G₀.encDesc),
  xWord : encBits,
  yWords : (encList encBits),
  mNats : (encList encNat),
  s1Word : encBits,
  s2Word : encBits

private theorem computableInPolyTime_psVectorVerify_parsed (P : DecodablePairingGroupFamily)
    (r : ℕ) :
    ComputableInPolyTime
      (fun v : VerifyParsed P.toPairingGroupFamily =>
        let q := P.G₀.order v.desc
        let zero₀ := P.G₀.encode v.desc 0
        if v.yWords.length == r && v.mNats.length == r && v.mNats.all (· < q) &&
            P.isElem₀ (v.desc, v.s1Word) && P.isElem₀ (v.desc, v.s2Word) &&
            (v.s1Word != zero₀) then
          let aggPK := addScaledList P.toPairingGroupFamily v.desc r v.xWord v.mNats v.yWords
          let g₁Word := P.G₁.encode v.desc (P.G₁.generator v.desc)
          P.pairEncoded (v.desc, v.s1Word, aggPK) == P.pairEncoded (v.desc, v.s2Word, g₁Word)
        else false)
      (encVerifyParsed P.toPairingGroupFamily) encBool := by
  have hd : ComputableInPolyTime (fun v : VerifyParsed P.toPairingGroupFamily => v.desc)
      (encVerifyParsed P.toPairingGroupFamily) P.G₀.encDesc := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hy : ComputableInPolyTime (fun v : VerifyParsed P.toPairingGroupFamily => v.yWords)
      (encVerifyParsed P.toPairingGroupFamily) (encList encBits) := by fun_prop
  have hm : ComputableInPolyTime (fun v : VerifyParsed P.toPairingGroupFamily => v.mNats)
      (encVerifyParsed P.toPairingGroupFamily) (encList encNat) := by fun_prop
  have hs1 : ComputableInPolyTime (fun v : VerifyParsed P.toPairingGroupFamily => v.s1Word)
      (encVerifyParsed P.toPairingGroupFamily) encBits := by fun_prop
  have hs2 : ComputableInPolyTime (fun v : VerifyParsed P.toPairingGroupFamily => v.s2Word)
      (encVerifyParsed P.toPairingGroupFamily) encBits := by fun_prop
  have hyl := (ComputableInPolyTime.length_list' hy).beq (ComputableInPolyTime.const r)
  have hml := (ComputableInPolyTime.length_list' hm).beq (ComputableInPolyTime.const r)
  have hlt : ComputableInPolyTime
      (fun p : VerifyParsed P.toPairingGroupFamily × ℕ => decide (p.2 < P.G₀.order p.1.desc))
      (encProd (encVerifyParsed P.toPairingGroupFamily) encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (hq.comp (ComputableInPolyTime.fst _ _))
  have hall : ComputableInPolyTime
      (fun v : VerifyParsed P.toPairingGroupFamily => v.mNats.all (· < P.G₀.order v.desc))
      (encVerifyParsed P.toPairingGroupFamily) encBool :=
    ComputableInPolyTime.allWith hlt (ComputableInPolyTime.id') hm
  have he1 := P.computableInPolyTime_isElem₀_app hd hs1
  have he2 := P.computableInPolyTime_isElem₀_app hd hs2
  have hz0 := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hnz := ComputableInPolyTime.bool_not.comp (hs1.beq hz0)
  have hcond := ((((hyl.bool_and' hml).bool_and' hall).bool_and' he1).bool_and' he2).bool_and' hnz
  have hxWord : ComputableInPolyTime (fun v : VerifyParsed P.toPairingGroupFamily => v.xWord)
      (encVerifyParsed P.toPairingGroupFamily) encBits := by fun_prop
  have hagg := computableInPolyTime_addScaledList P.toPairingGroupFamily r hd hxWord hm hy
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hlhs : ComputableInPolyTime
      (fun v : VerifyParsed P.toPairingGroupFamily =>
        P.pairEncoded (v.desc, v.s1Word,
          addScaledList P.toPairingGroupFamily v.desc r v.xWord v.mNats v.yWords))
      (encVerifyParsed P.toPairingGroupFamily) encBits :=
    (P.computableInPolyTime_pairEncoded.comp (hd.prod (hs1.prod hagg))).of_enc_eq fun _ => rfl
  have hrhs : ComputableInPolyTime
      (fun v : VerifyParsed P.toPairingGroupFamily =>
        P.pairEncoded (v.desc, v.s2Word, P.G₁.encode v.desc (P.G₁.generator v.desc)))
      (encVerifyParsed P.toPairingGroupFamily) encBits :=
    (P.computableInPolyTime_pairEncoded.comp (hd.prod (hs2.prod hg₁))).of_enc_eq fun _ => rfl
  have heq := hlhs.beq hrhs
  exact (ComputableInPolyTime.ite hcond heq (ComputableInPolyTime.const false)).of_enc_eq fun _ =>
    rfl

@[program_certificate, fun_prop] theorem computableInPolyTime_psVectorVerify
    (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool =>
        psVectorVerify P p.1 r p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  let EIn := encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))
  have hid := ComputableInPolyTime.id' (encIn := EIn)
  have hpkDec := pkPayloadDecoder.computable.comp hid.snd'.fst'
  have hmDec := natListDecoder.computable.comp hid.snd'.snd'.fst'
  have hsigDec := bitsPairDecoder.computable.comp hid.snd'.snd'.snd'
  have hallSome := (hpkDec.optionIsSome.bool_and' hmDec.optionIsSome).bool_and' hsigDec.optionIsSome
  have hparse : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool =>
        let pk := (pkPayloadDecoder.decode p.2.1).getD ([], [])
        let ms := (natListDecoder.decode p.2.2.1).getD []
        let sig := (bitsPairDecoder.decode p.2.2.2).getD ([], [])
        (⟨p.1, pk.1, pk.2, ms, sig.1, sig.2⟩ : VerifyParsed P.toPairingGroupFamily))
      EIn (encVerifyParsed P.toPairingGroupFamily) := by
    have hpk := hpkDec.optionGetDWithInput (ComputableInPolyTime.const ([], []))
    have hms := hmDec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
    have hsig := hsigDec.optionGetDWithInput (ComputableInPolyTime.const ([], []))
    exact encVerifyParsed_mk_polyTime P.toPairingGroupFamily
      hid.fst' hpk.fst' hpk.snd' hms hsig.fst' hsig.snd'
  have heval := (computableInPolyTime_psVectorVerify_parsed P r).comp hparse
  refine (ComputableInPolyTime.ite hallSome heval (ComputableInPolyTime.const false)).of_enc_eq
    fun p => ?_
  cases hpk : pkPayloadDecoder.decode p.2.1 <;> cases hm : natListDecoder.decode p.2.2.1 <;>
    cases hsig : bitsPairDecoder.decode p.2.2.2 <;>
    simp [psVectorVerify, hpk, hm, hsig]

/-- Word-level signature rerandomization: scales both `G₀` signature components by a random
nonzero scalar sampled via `nonzeroModOrOne`. -/
@[expose] noncomputable def psVectorRerand (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (sigWord : List Bool) : ProbComp (List Bool) :=
  match bitsPairDecoder.decode sigWord with
  | none => pure []
  | some (s1Word, s2Word) => do
    let t ← P.G₀.sampleExp n d
    let tnz := nonzeroModOrOne (P.G₀.order d) t
    return encProd encBits encBits (P.G₀.smul (d, tnz, s1Word), P.G₀.smul (d, tnz, s2Word))

@[program_certificate] theorem isPPTOn_psVectorRerand (P : DecodablePairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encBits)) encBits
      (fun p : ℕ × P.G₀.Desc × List Bool => psVectorRerand P p.1 p.2.1 p.2.2) := by
  let EIn := encProd encUnary (encProd P.G₀.encDesc encBits)
  have hin := ComputableInPolyTime.id' (encIn := EIn)
  have hsigDec := bitsPairDecoder.computable.comp hin.snd'.snd'
  have hsamp : IsPPTOn (encProd EIn (encProd encBits encBits)) encNat
      fun pair : (ℕ × P.G₀.Desc × List Bool) × (List Bool × List Bool) =>
        P.G₀.sampleExp pair.1.1 pair.1.2.1 :=
    P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun pair : ((ℕ × P.G₀.Desc × List Bool) × (List Bool × List Bool)) × ℕ =>
        let d := pair.1.1.2.1
        let tnz := nonzeroModOrOne (P.G₀.order d) pair.2
        encProd encBits encBits
          (P.G₀.smul (d, tnz, pair.1.2.1), P.G₀.smul (d, tnz, pair.1.2.2)))
      (encProd (encProd EIn (encProd encBits encBits)) encNat) encBits := by
    let EPost := encProd (encProd EIn (encProd encBits encBits)) encNat
    have hpost_id := ComputableInPolyTime.id' (encIn := EPost)
    have hd := hpost_id.fst'.fst'.snd'.fst'
    have hs1_in := hpost_id.fst'.snd'.fst'
    have hs2_in := hpost_id.fst'.snd'.snd'
    have hq := P.G₀.computableInPolyTime_order.comp hd
    have htnz := computableInPolyTime_nonzeroModOrOne hq hpost_id.snd'
    have hs1 := (P.G₀.computableInPolyTime_smul.comp (hd.prod (htnz.prod hs1_in))).of_enc_eq
      fun _ => rfl
    have hs2 := (P.G₀.computableInPolyTime_smul.comp (hd.prod (htnz.prod hs2_in))).of_enc_eq
      fun _ => rfl
    exact (hs1.prod hs2).encoding_comp
  have hget : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × List Bool =>
        (p, (bitsPairDecoder.decode p.2.2).getD ([], [])))
      EIn (encProd EIn (encProd encBits encBits)) :=
    hin.prod (hsigDec.optionGetDWithInput (ComputableInPolyTime.const ([], [])))
  have hbranch := (hsamp.map_with
    (f := fun (pair : (ℕ × P.G₀.Desc × List Bool) × (List Bool × List Bool)) (t : ℕ) =>
      let d := pair.1.2.1
      let tnz := nonzeroModOrOne (P.G₀.order d) t
      encProd encBits encBits (P.G₀.smul (d, tnz, pair.2.1), P.G₀.smul (d, tnz, pair.2.2)))
    hpost).preprocess hget
  refine (IsPPTOn.cond hsigDec.optionIsSome hbranch
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn).congr fun p => ?_
  dsimp only [psVectorRerand, Function.comp_apply]
  rcases Option.eq_none_or_eq_some (bitsPairDecoder.decode p.2.2) with h | ⟨v, h⟩
  · simp [h]
  · simp [h, bind_pure_comp]

/-! ### Completeness and rerandomization invariance -/

theorem psVectorVerify_encode_iff (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pk : PublicKey (P.G₁.Carrier d) r) (m : Fin r → ZMod (P.G₀.order d))
    (s : Sig (P.G₀.Carrier d)) :
    let pkWord := encPKPayload
      (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i))
    let sigWord := encProd encBits encBits (P.G₀.encode d s.σ₁, P.G₀.encode d s.σ₂)
    psVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true ↔
      (toPSParams P.toPairingGroupFamily d).Verify pk m s := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pkWord sigWord
  have hpkDec : pkPayloadDecoder.decode pkWord =
      some (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)) :=
    pkPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) :=
    natListDecoder.decode_enc _
  have hsigDec : bitsPairDecoder.decode sigWord =
      some (P.G₀.encode d s.σ₁, P.G₀.encode d s.σ₂) :=
    bitsPairDecoder.decode_enc _
  have hall : (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩
    exact ZMod.val_lt (m i)
  have hagg : addScaledList P.toPairingGroupFamily d r (P.G₁.encode d pk.X)
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => P.G₁.encode d (pk.Y i)) =
      P.G₁.encode d (pk.X + ∑ i : Fin r, m i • pk.Y i) :=
    addScaledList_ofFn P.toPairingGroupFamily d r pk.X m pk.Y
  have he1 : P.isElem₀ (d, P.G₀.encode d s.σ₁) = true :=
    P.toDecodableG₀.isElem_encode d s.σ₁
  have he2 : P.isElem₀ (d, P.G₀.encode d s.σ₂) = true :=
    P.toDecodableG₀.isElem_encode d s.σ₂
  simp only [psVectorVerify, hpkDec, hmDec, hsigDec, List.length_ofFn, beq_self_eq_true, hall,
    he1, he2, Bool.true_and, bne_iff_ne, ne_eq, (P.G₀.encode_injective d).eq_iff]
  by_cases hne : s.σ₁ = 0
  · simp [Params.Verify, toPSParams, hne]
  · simp only [hne, not_false_eq_true, ↓reduceIte, hagg, P.pairEncoded_encode, beq_iff_eq,
      (P.GT.encode_injective d).eq_iff]
    exact ⟨fun hp => ⟨hne, hp⟩, fun hp => hp.2⟩

theorem psVectorVerify_sign (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    {pkWord skWord : List Bool}
    (hkeys : (pkWord, skWord) ∈ (ProbComp.eval (psVectorKeyGen P d r n)).support)
    (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈ (ProbComp.eval (psVectorSign P n d r skWord (encodeMsgVector m))).support) :
    psVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [psVectorKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  obtain ⟨x, _, ys, _, rfl, rfl⟩ := hkeys
  let sk : SecretKey (P.G₀.order d) r := ⟨x, fun i => ys i⟩
  let pk := (toPSParams P.toPairingGroupFamily d).publicKey sk
  have hskDec : skPayloadDecoder.decode (encProd encNat (encList encNat)
      (x % P.G₀.order d, List.ofFn fun i => ys i % P.G₀.order d)) =
      some (x % P.G₀.order d, List.ofFn fun i => ys i % P.G₀.order d) :=
    skPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) :=
    natListDecoder.decode_enc _
  have hall : (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩
    exact ZMod.val_lt (m i)
  have hmod_x : x % P.G₀.order d % P.G₀.order d = sk.x.val := by
    rw [Nat.mod_mod_of_dvd _ dvd_rfl]
    simp [sk, ZMod.val_natCast]
  have hys_val : (List.ofFn fun i : Fin r => ys i % P.G₀.order d) =
      List.ofFn fun i => (sk.y i).val := by
    congr 1 with i
    simp [sk, ZMod.val_natCast]
  have hexp : addScaledNat (P.G₀.order d) r (x % P.G₀.order d % P.G₀.order d)
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => ys i % P.G₀.order d) =
      (sk.exponent m).val := by
    rw [hmod_x, hys_val, addScaledNat_ofFn]
    simp [SecretKey.exponent, mul_comm]
  simp only [psVectorSign, hskDec, hmDec, List.length_ofFn, beq_self_eq_true, hall,
    Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  obtain ⟨u, _, rfl⟩ := hsig
  let unz : ZMod (P.G₀.order d) := nonzeroUnitOrOne (P.G₀.order d) u
  have hunz_ne : unz ≠ 0 := nonzeroModOrOne_ne_zero (P.G₀.order d) u
  have hhWord : P.G₀.smul (d, nonzeroModOrOne (P.G₀.order d) u,
      P.G₀.encode d (P.G₀.generator d)) = P.G₀.encode d (unz • P.G₀.generator d) := by
    rw [P.G₀.smul_encode]
    rfl
  have hs2Word : P.G₀.smul (d,
      addScaledNat (P.G₀.order d) r (x % P.G₀.order d % P.G₀.order d)
        (List.ofFn fun i => (m i).val) (List.ofFn fun i => ys i % P.G₀.order d),
      P.G₀.encode d (unz • P.G₀.generator d)) =
      P.G₀.encode d ((sk.exponent m) • (unz • P.G₀.generator d)) := by
    rw [hexp, P.G₀.smul_encode, ZMod.natCast_zmod_val]
  have hs_ver := (toPSParams P.toPairingGroupFamily d).verify_sign sk m
    (smul_ne_zero hunz_ne (P.G₀.generator_ne_zero d))
  have hiff := (psVectorVerify_encode_iff P d r pk m
    (sign sk m (unz • P.G₀.generator d))).mpr hs_ver
  simpa only [hhWord, hs2Word, pk, Params.publicKey, toPSParams, sk, sign] using hiff

theorem psVectorVerify_rerand (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (pk : PublicKey (P.G₁.Carrier d) r) (m : Fin r → ZMod (P.G₀.order d))
    {sigWord rerandWord : List Bool}
    (hver : psVectorVerify P d r
      (encPKPayload
        (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      (encodeMsgVector m) sigWord = true)
    (hrerand : rerandWord ∈ (ProbComp.eval (psVectorRerand P n d sigWord)).support) :
    psVectorVerify P d r
      (encPKPayload
        (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      (encodeMsgVector m) rerandWord = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let pkWord := encProd encBits (encList encBits)
    (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i))
  have hpk : pkPayloadDecoder.decode pkWord =
      some (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)) :=
    pkPayloadDecoder.decode_enc _
  have hm : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) :=
    natListDecoder.decode_enc _
  change psVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true at hver
  change psVectorVerify P d r pkWord (encodeMsgVector m) rerandWord = true
  have hver_orig := hver
  simp only [psVectorVerify, hpk, hm] at hver
  match hsig : bitsPairDecoder.decode sigWord with
  | none => simp [hsig] at hver
  | some (s1Word, s2Word) =>
    simp only [hsig] at hver
    split_ifs at hver with hcond
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, he1⟩, he2⟩, _⟩ := hcond
    obtain ⟨(σ₁ : P.G₀.Carrier d), _, hs1eq⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he1
    obtain ⟨(σ₂ : P.G₀.Carrier d), _, hs2eq⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he2
    change P.G₀.encode d σ₁ = s1Word at hs1eq
    change P.G₀.encode d σ₂ = s2Word at hs2eq
    subst hs1eq hs2eq
    have hsigEq : sigWord =
        encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂) :=
      ((bitsPairDecoder.decode_eq_some_iff sigWord _).mp hsig).symm
    have hV : (toPSParams P.toPairingGroupFamily d).Verify pk m ⟨σ₁, σ₂⟩ := by
      have hiff := psVectorVerify_encode_iff P d r pk m ⟨σ₁, σ₂⟩
      dsimp only at hiff
      rw [← hiff, ← hsigEq]
      exact hver_orig
    simp only [psVectorRerand, hsig, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrerand
    obtain ⟨t, _, rfl⟩ := hrerand
    let tnz : ZMod (P.G₀.order d) := nonzeroUnitOrOne (P.G₀.order d) t
    have htnz : tnz ≠ 0 := nonzeroModOrOne_ne_zero (P.G₀.order d) t
    have h1 : P.G₀.smul (d, nonzeroModOrOne (P.G₀.order d) t, P.G₀.encode d σ₁) =
        P.G₀.encode d (tnz • σ₁) := by rw [P.G₀.smul_encode]; rfl
    have h2 : P.G₀.smul (d, nonzeroModOrOne (P.G₀.order d) t, P.G₀.encode d σ₂) =
        P.G₀.encode d (tnz • σ₂) := by rw [P.G₀.smul_encode]; rfl
    rw [h1, h2]
    refine (psVectorVerify_encode_iff P d r pk m (rerand tnz ⟨σ₁, σ₂⟩)).mpr
      ⟨smul_ne_zero htnz hV.1, ?_⟩
    simp only [rerand, map_smul, LinearMap.smul_apply]
    exact congrArg (tnz • ·) hV.2

end Cslib.Crypto.PointchevalSandersSig
