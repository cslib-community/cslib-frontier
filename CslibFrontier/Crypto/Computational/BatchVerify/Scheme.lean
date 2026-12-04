/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BatchVerify
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Computational.SchnorrSignature.NativeROM
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Word-Level Batch Verification for Schnorr and BLS Signatures

This module realizes executable, uniform strict oracle-PPT word-level batch verification for
Schnorr signatures over any `F : DecodablePrimeOrderGroupFamily` and shared-public-key BLS
signatures over any `P : DecodablePairingGroupFamily`, bridging directly to the algebraic and
exact-`PMF` core in `CslibFrontier.Crypto.Protocols.BatchVerify`.

## Main definitions

* `Cslib.Crypto.WordSchnorrBatchEntry`: `(pk, msg, sig)` batch entry encoded via `enc_structure`.
* `Cslib.Crypto.WordBLSBatchEntry`: `(msg, sig)` shared-key BLS batch entry encoded via
  `enc_structure`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchSchnorrCheck`: deterministic polynomial-time
  batched Schnorr equation checker rejecting non-canonical encodings via `F.isElem`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall`: strict oracle-PPT
  small-exponent (`ℓ`-bit weight) batch Schnorr verifier.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord`: strict oracle-PPT
  full-scalar (`sampleExp`) batch Schnorr verifier.
* `Cslib.Crypto.DecodablePairingGroupFamily.batchBLSCheckShared`: deterministic polynomial-time
  `2`-pairing shared-public-key BLS batch checker rejecting non-canonical encodings via `P.isElem₀`.
* `Cslib.Crypto.DecodablePairingGroupFamily.batchVerifyBLSWordShared`: strict oracle-PPT shared-key
  BLS batch pairing verifier.

## Main results

* `computableInPolyTime_batchSchnorrCheck`, `computableInPolyTime_batchBLSCheckShared`:
  polynomial-time certificates via `FoldBounds` and `exists_length_encode_le`.
* `isOraclePPTOn_batchVerifySchnorrWordSmall`, `isOraclePPTOn_batchVerifySchnorrWord`,
  `isOraclePPTOn_batchVerifyBLSWordShared`: uniform strict oracle-PPT certificates.
* `batchSchnorrCheck_iff_batchVerifySchnorrSmall`, `batchSchnorrCheck_iff_batchVerifySchnorr`,
  `batchBLSCheckShared_iff_batchVerifyPairingShared`: exact bridges to `Protocols.BatchVerify`.
* `eval_batchVerifySchnorrWordSmall_le_inv`, `eval_batchVerifySchnorrWord_le_inv_q`,
  `eval_batchVerifyBLSWordShared_le_inv_q`: exact soundness bounds for any fixed invalid batch.

## Scope

This module formalizes an unregistered step building on `CslibFrontier.Crypto.Protocols.BatchVerify`
and the existing native Schnorr and BLS word schemes. Bellare, Garay, and Rabin (EUROCRYPT 1998)
serve as background motivation only; no primary-source theorem, section, or page locators are
claimed, and `references.bib` / `manual/` are untouched. `[BonehShoup2023]` Sections 15.5.1 and
19.2.2 are cited solely as context for the underlying BLS and Schnorr signature schemes.

## References

* M. Bellare, J. A. Garay, and T. Rabin, *Fast Batch Verification for Modular Exponentiation and
  Digital Signatures*, EUROCRYPT 1998.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 15.5.1 and 19.2.2.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.BatchVerify Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Batch entry structures (`enc_structure`) -/

/-- A word-level Schnorr batch entry `(pk, msg, sig)`. -/
structure WordSchnorrBatchEntry where
  /-- Encoded public key word. -/
  pk : List Bool
  /-- Message bit string. -/
  msg : List Bool
  /-- Encoded `(R, z)` signature bit string. -/
  sig : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordSchnorrBatchEntry` via `enc_structure`. -/
enc_structure encWordSchnorrBatchEntry : WordSchnorrBatchEntry where
  pk : encBits, msg : encBits, sig : encBits

/-- A word-level shared-public-key BLS batch entry `(msg, sig)`. -/
structure WordBLSBatchEntry where
  /-- Message bit string. -/
  msg : List Bool
  /-- Encoded `G₀` signature bit string. -/
  sig : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordBLSBatchEntry` via `enc_structure`. -/
enc_structure encWordBLSBatchEntry : WordBLSBatchEntry where
  msg : encBits, sig : encBits

/-! ### Shared list-fold and group-addition helpers -/

private theorem foldl_zSum_mod {α : Type*} (q : ℕ) (f : α → ℕ)
    (l : List α) (init : ℕ) :
    ((l.foldl (fun acc x => (acc + f x) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) + ∑ i : Fin l.length, (f l[i] : ZMod q) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [ZMod.natCast_mod, Fin.sum_univ_succ, add_assoc]

private theorem foldl_encode_add {α : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (cond : α → Bool) (elem : α → F.Carrier d)
    (step : List Bool → α → List Bool)
    (hstep : ∀ x a, cond a = true →
      step (F.encode d x) a = F.encode d (x + elem a))
    (l : List α) (hcond : ∀ a ∈ l, cond a = true)
    (init : F.Carrier d) :
    l.foldl step (F.encode d init) =
      F.encode d (init + ∑ i : Fin l.length, elem l[i]) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    have hx : cond x = true := hcond x List.mem_cons_self
    have hxs : ∀ a ∈ xs, cond a = true := fun a ha => hcond a (List.mem_cons_of_mem x ha)
    rw [List.foldl_cons, hstep init x hx, ih hxs (init + elem x)]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, add_assoc]
    rfl

private theorem zip3_length {α β γ : Type*} (a : List α) (b : List β) (c : List γ)
    (hab : b.length = a.length) (hac : c.length = a.length) :
    ((a.zip b).zip c).length = a.length := by
  simp [hab, hac]

private theorem list_all_iff_fin {α : Type*} (p : α → Bool) (l : List α) :
    l.all p = true ↔ ∀ i : Fin l.length, p l[i] = true := by
  rw [List.all_eq_true]
  exact ⟨fun h i => h _ (List.getElem_mem i.isLt),
    fun h a ha => let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha; heq ▸ h ⟨i, hi⟩⟩

private theorem iid_sampleExp_prob_le_of_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) (pred : (Fin m → ZMod (F.order d)) → Bool) {pBound : ℝ≥0∞}
    (hunif : ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map pred) true ≤ pBound) :
    ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind
      fun a => PMF.pure (pred fun i => (a i : ZMod (F.order d)))) true ≤
      pBound + (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hid := F.advantage_bind_iid_sampleExp_le n d m (fun s => PMF.pure (pred s))
  have hadv := Game.succProbability_le_add_of_advantage_le hid
  simp only [Game.succProbability] at hadv
  have hle : ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind
      fun a => PMF.pure (pred fun i => (a i : ZMod (F.order d)))) true ≤
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind
        fun s => PMF.pure (pred s)) true + (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hlt1 : ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind
        fun a => PMF.pure (pred fun i => (a i : ZMod (F.order d)))) true ≠ ⊤ :=
      ((PMF.coe_le_one _ true).trans_lt ENNReal.one_lt_top).ne
    have hlt2 : ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind
        fun s => PMF.pure (pred s)) true ≠ ⊤ :=
      ((PMF.coe_le_one _ true).trans_lt ENNReal.one_lt_top).ne
    calc
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind
          fun a => PMF.pure (pred fun i => (a i : ZMod (F.order d)))) true
        = (((((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind
            fun a => PMF.pure (pred fun i => (a i : ZMod (F.order d)))) true).toNNReal : ℝ≥0∞)) :=
          (ENNReal.coe_toNNReal hlt1).symm
      _ ≤ ((((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind
            fun s => PMF.pure (pred s)) true).toNNReal + ((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0) :=
          ENNReal.coe_le_coe.mpr hadv
      _ = ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind
            fun s => PMF.pure (pred s)) true + (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_add, ENNReal.coe_toNNReal hlt2]
  refine hle.trans (add_le_add ?_ le_rfl)
  simpa [PMF.iid_uniformOfFintype, PMF.map] using hunif

/-! ### 1. Word-level Schnorr batch verification (`DecodablePrimeOrderGroupFamily`) -/

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Accumulated response scalar sum `(∑ s_i * z_i) mod q` for batch Schnorr checking. -/
def batchSchnorrZSum (d : F.Desc) (items : List ((WordSchnorrBatchEntry × List Bool) × ℕ)) : ℕ :=
  items.foldl (fun acc item =>
    match item with
    | ((e, _), s) =>
      let z := ((Decoder.bits.pair Decoder.bits).decode e.sig).2
      (acc + s * ofBits z) % F.order d) 0

/-- Accumulated right-hand-side group sum `∑ s_i • R_i + ∑ (s_i * c_i) • pk_i` in `F.Carrier d`,
skipping non-canonical entries so the invariant `acc ∈ Set.range (F.encode d)` holds
unconditionally on all inputs. -/
def batchSchnorrRhsSum (d : F.Desc)
    (items : List ((WordSchnorrBatchEntry × List Bool) × ℕ)) : List Bool :=
  items.foldl (fun acc item =>
    match item with
    | ((e, c), s) =>
      let sigR := ((Decoder.bits.pair Decoder.bits).decode e.sig).1
      if F.isElem (d, e.pk) && F.isElem (d, sigR) then
        F.add (d, acc, F.add (d, F.smul (d, s, sigR),
          F.smul (d, (s * ofBits c) % F.order d, e.pk)))
      else acc) (F.encode d 0)

/-- Deterministic word-level batch Schnorr check against challenge words `cs` and integer weights
`ws`: verifies length alignment, canonical `F.isElem` membership on all `pk` and commitment words
`R`, and the combined Schnorr equation. -/
def batchSchnorrCheck (d : F.Desc) (entries : List WordSchnorrBatchEntry)
    (cs : List (List Bool)) (ws : List ℕ) : Bool :=
  let items := (entries.zip cs).zip ws
  decide (cs.length = entries.length) && decide (ws.length = entries.length) &&
    entries.all (fun e => F.isElem (d, e.pk) &&
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode e.sig).1)) &&
    (F.smul (d, F.batchSchnorrZSum d items, F.encode d (F.generator d)) ==
      F.batchSchnorrRhsSum d items)

/-- Encoding of `(d, entries, cs, ws)` passed to `batchSchnorrCheck`. -/
abbrev encSchnorrCheckInput :
    (F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ) ↪ List Bool :=
  encProd F.encDesc (encProd (encList encWordSchnorrBatchEntry)
    (encProd (encList encBits) (encList encNat)))

/-- Encoding of `(d, items)` passed to `batchSchnorrZSum` and `batchSchnorrRhsSum`. -/
abbrev encSchnorrItems :
    (F.Desc × List ((WordSchnorrBatchEntry × List Bool) × ℕ)) ↪ List Bool :=
  encProd F.encDesc (encList (encProd (encProd encWordSchnorrBatchEntry encBits) encNat))

private theorem computableInPolyTime_batchSchnorrZSum :
    ComputableInPolyTime
      (fun p : F.Desc × List ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
        F.batchSchnorrZSum p.1 p.2) F.encSchnorrItems encNat := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  let EStep := encProd (encProd F.encDesc encNat)
    (encProd (encProd encWordSchnorrBatchEntry encBits) encNat)
  dsimp only [batchSchnorrZSum]
  refine ComputableInPolyTime.foldlWith_nat_le (encIn := F.encSchnorrItems)
    (encA := encProd (encProd encWordSchnorrBatchEntry encBits) encNat) (encP := F.encDesc)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => 0) (bound := fun p => F.order p.1)
    (step := fun d acc item =>
      (acc + item.2 * ofBits ((Decoder.bits.pair Decoder.bits).decode item.1.1.sig).2) % F.order d)
    (.fst _ _) (.snd _ _) (.const 0) (by fun_prop) ?_
    (fun _ => Nat.zero_le _) fun p _ _ _ _ => Nat.le_of_lt (Nat.mod_lt _ (F.prime_order p.1).pos)
  have hacc : ComputableInPolyTime (fun q : (F.Desc × ℕ) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) => q.1.2) EStep encNat := by fun_prop
  have hs : ComputableInPolyTime (fun q : (F.Desc × ℕ) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) => q.2.2) EStep encNat := by fun_prop
  have hz : ComputableInPolyTime (fun q : (F.Desc × ℕ) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
      ofBits ((Decoder.bits.pair Decoder.bits).decode q.2.1.1.sig).2) EStep encNat := by fun_prop
  have hq : ComputableInPolyTime (fun q : (F.Desc × ℕ) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) => F.order q.1.1) EStep encNat := by fun_prop
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hacc (ComputableInPolyTime.binary_mul' hs hz)) hq

private theorem computableInPolyTime_batchSchnorrRhsSum :
    ComputableInPolyTime
      (fun p : F.Desc × List ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
        F.batchSchnorrRhsSum p.1 p.2) F.encSchnorrItems encBits := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  obtain ⟨c, k, hck⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  let EIn := F.encSchnorrItems
  let EStep := encProd (encProd F.encDesc encBits)
    (encProd (encProd encWordSchnorrBatchEntry encBits) encNat)
  have hsz : PolyBounded (fun x : F.Desc × List ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
      (EIn x).length) (fun x => c * ((EIn x).length + 1) ^ k + 1) :=
    ((PolyBounded.const c).mul ((PolyBounded.self.add (.const 1)).pow k)).add (.const 1)
  have hd : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) => q.1.1) EStep F.encDesc := by fun_prop
  have hacc : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) => q.1.2) EStep encBits := by fun_prop
  have hpk : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) => q.2.1.1.pk) EStep encBits := by fun_prop
  have hR : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
      ((Decoder.bits.pair Decoder.bits).decode q.2.1.1.sig).1) EStep encBits := by fun_prop
  have hcond : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
      F.isElem (q.1.1, q.2.1.1.pk) &&
        F.isElem (q.1.1, ((Decoder.bits.pair Decoder.bits).decode q.2.1.1.sig).1)) EStep encBool :=
    ComputableInPolyTime.bool_and'
      (F.computableInPolyTime_isElem_app hd hpk) (F.computableInPolyTime_isElem_app hd hR)
  have hsc : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
      (q.2.2 * ofBits q.2.1.2) % F.order q.1.1) EStep encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop)) (by fun_prop)
  have hsmulS : ComputableInPolyTime
      (fun q : (F.Desc × List Bool) × ((WordSchnorrBatchEntry × List Bool) × ℕ) => q.2.2)
      EStep encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hthen : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
      F.add (q.1.1, q.1.2, F.add (q.1.1,
        F.smul (q.1.1, q.2.2, ((Decoder.bits.pair Decoder.bits).decode q.2.1.1.sig).1),
        F.smul (q.1.1, (q.2.2 * ofBits q.2.1.2) % F.order q.1.1, q.2.1.1.pk)))) EStep encBits :=
    F.computableInPolyTime_add.comp (hd.prod (hacc.prod
      (F.computableInPolyTime_add.comp (hd.prod
        ((F.computableInPolyTime_smul.comp (hd.prod (hsmulS.prod hR))).prod
         (F.computableInPolyTime_smul.comp (hd.prod (hsc.prod hpk))))))))
  have hstep : ComputableInPolyTime (fun q : (F.Desc × List Bool) ×
      ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
      if F.isElem (q.1.1, q.2.1.1.pk) &&
          F.isElem (q.1.1, ((Decoder.bits.pair Decoder.bits).decode q.2.1.1.sig).1) then
        F.add (q.1.1, q.1.2, F.add (q.1.1,
          F.smul (q.1.1, q.2.2, ((Decoder.bits.pair Decoder.bits).decode q.2.1.1.sig).1),
          F.smul (q.1.1, (q.2.2 * ofBits q.2.1.2) % F.order q.1.1, q.2.1.1.pk)))
      else q.1.2) EStep encBits := hcond.ite hthen hacc
  refine ComputableInPolyTime.foldlWith_inv (encIn := EIn)
    (encA := encProd (encProd encWordSchnorrBatchEntry encBits) encNat) (encP := F.encDesc)
    (par := Prod.fst) (list := Prod.snd) (init := fun p => F.encode p.1 0)
    (step := fun d acc item =>
      if F.isElem (d, item.1.1.pk) &&
          F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode item.1.1.sig).1) then
        F.add (d, acc, F.add (d,
          F.smul (d, item.2, ((Decoder.bits.pair Decoder.bits).decode item.1.1.sig).1),
          F.smul (d, (item.2 * ofBits item.1.2) % F.order d, item.1.1.pk)))
      else acc)
    (.fst _ _) (.snd _ _)
    (F.computableInPolyTime_encode_zero (.fst _ _)) hstep
    (fun p acc => acc ∈ Set.range (F.encode p.1)) (fun _ => ⟨0, rfl⟩) ?_ hsz ?_
  · intro p acc item _ ⟨x, hx⟩
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨u, _, hu⟩ := F.exists_decode_eq_some_of_isElem hc.1
      obtain ⟨rPoint, _, hR⟩ := F.exists_decode_eq_some_of_isElem hc.2
      rw [← hx, ← hu, ← hR, F.smul_encode, F.smul_encode, F.add_encode, F.add_encode]
      exact ⟨_, rfl⟩
    · exact ⟨x, hx⟩
  · intro p acc ⟨x, hx⟩
    rw [← hx, encBits_apply]
    have hdesc : (F.encDesc p.1).length ≤ (EIn p).length := by
      change (F.encDesc p.1).length ≤ (encProd F.encDesc
        (encList (encProd (encProd encWordSchnorrBatchEntry encBits) encNat)) p).length
      rw [length_encProd]
      omega
    exact (hck p.1 x).trans (Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.add_le_add_right hdesc 1) k)) (Nat.le_succ _))

/-- `batchSchnorrCheck` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_batchSchnorrCheck :
    ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        F.batchSchnorrCheck p.1 p.2.1 p.2.2.1 p.2.2.2)
      F.encSchnorrCheckInput encBool := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  let E := F.encSchnorrCheckInput
  have hd : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ => p.1)
      E F.encDesc := by fun_prop
  have hentries : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ => p.2.1)
      E (encList encWordSchnorrBatchEntry) := by fun_prop
  have hcs : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ => p.2.2.1)
      E (encList encBits) := by fun_prop
  have hws : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ => p.2.2.2)
      E (encList encNat) := by fun_prop
  have hitems : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        (p.2.1.zip p.2.2.1).zip p.2.2.2)
      E (encList (encProd (encProd encWordSchnorrBatchEntry encBits) encNat)) := by fun_prop
  have hlen1 : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        decide (p.2.2.1.length = p.2.1.length)) E encBool :=
    ComputableInPolyTime.unary_decide_eq ((ComputableInPolyTime.length_list encBits).comp hcs)
      ((ComputableInPolyTime.length_list encWordSchnorrBatchEntry).comp hentries)
  have hlen2 : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        decide (p.2.2.2.length = p.2.1.length)) E encBool :=
    ComputableInPolyTime.unary_decide_eq ((ComputableInPolyTime.length_list encNat).comp hws)
      ((ComputableInPolyTime.length_list encWordSchnorrBatchEntry).comp hentries)
  have htpk : ComputableInPolyTime
      (fun p : F.Desc × WordSchnorrBatchEntry => p.2.pk)
      (encProd F.encDesc encWordSchnorrBatchEntry) encBits := by fun_prop
  have htR : ComputableInPolyTime
      (fun p : F.Desc × WordSchnorrBatchEntry =>
        ((Decoder.bits.pair Decoder.bits).decode p.2.sig).1)
      (encProd F.encDesc encWordSchnorrBatchEntry) encBits := by fun_prop
  have htest : ComputableInPolyTime (fun p : F.Desc × WordSchnorrBatchEntry =>
      F.isElem (p.1, p.2.pk) && F.isElem (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2.sig).1))
      (encProd F.encDesc encWordSchnorrBatchEntry) encBool :=
    ComputableInPolyTime.bool_and'
      (F.computableInPolyTime_isElem_app (.fst _ _) htpk)
      (F.computableInPolyTime_isElem_app (.fst _ _) htR)
  have hall : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        p.2.1.all (fun e => F.isElem (p.1, e.pk) &&
          F.isElem (p.1, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))) E encBool :=
    ComputableInPolyTime.allWith htest hd hentries
  have hz := F.computableInPolyTime_batchSchnorrZSum.comp (hd.prod hitems)
  have hrhs := F.computableInPolyTime_batchSchnorrRhsSum.comp (hd.prod hitems)
  have hlhs := F.computableInPolyTime_smul.comp
    (hd.prod (hz.prod (F.computableInPolyTime_encode_generator hd)))
  have heq : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        F.smul (p.1, F.batchSchnorrZSum p.1 ((p.2.1.zip p.2.2.1).zip p.2.2.2),
          F.encode p.1 (F.generator p.1)) ==
          F.batchSchnorrRhsSum p.1 ((p.2.1.zip p.2.2.1).zip p.2.2.2)) E encBool :=
    hlhs.beq hrhs
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlen1 hlen2) hall) heq

/-- Small-exponent word-level Schnorr batch verification: queries the shared random oracle at
`(e.msg, R)` for each entry (`m` challenge bits), samples independent `ℓ`-bit weights via
`BitString.sampleList ℓ`, and invokes `batchSchnorrCheck`. -/
noncomputable def batchVerifySchnorrWordSmall (d : F.Desc) (m ℓ : ℕ)
    (entries : List WordSchnorrBatchEntry) : WordOracleComp Unit Bool := do
  let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query
    ((), encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))
  let wsBits ← ProbOracleComp.sample (OracleComp.replicate entries.length (BitString.sampleList ℓ))
  return F.batchSchnorrCheck d entries cs (wsBits.map ofBits)

/-- Full-scalar word-level Schnorr batch verification: queries the shared random oracle at
`(e.msg, R)` for each entry (`m` challenge bits), samples independent `sampleExp n d` weights, and
invokes `batchSchnorrCheck`. -/
noncomputable def batchVerifySchnorrWord (n : ℕ) (d : F.Desc) (m : ℕ)
    (entries : List WordSchnorrBatchEntry) : WordOracleComp Unit Bool := do
  let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query
    ((), encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))
  let ws ← ProbOracleComp.sample (OracleComp.replicate entries.length (F.sampleExp n d))
  return F.batchSchnorrCheck d entries cs ws

/-- Encoding of `(d, m, ℓ, entries)` passed to `batchVerifySchnorrWordSmall`. -/
abbrev encSchnorrSmallInput :
    (F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) ↪ List Bool :=
  encProd F.encDesc (encProd encUnary (encProd encUnary (encList encWordSchnorrBatchEntry)))

/-- Encoding of `(n, d, m, entries)` passed to `batchVerifySchnorrWord`. -/
abbrev encSchnorrWordInput :
    (ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encUnary (encList encWordSchnorrBatchEntry)))

/-- `batchVerifySchnorrWordSmall` is uniformly strict oracle-PPT in `(d, unary m, unary ℓ,
entries)`. -/
theorem isOraclePPTOn_batchVerifySchnorrWordSmall :
    IsOraclePPTOn F.encSchnorrSmallInput encBool
      (fun p : F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry =>
        F.batchVerifySchnorrWordSmall p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  let E := F.encSchnorrSmallInput
  have hm : ComputableInPolyTime
      (fun p : F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry => p.2.1) E encUnary := by fun_prop
  have hl : ComputableInPolyTime
      (fun p : F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry => p.2.2.1) E encUnary := by fun_prop
  have hentries : ComputableInPolyTime
      (fun p : F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry => p.2.2.2) E
      (encList encWordSchnorrBatchEntry) := by fun_prop
  have hkeys : ComputableInPolyTime
      (fun p : F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry => p.2.2.2.map fun e =>
        encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))
      E (encList encBits) := by fun_prop
  have hq : IsOraclePPTOn E (encList encBits)
      (fun p => (p.2.2.2.map fun e =>
        encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1)).mapM
        fun x => List.take p.2.1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.mapM_query_take () hkeys hm
  have hs0 : IsPPTOn E (encList encBits)
      (fun p => OracleComp.replicate p.2.2.2.length (BitString.sampleList p.2.2.1)) :=
    IsPPTOn.replicate (ComputableInPolyTime.sampleList hl)
      ((ComputableInPolyTime.length_list encWordSchnorrBatchEntry).comp hentries)
  have hs : IsOraclePPTOn (encProd E (encList encBits)) (encList encBits)
      (fun p => ProbOracleComp.sample
        (OracleComp.replicate p.1.2.2.2.length (BitString.sampleList p.1.2.2.1))) :=
    (hs0.preprocess (.fst _ _)).isOraclePPTOn (Operation := Unit)
  let EMid := encProd (encProd E (encList encBits)) (encList encBits)
  have hcheck : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) ×
          List (List Bool)) × List (List Bool) =>
        F.batchSchnorrCheck q.1.1.1 q.1.1.2.2.2 q.1.2 (q.2.map ofBits)) EMid encBool := by
    have hd : ComputableInPolyTime
        (fun q : ((F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List (List Bool) => q.1.1.1) EMid F.encDesc := by fun_prop
    have he : ComputableInPolyTime
        (fun q : ((F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List (List Bool) => q.1.1.2.2.2) EMid
        (encList encWordSchnorrBatchEntry) := by fun_prop
    have hc : ComputableInPolyTime
        (fun q : ((F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List (List Bool) => q.1.2) EMid (encList encBits) := by fun_prop
    have hws : ComputableInPolyTime
        (fun q : ((F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List (List Bool) => q.2.map ofBits) EMid (encList encNat) := by
      fun_prop
    exact F.computableInPolyTime_batchSchnorrCheck.comp (hd.prod (he.prod (hc.prod hws)))
  have hs2 : IsOraclePPTOn (encProd E (encList encBits)) encBool
      (fun pair : (F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) × List (List Bool) => do
        let wsBits ← ProbOracleComp.sample
          (OracleComp.replicate pair.1.2.2.2.length (BitString.sampleList pair.1.2.2.1))
        return F.batchSchnorrCheck pair.1.1 pair.1.2.2.2 pair.2 (wsBits.map ofBits)) :=
    hs.bind_with (second := fun pair wsBits =>
      pure (F.batchSchnorrCheck pair.1.1 pair.1.2.2.2 pair.2 (wsBits.map ofBits)))
      hcheck.isOraclePPTOn
  refine ((hq.bind_with (second := fun p cs => do
    let wsBits ← ProbOracleComp.sample
      (OracleComp.replicate p.2.2.2.length (BitString.sampleList p.2.2.1))
    return F.batchSchnorrCheck p.1 p.2.2.2 cs (wsBits.map ofBits)) hs2).congr
      fun p State oracle s => ?_)
  simp only [batchVerifySchnorrWordSmall, List.mapM_map, Function.comp_def]

private noncomputable def sampleSchnorrBatchWeights (F : PrimeOrderGroupFamily)
    (p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) : ProbComp (List ℕ) :=
  OracleComp.replicate p.2.2.2.length (F.sampleExp p.1 p.2.1)

/-- `batchVerifySchnorrWord` is uniformly strict oracle-PPT in `(unary n, d, unary m, entries)`.
-/
theorem isOraclePPTOn_batchVerifySchnorrWord :
    IsOraclePPTOn F.encSchnorrWordInput encBool
      (fun p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry =>
        F.batchVerifySchnorrWord p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  let E := F.encSchnorrWordInput
  have hn : ComputableInPolyTime
      (fun p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry => p.1) E encUnary := by fun_prop
  have hd0 : ComputableInPolyTime
      (fun p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry => p.2.1) E F.encDesc := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry => p.2.2.1) E encUnary := by fun_prop
  have hentries : ComputableInPolyTime
      (fun p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry => p.2.2.2) E
      (encList encWordSchnorrBatchEntry) := by fun_prop
  have hkeys : ComputableInPolyTime
      (fun p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry => p.2.2.2.map fun e =>
        encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))
      E (encList encBits) := by fun_prop
  have hq : IsOraclePPTOn E (encList encBits)
      (fun p => (p.2.2.2.map fun e =>
        encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1)).mapM
        fun x => List.take p.2.2.1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.mapM_query_take () hkeys hm
  have hs0 : IsPPTOn E (encList encNat)
      (fun p => sampleSchnorrBatchWeights F.toPrimeOrderGroupFamily p) :=
    IsPPTOn.replicate (F.toPrimeOrderGroupFamily.isPPTOn_sampleExp hn hd0)
      ((ComputableInPolyTime.length_list encWordSchnorrBatchEntry).comp hentries)
  have hs : IsOraclePPTOn (encProd E (encList encBits)) (encList encNat)
      (fun p => ProbOracleComp.sample
        (sampleSchnorrBatchWeights F.toPrimeOrderGroupFamily p.1)) :=
    (hs0.preprocess (.fst _ _)).isOraclePPTOn (Operation := Unit)
  let EMid := encProd (encProd E (encList encBits)) (encList encNat)
  have hcheck : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) ×
          List (List Bool)) × List ℕ =>
        F.batchSchnorrCheck q.1.1.2.1 q.1.1.2.2.2 q.1.2 q.2) EMid encBool := by
    have hd : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List ℕ => q.1.1.2.1) EMid F.encDesc := by fun_prop
    have he : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List ℕ => q.1.1.2.2.2) EMid
        (encList encWordSchnorrBatchEntry) := by fun_prop
    have hc : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List ℕ => q.1.2) EMid (encList encBits) := by fun_prop
    have hws : ComputableInPolyTime
        (fun q : ((ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) ×
            List (List Bool)) × List ℕ => q.2) EMid (encList encNat) := by fun_prop
    exact F.computableInPolyTime_batchSchnorrCheck.comp (hd.prod (he.prod (hc.prod hws)))
  have hs2 : IsOraclePPTOn (encProd E (encList encBits)) encBool
      (fun pair : (ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) × List (List Bool) => do
        let ws ← ProbOracleComp.sample
          (sampleSchnorrBatchWeights F.toPrimeOrderGroupFamily pair.1)
        return F.batchSchnorrCheck pair.1.2.1 pair.1.2.2.2 pair.2 ws) :=
    hs.bind_with (second := fun pair ws =>
      pure (F.batchSchnorrCheck pair.1.2.1 pair.1.2.2.2 pair.2 ws))
      hcheck.isOraclePPTOn
  refine ((hq.bind_with (second := fun p cs => do
    let ws ← ProbOracleComp.sample (sampleSchnorrBatchWeights F.toPrimeOrderGroupFamily p)
    return F.batchSchnorrCheck p.2.1 p.2.2.2 cs ws) hs2).congr
      fun p State oracle s => ?_)
  simp only [batchVerifySchnorrWord, sampleSchnorrBatchWeights, List.mapM_map,
    Function.comp_def]

/-- Algebraic `SchnorrEntry` extracted from a canonical batch entry `e`, challenge word `c`, and
group elements `(u, R)`. -/
def decodeSchnorrEntry (d : F.Desc) (u R : F.Carrier d) (c z : List Bool) :
    SchnorrEntry (F.order d) (F.Carrier d) where
  pk := u
  R := R
  c := (ofBits c : ZMod (F.order d))
  z := (ofBits z : ZMod (F.order d))

/-- On canonical `entries` (all satisfying `F.isElem`), `decodeSchnorrEntry` satisfies `valid g` iff
`F.schnorrSigVerifyBits` accepts. -/
theorem decodeSchnorrEntry_valid_iff (d : F.Desc) (u R : F.Carrier d)
    (msg c z : List Bool) :
    (F.decodeSchnorrEntry d u R c z).valid (F.generator d) ↔
      F.schnorrSigVerifyBits (d, F.encode d u, msg, (F.encode d R, z), c) = true := by
  rw [SchnorrEntry.valid, PrimeOrderGroupFamily.schnorrSigVerifyBits,
    PrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff, (F.encode_injective d).eq_iff]
  simp only [decodeSchnorrEntry]
  exact ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩

private theorem batchSchnorrCheck_eq_iff_common (d : F.Desc)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)) (ws : List ℕ)
    (hcs : cs.length = entries.length) (hws : ws.length = entries.length)
    (uFn : Fin entries.length → F.Carrier d)
    (RFn : Fin entries.length → F.Carrier d)
    (hu : ∀ i : Fin entries.length, F.encode d (uFn i) = entries[i].pk)
    (hR : ∀ i : Fin entries.length,
      F.encode d (RFn i) = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1)
    (hpkElem : ∀ i : Fin entries.length, F.isElem (d, entries[i].pk) = true)
    (hRElem : ∀ i : Fin entries.length,
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = true) :
    F.batchSchnorrCheck d entries cs ws = true ↔
      (∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (F.order d)) *
          (ofBits ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2 :
            ZMod (F.order d))) •
          F.generator d =
        (∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (F.order d)) • RFn i) +
          ∑ i : Fin entries.length, ((ws[i.cast hws.symm] : ZMod (F.order d)) *
            (ofBits cs[i.cast hcs.symm] : ZMod (F.order d))) • uFn i := by
  let items := (entries.zip cs).zip ws
  have hlen : items.length = entries.length := zip3_length entries cs ws hcs hws
  have hall : entries.all (fun e => F.isElem (d, e.pk) &&
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode e.sig).1)) = true :=
    (list_all_iff_fin _ entries).mpr fun i => by
      have h1 := hpkElem i
      have h2 := hRElem i
      simp only [Fin.getElem_fin] at h1 h2
      simp only [Fin.getElem_fin, h1, h2, Bool.and_self]
  have hz : ((F.batchSchnorrZSum d items : ℕ) : ZMod (F.order d)) =
      ∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (F.order d)) *
        (ofBits ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2 :
          ZMod (F.order d)) := by
    rw [batchSchnorrZSum, foldl_zSum_mod, Nat.cast_zero, zero_add]
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
    simp [items, List.getElem_zip]
  have hlhs : F.smul (d, F.batchSchnorrZSum d items, F.encode d (F.generator d)) =
      F.encode d ((∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (F.order d)) *
        (ofBits ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2 :
          ZMod (F.order d))) •
          F.generator d) := by
    rw [F.smul_encode, hz]
  have hcond : ∀ item ∈ items,
      F.isElem (d, item.1.1.pk) &&
        F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode item.1.1.sig).1) = true := by
    intro item hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hi' : i < entries.length := hlen ▸ hi
    have h1 := hpkElem ⟨i, hi'⟩
    have h2 := hRElem ⟨i, hi'⟩
    simp only [Fin.getElem_fin] at h1 h2
    dsimp only [items]
    simp [List.getElem_zip, h1, h2]
  let elemFn : ((WordSchnorrBatchEntry × List Bool) × ℕ) → F.Carrier d := fun item =>
    (item.2 : ZMod (F.order d)) •
      (F.decode d ((Decoder.bits.pair Decoder.bits).decode item.1.1.sig).1).getD 0 +
      ((item.2 * ofBits item.1.2 : ℕ) : ZMod (F.order d)) •
        (F.decode d item.1.1.pk).getD 0
  have hrhs_step : ∀ x item,
      (F.isElem (d, item.1.1.pk) &&
        F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode item.1.1.sig).1)) = true →
      (let e := item.1.1; let c := item.1.2; let s := item.2;
        let sigR := ((Decoder.bits.pair Decoder.bits).decode e.sig).1
        if F.isElem (d, e.pk) && F.isElem (d, sigR) then
          F.add (d, F.encode d x, F.add (d, F.smul (d, s, sigR),
            F.smul (d, (s * ofBits c) % F.order d, e.pk)))
        else F.encode d x) = F.encode d (x + elemFn item) := by
    intro x item hc
    simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨u, hu, huenc⟩ := F.exists_decode_eq_some_of_isElem hc.1
    obtain ⟨rP, hrP, hRenc⟩ := F.exists_decode_eq_some_of_isElem hc.2
    rw [← huenc, ← hRenc, F.smul_encode, F.smul_encode, F.add_encode, F.add_encode]
    simp [elemFn, hu, hrP, ZMod.natCast_mod]
  have hrhs : F.batchSchnorrRhsSum d items =
      F.encode d ((∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (F.order d)) • RFn i) +
        ∑ i : Fin entries.length, ((ws[i.cast hws.symm] : ZMod (F.order d)) *
          (ofBits cs[i.cast hcs.symm] : ZMod (F.order d))) • uFn i) := by
    rw [batchSchnorrRhsSum, foldl_encode_add F.toPrimeOrderGroupFamily d _ elemFn _ hrhs_step
      items hcond 0, zero_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
    simp only [items, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, Fin.getElem_fin,
      List.getElem_zip, elemFn]
    have hi : i.val < entries.length := hlen ▸ i.isLt
    have hu_i := hu ⟨i.val, hi⟩
    have hR_i := hR ⟨i.val, hi⟩
    simp only [Fin.getElem_fin] at hu_i hR_i
    rw [← hu_i, ← hR_i, F.decode_encode, F.decode_encode]
    simp only [Nat.cast_mul]
    rfl
  simp only [batchSchnorrCheck, hcs, decide_true, hws, hall, Bool.true_and]
  change (F.smul (d, F.batchSchnorrZSum d items, F.encode d (F.generator d)) ==
    F.batchSchnorrRhsSum d items) = true ↔ _
  rw [hlhs, hrhs]
  exact beq_iff_eq.trans (F.encode_injective d).eq_iff

/-- **Bridge to `Protocols.BatchVerify.batchVerifySchnorr`**: on canonical entries with matching
lengths, `batchSchnorrCheck` agrees iff `batchVerifySchnorr` holds on the decoded entries. -/
theorem batchSchnorrCheck_iff_batchVerifySchnorr (d : F.Desc)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)) (ws : List ℕ)
    (hcs : cs.length = entries.length) (hws : ws.length = entries.length)
    (uFn : Fin entries.length → F.Carrier d)
    (RFn : Fin entries.length → F.Carrier d)
    (hu : ∀ i : Fin entries.length, F.encode d (uFn i) = entries[i].pk)
    (hR : ∀ i : Fin entries.length,
      F.encode d (RFn i) = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) :
    F.batchSchnorrCheck d entries cs ws = true ↔
      batchVerifySchnorr (F.generator d) (fun i => (ws[i.cast hws.symm] : ZMod (F.order d)))
        (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
          ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2) := by
  have hpkElem : ∀ i : Fin entries.length, F.isElem (d, entries[i].pk) = true := fun i => by
    rw [← hu i]; exact F.isElem_encode d (uFn i)
  have hRElem : ∀ i : Fin entries.length,
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = true :=
    fun i => by rw [← hR i]; exact F.isElem_encode d (RFn i)
  exact F.batchSchnorrCheck_eq_iff_common d entries cs ws hcs hws uFn RFn hu hR hpkElem hRElem

/-- **Bridge to `Protocols.BatchVerify.batchVerifySchnorrSmall`**: on canonical entries with small
exponents `s : Fin entries.length → Fin L`, `batchSchnorrCheck` agrees iff
`batchVerifySchnorrSmall` holds on the decoded entries. -/
theorem batchSchnorrCheck_iff_batchVerifySchnorrSmall (d : F.Desc) {L : ℕ}
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)) (s : Fin entries.length → Fin L)
    (hcs : cs.length = entries.length)
    (uFn : Fin entries.length → F.Carrier d)
    (RFn : Fin entries.length → F.Carrier d)
    (hu : ∀ i : Fin entries.length, F.encode d (uFn i) = entries[i].pk)
    (hR : ∀ i : Fin entries.length,
      F.encode d (RFn i) = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) :
    F.batchSchnorrCheck d entries cs (List.ofFn fun i => (s i).val) = true ↔
      batchVerifySchnorrSmall (F.generator d) s
        (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
          ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2) := by
  have hws : (List.ofFn fun i => (s i).val).length = entries.length := by simp
  rw [F.batchSchnorrCheck_iff_batchVerifySchnorr d entries cs _ hcs hws uFn RFn hu hR]
  simp only [batchVerifySchnorr, batchVerifySchnorrSmall, Fin.getElem_fin, List.getElem_ofFn,
    Fin.val_cast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (F.order d))]

/-- Every canonical list of `WordSchnorrBatchEntry` with `F.isElem` passes `batchSchnorrCheck` when
all entries individually verify against `cs`. -/
theorem batchSchnorrCheck_of_forall_verify (d : F.Desc) (entries : List WordSchnorrBatchEntry)
    (cs : List (List Bool)) (ws : List ℕ) (hcs : cs.length = entries.length)
    (hws : ws.length = entries.length)
    (hcanon : ∀ i : Fin entries.length,
      F.isElem (d, entries[i].pk) = true ∧
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = true) :
    F.batchSchnorrCheck d entries cs ws = true := by
  have hpk : ∀ i : Fin entries.length, ∃ u, F.encode d u = entries[i].pk := fun i =>
    F.exists_decode_eq_some_of_isElem (hcanon i).1 |> fun ⟨u, _, hu⟩ => ⟨u, hu⟩
  choose uFn hu using hpk
  have hR : ∀ i : Fin entries.length, ∃ R,
      F.encode d R = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1 := by
    intro i
    have hver := (hcanon i).2
    rw [← hu i] at hver
    exact F.toPrimeOrderGroupFamily.schnorrSigVerifyBits_commitment_mem_range d (uFn i)
      entries[i].msg ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1
      ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2 cs[i.cast hcs.symm] hver
  choose RFn hR using hR
  rw [F.batchSchnorrCheck_iff_batchVerifySchnorr d entries cs ws hcs hws uFn RFn hu hR]
  refine batchVerifySchnorr_of_forall_valid (F.generator d) (fun i => ?_) _
  rw [F.decodeSchnorrEntry_valid_iff d (uFn i) (RFn i) entries[i].msg _ _]
  rw [hu i, hR i]
  exact (hcanon i).2

/-- Conditioned soundness for `batchVerifySchnorrWordSmall` given any already-resolved challenge
list `cs : List (List Bool)` of length `entries.length`: if either some entry has a non-canonical
encoding (`¬ F.isElem`) or fails `schnorrSigVerifyBits` against `cs`, then sampling `ℓ`-bit
weights in `batchSchnorrCheck` passes with probability at most `(2 ^ ℓ : ℝ≥0∞)⁻¹` when
`2 ^ ℓ ≤ F.order d`. -/
theorem eval_batchSchnorrCheck_small_le_inv (d : F.Desc) {ℓ : ℕ}
    (hL : 2 ^ ℓ ≤ F.order d)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool))
    (hcs : cs.length = entries.length)
    (hbad : ∃ i : Fin entries.length,
      F.isElem (d, entries[i].pk) = false ∨
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = false ∨
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) :
    ((ProbComp.eval (OracleComp.replicate entries.length (BitString.sampleList ℓ))).map
      fun wsBits => F.batchSchnorrCheck d entries cs (wsBits.map ofBits)) true ≤
      (2 ^ ℓ : ℝ≥0∞)⁻¹ := by
  by_cases hcan : ∀ i : Fin entries.length,
      F.isElem (d, entries[i].pk) = true ∧
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = true
  · have hpk : ∀ i : Fin entries.length, ∃ u, F.encode d u = entries[i].pk := fun i =>
      let ⟨u, _, hu⟩ := F.exists_decode_eq_some_of_isElem (hcan i).1; ⟨u, hu⟩
    have hR : ∀ i : Fin entries.length, ∃ R,
        F.encode d R = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1 := fun i =>
      let ⟨R, _, hR⟩ := F.exists_decode_eq_some_of_isElem (hcan i).2; ⟨R, hR⟩
    choose uFn hu using hpk
    choose RFn hR using hR
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ two_ne_zero⟩
    let equivW : (Fin entries.length → BitString ℓ) ≃ (Fin entries.length → Fin (2 ^ ℓ)) :=
      Equiv.piCongrRight fun _ => BitString.equivFin ℓ
    rw [ProbComp.eval_replicate_sampleList, PMF.map_comp,
      ← PMF.uniformOfFintype_map_equiv equivW.symm, PMF.map_comp]
    have hcongr : (((fun wsBits => F.batchSchnorrCheck d entries cs (wsBits.map ofBits)) ∘
        (fun words => List.map List.ofFn (List.ofFn words))) ∘ (equivW.symm :
          (Fin entries.length → Fin (2 ^ ℓ)) → Fin entries.length → BitString ℓ)) =
        fun s => decide (batchVerifySchnorrSmall (F.generator d) s
          (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
            ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2)) := by
      funext s
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Function.comp_apply]
      have hmap : (List.map List.ofFn (List.ofFn (equivW.symm s))).map ofBits =
          List.ofFn fun i => (s i).val := by
        apply List.ext_getElem (by simp)
        intro j hj _
        simp [equivW, ofBits_ofFn]
      rw [hmap]
      exact F.batchSchnorrCheck_iff_batchVerifySchnorrSmall d entries cs s hcs uFn RFn hu hR
    rw [hcongr]
    obtain ⟨i, hi⟩ := hbad
    have hinv : ¬ (F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
        ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2).valid (F.generator d) := by
      rcases hi with h1 | h2 | h3
      · simp only [Fin.getElem_fin] at h1
        exact absurd (hcan i).1 (by simp [h1])
      · simp only [Fin.getElem_fin] at h2
        exact absurd (hcan i).2 (by simp [h2])
      · rw [F.decodeSchnorrEntry_valid_iff, hu i, hR i]
        simpa [Prod.mk.eta] using Bool.eq_false_iff.mp h3
    exact (eval_batchVerifySchnorrSmall_le_inv hL (F.generator d)
      (entries := fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
        ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2) ⟨i, hinv⟩).trans_eq
      (by push_cast; rfl)
  · have hfalse : ∀ wsBits : List (List Bool),
        F.batchSchnorrCheck d entries cs (wsBits.map ofBits) = false := by
      intro wsBits
      by_contra htrue
      have ht := Bool.eq_true_of_not_eq_false htrue
      simp only [batchSchnorrCheck, Bool.and_eq_true, list_all_iff_fin] at ht
      exact hcan fun i => by
        have hci := ht.1.2 i
        simp only [Fin.getElem_fin] at hci
        exact hci
    rw [PMF.map_apply]
    simp [hfalse]

/-- Conditioned soundness for `batchVerifySchnorrWord` given any already-resolved challenge list
`cs : List (List Bool)` of length `entries.length`: if any entry has a non-canonical encoding or
fails `schnorrSigVerifyBits`, sampling `sampleExp n d` weights passes with probability at most
`(F.order d : ℝ≥0∞)⁻¹ + entries.length / 2 ^ n`. -/
theorem eval_batchSchnorrCheck_sampleExp_le_inv_q (n : ℕ) (d : F.Desc)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool))
    (hcs : cs.length = entries.length)
    (hbad : ∃ i : Fin entries.length,
      F.isElem (d, entries[i].pk) = false ∨
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = false ∨
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) :
    ((ProbComp.eval (OracleComp.replicate entries.length (F.sampleExp n d))).map
      fun ws => F.batchSchnorrCheck d entries cs ws) true ≤
      (F.order d : ℝ≥0∞)⁻¹ + (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  by_cases hcan : ∀ i : Fin entries.length,
      F.isElem (d, entries[i].pk) = true ∧
      F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) = true
  · have hpk : ∀ i : Fin entries.length, ∃ u, F.encode d u = entries[i].pk := fun i =>
      let ⟨u, _, hu⟩ := F.exists_decode_eq_some_of_isElem (hcan i).1; ⟨u, hu⟩
    have hR : ∀ i : Fin entries.length, ∃ R,
        F.encode d R = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1 := fun i =>
      let ⟨R, _, hR⟩ := F.exists_decode_eq_some_of_isElem (hcan i).2; ⟨R, hR⟩
    choose uFn hu using hpk
    choose RFn hR using hR
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let pred : (Fin entries.length → ZMod (F.order d)) → Bool := fun s =>
      decide (batchVerifySchnorr (F.generator d) s
        (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
          ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2))
    have hreal : (ProbComp.eval (OracleComp.replicate entries.length (F.sampleExp n d))).map
        (fun ws => F.batchSchnorrCheck d entries cs ws) =
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) entries.length).bind fun a =>
          PMF.pure (pred fun i => (a i : ZMod (F.order d))) := by
      rw [ProbComp.eval_replicate_iid, PMF.map_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun a _ => congrArg PMF.pure ?_
      change F.batchSchnorrCheck d entries cs (List.ofFn a) = pred fun i => (a i : ZMod (F.order d))
      rw [Bool.eq_iff_iff]
      have hlen : (List.ofFn a).length = entries.length := by simp
      rw [F.batchSchnorrCheck_iff_batchVerifySchnorr d entries cs (List.ofFn a) hcs hlen uFn RFn
        hu hR]
      simp [pred]
    rw [hreal]
    obtain ⟨i, hi⟩ := hbad
    have hinv : ¬ (F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
        ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2).valid (F.generator d) := by
      rcases hi with h1 | h2 | h3
      · simp only [Fin.getElem_fin] at h1
        exact absurd (hcan i).1 (by simp [h1])
      · simp only [Fin.getElem_fin] at h2
        exact absurd (hcan i).2 (by simp [h2])
      · rw [F.decodeSchnorrEntry_valid_iff, hu i, hR i]
        simpa [Prod.mk.eta] using Bool.eq_false_iff.mp h3
    exact iid_sampleExp_prob_le_of_uniform F.toPrimeOrderGroupFamily n d entries.length pred
      (eval_batchVerifySchnorr_le_inv_q (F.generator d) ⟨i, hinv⟩)
  · have hfalse : ∀ ws : List ℕ, F.batchSchnorrCheck d entries cs ws = false := by
      intro ws
      by_contra htrue
      have ht := Bool.eq_true_of_not_eq_false htrue
      simp only [batchSchnorrCheck, Bool.and_eq_true, list_all_iff_fin] at ht
      exact hcan fun i => by
        have hci := ht.1.2 i
        simp only [Fin.getElem_fin] at hci
        exact hci
    rw [PMF.map_apply]
    simp [hfalse]

end DecodablePrimeOrderGroupFamily

/-! ### 2. Word-level shared-PK BLS batch pairing verification (`DecodablePairingGroupFamily`) -/

namespace DecodablePairingGroupFamily

variable (P : DecodablePairingGroupFamily)

/-- Accumulated weighted signature sum `∑ s_i • σ_i` in `G₀`, skipping non-canonical entries so the
invariant `acc ∈ Set.range (P.G₀.encode d)` holds unconditionally. -/
def batchBLSAggSig (d : P.G₀.Desc) (items : List (WordBLSBatchEntry × ℕ)) : List Bool :=
  items.foldl (fun acc item =>
    if P.isElem₀ (d, item.1.sig) then P.G₀.add (d, acc, P.G₀.smul (d, item.2, item.1.sig))
    else acc) (P.G₀.encode d 0)

/-- Accumulated weighted message-hash sum `∑ s_i • H(m_i)` in `G₀`, skipping non-canonical entries
so the invariant `acc ∈ Set.range (P.G₀.encode d)` holds unconditionally. -/
def batchBLSAggHash (d : P.G₀.Desc) (items : List (List Bool × ℕ)) : List Bool :=
  items.foldl (fun acc item =>
    if P.isElem₀ (d, item.1) then P.G₀.add (d, acc, P.G₀.smul (d, item.2, item.1))
    else acc) (P.G₀.encode d 0)

/-- Deterministic shared-public-key BLS batch pairing check (`2` pairings total): verifies
length alignment, canonical `G₀` membership on every signature and hash digest, and
`e(∑ s_i • σ_i, g₁) = e(∑ s_i • H(m_i), pk)`. -/
def batchBLSCheckShared (d : P.G₀.Desc) (pk : List Bool) (entries : List WordBLSBatchEntry)
    (hs : List (List Bool)) (ws : List ℕ) : Bool :=
  decide (hs.length = entries.length) && decide (ws.length = entries.length) &&
    entries.all (fun e => P.isElem₀ (d, e.sig)) &&
    hs.all (fun h => P.isElem₀ (d, h)) &&
    (P.pairEncoded (d, P.batchBLSAggSig d (entries.zip ws), P.G₁.encode d (P.G₁.generator d)) ==
      P.pairEncoded (d, P.batchBLSAggHash d (hs.zip ws), pk))

/-- Encoding of `(d, pk, entries, hs, ws)` passed to `batchBLSCheckShared`. -/
abbrev encBLSCheckInput :
    (P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd (encList encWordBLSBatchEntry)
    (encProd (encList encBits) (encList encNat))))

private theorem computableInPolyTime_batchBLSAgg {Item : Type} (encItem : Item ↪ List Bool)
    (proj : Item → List Bool)
    (hproj : ComputableInPolyTime proj encItem encBits) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List (Item × ℕ) =>
        p.2.foldl (fun acc item =>
          if P.isElem₀ (p.1, proj item.1) then
            P.G₀.add (p.1, acc, P.G₀.smul (p.1, item.2, proj item.1))
          else acc) (P.G₀.encode p.1 0))
      (encProd P.G₀.encDesc (encList (encProd encItem encNat))) encBits := by
  obtain ⟨c, k, hck⟩ := P.G₀.exists_length_encode_le
  let EIn := encProd P.G₀.encDesc (encList (encProd encItem encNat))
  have hsz : PolyBounded (fun x : P.G₀.Desc × List (Item × ℕ) => (EIn x).length)
      (fun x => c * ((EIn x).length + 1) ^ k + 1) :=
    ((PolyBounded.const c).mul ((PolyBounded.self.add (.const 1)).pow k)).add (.const 1)
  let EStep := encProd (encProd P.G₀.encDesc encBits) (encProd encItem encNat)
  have hstep : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × (Item × ℕ) =>
      if P.isElem₀ (q.1.1, proj q.2.1) then
        P.G₀.add (q.1.1, q.1.2, P.G₀.smul (q.1.1, q.2.2, proj q.2.1))
      else q.1.2)
      EStep encBits := by
    have hdStep : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × (Item × ℕ) => q.1.1)
        EStep P.G₀.encDesc := by polytime
    have haccStep : ComputableInPolyTime
        (fun q : (P.G₀.Desc × List Bool) × (Item × ℕ) => q.1.2) EStep encBits := by polytime
    have hsStep : ComputableInPolyTime
        (fun q : (P.G₀.Desc × List Bool) × (Item × ℕ) => q.2.2) EStep encNat := by polytime
    have hpr : ComputableInPolyTime
        (fun q : (P.G₀.Desc × List Bool) × (Item × ℕ) => proj q.2.1) EStep encBits :=
      hproj.comp (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.snd _ _))
    have hcond : ComputableInPolyTime
        (fun q : (P.G₀.Desc × List Bool) × (Item × ℕ) => P.isElem₀ (q.1.1, proj q.2.1)) EStep
        encBool :=
      P.computableInPolyTime_isElem₀_app hdStep hpr
    have hthen : ComputableInPolyTime
        (fun q : (P.G₀.Desc × List Bool) × (Item × ℕ) =>
          P.G₀.add (q.1.1, q.1.2, P.G₀.smul (q.1.1, q.2.2, proj q.2.1))) EStep encBits :=
      P.G₀.computableInPolyTime_add.comp (hdStep.prod (haccStep.prod
        (P.G₀.computableInPolyTime_smul.comp (hdStep.prod (hsStep.prod hpr)))))
    exact hcond.ite hthen haccStep
  refine ComputableInPolyTime.foldlWith_inv (encIn := EIn) (encA := encProd encItem encNat)
    (encP := P.G₀.encDesc) (par := Prod.fst) (list := Prod.snd)
    (init := fun p => P.G₀.encode p.1 0)
    (step := fun d acc item =>
      if P.isElem₀ (d, proj item.1) then
        P.G₀.add (d, acc, P.G₀.smul (d, item.2, proj item.1))
      else acc)
    (ComputableInPolyTime.fst P.G₀.encDesc (encList (encProd encItem encNat)))
    (ComputableInPolyTime.snd P.G₀.encDesc (encList (encProd encItem encNat)))
    (P.G₀.computableInPolyTime_encode_zero
      (ComputableInPolyTime.fst P.G₀.encDesc (encList (encProd encItem encNat)))) hstep
    (fun p acc => acc ∈ Set.range (P.G₀.encode p.1)) (fun _ => ⟨0, rfl⟩) ?_ hsz ?_
  · intro p acc item _ ⟨x, hx⟩
    by_cases hc : P.isElem₀ (p.1, proj item.1) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨(y : P.G₀.Carrier p.1), _, hy⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hc
      change P.G₀.encode p.1 y = proj item.1 at hy
      rw [← hx, ← hy, P.G₀.smul_encode, P.G₀.add_encode]
      exact ⟨_, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨x, hx⟩
  · intro p acc ⟨x, hx⟩
    rw [← hx, encBits_apply]
    have hdesc : (P.G₀.encDesc p.1).length ≤ (EIn p).length := by
      change (P.G₀.encDesc p.1).length ≤
        (encProd P.G₀.encDesc (encList (encProd encItem encNat)) p).length
      rw [length_encProd]
      omega
    exact (hck p.1 x).trans (Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.add_le_add_right hdesc 1) k)) (Nat.le_succ _))

/-- `batchBLSCheckShared` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_batchBLSCheckShared :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        P.batchBLSCheckShared p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      P.encBLSCheckInput encBool := by
  let E := P.encBLSCheckInput
  have hd : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ => p.1)
      E P.G₀.encDesc := by polytime
  have hpk : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.1) E encBits := by polytime
  have hentries : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.2.1) E (encList encWordBLSBatchEntry) := by polytime
  have hhs : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.2.2.1) E (encList encBits) := by polytime
  have hws : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.2.2.2) E (encList encNat) := by polytime
  have hlen1 : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        decide (p.2.2.2.1.length = p.2.2.1.length)) E encBool :=
    ComputableInPolyTime.unary_decide_eq ((ComputableInPolyTime.length_list encBits).comp hhs)
      ((ComputableInPolyTime.length_list encWordBLSBatchEntry).comp hentries)
  have hlen2 : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        decide (p.2.2.2.2.length = p.2.2.1.length)) E encBool :=
    ComputableInPolyTime.unary_decide_eq ((ComputableInPolyTime.length_list encNat).comp hws)
      ((ComputableInPolyTime.length_list encWordBLSBatchEntry).comp hentries)
  have hsigField : ComputableInPolyTime (fun p : P.G₀.Desc × WordBLSBatchEntry => p.2.sig)
      (encProd P.G₀.encDesc encWordBLSBatchEntry) encBits := by polytime
  have hallE : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.2.1.all (fun e => P.isElem₀ (p.1, e.sig))) E encBool :=
    ComputableInPolyTime.allWith
      (P.computableInPolyTime_isElem₀_app (.fst _ _) hsigField) hd hentries
  have hallH : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.2.2.1.all (fun h => P.isElem₀ (p.1, h))) E encBool :=
    ComputableInPolyTime.allWith
      (P.computableInPolyTime_isElem₀_app (.fst _ _) (.snd _ _)) hd hhs
  have hsigAgg : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        P.batchBLSAggSig p.1 (p.2.2.1.zip p.2.2.2.2)) E encBits :=
    (P.computableInPolyTime_batchBLSAgg encWordBLSBatchEntry WordBLSBatchEntry.sig
      (by polytime)).comp
      (hd.prod ((ComputableInPolyTime.zip encWordBLSBatchEntry encNat).comp (hentries.prod hws)))
  have hhashAgg : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        P.batchBLSAggHash p.1 (p.2.2.2.1.zip p.2.2.2.2)) E encBits :=
    (P.computableInPolyTime_batchBLSAgg encBits id (by polytime)).comp
      (hd.prod ((ComputableInPolyTime.zip encBits encNat).comp (hhs.prod hws)))
  have hlhs := P.toPairingGroupFamily.computableInPolyTime_pairEncoded.comp
    (hd.prod (hsigAgg.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have hrhs := P.toPairingGroupFamily.computableInPolyTime_pairEncoded.comp
    (hd.prod (hhashAgg.prod hpk))
  have heq := hlhs.beq hrhs
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlen1 hlen2) hallE) hallH)
    heq

/-- Word-level shared-public-key BLS batch pairing verification: queries the shared random oracle
at `e.msg` for each entry (`limit` digest bits), samples independent `P.G₀.sampleExp n d` weights,
and executes the `2`-pairing `batchBLSCheckShared` test. -/
noncomputable def batchVerifyBLSWordShared (n : ℕ) (d : P.G₀.Desc) (limit : ℕ) (pk : List Bool)
    (entries : List WordBLSBatchEntry) : WordOracleComp Unit Bool := do
  let hs ← entries.mapM fun e => List.take limit <$> ProbOracleComp.query ((), e.msg)
  let ws ← ProbOracleComp.sample (OracleComp.replicate entries.length (P.G₀.sampleExp n d))
  return P.batchBLSCheckShared d pk entries hs ws

/-- Encoding of `(n, d, limit, pk, entries)` passed to `batchVerifyBLSWordShared`. -/
abbrev encBLSWordInput :
    (ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encUnary
    (encProd encBits (encList encWordBLSBatchEntry))))

private noncomputable def sampleBLSBatchWeights (P : DecodablePairingGroupFamily)
    (p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) : ProbComp (List ℕ) :=
  OracleComp.replicate p.2.2.2.2.length (P.G₀.sampleExp p.1 p.2.1)

/-- `batchVerifyBLSWordShared` is uniformly strict oracle-PPT in `(unary n, d, unary limit, pk,
entries)`. -/
theorem isOraclePPTOn_batchVerifyBLSWordShared :
    IsOraclePPTOn P.encBLSWordInput encBool
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry =>
        P.batchVerifyBLSWordShared p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let E := P.encBLSWordInput
  have hn : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry => p.1)
      E encUnary := by fun_prop
  have hd0 : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry => p.2.1)
      E P.G₀.encDesc := by fun_prop
  have hlimit : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry => p.2.2.1)
      E encUnary := by fun_prop
  have hentries : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry => p.2.2.2.2)
      E (encList encWordBLSBatchEntry) := by fun_prop
  have hkeys : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry =>
        p.2.2.2.2.map WordBLSBatchEntry.msg) E (encList encBits) := by fun_prop
  have hq : IsOraclePPTOn E (encList encBits)
      (fun p => (p.2.2.2.2.map WordBLSBatchEntry.msg).mapM
        fun x => List.take p.2.2.1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.mapM_query_take () hkeys hlimit
  have hs0 : IsPPTOn E (encList encNat) (fun p => sampleBLSBatchWeights P p) :=
    IsPPTOn.replicate (P.G₀.isPPTOn_sampleExp hn hd0)
      ((ComputableInPolyTime.length_list encWordBLSBatchEntry).comp hentries)
  have hs : IsOraclePPTOn (encProd E (encList encBits)) (encList encNat)
      (fun p => ProbOracleComp.sample (sampleBLSBatchWeights P p.1)) :=
    (hs0.preprocess (.fst _ _)).isOraclePPTOn (Operation := Unit)
  let EMid := encProd (encProd E (encList encBits)) (encList encNat)
  have hcheck : ComputableInPolyTime
      (fun q : ((ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ×
          List (List Bool)) × List ℕ =>
        P.batchBLSCheckShared q.1.1.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2 q.2) EMid encBool := by
    have hd : ComputableInPolyTime
        (fun q : ((ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ×
            List (List Bool)) × List ℕ => q.1.1.2.1) EMid P.G₀.encDesc := by fun_prop
    have hpk : ComputableInPolyTime
        (fun q : ((ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ×
            List (List Bool)) × List ℕ => q.1.1.2.2.2.1) EMid encBits := by fun_prop
    have he : ComputableInPolyTime
        (fun q : ((ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ×
            List (List Bool)) × List ℕ => q.1.1.2.2.2.2) EMid
        (encList encWordBLSBatchEntry) := by fun_prop
    have hh : ComputableInPolyTime
        (fun q : ((ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ×
            List (List Bool)) × List ℕ => q.1.2) EMid (encList encBits) := by fun_prop
    have hw : ComputableInPolyTime
        (fun q : ((ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ×
            List (List Bool)) × List ℕ => q.2) EMid (encList encNat) := by fun_prop
    exact P.computableInPolyTime_batchBLSCheckShared.comp
      (hd.prod (hpk.prod (he.prod (hh.prod hw))))
  have hs2 : IsOraclePPTOn (encProd E (encList encBits)) encBool
      (fun pair : (ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) × List (List Bool) => do
        let ws ← ProbOracleComp.sample (sampleBLSBatchWeights P pair.1)
        return P.batchBLSCheckShared pair.1.2.1 pair.1.2.2.2.1 pair.1.2.2.2.2 pair.2 ws) :=
    hs.bind_with (second := fun pair ws =>
      pure (P.batchBLSCheckShared pair.1.2.1 pair.1.2.2.2.1 pair.1.2.2.2.2 pair.2 ws))
      hcheck.isOraclePPTOn
  refine ((hq.bind_with (second := fun p hs' => do
    let ws ← ProbOracleComp.sample (sampleBLSBatchWeights P p)
    return P.batchBLSCheckShared p.2.1 p.2.2.2.1 p.2.2.2.2 hs' ws) hs2).congr
      fun p State oracle s => ?_)
  simp only [batchVerifyBLSWordShared, sampleBLSBatchWeights, List.mapM_map,
    Function.comp_def]

/-- **Bridge to `Protocols.BatchVerify.batchVerifyPairingShared`**: under canonical public key
`P.G₁.encode d u`, canonical `G₀` signatures, and canonical `G₀` hash digests,
`batchBLSCheckShared` agrees iff `batchVerifyPairingShared` holds. -/
theorem batchBLSCheckShared_iff_batchVerifyPairingShared (d : P.G₀.Desc) (u : P.G₁.Carrier d)
    (entries : List WordBLSBatchEntry) (hs : List (List Bool)) (ws : List ℕ)
    (hhs : hs.length = entries.length) (hws : ws.length = entries.length)
    (σFn hFn : Fin entries.length → P.G₀.Carrier d)
    (hσ : ∀ i : Fin entries.length, P.G₀.encode d (σFn i) = entries[i].sig)
    (hh : ∀ i : Fin entries.length, P.G₀.encode d (hFn i) = hs[i.cast hhs.symm]) :
    P.batchBLSCheckShared d (P.G₁.encode d u) entries hs ws = true ↔
      batchVerifyPairingShared (P.pair d) (P.G₁.generator d) u
        (fun i => (ws[i.cast hws.symm] : ZMod (P.G₀.order d))) σFn hFn := by
  have hallE : entries.all (fun e => P.isElem₀ (d, e.sig)) = true :=
    (list_all_iff_fin _ entries).mpr fun i => by
      rw [← hσ i]; exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (σFn i)
  have hallH : hs.all (fun h => P.isElem₀ (d, h)) = true :=
    (list_all_iff_fin _ hs).mpr fun i => by
      have hi : i.val < entries.length := hhs ▸ i.isLt
      have hhi := hh ⟨i.val, hi⟩
      simp only [Fin.getElem_fin, Fin.val_cast] at hhi
      simp only [Fin.getElem_fin]
      rw [← hhi]
      exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (hFn ⟨i.val, hi⟩)
  have hcondS : ∀ item ∈ entries.zip ws, P.isElem₀ (d, item.1.sig) = true := fun item hmem =>
    (List.all_eq_true.mp hallE) item.1 (List.of_mem_zip hmem).1
  have hcondH : ∀ item ∈ hs.zip ws, P.isElem₀ (d, item.1) = true := fun item hmem =>
    (List.all_eq_true.mp hallH) item.1 (List.of_mem_zip hmem).1
  have hsStep : ∀ (x : P.G₀.Carrier d) (item : WordBLSBatchEntry × ℕ),
      P.isElem₀ (d, item.1.sig) = true →
      (if P.isElem₀ (d, item.1.sig) then
        P.G₀.add (d, P.G₀.encode d x, P.G₀.smul (d, item.2, item.1.sig))
      else P.G₀.encode d x) =
      P.G₀.encode d (x + (item.2 : ZMod (P.G₀.order d)) • (P.decode₀ d item.1.sig).getD 0) := by
    intro x item hc
    obtain ⟨(σ : P.G₀.Carrier d), hσdec, hσenc⟩ :=
      P.toDecodableG₀.exists_decode_eq_some_of_isElem hc
    change P.decode₀ d item.1.sig = some σ at hσdec
    change P.G₀.encode d σ = item.1.sig at hσenc
    simp only [hc, ↓reduceIte]
    have hsm : P.G₀.smul (d, item.2, item.1.sig) =
        P.G₀.encode d ((item.2 : ZMod (P.G₀.order d)) • σ) := by
      rw [← hσenc, P.G₀.smul_encode]
    rw [hsm, P.G₀.add_encode, hσdec]
    rfl
  have hhStep : ∀ (x : P.G₀.Carrier d) (item : List Bool × ℕ), P.isElem₀ (d, item.1) = true →
      (if P.isElem₀ (d, item.1) then
        P.G₀.add (d, P.G₀.encode d x, P.G₀.smul (d, item.2, item.1))
      else P.G₀.encode d x) =
      P.G₀.encode d (x + (item.2 : ZMod (P.G₀.order d)) • (P.decode₀ d item.1).getD 0) := by
    intro x item hc
    obtain ⟨(h : P.G₀.Carrier d), hhdec, hhenc⟩ :=
      P.toDecodableG₀.exists_decode_eq_some_of_isElem hc
    change P.decode₀ d item.1 = some h at hhdec
    change P.G₀.encode d h = item.1 at hhenc
    simp only [hc, ↓reduceIte]
    have hsm : P.G₀.smul (d, item.2, item.1) =
        P.G₀.encode d ((item.2 : ZMod (P.G₀.order d)) • h) := by
      rw [← hhenc, P.G₀.smul_encode]
    rw [hsm, P.G₀.add_encode, hhdec]
    rfl
  have hsigAgg : P.batchBLSAggSig d (entries.zip ws) =
      P.G₀.encode d
        (∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (P.G₀.order d)) • σFn i) := by
    have hlen : (entries.zip ws).length = entries.length := by simp [hws]
    rw [batchBLSAggSig, foldl_encode_add P.G₀ d (fun item => P.isElem₀ (d, item.1.sig))
      (fun item => (item.2 : ZMod (P.G₀.order d)) • (P.decode₀ d item.1.sig).getD 0)
      _ hsStep (entries.zip ws) hcondS 0, zero_add]
    congr 1
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
    have hi : i.val < entries.length := hlen ▸ i.isLt
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, Fin.getElem_fin,
      List.getElem_zip]
    have hσi := hσ ⟨i.val, hi⟩
    simp only [Fin.getElem_fin] at hσi
    rw [← hσi, P.decode₀_encode]
    rfl
  have hhashAgg : P.batchBLSAggHash d (hs.zip ws) =
      P.G₀.encode d
        (∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (P.G₀.order d)) • hFn i) := by
    have hlen : (hs.zip ws).length = entries.length := by simp [hhs, hws]
    rw [batchBLSAggHash, foldl_encode_add P.G₀ d (fun item => P.isElem₀ (d, item.1))
      (fun item => (item.2 : ZMod (P.G₀.order d)) • (P.decode₀ d item.1).getD 0)
      _ hhStep (hs.zip ws) hcondH 0, zero_add]
    congr 1
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
    have hi : i.val < entries.length := hlen ▸ i.isLt
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, Fin.getElem_fin,
      List.getElem_zip]
    have hhi := hh ⟨i.val, hi⟩
    simp only [Fin.getElem_fin, Fin.val_cast] at hhi
    rw [← hhi, P.decode₀_encode]
    rfl
  simp only [batchBLSCheckShared, hhs, decide_true, hws, hallE, hallH, Bool.and_true]
  change (P.pairEncoded (d, P.batchBLSAggSig d (entries.zip ws),
      P.G₁.encode d (P.G₁.generator d)) ==
    P.pairEncoded (d, P.batchBLSAggHash d (hs.zip ws), P.G₁.encode d u)) = true ↔ _
  rw [hsigAgg, hhashAgg, P.pairEncoded_encode, P.pairEncoded_encode]
  exact beq_iff_eq.trans (P.GT.encode_injective d).eq_iff

/-- Completeness of `batchBLSCheckShared`: every canonical list of `WordBLSBatchEntry` passes when
all entries individually verify under canonical `G₀` hash digests. -/
theorem batchBLSCheckShared_of_forall_verify (d : P.G₀.Desc) (u : P.G₁.Carrier d)
    (entries : List WordBLSBatchEntry) (hFn : Fin entries.length → P.G₀.Carrier d)
    (ws : List ℕ) (hws : ws.length = entries.length)
    (hvalid : ∀ i : Fin entries.length,
      P.isElem₀ (d, entries[i].sig) = true ∧
      P.pairEncoded (d, P.G₀.encode d (hFn i), P.G₁.encode d u) =
        P.pairEncoded (d, entries[i].sig, P.G₁.encode d (P.G₁.generator d))) :
    P.batchBLSCheckShared d (P.G₁.encode d u) entries
        (List.ofFn fun i => P.G₀.encode d (hFn i)) ws = true := by
  let hs := List.ofFn fun i => P.G₀.encode d (hFn i)
  have hhs : hs.length = entries.length := by simp [hs]
  have hσ : ∀ i : Fin entries.length, ∃ σ, P.G₀.encode d σ = entries[i].sig := fun i =>
    let ⟨σ, _, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem (hvalid i).1; ⟨σ, hσ⟩
  choose σFn hσ using hσ
  have hh : ∀ i : Fin entries.length, P.G₀.encode d (hFn i) = hs[i.cast hhs.symm] := fun i => by
    simp [hs]
  rw [P.batchBLSCheckShared_iff_batchVerifyPairingShared d u entries hs ws hhs hws σFn hFn hσ hh]
  refine batchVerifyPairingShared_of_forall_valid (P.pair d) (P.G₁.generator d) u (fun i => ?_) _
  have hv := (hvalid i).2
  rw [← hσ i, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hv
  exact hv.symm

/-- Conditioned soundness for `batchVerifyBLSWordShared` given canonical public key
`P.G₁.encode d u` and canonical `G₀` hash digests `hFn : Fin entries.length → P.G₀.Carrier d`: if
any entry fails canonical `G₀` membership or individual pairing verification, sampling
`P.G₀.sampleExp n d` weights passes `batchBLSCheckShared` with probability at most
`(P.G₀.order d : ℝ≥0∞)⁻¹ + entries.length / 2 ^ n`. -/
theorem eval_batchBLSCheckShared_le_inv_q (n : ℕ) (d : P.G₀.Desc) (u : P.G₁.Carrier d)
    (entries : List WordBLSBatchEntry) (hFn : Fin entries.length → P.G₀.Carrier d)
    (hbad : ∃ i : Fin entries.length,
      P.isElem₀ (d, entries[i].sig) = false ∨
      P.pairEncoded (d, P.G₀.encode d (hFn i), P.G₁.encode d u) ≠
        P.pairEncoded (d, entries[i].sig, P.G₁.encode d (P.G₁.generator d))) :
    ((ProbComp.eval (OracleComp.replicate entries.length (P.G₀.sampleExp n d))).map
      fun ws => P.batchBLSCheckShared d (P.G₁.encode d u) entries
        (List.ofFn fun i => P.G₀.encode d (hFn i)) ws) true ≤
      (P.G₀.order d : ℝ≥0∞)⁻¹ + (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let hs := List.ofFn fun i => P.G₀.encode d (hFn i)
  have hhs : hs.length = entries.length := by simp [hs]
  by_cases hcan : ∀ i : Fin entries.length, P.isElem₀ (d, entries[i].sig) = true
  · have hσ : ∀ i : Fin entries.length, ∃ σ, P.G₀.encode d σ = entries[i].sig := fun i =>
      let ⟨σ, _, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem (hcan i); ⟨σ, hσ⟩
    choose σFn hσ using hσ
    have hh : ∀ i : Fin entries.length, P.G₀.encode d (hFn i) = hs[i.cast hhs.symm] := fun i => by
      simp [hs]
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let pred : (Fin entries.length → ZMod (P.G₀.order d)) → Bool := fun s =>
      decide (batchVerifyPairingShared (P.pair d) (P.G₁.generator d) u s σFn hFn)
    have hreal : (ProbComp.eval (OracleComp.replicate entries.length (P.G₀.sampleExp n d))).map
        (fun ws => P.batchBLSCheckShared d (P.G₁.encode d u) entries hs ws) =
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) entries.length).bind fun a =>
          PMF.pure (pred fun i => (a i : ZMod (P.G₀.order d))) := by
      rw [ProbComp.eval_replicate_iid, PMF.map_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun a _ => congrArg PMF.pure ?_
      change P.batchBLSCheckShared d (P.G₁.encode d u) entries hs (List.ofFn a) =
        pred fun i => (a i : ZMod (P.G₀.order d))
      rw [Bool.eq_iff_iff]
      have hlen : (List.ofFn a).length = entries.length := by simp
      rw [P.batchBLSCheckShared_iff_batchVerifyPairingShared d u entries hs (List.ofFn a) hhs hlen
        σFn hFn hσ hh]
      simp [pred]
    rw [hreal]
    obtain ⟨i, hi⟩ := hbad
    have hinv : (P.pair d) (σFn i) (P.G₁.generator d) ≠ (P.pair d) (hFn i) u := by
      rcases hi with h1 | h2
      · simp only [Fin.getElem_fin] at h1
        have hci := hcan i
        simp only [Fin.getElem_fin] at hci
        rw [h1] at hci
        cases hci
      · intro heq
        apply h2
        rw [← hσ i, P.pairEncoded_encode, P.pairEncoded_encode, heq]
    exact iid_sampleExp_prob_le_of_uniform P.G₀ n d entries.length pred
      (eval_batchVerifyPairingShared_le_inv_q (P.pair d) (P.G₁.generator d) u ⟨i, hinv⟩)
  · have hfalse : ∀ ws : List ℕ,
        P.batchBLSCheckShared d (P.G₁.encode d u) entries hs ws = false := by
      intro ws
      by_contra htrue
      have ht := Bool.eq_true_of_not_eq_false htrue
      simp only [batchBLSCheckShared, Bool.and_eq_true, list_all_iff_fin] at ht
      exact hcan fun i => by
        simpa [Fin.getElem_fin] using ht.1.1.2 i
    rw [PMF.map_apply]
    simp [show ∀ a, P.batchBLSCheckShared d (P.G₁.encode d u) entries
      (List.ofFn fun i => P.G₀.encode d (hFn i)) a = false from hfalse]

end DecodablePairingGroupFamily

end Cslib.Crypto
