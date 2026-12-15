/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.GPVIBE.IBEEager
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Computable Bit-Word Reduction and `IsPPT` Realization for `GPVIBE`

Realizes the eager `(m + 1)`-sample Decision-LWE distinguisher `gpvIBELWEAdv` from
`CslibFrontier.Crypto.Computational.GPVIBE.IBEEager` as a uniform strict-PPT `LWE.Distinguisher`
(`gpvWordLWEDistinguisher` and `isPPT_gpvWordLWEDistinguisher`), using:

* binary-word extraction (`gpvLWEExtractA`, `gpvLWEExtractUSlot`, `DualRegev.lweExtractChallenge`),
  direct `mod 2 ^ w` syndrome evaluation (`gpvSyndromeWord`), and framed integer-list preimage
  encoding (`gpvEncodePre`, `gpvVecOfList`);
* a uniform strict-PPT stateful simulator oracle (`gpvWordSimOracle`) verified via `realize_ppt` and
  `IsOraclePPTOn.isPPTOn_runState`;
* exact dyadic target-slot sampling via `ProbComp.sampleDyadicIndex (q₁ κ + 1)` whose abort branch
  returns the fresh challenge bit `bit`, giving the exact scaling identity
  `gpvIBELWEProb_eq_dyadic_mul_advantage`.

This implements the computable word-level LWE distinguisher and PPT reduction half of `#13801`
item 1; concrete `gpvMPTrapdoor` PPT instantiation (`#13801` item 2) remains deferred alongside
`#6861`, `#1213`, and `#640`.

## Main definitions

* `Cslib.Crypto.GPVIBE.encGPVChallenge`: framed `enc_structure` encoding for
  `GPVIBEChallenge (List Bool)`.
* `Cslib.Crypto.GPVIBE.gpvWordToTyped`: untruncated word-stage adapter compiling bit-word `(choose,
  guess)` programs into a typed `GPVIBEAdversary n m w (List Bool)`.
* `Cslib.Crypto.GPVIBE.GPVWordAdversaryFamily`,
  `Cslib.Crypto.GPVIBE.GPVWordAdversaryFamily.IsPPT`: parameter-indexed word-level `GPVIBE`
  adversary family and its uniform strict oracle-PPT predicate.
* `Cslib.Crypto.GPVIBE.gpvEncodeSyndrome`, `Cslib.Crypto.GPVIBE.gpvEncodePre`,
  `Cslib.Crypto.GPVIBE.gpvVecOfList`: canonical binary encodings and zero-padded list decoder.
* `Cslib.Crypto.GPVIBE.gpvWordLWEDistinguisher`: computable `(m + 1)`-sample Decision-LWE
  distinguisher realizing `gpvIBELWEAdv` with dyadic target-slot sampling.

## Main results

* `Cslib.Crypto.GPVIBE.isPPT_gpvWordLWEDistinguisher`: uniform strict-PPT certificate
  (`LWE.Distinguisher.IsPPT`) for `gpvWordLWEDistinguisher`.
* `Cslib.Crypto.GPVIBE.gpvIBELWEProb_eq_dyadic_mul_advantage`: exact dyadic-scaling identity
  relating `gpvIBELWEProb` on `(ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))` to
  `LWE.advantage` of `gpvWordLWEDistinguisher`.
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib.Probability Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Framed encoding of `GPVIBEChallenge (List Bool)` into bit lists via `enc_structure`. -/
enc_structure encGPVChallenge : GPVIBEChallenge (List Bool) where
  idStar : encBits, m₀ : encBool, m₁ : encBool, state : encBits

/-- Untruncated word-stage adapter compiling bit-word `(choose, guess)` programs into a typed
`GPVIBEAdversary n m w (List Bool)`. -/
@[expose] def gpvWordToTyped (n m w : ℕ)
    (encodePre : (Fin m → ℤ) → List Bool)
    (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (choose : List Bool → FunctionOracleComp Bool (GPVIBEChallenge (List Bool)))
    (guess : List Bool → List Bool → FunctionOracleComp Bool Bool) :
    GPVIBEAdversary n m w (List Bool) where
  choose A := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (choose (Cslib.Matrix.toBinary A))
  guess st ct := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (guess st (DualRegev.serializeCiphertext ct))

/-- Parameter-indexed word-level two-stage adaptive ROM adversary for `GPVIBE`. -/
structure GPVWordAdversaryFamily where
  /-- Stage 1: given unary security parameter and binary `A`, query `(Extract, H)` and choose
  `(id*, m₀, m₁, state)`. -/
  choose : ℕ → List Bool → FunctionOracleComp Bool (GPVIBEChallenge (List Bool))
  /-- Stage 2: given unary security parameter, saved state, and serialized ciphertext, query
  `(Extract, H)` and output a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → FunctionOracleComp Bool Bool

/-- Uniform strict oracle PPT admissibility for both stages of a `GPVWordAdversaryFamily`. -/
@[expose] def GPVWordAdversaryFamily.IsPPT (adv : GPVWordAdversaryFamily) : Prop :=
  IsOraclePPT (Operation := Bool) encGPVChallenge adv.choose ∧
    IsOraclePPTOn (Operation := Bool) (encProd encUnary (encProd encBits encBits)) encBool
      (fun x => adv.guess x.1 x.2.1 x.2.2)

/-- Canonical `n * w`-bit row-vector encoding of a digest `u : Fin n → ZMod (2 ^ w)`. -/
@[expose] def gpvEncodeSyndrome (n w : ℕ) (u : Fin n → ZMod (2 ^ w)) : List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => u)

/-- Framed binary integer list encoding of a preimage vector `e : Fin m → ℤ`. -/
@[expose] def gpvEncodePre (m : ℕ) (e : Fin m → ℤ) : List Bool :=
  encList encIntBin (List.ofFn e)

/-- Total decoder from `List ℤ` to `Fin m → ℤ` (zero-padded). -/
@[expose] def gpvVecOfList (m : ℕ) (zs : List ℤ) : Fin m → ℤ :=
  fun i => zs.getD i.val 0

private def gpvLWEExtractA (n m w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range m).flatMap fun i =>
    (List.range n).flatMap fun j =>
      Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord (i + 1) (j + 1))

private def gpvLWEExtractUSlot (n w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range n).flatMap fun j =>
    Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 (j + 1))

private def gpvSyndromeWord (n m w : ℕ) (aWord : List Bool) (zs : List ℤ) : List Bool :=
  (List.range n).flatMap fun j =>
    Cslib.BitString.lowBits w
      (((((List.range m).map fun i =>
          zs.getD i 0 * (Cslib.Matrix.binaryEntry n w aWord i j : ℤ)).sum).emod
        ((2 ^ w : ℕ) : ℤ)).toNat)

private def gpvEncodePreList (m : ℕ) (zs : List ℤ) : List Bool :=
  encList encIntBin ((List.range m).map fun i => zs.getD i 0)

private theorem gpvEncodePreList_eq (m : ℕ) (zs : List ℤ) :
    gpvEncodePreList m zs = gpvEncodePre m (gpvVecOfList m zs) := by
  unfold gpvEncodePreList gpvEncodePre gpvVecOfList
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

private theorem gpvEncodePreList_zero (m : ℕ) :
    gpvEncodePreList m [] = gpvEncodePre m 0 := by
  rw [gpvEncodePreList_eq]
  rfl

private theorem length_gpvSyndromeWord_eq (n m w : ℕ) (aWord : List Bool) (zs : List ℤ) :
    (gpvSyndromeWord n m w aWord zs).length = n * w := by
  unfold gpvSyndromeWord
  rw [List.length_flatMap,
    List.map_congr_left (fun _ _ => Cslib.BitString.length_lowBits _ _),
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

private theorem length_gpvLWEExtractUSlot (n w : ℕ) (lweWord : List Bool) :
    (gpvLWEExtractUSlot n w lweWord).length = n * w := by
  unfold gpvLWEExtractUSlot
  rw [List.length_flatMap,
    List.map_congr_left (fun _ _ => Cslib.BitString.length_lowBits _ _),
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

private theorem gpvLWEExtractA_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) :
    gpvLWEExtractA n m w (Cslib.Matrix.toBinary M) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun i j => M i.succ j.succ) := by
  unfold gpvLWEExtractA
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))))
  rw [← Cslib.BitString.lowBits_mod_two_pow, ← ZMod.val_natCast, ← Fin.val_succ i, ← Fin.val_succ j,
    Cslib.Matrix.binaryEntry_toBinary M i.succ j.succ, Cslib.BitString.lowBits_eq_ofFn]
  rfl

private theorem gpvLWEExtractUSlot_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) :
    gpvLWEExtractUSlot n w (Cslib.Matrix.toBinary M) =
      gpvEncodeSyndrome n w (fun j => M 0 j.succ) := by
  unfold gpvLWEExtractUSlot gpvEncodeSyndrome
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  have h0 := Cslib.Matrix.binaryEntry_toBinary M 0 j.succ
  simp only [Fin.val_zero, Fin.val_succ] at h0
  rw [← Cslib.BitString.lowBits_mod_two_pow, ← ZMod.val_natCast, h0,
    Cslib.BitString.lowBits_eq_ofFn]
  rfl

private theorem gpvSyndromeWord_toBinary {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (zs : List ℤ) :
    gpvSyndromeWord n m w (Cslib.Matrix.toBinary A) zs =
      gpvEncodeSyndrome n w (GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs)) := by
  unfold gpvSyndromeWord gpvEncodeSyndrome
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  have hval :
      (((((List.ofFn fun i : Fin m =>
          zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
            ℤ)).sum).emod ((2 ^ w : ℕ) : ℤ)).toNat : ℕ)) =
        (GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j).val := by
    have hsum :
        ((((List.ofFn fun i : Fin m =>
            zs.getD i.val 0 *
              (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val : ℤ)).sum : ℤ) :
          ZMod (2 ^ w))) = GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j := by
      simp only [List.sum_ofFn, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        Cslib.Matrix.binaryEntry_toBinary, GPVSignature.gpvSyndromeOf,
        DualRegev.castVector, gpvVecOfList, _root_.Matrix.vecMul, dotProduct]
    have hpos : (0 : ℤ) < (2 ^ w : ℕ) := by positivity
    have heq : (((((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum % ((2 ^ w : ℕ) : ℤ)).toNat : ℕ) : ZMod (2 ^ w))) =
        GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j := by
      rw [← hsum, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'),
        ZMod.intCast_mod]
    have hlt : (((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum % ((2 ^ w : ℕ) : ℤ)).toNat) < 2 ^ w := by
      have := Int.emod_lt_of_pos ((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum) hpos
      omega
    change (((((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum % ((2 ^ w : ℕ) : ℤ)).toNat : ℕ))) =
      (GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j).val
    rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval, Cslib.BitString.lowBits_eq_ofFn]
  rfl

private theorem gpvLWEExtractChallenge_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) (msg : Bool) :
    DualRegev.lweExtractChallenge m n w (Cslib.Matrix.toBinary M) msg =
      DualRegev.serializeCiphertext ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w msg⟩ := by
  unfold DualRegev.lweExtractChallenge DualRegev.serializeCiphertext
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  congr 1
  · have h0 := Cslib.Matrix.binaryEntry_toBinary M 0 0
    simp only [Fin.val_zero] at h0
    have hcast :
        (((Cslib.Matrix.binaryEntry (n + 1) w (Cslib.Matrix.toBinary M) 0 0 +
            msg.toNat * 2 ^ (w - 1)) : ℕ) : ZMod (2 ^ w)) =
          M 0 0 + LWE.encodeBit w msg := by
      rw [Nat.cast_add, h0]
      cases msg <;> simp [LWE.encodeBit]
    rw [← ZMod.val_natCast, hcast, Cslib.BitString.lowBits_eq_ofFn]
    rfl
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    have hi := Cslib.Matrix.binaryEntry_toBinary M i.succ 0
    simp only [Fin.val_zero] at hi
    rw [← Cslib.BitString.lowBits_mod_two_pow, ← ZMod.val_natCast, ← Fin.val_succ i, hi,
      Cslib.BitString.lowBits_eq_ofFn]
    rfl

private def gpvTargetSlotNat (q_1 : ℕ) (keys : List (List Bool)) (idStar : List Bool) : ℕ :=
  let rev := keys.reverse
  if rev.idxOf idStar < q_1 ∧ idStar ∈ keys then rev.idxOf idStar else q_1

private theorem gpvTargetSlot_val_eq (q_1 : ℕ) (keys : List (List Bool)) (idStar : List Bool) :
    (gpvTargetSlot q_1 keys idStar).val = gpvTargetSlotNat q_1 keys idStar := by
  have hidx : @List.idxOf (List Bool) instBEqOfDecidableEq idStar keys.reverse =
      keys.reverse.idxOf idStar := by
    simp only [List.idxOf]
    congr 1
    funext x
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [gpvTargetSlot, gpvTargetSlotNat]
  split_ifs <;> first | exact hidx | rfl | (exfalso; simp_all)

private structure GPVWordSimState where
  cache : List (List Bool × (List Bool × Option (List Bool)))
  aborted : Bool

private enc_structure encGPVWordSimState : GPVWordSimState where
  cache : (encMemoCache encBits (encProd encBits (encSilentOption encBits))),
  aborted : encBool

private noncomputable def gpvWordSimOracle (n m w : ℕ) (D : ProbComp (List ℤ))
    (aWord uSlotWord : List Bool) (targetIdx : ℕ) (phase2Target : Option (List Bool))
    (request : Bool × List Bool) (state : GPVWordSimState) :
    ProbComp (List Bool × GPVWordSimState) :=
  phase2Target.elim
    ((state.cache.lookup request.2).elim
      (if state.cache.length = targetIdx then
        pure (if request.1 then uSlotWord else gpvEncodePreList m [],
          ⟨(request.2, (uSlotWord, none)) :: state.cache, state.aborted || !request.1⟩)
      else do
        let zs ← D
        let uWord := gpvSyndromeWord n m w aWord zs
        let eWord := gpvEncodePreList m zs
        pure (if request.1 then uWord else eWord,
          ⟨(request.2, (uWord, some eWord)) :: state.cache, state.aborted⟩))
      fun entry => entry.2.elim
        (pure (if request.1 then entry.1 else gpvEncodePreList m [],
          ⟨state.cache, state.aborted || !request.1⟩))
        (fun eWord => pure (if request.1 then entry.1 else eWord, state)))
    fun idStar =>
      if !request.1 && decide (request.2 = idStar) then
        pure (gpvEncodePreList m [], ⟨state.cache, true⟩)
      else
        (state.cache.lookup request.2).elim
          (do
            let zs ← D
            let uWord := gpvSyndromeWord n m w aWord zs
            let eWord := gpvEncodePreList m zs
            pure (if request.1 then uWord else eWord,
              ⟨(request.2, (uWord, some eWord)) :: state.cache, state.aborted⟩))
          fun entry => entry.2.elim
            (pure (if request.1 then entry.1 else gpvEncodePreList m [],
              ⟨state.cache, state.aborted || !request.1⟩))
            (fun eWord => pure (if request.1 then entry.1 else eWord, state))

section WordPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop]
private theorem computableInPolyTime_gpvLWEExtractA {n m w : α → ℕ} {lweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlwe : ComputableInPolyTime lweWord input encBits) :
    ComputableInPolyTime (fun a => gpvLWEExtractA (n a) (m a) (w a) (lweWord a)) input encBits := by
  realize_ppt [gpvLWEExtractA]

@[fun_prop]
private theorem computableInPolyTime_gpvLWEExtractUSlot {n w : α → ℕ} {lweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlwe : ComputableInPolyTime lweWord input encBits) :
    ComputableInPolyTime (fun a => gpvLWEExtractUSlot (n a) (w a) (lweWord a)) input encBits := by
  realize_ppt [gpvLWEExtractUSlot]

@[fun_prop]
private theorem computableInPolyTime_gpvEncodePreList {m : α → ℕ} {zs : α → List ℤ}
    (hm : ComputableInPolyTime m input encUnary)
    (hzs : ComputableInPolyTime zs input (encList encIntBin)) :
    ComputableInPolyTime (fun a => gpvEncodePreList (m a) (zs a)) input encBits := by
  have hlist : ComputableInPolyTime (fun a => (List.range (m a)).map fun i => (zs a).getD i 0)
      input (encList encIntBin) := by
    refine Turing.MultiTapeTM.ComputableInPolyTime.listTabulate hm ?_
    exact Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  exact hlist.of_enc_eq fun _ => by simp [gpvEncodePreList, encBits_apply]

@[fun_prop]
private theorem computableInPolyTime_gpvSyndromeWord {n m w : α → ℕ} {aWord : α → List Bool}
    {zs : α → List ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (ha : ComputableInPolyTime aWord input encBits)
    (hzs : ComputableInPolyTime zs input (encList encIntBin)) :
    ComputableInPolyTime (fun a => gpvSyndromeWord (n a) (m a) (w a) (aWord a) (zs a))
      input encBits := by
  unfold gpvSyndromeWord
  refine Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hn) ?_
  refine Turing.MultiTapeTM.ComputableInPolyTime.bitsLow (by fun_prop) ?_
  refine Turing.MultiTapeTM.ComputableInPolyTime.intBin_emodNat' ?_
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp (by fun_prop))
  refine Turing.MultiTapeTM.ComputableInPolyTime.intBin_sum.comp ?_
  refine Turing.MultiTapeTM.ComputableInPolyTime.listTabulate (by fun_prop) ?_
  refine Turing.MultiTapeTM.ComputableInPolyTime.intBin_mul'
    (Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0) ?_
  exact Turing.MultiTapeTM.ComputableInPolyTime.intBin_natCast.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.matrixBinaryEntry (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop))

@[fun_prop]
private theorem computableInPolyTime_gpvTargetSlotNat {q_1 : α → ℕ} {keys : α → List (List Bool)}
    {idStar : α → List Bool} (hq : ComputableInPolyTime q_1 input encUnary)
    (hkeys : ComputableInPolyTime keys input (encList encBits))
    (hid : ComputableInPolyTime idStar input encBits) :
    ComputableInPolyTime (fun a => gpvTargetSlotNat (q_1 a) (keys a) (idStar a))
      input encUnary := by
  have hrev : ComputableInPolyTime (fun a => (keys a).reverse) input (encList encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.listReverseWithInput hkeys
  have hidx_find : ComputableInPolyTime
      (fun a => (keys a).reverse.findIdx (fun x => decide (x = idStar a))) input encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.findIdxWithInput hrev
      (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq'
        (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
        (hid.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)))
  have hidx : ComputableInPolyTime (fun a => (keys a).reverse.idxOf (idStar a)) input encUnary :=
    hidx_find.of_enc_eq fun a => congrArg encUnary (by
      simp only [List.idxOf]; congr 1; funext x; by_cases hx : x = idStar a <;> simp [hx])
  have hmem : ComputableInPolyTime (fun a => decide (idStar a ∈ keys a)) input encBool := by
    have hany := Turing.MultiTapeTM.ComputableInPolyTime.anyWithInput
      (test := fun a k => decide (k = idStar a)) hkeys (by fun_prop)
    exact hany.of_enc_eq fun a => congrArg encBool (by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun hm => ⟨idStar a, hm, rfl⟩, fun ⟨_, hm, heq⟩ => heq ▸ hm⟩)
  have hcond : ComputableInPolyTime
      (fun a => decide ((keys a).reverse.idxOf (idStar a) < q_1 a) && decide (idStar a ∈ keys a))
      input encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bool_and'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hidx.prod hq)) hmem
  exact (hcond.ite' hidx hq).of_enc_eq fun a => congrArg encUnary (by
    simp only [gpvTargetSlotNat, Bool.and_eq_true, decide_eq_true_eq])

end WordPolyTime

private structure GPVWordCaller where
  n : ℕ
  m : ℕ
  w : ℕ
  aWord : List Bool
  uSlotWord : List Bool
  targetIdx : ℕ
  phase2Target : Option (List Bool)
  secParam : ℕ

private enc_structure encGPVWordCaller : GPVWordCaller where
  n : encUnary,
  m : encUnary,
  w : encUnary,
  aWord : encBits,
  uSlotWord : encBits,
  targetIdx : encUnary,
  phase2Target : (encSilentOption encBits),
  secParam : encUnary

private theorem isPPTOn_gpvWordSimOracle {D : ℕ → ProbComp (List ℤ)}
    (hD : IsPPTOn encUnary (encList encIntBin) D) :
    IsPPTOn (encHandlerCall encGPVWordCaller encBool encGPVWordSimState)
      (encProd encBits encGPVWordSimState)
      (fun x => gpvWordSimOracle x.1.n x.1.m x.1.w (D x.1.secParam) x.1.aWord x.1.uSlotWord
        x.1.targetIdx x.1.phase2Target x.2.1 x.2.2) := by
  have _ : IsPPTOn (encHandlerCall encGPVWordCaller encBool encGPVWordSimState)
      (encList encIntBin) (fun x : GPVWordCaller × (Bool × List Bool) × GPVWordSimState =>
        D x.1.secParam) :=
    hD.preprocess
      (prepare := fun x : GPVWordCaller × (Bool × List Bool) × GPVWordSimState => x.1.secParam)
      (by dsimp only [encHandlerCall]; fun_prop)
  have _ : ComputableInPolyTime
      (fun x : GPVWordCaller × (Bool × List Bool) × GPVWordSimState =>
        x.2.2.cache.lookup x.2.1.2)
      (encHandlerCall encGPVWordCaller encBool encGPVWordSimState)
      (encSilentOption (encProd encBits (encSilentOption encBits))) :=
    Turing.MultiTapeTM.ComputableInPolyTime.listLookup_with
      (by dsimp only [encHandlerCall]; fun_prop) (by dsimp only [encHandlerCall]; fun_prop)
  realize_ppt [gpvWordSimOracle, encHandlerCall]

private theorem length_encGPVWordSimState (s : GPVWordSimState) :
    (encGPVWordSimState s).length =
      2 * (encMemoCache encBits (encProd encBits (encSilentOption encBits)) s.cache).length +
        2 := by
  enc_len [encGPVWordSimState_apply]

private theorem mem_of_lookup_eq_some {K V : Type} [BEq K] [LawfulBEq K] {l : List (K × V)}
    {k : K} {v : V} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup_cons] at h
    by_cases hbeq : k == k'
    · simp only [hbeq, Option.some.injEq] at h
      obtain rfl : k = k' := beq_iff_eq.mp hbeq
      rw [h]
      exact List.mem_cons_self
    · simp only [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem length_encList_encIntBin_range_getD_le (m : ℕ) (zs : List ℤ) :
    (encList encIntBin ((List.range m).map fun i => zs.getD i 0)).length ≤
      m * (2 * (encList encIntBin zs).length + 3) := by
  rw [length_encList]
  have hterm : ∀ i ∈ (List.range m).map (fun i => zs.getD i 0),
      2 * (encIntBin i).length + 1 ≤ 2 * (encList encIntBin zs).length + 3 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    by_cases hj : j < zs.length
    · have hmem : zs[j] ∈ zs := List.getElem_mem hj
      have hlen_x : (encIntBin (zs.getD j 0)).length ≤ (encList encIntBin zs).length := by
        rw [List.getD, List.getElem?_eq_getElem hj, Option.getD_some, length_encList]
        have hle := List.le_sum_of_mem (x := 2 * (encIntBin zs[j]).length + 1)
          (xs := zs.map fun a : ℤ => 2 * (encIntBin a).length + 1)
          (List.mem_map.mpr ⟨zs[j], hmem, rfl⟩)
        omega
      omega
    · have hdef : zs.getD j 0 = 0 := by
        simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [hdef]
      have h0 : (encIntBin 0).length = 1 := rfl
      omega
  have hsum : (((List.range m).map (fun i => zs.getD i 0)).map
      fun a => 2 * (encIntBin a).length + 1).sum ≤
      ((List.range m).map (fun i => zs.getD i 0)).length *
        (2 * (encList encIntBin zs).length + 3) := by
    refine (List.sum_le_sum (g := fun _ => 2 * (encList encIntBin zs).length + 3)
      (fun a ha => hterm a ha)).trans_eq ?_
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
  simpa using hsum

private def gpvWordOracleBound (n w preBound : ℕ) (reqWord : List Bool) : ℕ :=
  8 * reqWord.length + 8 * (n * w) + 4 * preBound + 32

private theorem gpvWordSimOracle_cons_len {n w : ℕ} {req : Bool × List Bool}
    {state : GPVWordSimState} {preBound : ℕ} {u : List Bool} {opt : Option (List Bool)}
    (hu : u.length ≤ n * w) (ho : opt.elim True (fun e => e.length ≤ preBound)) :
    (encGPVWordSimState ⟨(req.2, (u, opt)) :: state.cache, state.aborted || !req.1⟩).length ≤
      (encGPVWordSimState state).length + gpvWordOracleBound n w preBound req.2 ∧
    (encGPVWordSimState ⟨(req.2, (u, opt)) :: state.cache, state.aborted⟩).length ≤
      (encGPVWordSimState state).length + gpvWordOracleBound n w preBound req.2 := by
  have hopt : (encSilentOption encBits opt).length ≤ preBound + 1 := by
    cases opt with
    | none => simp
    | some e => simpa [encSilentOption] using Nat.succ_le_succ ho
  have hpair : (encProd encBits (encProd encBits (encSilentOption encBits))
      (req.2, (u, opt))).length ≤ 2 * req.2.length + 2 * (n * w) + preBound + 3 := by enc_len
  have hcache :
      (encMemoCache encBits (encProd encBits (encSilentOption encBits))
        ((req.2, (u, opt)) :: state.cache)).length ≤
        (encMemoCache encBits (encProd encBits (encSilentOption encBits)) state.cache).length +
          2 * (2 * req.2.length + 2 * (n * w) + preBound + 3) + 1 := by
    simp only [encMemoCache, List.map_cons, List.sum_cons, length_encList]; omega
  simp only [length_encGPVWordSimState, gpvWordOracleBound]
  constructor <;> omega

private theorem gpvWordSimOracle_draw_preserve {D : ℕ → ProbComp (List ℤ)} {cD dD : ℕ}
    (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    {n m w κ : ℕ} {aWord : List Bool} {req : Bool × List Bool} {state : GPVWordSimState}
    (hinv : ∀ p ∈ state.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3)))
    {res : List Bool × GPVWordSimState}
    (hres : res ∈ (ProbComp.eval ((D κ) >>= fun zs => pure
      (if req.1 then gpvSyndromeWord n m w aWord zs else gpvEncodePreList m zs,
        ⟨(req.2, (gpvSyndromeWord n m w aWord zs, some (gpvEncodePreList m zs))) :: state.cache,
          state.aborted⟩))).support) :
    (∀ p ∈ res.2.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3))) ∧
      res.1.length ≤ gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 ∧
      (encGPVWordSimState res.2).length ≤ (encGPVWordSimState state).length +
        gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hres
  obtain ⟨zs, hzs, rfl⟩ := hres
  have hu : (gpvSyndromeWord n m w aWord zs).length ≤ n * w :=
    (length_gpvSyndromeWord_eq n m w aWord zs).le
  have he : (gpvEncodePreList m zs).length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3) :=
    (length_encList_encIntBin_range_getD_le m zs).trans
      (Nat.mul_le_mul_left m (by have := hD_len κ zs hzs; omega))
  refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hu, he⟩) (hinv p), ?_,
    (gpvWordSimOracle_cons_len (opt := some _) hu he).2⟩
  cases req.1 <;> simp [gpvWordOracleBound] <;> omega

private theorem gpvWordSimOracle_lookup_hit {n m w preBound : ℕ}
    {req : Bool × List Bool} {state : GPVWordSimState}
    (hzero : (gpvEncodePreList m []).length ≤ preBound)
    (hinv : ∀ p ∈ state.cache, p.2.1.length ≤ n * w ∧ p.2.2.elim True (·.length ≤ preBound))
    {uWord : List Bool} {opt : Option (List Bool)}
    (hlk : state.cache.lookup req.2 = some (uWord, opt))
    {res : List Bool × GPVWordSimState}
    (hres : res ∈ (ProbComp.eval (opt.elim
      (pure (if req.1 then uWord else gpvEncodePreList m [],
        ⟨state.cache, state.aborted || !req.1⟩))
      fun e => pure (if req.1 then uWord else e, state))).support) :
    (∀ p ∈ res.2.cache, p.2.1.length ≤ n * w ∧ p.2.2.elim True (·.length ≤ preBound)) ∧
      res.1.length ≤ gpvWordOracleBound n w preBound req.2 ∧
      (encGPVWordSimState res.2).length ≤
        (encGPVWordSimState state).length + gpvWordOracleBound n w preBound req.2 := by
  have ⟨hu, ho⟩ := hinv (req.2, (uWord, opt)) (mem_of_lookup_eq_some hlk)
  dsimp only at hu ho
  cases opt <;> simp only [Option.elim_some, Option.elim_none, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hres <;> subst hres
  · exact ⟨hinv, by cases req.1 <;> simp [gpvWordOracleBound] <;> omega,
      by simp only [length_encGPVWordSimState, gpvWordOracleBound]; omega⟩
  · dsimp only [Option.elim] at ho
    exact ⟨hinv, by cases req.1 <;> simp [gpvWordOracleBound] <;> omega,
      by simp only [length_encGPVWordSimState, gpvWordOracleBound]; omega⟩

private theorem gpvWordSimOracle_preserve {D : ℕ → ProbComp (List ℤ)} {cD dD : ℕ}
    (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    {n m w κ : ℕ} {aWord uSlotWord : List Bool}
    (huSlot : uSlotWord.length ≤ n * w) {targetIdx : ℕ} {phase2Target : Option (List Bool)}
    {req : Bool × List Bool} {state : GPVWordSimState}
    (hinv : ∀ p ∈ state.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3)))
    {res : List Bool × GPVWordSimState}
    (hres : res ∈ (ProbComp.eval (gpvWordSimOracle n m w (D κ) aWord uSlotWord targetIdx
      phase2Target req state)).support) :
    (∀ p ∈ res.2.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3))) ∧
      res.1.length ≤ gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 ∧
      (encGPVWordSimState res.2).length ≤ (encGPVWordSimState state).length +
        gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 := by
  let preBound := m * (2 * (cD * (κ + 1) ^ dD) + 3)
  have hzero : (gpvEncodePreList m []).length ≤ preBound :=
    (length_encList_encIntBin_range_getD_le m []).trans (Nat.mul_le_mul_left m (by simp))
  unfold gpvWordSimOracle at hres
  cases phase2Target with
  | none =>
    simp only [Option.elim_none] at hres
    cases hlk : state.cache.lookup req.2 with
    | none =>
      rw [hlk] at hres; simp only [Option.elim_none] at hres
      by_cases hslot : state.cache.length = targetIdx
      · simp only [hslot, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hres
        subst hres
        exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨huSlot, trivial⟩) (hinv p),
          by cases req.1 <;> simp [gpvWordOracleBound] <;> omega,
          (gpvWordSimOracle_cons_len (opt := none) huSlot trivial).1⟩
      · simp only [hslot, ↓reduceIte] at hres
        exact gpvWordSimOracle_draw_preserve hD_len hinv hres
    | some val =>
      rw [hlk] at hres; exact gpvWordSimOracle_lookup_hit hzero hinv hlk hres
  | some idStar =>
    simp only [Option.elim_some] at hres
    by_cases hmatch : (!req.1 && decide (req.2 = idStar)) = true
    · simp only [hmatch, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨hinv, hzero.trans (by simp [gpvWordOracleBound]; omega),
        by simp only [length_encGPVWordSimState, gpvWordOracleBound]; omega⟩
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hres
      cases hlk : state.cache.lookup req.2 with
      | none => rw [hlk] at hres; exact gpvWordSimOracle_draw_preserve hD_len hinv hres
      | some val => rw [hlk] at hres; exact gpvWordSimOracle_lookup_hit hzero hinv hlk hres

private noncomputable def gpvWordLWEDistinguisherCore (n m w : ℕ → ℕ)
    (D : ℕ → ProbComp (List ℤ)) (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily)
    (κ : ℕ) (lweWord : List Bool) : ProbComp Bool := do
  let aWord := gpvLWEExtractA (n κ) (m κ) (w κ) lweWord
  let uSlotWord := gpvLWEExtractUSlot (n κ) (w κ) lweWord
  let bit ← ProbComp.uniform Bool
  let iStarRaw ← ProbComp.sampleDyadicIndex (q₁ κ + 1)
  if iStarRaw < q₁ κ + 1 then
    let out₁ ← (ProbOracleComp.runState (adv.choose κ aWord)
      (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw none)).run ⟨[], false⟩
    let ch := out₁.1
    let st₁ := out₁.2
    if st₁.aborted || !decide (gpvTargetSlotNat (q₁ κ) (st₁.cache.map Prod.fst) ch.idStar =
        iStarRaw) then
      return bit
    else
      let cache₁' := if (st₁.cache.lookup ch.idStar).isSome then st₁.cache
        else (ch.idStar, (uSlotWord, none)) :: st₁.cache
      let msg := if bit then ch.m₁ else ch.m₀
      let ctWord := DualRegev.lweExtractChallenge (m κ) (n κ) (w κ) lweWord msg
      let out₂ ← (ProbOracleComp.runState (adv.guess κ ch.state ctWord)
        (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw
          (some ch.idStar))).run ⟨cache₁', false⟩
      return (if out₂.2.aborted then false else out₂.1) ^^ bit
  else
    return bit

/-- Computable uniform strict-PPT `(m + 1)`-sample Decision-LWE distinguisher realizing
`gpvIBELWEAdv` with dyadic target-slot sampling (`ProbComp.sampleDyadicIndex (q₁ κ + 1)`). -/
noncomputable def gpvWordLWEDistinguisher (n m w : ℕ → ℕ)
    (D : ℕ → ProbComp (List ℤ)) (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily) :
    LWE.Distinguisher n (fun κ => m κ + 1) w :=
  LWE.Distinguisher.ofWords (gpvWordLWEDistinguisherCore n m w D q₁ adv)

private theorem gpvWordInv_init_stage2 {n m w cD dD κ : ℕ} {uSlotWord idStar : List Bool}
    (huSlot : uSlotWord.length ≤ n * w)
    {cache : List (List Bool × (List Bool × Option (List Bool)))}
    (hinv : ∀ p ∈ cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3))) :
    ∀ p ∈ (if (cache.lookup idStar).isSome then cache else (idStar, (uSlotWord, none)) :: cache),
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3)) := by
  by_cases hlk : (cache.lookup idStar).isSome <;> simp only [hlk, ↓reduceIte, Bool.false_eq_true]
  · exact hinv
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨huSlot, trivial⟩
    · exact hinv p hp'

private def gpvWordOkCache (n m w : ℕ → ℕ) (cD dD : ℕ) (κ : ℕ) (s : GPVWordSimState) :
    Bool :=
  s.cache.all fun p =>
    decide (p.2.1.length ≤ n κ * w κ) &&
      p.2.2.elim true fun e => decide (e.length ≤ m κ * (2 * (cD * (κ + 1) ^ dD) + 3))

private theorem computableInPolyTime_gpvWordOkCache {n m w : ℕ → ℕ} (cD dD : ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × GPVWordSimState => gpvWordOkCache n m w cD dD p.1 p.2)
      (encProd encUnary encGPVWordSimState) encBool := by
  unfold gpvWordOkCache
  fun_prop

private def gpvWordStage2Init (n m w : ℕ → ℕ) (cD dD κ : ℕ) (lweWord idStar : List Bool)
    (st₁ : GPVWordSimState) : GPVWordSimState :=
  let uSlotWord := gpvLWEExtractUSlot (n κ) (w κ) lweWord
  let safeCache := if gpvWordOkCache n m w cD dD κ st₁ then st₁.cache else []
  let cache₁' := if (safeCache.lookup idStar).isSome then safeCache
    else (idStar, (uSlotWord, none)) :: safeCache
  ⟨cache₁', false⟩

private theorem computableInPolyTime_gpvWordStage2Init {n m w : ℕ → ℕ} (cD dD : ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × (Bool × ℕ)) ×
          (GPVIBEChallenge (List Bool) × GPVWordSimState) =>
        gpvWordStage2Init n m w cD dD z.1.1.1 z.1.1.2 z.2.1.idStar z.2.2)
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState))
      encGPVWordSimState := by
  have _ : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × (Bool × ℕ)) ×
          (GPVIBEChallenge (List Bool) × GPVWordSimState) =>
        gpvWordOkCache n m w cD dD z.1.1.1 z.2.2)
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState)) encBool :=
    (computableInPolyTime_gpvWordOkCache cD dD hn hm hw).comp
      (by fun_prop : ComputableInPolyTime
        (fun z : ((ℕ × List Bool) × (Bool × ℕ)) ×
            (GPVIBEChallenge (List Bool) × GPVWordSimState) => (z.1.1.1, z.2.2))
        (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
          (encProd encGPVChallenge encGPVWordSimState))
        (encProd encUnary encGPVWordSimState))
  unfold gpvWordStage2Init
  realize_ppt

private noncomputable def gpvWordDistSafe (n m w : ℕ → ℕ) (D : ℕ → ProbComp (List ℤ))
    (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily) (cD dD : ℕ)
    (κ : ℕ) (lweWord : List Bool) : ProbComp Bool := do
  let aWord := gpvLWEExtractA (n κ) (m κ) (w κ) lweWord
  let uSlotWord := gpvLWEExtractUSlot (n κ) (w κ) lweWord
  let bit ← ProbComp.uniform Bool
  let iStarRaw ← ProbComp.sampleDyadicIndex (q₁ κ + 1)
  if iStarRaw < q₁ κ + 1 then
    let out₁ ← (ProbOracleComp.runState (adv.choose κ aWord)
      (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw none)).run ⟨[], false⟩
    if out₁.2.aborted || !decide (gpvTargetSlotNat (q₁ κ) (out₁.2.cache.map Prod.fst)
        out₁.1.idStar = iStarRaw) then
      return bit
    else
      let msg := if bit then out₁.1.m₁ else out₁.1.m₀
      let ctWord := DualRegev.lweExtractChallenge (m κ) (n κ) (w κ) lweWord msg
      let out₂ ← (ProbOracleComp.runState (adv.guess κ out₁.1.state ctWord)
        (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw
          (some out₁.1.idStar))).run
          (gpvWordStage2Init n m w cD dD κ lweWord out₁.1.idStar out₁.2)
      return (if out₂.2.aborted then false else out₂.1) ^^ bit
  else
    return bit

private theorem isPPTOn_gpvWordStage1 {n m w : ℕ → ℕ} {D : ℕ → ProbComp (List ℤ)}
    {adv : GPVWordAdversaryFamily} {cD dD : ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hD : IsPPTOn encUnary (encList encIntBin) D)
    (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    (hchoose : IsOraclePPT encGPVChallenge adv.choose) :
    IsPPTOn (encProd (encProd encUnary encBits) encUnary)
      (encProd encGPVChallenge encGPVWordSimState)
      (fun z : (ℕ × List Bool) × ℕ =>
        (ProbOracleComp.runState
          (adv.choose z.1.1 (gpvLWEExtractA (n z.1.1) (m z.1.1) (w z.1.1) z.1.2))
          (gpvWordSimOracle (n z.1.1) (m z.1.1) (w z.1.1) (D z.1.1)
            (gpvLWEExtractA (n z.1.1) (m z.1.1) (w z.1.1) z.1.2)
            (gpvLWEExtractUSlot (n z.1.1) (w z.1.1) z.1.2) z.2 none)).run ⟨[], false⟩) := by
  let caller₁ (z : (ℕ × List Bool) × ℕ) : GPVWordCaller :=
    ⟨n z.1.1, m z.1.1, w z.1.1, gpvLWEExtractA (n z.1.1) (m z.1.1) (w z.1.1) z.1.2,
      gpvLWEExtractUSlot (n z.1.1) (w z.1.1) z.1.2, z.2, none, z.1.1⟩
  have hcaller₁_comp : ComputableInPolyTime caller₁
      (encProd (encProd encUnary encBits) encUnary) encGPVWordCaller := by
    unfold caller₁; fun_prop
  have horacle₁ := (isPPTOn_gpvWordSimOracle hD).preprocess
    (prepare := fun p : ((ℕ × List Bool) × ℕ) × (Bool × List Bool) × GPVWordSimState =>
      (caller₁ p.1, p.2))
    (by
      dsimp only [encHandlerCall]
      exact (hcaller₁_comp.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hres_comp :
      ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
          gpvWordOracleBound (caller₁ p.1).n (caller₁ p.1).w
            ((caller₁ p.1).m * (2 * (cD * ((caller₁ p.1).secParam + 1) ^ dD) + 3)) p.2)
        (encProd (encProd (encProd encUnary encBits) encUnary) encBits) encUnary := by
    have hb : ComputableInPolyTime
        (fun p : GPVWordCaller × List Bool =>
          gpvWordOracleBound p.1.n p.1.w (p.1.m * (2 * (cD * (p.1.secParam + 1) ^ dD) + 3)) p.2)
        (encProd encGPVWordCaller encBits) encUnary := by
      unfold gpvWordOracleBound; fun_prop
    exact hb.comp ((hcaller₁_comp.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))
  have hprep₁_comp :
      ComputableInPolyTime
        (fun z : (ℕ × List Bool) × ℕ =>
          (z.1.1, gpvLWEExtractA (n z.1.1) (m z.1.1) (w z.1.1) z.1.2))
        (encProd (encProd encUnary encBits) encUnary) (encProd encUnary encBits) := by
    fun_prop
  have hinit₁_comp :
      ComputableInPolyTime (fun _ : (ℕ × List Bool) × ℕ => (⟨[], false⟩ : GPVWordSimState))
        (encProd (encProd encUnary encBits) encUnary) encGPVWordSimState := by
    fun_prop
  exact IsOraclePPTOn.isPPTOn_runState
    (program := fun p : ℕ × List Bool => adv.choose p.1 p.2)
    (oracle := fun z req state =>
      gpvWordSimOracle (caller₁ z).n (caller₁ z).m (caller₁ z).w (D (caller₁ z).secParam)
        (caller₁ z).aWord (caller₁ z).uSlotWord (caller₁ z).targetIdx (caller₁ z).phase2Target
        req state)
    hchoose.on hprep₁_comp horacle₁ hinit₁_comp
    (fun z s => ∀ p ∈ s.cache, p.2.1.length ≤ (caller₁ z).n * (caller₁ z).w ∧
      p.2.2.elim True (fun e =>
        e.length ≤ (caller₁ z).m * (2 * (cD * ((caller₁ z).secParam + 1) ^ dD) + 3)))
    (fun _ _ hp => by cases hp) hres_comp
    (fun z req s hs res hres =>
      gpvWordSimOracle_preserve hD_len (length_gpvLWEExtractUSlot _ _ _).le hs hres)

private theorem isPPTOn_gpvWordStage2 {n m w : ℕ → ℕ} {D : ℕ → ProbComp (List ℤ)}
    {adv : GPVWordAdversaryFamily} {cD dD : ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hD : IsPPTOn encUnary (encList encIntBin) D)
    (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    (hguess : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encBool
      (fun x => adv.guess x.1 x.2.1 x.2.2)) :
    IsPPTOn
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState))
      (encProd encBool encGPVWordSimState)
      (fun z =>
        (ProbOracleComp.runState
          (adv.guess z.1.1.1 z.2.1.state
            (DualRegev.lweExtractChallenge (m z.1.1.1) (n z.1.1.1) (w z.1.1.1) z.1.1.2
              (if z.1.2.1 then z.2.1.m₁ else z.2.1.m₀)))
          (gpvWordSimOracle (n z.1.1.1) (m z.1.1.1) (w z.1.1.1) (D z.1.1.1)
            (gpvLWEExtractA (n z.1.1.1) (m z.1.1.1) (w z.1.1.1) z.1.1.2)
            (gpvLWEExtractUSlot (n z.1.1.1) (w z.1.1.1) z.1.1.2) z.1.2.2
            (some z.2.1.idStar))).run
          (gpvWordStage2Init n m w cD dD z.1.1.1 z.1.1.2 z.2.1.idStar z.2.2)) := by
  let caller₂ (z : ((ℕ × List Bool) × (Bool × ℕ)) ×
      (GPVIBEChallenge (List Bool) × GPVWordSimState)) : GPVWordCaller :=
    ⟨n z.1.1.1, m z.1.1.1, w z.1.1.1,
      gpvLWEExtractA (n z.1.1.1) (m z.1.1.1) (w z.1.1.1) z.1.1.2,
      gpvLWEExtractUSlot (n z.1.1.1) (w z.1.1.1) z.1.1.2, z.1.2.2,
      some z.2.1.idStar, z.1.1.1⟩
  have hcaller₂_comp : ComputableInPolyTime caller₂
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState)) encGPVWordCaller := by
    unfold caller₂
    fun_prop
  have horacle₂ := (isPPTOn_gpvWordSimOracle hD).preprocess
    (prepare := fun p : _ × (Bool × List Bool) × GPVWordSimState => (caller₂ p.1, p.2)) (by
      dsimp only [encHandlerCall]
      exact (hcaller₂_comp.comp (.fst _ _)).prod (.snd _ _))
  have hres_comp : ComputableInPolyTime
      (fun p : _ × List Bool => gpvWordOracleBound (caller₂ p.1).n (caller₂ p.1).w
        ((caller₂ p.1).m * (2 * (cD * ((caller₂ p.1).secParam + 1) ^ dD) + 3)) p.2)
      (encProd (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState)) encBits) encUnary :=
    (by
      unfold gpvWordOracleBound
      fun_prop :
      ComputableInPolyTime (fun p : GPVWordCaller × List Bool => gpvWordOracleBound p.1.n p.1.w
        (p.1.m * (2 * (cD * (p.1.secParam + 1) ^ dD) + 3)) p.2)
        (encProd encGPVWordCaller encBits) encUnary).comp
      ((hcaller₂_comp.comp (.fst _ _)).prod (.snd _ _))
  have hprep₂_comp : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × (Bool × ℕ)) × (GPVIBEChallenge (List Bool) × GPVWordSimState) =>
        (z.1.1.1, z.2.1.state,
          DualRegev.lweExtractChallenge (m z.1.1.1) (n z.1.1.1) (w z.1.1.1) z.1.1.2
            (if z.1.2.1 then z.2.1.m₁ else z.2.1.m₀)))
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState))
      (encProd encUnary (encProd encBits encBits)) := by
    realize_ppt [DualRegev.lweExtractChallenge]
  refine IsOraclePPTOn.isPPTOn_runState
    (program := fun p : ℕ × List Bool × List Bool => adv.guess p.1 p.2.1 p.2.2)
    (oracle := fun z req state =>
      gpvWordSimOracle (caller₂ z).n (caller₂ z).m (caller₂ z).w (D (caller₂ z).secParam)
        (caller₂ z).aWord (caller₂ z).uSlotWord (caller₂ z).targetIdx (caller₂ z).phase2Target
        req state)
    hguess hprep₂_comp horacle₂ (computableInPolyTime_gpvWordStage2Init cD dD hn hm hw)
    (fun z s => ∀ p ∈ s.cache, p.2.1.length ≤ (caller₂ z).n * (caller₂ z).w ∧
      p.2.2.elim True (fun e =>
        e.length ≤ (caller₂ z).m * (2 * (cD * ((caller₂ z).secParam + 1) ^ dD) + 3)))
    ?_ hres_comp (fun z req s hs res hres =>
      gpvWordSimOracle_preserve hD_len (length_gpvLWEExtractUSlot _ _ _).le hs hres)
  intro z
  refine gpvWordInv_init_stage2 (length_gpvLWEExtractUSlot _ _ _).le ?_
  by_cases hok : gpvWordOkCache n m w cD dD z.1.1.1 z.2.2 = true
  · simp only [hok, ↓reduceIte]
    intro p hp
    have hall := List.all_eq_true.mp hok p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1, by cases h2 : p.2.2 with | none => trivial | some e => simpa [h2] using hall.2⟩
  · simp [hok]

/-- Uniform strict-PPT admissibility of `gpvWordLWEDistinguisher` for any unary poly-time
parameter tuple `(n, m, w, q₁)`, PPT sampler `D`, and `GPVWordAdversaryFamily.IsPPT` `adv`. -/
theorem isPPT_gpvWordLWEDistinguisher {n m w q₁ : ℕ → ℕ} {D : ℕ → ProbComp (List ℤ)}
    {adv : GPVWordAdversaryFamily}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hD : IsPPTOn encUnary (encList encIntBin) D) (hadv : adv.IsPPT) :
    (gpvWordLWEDistinguisher n m w D q₁ adv).IsPPT := by
  obtain ⟨cD, dD, hD_len'⟩ := hD.length_le
  have hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD := by
    intro κ zs hzs
    have h1 := hD_len' κ zs hzs
    have hlenκ : (encUnary κ).length = κ := by enc_len
    rwa [hlenκ] at h1
  have _ := isPPTOn_gpvWordStage1 hn hm hw hD hD_len hadv.1
  have _ := isPPTOn_gpvWordStage2 hn hm hw hD hD_len hadv.2
  have hsafe_ppt : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => gpvWordDistSafe n m w D q₁ adv cD dD p.1 p.2) := by
    unfold gpvWordDistSafe
    realize_ppt
  have hcore_ppt :
      IsPPTOn (encProd encUnary encBits) encBool
        (fun p => gpvWordLWEDistinguisherCore n m w D q₁ adv p.1 p.2) := by
    refine hsafe_ppt.congr fun ⟨κ, lweWord⟩ => ?_
    dsimp only [gpvWordLWEDistinguisherCore, gpvWordDistSafe, gpvWordStage2Init]
    simp only [ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun bit _ =>
      PMF.bind_congr_on_support _ _ _ fun iStarRaw _ => ?_
    by_cases hlt : iStarRaw < q₁ κ + 1
    · simp only [hlt, ↓reduceIte, ProbComp.eval_bind]
      refine PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
      rw [ProbOracleComp.eval_runState] at hout₁
      have hinv₁ : ∀ p ∈ out₁.2.cache, p.2.1.length ≤ n κ * w κ ∧
          p.2.2.elim True (fun e => e.length ≤ m κ * (2 * (cD * (κ + 1) ^ dD) + 3)) :=
        ProbOracleComp.runWith_invariant _
          (fun s : GPVWordSimState => ∀ p ∈ s.cache, p.2.1.length ≤ n κ * w κ ∧
            p.2.2.elim True (fun e => e.length ≤ m κ * (2 * (cD * (κ + 1) ^ dD) + 3)))
          (fun req s hs a s' hsupp =>
            (gpvWordSimOracle_preserve hD_len (length_gpvLWEExtractUSlot _ _ _).le hs hsupp).1)
          _ ⟨[], false⟩ (fun _ hp => by cases hp) out₁.1 out₁.2 hout₁
      have hok : gpvWordOkCache n m w cD dD κ out₁.2 = true := by
        simp only [gpvWordOkCache, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        intro p hp
        obtain ⟨hp1, hp2⟩ := hinv₁ p hp
        refine ⟨hp1, ?_⟩
        cases hopt : p.2.2 with
        | none => simp
        | some e => simpa [hopt] using hp2
      simp only [hok, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
  exact hcore_ppt.preprocess (prepare := LWE.Input.words)
    (ComputableInPolyTime.of_eq fun _ => rfl)

private def gpvEncodeSimCache (n m w : ℕ) (c : GPVIBESimCache n m w (List Bool)) :
    List (List Bool × (List Bool × Option (List Bool))) :=
  c.map fun ⟨id, (u, opt)⟩ => (id, (gpvEncodeSyndrome n w u, opt.map (gpvEncodePre m)))

private def gpvEncodeSimState (n m w : ℕ) (st : GPVIBESimCache n m w (List Bool) × Bool) :
    GPVWordSimState :=
  ⟨gpvEncodeSimCache n m w st.1, st.2⟩

private theorem length_gpvEncodeSimCache (n m w : ℕ) (c : GPVIBESimCache n m w (List Bool)) :
    (gpvEncodeSimCache n m w c).length = c.length :=
  List.length_map _

private theorem map_fst_gpvEncodeSimCache (n m w : ℕ) (c : GPVIBESimCache n m w (List Bool)) :
    (gpvEncodeSimCache n m w c).map Prod.fst = c.map Prod.fst := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨id, u, opt⟩
    simp [gpvEncodeSimCache]

private theorem lookup_gpvEncodeSimCache (n m w : ℕ)
    (c : GPVIBESimCache n m w (List Bool)) (k : List Bool) :
    (gpvEncodeSimCache n m w c).lookup k =
      (c.lookup k).map fun p => (gpvEncodeSyndrome n w p.1, p.2.map (gpvEncodePre m)) := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨id, u, opt⟩
    simp only [gpvEncodeSimCache, List.map_cons, List.lookup_cons]
    by_cases h : k == id
    · simp [h]
    · simpa [gpvEncodeSimCache, h] using ih

private theorem lookup_decidableEq_eq {α : Type} {d : DecidableEq (List Bool)}
    (k : List Bool) (l : List (List Bool × α)) :
    @List.lookup (List Bool) α (@instBEqOfDecidableEq (List Bool) d) k l = l.lookup k := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have h1 : (@BEq.beq (List Bool) (@instBEqOfDecidableEq (List Bool) d) k a) = false := by
        simp [BEq.beq, h]
      have h2 : (k == a) = false := beq_false_of_ne h
      simp [h1, h2, ih]

private noncomputable def gpvToTypedOracleHandler (n m w : ℕ) (q : Bool × List Bool) :
    ProbOracleComp (GPVIBEOracleSpec n m w (List Bool)) (List Bool) :=
  if q.1 then
    gpvEncodeSyndrome n w <$>
      ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
  else
    gpvEncodePre m <$>
      ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2)

private theorem gpvWordSimOracle_sim1_step {n m w q₁ : ℕ} (D_prog : ProbComp (List ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q₁ + 1)) (q : Bool × List Bool)
    (st : GPVIBESimCache n m w (List Bool) × Bool) :
    ((ProbOracleComp.runWith (gpvIBESimHandler1PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          A uSlot iStar) (gpvToTypedOracleHandler n m w q) st).map
        fun (ans, st') => (ans, gpvEncodeSimState n m w st')) =
      ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
        (gpvEncodeSyndrome n w uSlot) iStar.val none q (gpvEncodeSimState n m w st)) := by
  rcases st with ⟨c, ab⟩
  cases hq : q.1 <;>
    simp only [gpvToTypedOracleHandler, hq, ↓reduceIte, Bool.false_eq_true,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
      Function.comp_def, gpvIBESimHandler1PMF, gpvWordSimOracle, gpvEncodeSimState,
      Option.elim_none]
  · rw [lookup_gpvEncodeSimCache, lookup_decidableEq_eq]
    cases hlk : c.lookup q.2 with
    | none =>
      simp only [Option.map_none, Option.elim_none, length_gpvEncodeSimCache]
      by_cases hlen : c.length = iStar.val
      · simp [hlen, gpvEncodeSimCache, gpvEncodePreList_zero]
      · simp [hlen, gpvEncodeSimCache, gpvSyndromeWord_toBinary, gpvEncodePreList_eq,
          PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    | some val =>
      rcases val with ⟨u, opt⟩
      cases opt <;> simp [gpvEncodePreList_zero]
  · rw [lookup_gpvEncodeSimCache, lookup_decidableEq_eq]
    cases hlk : c.lookup q.2 with
    | none =>
      simp only [Option.map_none, Option.elim_none, length_gpvEncodeSimCache]
      by_cases hlen : c.length = iStar.val
      · simp [hlen, gpvEncodeSimCache]
      · simp [hlen, gpvEncodeSimCache, gpvSyndromeWord_toBinary, gpvEncodePreList_eq,
          PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    | some val =>
      rcases val with ⟨u, opt⟩
      cases opt <;> simp

private theorem gpvWordSimOracle_sim2_step {n m w : ℕ} (D_prog : ProbComp (List ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : List Bool)
    (targetIdx : ℕ) (q : Bool × List Bool)
    (st : GPVIBESimCache n m w (List Bool) × Bool) :
    ((ProbOracleComp.runWith (gpvIBESimHandler2PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          A idStar) (gpvToTypedOracleHandler n m w q) st).map
        fun (ans, st') => (ans, gpvEncodeSimState n m w st')) =
      ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
        (gpvEncodeSyndrome n w 0) targetIdx (some idStar) q (gpvEncodeSimState n m w st)) := by
  rcases st with ⟨c, ab⟩
  cases hq : q.1 <;>
    simp only [gpvToTypedOracleHandler, hq, ↓reduceIte, Bool.false_eq_true,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
      Function.comp_def, gpvIBESimHandler2PMF, gpvWordSimOracle, gpvEncodeSimState,
      Option.elim_some]
  · by_cases hid : q.2 = idStar
    · subst hid; simp [gpvEncodePreList_zero]
    · simp only [hid, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte,
        Bool.false_eq_true]
      rw [lookup_gpvEncodeSimCache, lookup_decidableEq_eq]
      cases hlk : c.lookup q.2 with
      | none =>
        simp [gpvEncodeSimCache, gpvSyndromeWord_toBinary,
          gpvEncodePreList_eq, PMF.map, Function.comp_def]
      | some val =>
        rcases val with ⟨u, opt⟩
        cases opt <;> simp [gpvEncodePreList_zero]
  · simp only [Bool.not_true, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
    rw [lookup_gpvEncodeSimCache, lookup_decidableEq_eq]
    cases hlk : c.lookup q.2 with
    | none =>
      simp [gpvEncodeSimCache, gpvSyndromeWord_toBinary,
        gpvEncodePreList_eq, PMF.map, Function.comp_def]
    | some val =>
      rcases val with ⟨u, opt⟩
      cases opt <;> simp

private theorem gpvRunWith_sim1_eq {n m w q₁ : ℕ} (D_prog : ProbComp (List ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q₁ + 1)) (prog : FunctionOracleComp Bool (GPVIBEChallenge (List Bool))) :
    (ProbOracleComp.runWith (gpvIBESimHandler1PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          A uSlot iStar) (ProbOracleComp.simulate (gpvToTypedOracleHandler n m w) prog)
        ([], false)).map (fun (ch, st) => (ch, gpvEncodeSimState n m w st)) =
      ProbComp.eval ((ProbOracleComp.runState prog
        (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
          (gpvEncodeSyndrome n w uSlot) iStar.val none)).run ⟨[], false⟩) := by
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.eval_runState]
  have hsim := ProbOracleComp.runWith_simulation
    (fun q => ProbOracleComp.runWith (gpvIBESimHandler1PMF
      ((ProbComp.eval D_prog).map (gpvVecOfList m)) A uSlot iStar)
      (gpvToTypedOracleHandler n m w q))
    (fun q s => ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
      (gpvEncodeSyndrome n w uSlot) iStar.val none q s))
    (fun st => PMF.pure (gpvEncodeSimState n m w st))
    (fun q st => by
      simp only [PMF.map, Function.comp_def, PMF.pure_bind] at *
      change ((ProbOracleComp.runWith _ _ st).bind fun x =>
          PMF.pure (x.1, gpvEncodeSimState n m w x.2)) = _
      simpa only [PMF.map, Function.comp_def] using
        gpvWordSimOracle_sim1_step D_prog A uSlot iStar q st)
    prog ([], false)
  simp only [PMF.map, Function.comp_def, PMF.pure_bind] at hsim ⊢
  exact hsim

private theorem gpvRunWith_sim2_eq {n m w : ℕ} (D_prog : ProbComp (List ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (uSlotWord : List Bool) (targetIdx : ℕ) (idStar : List Bool)
    (prog : FunctionOracleComp Bool Bool)
    (st : GPVIBESimCache n m w (List Bool) × Bool) :
    (ProbOracleComp.runWith (gpvIBESimHandler2PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          A idStar) (ProbOracleComp.simulate (gpvToTypedOracleHandler n m w) prog) st).map
        (fun (b, st') => (b, gpvEncodeSimState n m w st')) =
      ProbComp.eval ((ProbOracleComp.runState prog
        (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A) uSlotWord targetIdx
          (some idStar))).run (gpvEncodeSimState n m w st)) := by
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.eval_runState]
  have hsim := ProbOracleComp.runWith_simulation
    (fun q => ProbOracleComp.runWith (gpvIBESimHandler2PMF
      ((ProbComp.eval D_prog).map (gpvVecOfList m)) A idStar)
      (gpvToTypedOracleHandler n m w q))
    (fun q s => ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
      uSlotWord targetIdx (some idStar) q s))
    (fun s => PMF.pure (gpvEncodeSimState n m w s))
    (fun q s => by
      have h0 := gpvWordSimOracle_sim2_step D_prog A idStar targetIdx q s
      have heq : gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
          (gpvEncodeSyndrome n w 0) targetIdx (some idStar) q =
          gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A) uSlotWord targetIdx
            (some idStar) q := by
        funext st'
        simp [gpvWordSimOracle]
      rw [heq] at h0
      simp only [PMF.map, Function.comp_def, PMF.pure_bind] at *
      exact h0)
    prog st
  simp only [PMF.map, Function.comp_def, PMF.pure_bind] at hsim ⊢
  exact hsim

private theorem gpvWordLWEDistinguisherCore_stage2_eq {n m w : ℕ}
    (D_prog : ProbComp (List ℤ))
    (guess : List Bool → List Bool → FunctionOracleComp Bool Bool)
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))
    (bit : Bool) (iStarRaw : ℕ) (ch : GPVIBEChallenge (List Bool))
    (cache₁ c₁' : GPVIBESimCache n m w (List Bool))
    (hc₁' : c₁' = match cache₁.lookup ch.idStar with
      | some _ => cache₁
      | none => (ch.idStar, (fun j => M 0 j.succ, none)) :: cache₁) :
    (ProbComp.eval ((ProbOracleComp.runState
        (guess ch.state (DualRegev.lweExtractChallenge m n w (Cslib.Matrix.toBinary M)
          (if bit then ch.m₁ else ch.m₀)))
        (gpvWordSimOracle n m w D_prog
          (Cslib.Matrix.toBinary fun i j => M i.succ j.succ)
          (gpvEncodeSyndrome n w fun j => M 0 j.succ) iStarRaw (some ch.idStar))).run
        ⟨if ((gpvEncodeSimCache n m w cache₁).lookup ch.idStar).isSome then
          gpvEncodeSimCache n m w cache₁
          else (ch.idStar, (gpvEncodeSyndrome n w (fun j => M 0 j.succ), none)) ::
            gpvEncodeSimCache n m w cache₁, false⟩)).bind
        (fun a => ProbComp.eval (pure ((if a.2.aborted then false else a.1) ^^ bit))) =
      PMF.map (· ^^ bit) ((ProbOracleComp.runWith
        (gpvIBESimHandler2PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          (fun i j => M i.succ j.succ) ch.idStar)
        ((gpvWordToTyped n m w (gpvEncodePre m) (gpvEncodeSyndrome n w)
          (fun _ => pure ch) guess).guess ch.state
          ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w (if bit then ch.m₁ else ch.m₀)⟩)
        (c₁', false)).map fun x => if x.2.2 then false else x.1) := by
  let A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) := fun i j => M i.succ j.succ
  let uSlot : Fin n → ZMod (2 ^ w) := fun j => M 0 j.succ
  let ct : DualRegev.Ciphertext m w :=
    ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w (if bit then ch.m₁ else ch.m₀)⟩
  have hcacheEq :
      (⟨if ((gpvEncodeSimCache n m w cache₁).lookup ch.idStar).isSome then
          gpvEncodeSimCache n m w cache₁
        else (ch.idStar, (gpvEncodeSyndrome n w uSlot, none)) :: gpvEncodeSimCache n m w cache₁,
        false⟩ : GPVWordSimState) = gpvEncodeSimState n m w (c₁', false) := by
    subst hc₁'
    simp only [gpvEncodeSimState, lookup_gpvEncodeSimCache, uSlot]
    cases cache₁.lookup ch.idStar <;> simp [gpvEncodeSimCache]
  have hsim2 := (gpvRunWith_sim2_eq D_prog A (gpvEncodeSyndrome n w uSlot)
    iStarRaw ch.idStar (guess ch.state (DualRegev.serializeCiphertext ct)) (c₁', false)).symm
  have h_op : gpvToTypedOracleHandler n m w = (fun q => if q.1 then
      gpvEncodeSyndrome n w <$>
        ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (.inr q.2)
    else gpvEncodePre m <$>
      ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (.inl q.2)) := rfl
  rw [h_op] at hsim2
  dsimp only [gpvWordToTyped] at hsim2 ⊢
  rw [gpvLWEExtractChallenge_toBinary]
  have harg := congrArg (fun st =>
    (ProbComp.eval ((ProbOracleComp.runState (guess ch.state (DualRegev.serializeCiphertext ct))
      (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A) (gpvEncodeSyndrome n w uSlot)
        iStarRaw (some ch.idStar))).run st)).bind
      fun a => ProbComp.eval (pure ((if a.2.aborted then false else a.1) ^^ bit))) hcacheEq
  have hstep := congrArg (fun p => p.bind
    fun a => ProbComp.eval (pure ((if a.2.aborted then false else a.1) ^^ bit))) hsim2
  refine (harg.trans hstep).trans ?_
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pure, gpvEncodeSimState, A, ct]

private theorem gpvWordLWEDistinguisherCore_eval_eq (n m w : ℕ → ℕ)
    (D_prog : ℕ → ProbComp (List ℤ)) (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily)
    (κ : ℕ) (M : _root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ))) :
    ProbComp.eval (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M)) =
      (ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ κ + 1))).bind fun iStarRaw =>
        if h : iStarRaw < q₁ κ + 1 then
          let A : _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) :=
            fun i j => M i.succ j.succ
          let uSlot : Fin (n κ) → ZMod (2 ^ w κ) := fun j => M 0 j.succ
          let D_vec := (ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))
          let advT := gpvWordToTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ)) (adv.choose κ) (adv.guess κ)
          (PMF.uniformOfFintype Bool).bind fun bit =>
            (gpvIBESimPhase A uSlot ⟨iStarRaw, h⟩ D_vec advT fun ch =>
              PMF.pure ⟨fun i => M i.succ 0,
                M 0 0 + LWE.encodeBit (w κ) (if bit then ch.m₁ else ch.m₀)⟩).map (· ^^ bit)
        else PMF.uniformOfFintype Bool := by
  unfold gpvWordLWEDistinguisherCore
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine PMF.bind_congr_on_support _ _ _ fun iStarRaw _ => ?_
  by_cases hlt : iStarRaw < q₁ κ + 1
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
    rw [gpvLWEExtractA_toBinary, gpvLWEExtractUSlot_toBinary]
    let A : _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) := fun i j => M i.succ j.succ
    let uSlot : Fin (n κ) → ZMod (2 ^ w κ) := fun j => M 0 j.succ
    have hsim1 := (gpvRunWith_sim1_eq (D_prog κ) A uSlot ⟨iStarRaw, hlt⟩
      (adv.choose κ (Cslib.Matrix.toBinary A))).symm
    dsimp only [gpvWordToTyped, gpvToTypedOracleHandler] at hsim1 ⊢
    rw [show _root_.Matrix.of (fun i j => M i.succ j.succ) = A from rfl,
      show (fun j => M 0 j.succ) = uSlot from rfl, hsim1]
    unfold gpvIBESimPhase
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, ⟨cache₁, ab₁⟩⟩ _ => ?_
    have hslot :
        decide (gpvTargetSlotNat (q₁ κ)
            ((gpvEncodeSimState (n κ) (m κ) (w κ) (cache₁, ab₁)).cache.map Prod.fst) ch.idStar =
            iStarRaw) =
          decide (gpvTargetSlot (q₁ κ) (cache₁.map Prod.fst) ch.idStar = ⟨iStarRaw, hlt⟩) := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, gpvEncodeSimState, map_fst_gpvEncodeSimCache,
        ← gpvTargetSlot_val_eq, Fin.ext_iff]
    rw [hslot]
    by_cases hab : ab₁ = true ∨ ¬gpvTargetSlot (q₁ κ) (cache₁.map Prod.fst) ch.idStar =
        ⟨iStarRaw, hlt⟩
    · have hb1 : (ab₁ || !decide (gpvTargetSlot (q₁ κ) (cache₁.map Prod.fst) ch.idStar =
          ⟨iStarRaw, hlt⟩)) = true := by rcases hab with rfl | hne <;> simp [*]
      simp [hb1, gpvEncodeSimState, ProbComp.eval_pure]
    · push Not at hab
      have hb1 : (ab₁ || !decide (gpvTargetSlot (q₁ κ) (cache₁.map Prod.fst) ch.idStar =
          ⟨iStarRaw, hlt⟩)) = false := by simp [hab.1, hab.2]
      simp only [hb1, gpvEncodeSimState, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
      refine (gpvWordLWEDistinguisherCore_stage2_eq (D_prog κ) (adv.guess κ) M bit iStarRaw ch
        cache₁ _ rfl).trans ?_
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, gpvWordToTyped]
      congr 1 with ⟨b₂, ⟨c₂, ab₂⟩⟩ : 1
      cases ab₂ <;> · dsimp only [A, uSlot]; congr 4; simp only [lookup_decidableEq_eq]
  · simp [hlt, ProbComp.eval_pure]

private theorem dyadicGuard_true_prob {q₁ : ℕ} (f : Fin (q₁ + 1) → PMF Bool) (c : PMF Bool) :
    ((ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ + 1))).bind fun i =>
        if h : i < q₁ + 1 then f ⟨i, h⟩ else c) true =
      ((dyadicSize (q₁ + 1) : ℝ≥0∞)⁻¹ * (((q₁ + 1 : ℕ) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind f true))) +
      ((dyadicSize (q₁ + 1) - (q₁ + 1) : ℕ) : ℝ≥0∞) *
        (dyadicSize (q₁ + 1) : ℝ≥0∞)⁻¹ * c true := by
  let M := dyadicSize (q₁ + 1)
  have hlt : q₁ + 1 < M := Probability.lt_dyadicSize (q₁ + 1)
  have hqne : ((q₁ + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q₁)
  have hqtop : ((q₁ + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Function.comp_def]
  change (∑ i : Fin M, (M : ℝ≥0∞)⁻¹ *
      (if h : i.val < q₁ + 1 then f ⟨i.val, h⟩ else c) true) = _
  rw [Fin.sum_univ_eq_sum_range (fun i =>
      (M : ℝ≥0∞)⁻¹ * (if h : i < q₁ + 1 then f ⟨i, h⟩ else c) true),
    show Finset.range M = Finset.range ((q₁ + 1) + (M - (q₁ + 1))) from
      congrArg Finset.range (Nat.add_sub_of_le hlt.le).symm, Finset.sum_range_add]
  have hleft : (∑ i ∈ Finset.range (q₁ + 1), (M : ℝ≥0∞)⁻¹ *
        (if h : i < q₁ + 1 then f ⟨i, h⟩ else c) true) =
      (M : ℝ≥0∞)⁻¹ * (((q₁ + 1 : ℕ) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind f true)) := by
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
    rw [← mul_assoc ((q₁ + 1 : ℕ) : ℝ≥0∞), ENNReal.mul_inv_cancel hqne hqtop, one_mul]
    refine congrArg ((M : ℝ≥0∞)⁻¹ * ·) ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < q₁ + 1 then f ⟨i, h⟩ else c) true)]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have hright : (∑ j ∈ Finset.range (M - (q₁ + 1)), (M : ℝ≥0∞)⁻¹ *
        (if h : q₁ + 1 + j < q₁ + 1 then f ⟨q₁ + 1 + j, h⟩ else c) true) =
      ((M - (q₁ + 1) : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ * c true := by
    have hc : ∀ j ∈ Finset.range (M - (q₁ + 1)), (M : ℝ≥0∞)⁻¹ *
        (if h : q₁ + 1 + j < q₁ + 1 then f ⟨q₁ + 1 + j, h⟩ else c) true =
        (M : ℝ≥0∞)⁻¹ * c true := fun j _ => by simp [show ¬(q₁ + 1 + j < q₁ + 1) by omega]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hleft, hright]

private theorem advantage_dyadicGuard_eq {q₁ : ℕ}
    (r u : Fin (q₁ + 1) → PMF Bool) (c : PMF Bool) :
    Game.advantage
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ + 1))).bind fun i =>
          if h : i < q₁ + 1 then r ⟨i, h⟩ else c)
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ + 1))).bind fun i =>
          if h : i < q₁ + 1 then u ⟨i, h⟩ else c) =
      ((q₁ + 1 : ℝ≥0) / dyadicSize (q₁ + 1)) *
        Game.advantage
          ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind r)
          ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind u) := by
  let M := dyadicSize (q₁ + 1)
  have hMne : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos (q₁ + 1)).ne'
  have hqtop : ((q₁ + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hne (f : Fin (q₁ + 1) → PMF Bool) : ((M : ℝ≥0∞)⁻¹ * (((q₁ + 1 : ℕ) : ℝ≥0∞) *
      ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind f true))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hMne)
      (ENNReal.mul_ne_top hqtop ((PMF.coe_le_one _ true).trans_lt ENNReal.one_lt_top).ne)
  have h3ne : ((M - (q₁ + 1) : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ * c true ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr hMne)) ((PMF.coe_le_one c true).trans_lt ENNReal.one_lt_top).ne
  ext1
  rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, Game.coe_advantage,
    Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, Game.coe_succProbability, dyadicGuard_true_prob r c,
    dyadicGuard_true_prob u c, ENNReal.toReal_add (hne r) h3ne, ENNReal.toReal_add (hne u) h3ne]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hqnonneg : (0 : ℝ) ≤ (q₁ + 1 : ℕ) / (M : ℝ) := by positivity
  calc _ = |((q₁ + 1 : ℕ) / (M : ℝ)) *
        (((PMF.uniformOfFintype (Fin (q₁ + 1))).bind r true).toReal -
          ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind u true).toReal)| := by congr 1; ring
    _ = ((q₁ + 1 : ℕ) / (M : ℝ)) *
        |((PMF.uniformOfFintype (Fin (q₁ + 1))).bind r true).toReal -
          ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind u true).toReal| := by
        rw [abs_mul, abs_of_nonneg hqnonneg]
    _ = _ := by push_cast; rfl

/-- Exact dyadic-scaling identity relating `gpvIBELWEProb` (for the decoded sampler law
`(ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))`) to `LWE.advantage` of
`gpvWordLWEDistinguisher`. -/
theorem gpvIBELWEProb_eq_dyadic_mul_advantage (n m w η q₁ : ℕ → ℕ)
    (D_prog : ℕ → ProbComp (List ℤ)) (adv : GPVWordAdversaryFamily) (κ : ℕ) :
    ((q₁ κ + 1 : ℝ≥0) / dyadicSize (q₁ κ + 1)) *
        gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
          (gpvWordToTyped (n κ) (m κ) (w κ) (gpvEncodePre (m κ))
            (gpvEncodeSyndrome (n κ) (w κ)) (adv.choose κ) (adv.guess κ)) =
      LWE.advantage
        (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
        (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) := by
  let D_vec := (ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))
  let advT := gpvWordToTyped (n κ) (m κ) (w κ)
    (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ)) (adv.choose κ) (adv.guess κ)
  have hrealGame : LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
        (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) =
      (LWE.publicMatrixLaw (n κ) (m κ + 1) (LWE.noiseLaw (w κ) (η κ))).bind fun M =>
        ProbComp.eval
          (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M)) := by
    simpa [Cslib.Crypto.distinguishingGame_eq_bind, LWE.realEnsemble, PMF.bind_map,
      Function.comp_def, gpvWordLWEDistinguisher] using
      (LWE.distinguishingGame_realEnsemble (n := n) (m := fun κ => m κ + 1) (w := w)
        (fun κ => LWE.noiseLaw (w κ) (η κ))
        (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv) κ).symm
  have hrandGame : LWE.randomGame (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))).bind
        fun M => ProbComp.eval
          (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M)) := by
    simpa [Cslib.Crypto.distinguishingGame_eq_bind, LWE.uniformEnsemble, PMF.bind_map,
      Function.comp_def, gpvWordLWEDistinguisher] using
      (LWE.distinguishingGame_uniformEnsemble (n := n) (m := fun κ => m κ + 1) (w := w)
        (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv) κ).symm
  let stepAdv (M : _root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))
      (iStar : Fin (q₁ κ + 1)) : PMF Bool :=
    (PMF.uniformOfFintype Bool).bind fun bit =>
      (gpvIBESimPhase (fun i j => M i.succ j.succ) (fun j => M 0 j.succ) iStar D_vec advT fun ch =>
        PMF.pure ⟨fun i => M i.succ 0,
          M 0 0 + LWE.encodeBit (w κ) (if bit then ch.m₁ else ch.m₀)⟩).map (· ^^ bit)
  have hwrap (law : PMF (_root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))) :
      law.bind (fun M => ProbComp.eval
          (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M))) =
        (ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ κ + 1))).bind fun iStarRaw =>
          if h : iStarRaw < q₁ κ + 1 then law.bind (fun M => stepAdv M ⟨iStarRaw, h⟩)
          else PMF.uniformOfFintype Bool := by
    have heq : law.bind (fun M => ProbComp.eval
          (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M))) =
        law.bind (fun M => (ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ κ + 1))).bind
          fun iStarRaw => if h : iStarRaw < q₁ κ + 1 then stepAdv M ⟨iStarRaw, h⟩
            else PMF.uniformOfFintype Bool) :=
      congrArg law.bind
        (funext fun M => gpvWordLWEDistinguisherCore_eval_eq n m w D_prog q₁ adv κ M)
    rw [heq, PMF.bind_comm]
    congr 1 with iStarRaw : 1
    by_cases hlt : iStarRaw < q₁ κ + 1 <;> simp [hlt, PMF.bind_const]
  have hadv_unif (law : PMF (_root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))) :
      law.bind (gpvIBELWEAdv (q₁ κ) D_vec advT) =
        (PMF.uniformOfFintype (Fin (q₁ κ + 1))).bind fun iStar =>
          law.bind (fun M => stepAdv M iStar) := by
    have h_swap : gpvIBELWEAdv (q₁ κ) D_vec advT =
        fun M => (PMF.uniformOfFintype (Fin (q₁ κ + 1))).bind fun iStar => stepAdv M iStar := by
      funext M; unfold gpvIBELWEAdv; simp only [PMF.map_bind, stepAdv]; exact PMF.bind_comm _ _ _
    rw [h_swap]
    exact PMF.bind_comm law (PMF.uniformOfFintype (Fin (q₁ κ + 1))) fun M iStar => stepAdv M iStar
  rw [LWE.advantage, hrealGame, hrandGame, hwrap, hwrap, gpvIBELWEProb, hadv_unif, hadv_unif]
  exact (advantage_dyadicGuard_eq _ _ (PMF.uniformOfFintype Bool)).symm

/-- Dyadic-range upper bound deriving
`(q₁ κ + 1) * gpvIBELWEProb ≤ 2 * (q₁ κ + 2) * LWE.advantage`. -/
theorem mul_gpvIBELWEProb_le_advantage (n m w η q₁ : ℕ → ℕ)
    (D_prog : ℕ → ProbComp (List ℤ)) (adv : GPVWordAdversaryFamily) (κ : ℕ) :
    ((q₁ κ + 1 : ℕ) : ℝ≥0) *
        gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
          (gpvWordToTyped (n κ) (m κ) (w κ) (gpvEncodePre (m κ))
            (gpvEncodeSyndrome (n κ) (w κ)) (adv.choose κ) (adv.guess κ)) ≤
      2 * ((q₁ κ + 2 : ℕ) : ℝ≥0) *
        LWE.advantage
          (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
          (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) := by
  have heq := gpvIBELWEProb_eq_dyadic_mul_advantage n m w η q₁ D_prog adv κ
  have hd_pos : (0 : ℝ≥0) < dyadicSize (q₁ κ + 1) := by
    exact_mod_cast Probability.dyadicSize_pos (q₁ κ + 1)
  have hd_le : (dyadicSize (q₁ κ + 1) : ℝ≥0) ≤ 2 * ((q₁ κ + 2 : ℕ) : ℝ≥0) := by
    exact_mod_cast (Probability.dyadicSize_le (q₁ κ + 1)).trans_eq (by ring)
  calc ((q₁ κ + 1 : ℕ) : ℝ≥0) *
        gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
          (gpvWordToTyped (n κ) (m κ) (w κ) (gpvEncodePre (m κ))
            (gpvEncodeSyndrome (n κ) (w κ)) (adv.choose κ) (adv.guess κ))
      = (dyadicSize (q₁ κ + 1) : ℝ≥0) *
          (((q₁ κ + 1 : ℝ≥0) / dyadicSize (q₁ κ + 1)) *
            gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
              (gpvWordToTyped (n κ) (m κ) (w κ) (gpvEncodePre (m κ))
                (gpvEncodeSyndrome (n κ) (w κ)) (adv.choose κ) (adv.guess κ))) := by
          push_cast
          rw [← mul_assoc, mul_div_cancel₀ _ hd_pos.ne']
    _ = (dyadicSize (q₁ κ + 1) : ℝ≥0) *
          LWE.advantage
            (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
            (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) := by rw [heq]
    _ ≤ 2 * ((q₁ κ + 2 : ℕ) : ℝ≥0) *
          LWE.advantage
            (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
            (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) :=
          mul_le_mul_of_nonneg_right hd_le bot_le

end Cslib.Crypto.GPVIBE
