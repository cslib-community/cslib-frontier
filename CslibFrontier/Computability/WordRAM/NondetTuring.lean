/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Quasilinear Nondeterministic `MultiTapeTM` Simulation of Additive `WordRAM`

Unconditional quasilinear nondeterministic simulation of fixed deterministic `Cslib.WordRAM`
programs over `Basis.additive` on bare `Turing.MultiTapeTM` (`ComputableInO` and
`Cslib.Complexity.NTIME`), via the chronological-trace and memory-sort method
([GurevichShelah1989]).

Unlike `RAMTIME_additive_subset_DTIME` (`O((n + T n + 1)^4 * (log n + 1)^3)`), the deterministic
trace verifier runs in time linear in `|input| + stepBound + 1` times `poly(w, log(stepBound + 2))`
on every certificate (valid or malformed), using: (1) a streaming bit-level frame prefilter
(`prefilterFrames`) enforcing snapshot count `≤ stepBound` and frame length
`≤ additiveTraceSnapBound`; (2) single-pass streaming decoding, transition checks, and memory-event
(`ComputableInO.streamFold`); (3) stable LSB radix sort (`radixSortLSB`) on `(addr, time)`; and
(4) a single-pass streaming memory-consistency scan.

## Main definitions and results

* `AdditiveExecQuery`, `encAdditiveExecQuery`, `AdditiveExecListQuery`, `encAdditiveExecListQuery`,
  `additiveTraceSnapBound`, `additiveCertLen`, `verifyAdditiveExec`, `verifyAdditiveExecList`.
* `computableInO_bitsToNats`: linear-time `MultiTapeTM` conversion `bs ↦ bs.map Bool.toNat`.
* `computableInO_listFoldl`, `computableInO_prefilterFrames`: generic single-pass `List.foldl` and
  streaming bit-level frame prefilter bounds in `MultiTapeTM.ComputableInO`.
* `verifyAdditiveExec_sound`, `verifyAdditiveExec_complete`, `verifyAdditiveExec_unique`, and
  their list-output analogues for `WordRAM.ExecutesList`.
* `computableInO_verifyAdditiveExec`, `computableInO_verifyAdditiveExecList`: unconditional
  quasilinear `ComputableInO` time and space bounds on all certificates.
* `mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive`: `RAMTIME .additive enc T ⊆ NTIME ∩ coNTIME`
  at time `(n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d`.

## References

* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
* [Y. Gurevich and S. Shelah, *Nearly linear time*][GurevichShelah1989]
-/

namespace Cslib.WordRAM

open Turing Cslib.Complexity
open Turing.MultiTapeTM (encBits encBool encNat encUnary encProd encList encOption encFinFn
  encFinFn_apply length_encFinFn_le
  delimit undelimit dropDelimited frames ofBits evalBits radixSortLSB listMax
  streamState streamEmit ComputableInDegree ComputableInTimeAndSpace length_encProd length_encList
  length_encList_le length_encNat_mono length_encNat_ofBits_le
  length_encNat_le_of_lt_two_pow length_encNat_le_log2 length_undelimit_le length_dropDelimited_le
  undelimit_delimit_append dropDelimited_delimit_append frames_encList frames_of_ne_nil
  computableInDegree_frames computableInPolyTime_frames
  computableInO_streamFlatMapWith
  computableInO_pair_const_id computableInO_radixSortLSB
  encBool_length_le_two evalBits_append evalBits_bits radixSortLSB_eq
  le_listMax listMax_le pow_shift_le log2_mono
  encList_nil encList_cons encList_append encProd_apply encBits_apply encNat_apply
  encUnary_apply encBool_apply encOption_some encOption_none delimit_cons length_delimit
  streamState_const)

/-! ### 1. Linear-time `List Bool → List ℕ` conversion and fixed-width register vectors -/

section Helpers
private abbrev TMCompO {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (T S : α → ℕ) : Prop := MultiTapeTM.ComputableInO f encA encB T S
private abbrev TMPoly {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-- Symmetric time/space weakening for `MultiTapeTM.ComputableInO`. -/
public theorem weaken_same {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {T T' : α → ℕ} (h : MultiTapeTM.ComputableInO f encA encB T T) (c : ℕ)
    (hb : ∀ a, T a ≤ c * (T' a + 1)) : MultiTapeTM.ComputableInO f encA encB T' T' :=
  h.weaken ⟨c, hb⟩ ⟨c, hb⟩

private theorem weaken_ts {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {T S T' : α → ℕ} (h : MultiTapeTM.ComputableInO f encA encB T S) (c : ℕ)
    (hb : ∀ a, T a ≤ c * (T' a + 1) ∧ S a ≤ c * (T' a + 1)) :
    MultiTapeTM.ComputableInO f encA encB T' T' :=
  h.weaken ⟨c, fun a => (hb a).1⟩ ⟨c, fun a => (hb a).2⟩
private theorem eq_polyTime {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    [DecidableEq β] {f g : α → β} (hf : TMPoly f encIn encB) (hg : TMPoly g encIn encB) :
    TMPoly (fun a => decide (f a = g a)) encIn encBool :=
  (MultiTapeTM.ComputableInPolyTime.beq hf hg).of_enc_eq fun _ =>
    congrArg encBool (by rw [Bool.eq_iff_iff]; simp)
private def bitsDoubleTrueT : MultiTapeTM.Transducer Bool Unit :=
  ⟨(), fun _ b => ((), if b then [true, true] else [false]), fun _ => [],
    fun _ b => by cases b <;> simp, fun _ => by simp⟩
private def closeTruePairsT : MultiTapeTM.Transducer Bool Bool :=
  ⟨false, fun q b => if q then (false, if b then [true, false] else [false])
    else if b then (true, [true]) else (false, [false]), fun _ => [],
    fun q b => by cases q <;> cases b <;> simp, fun _ => by simp⟩
private theorem closeTruePairsT_bitsDoubleTrueT (bs : List Bool) :
    closeTruePairsT.run false (bitsDoubleTrueT.run () bs) = encList encNat (bs.map Bool.toNat) := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp only [bitsDoubleTrueT, MultiTapeTM.Transducer.run_cons, Bool.false_eq_true,
      ↓reduceIte, List.cons_append, List.nil_append, closeTruePairsT, List.map_cons,
      encList_cons, Bool.toNat_false, Bool.toNat_true]
    · exact congrArg (false :: ·) ih
    · exact congrArg (fun rest => true :: true :: false :: rest) ih

/-- Converting `bs : List Bool` to `bs.map Bool.toNat` runs in linear `MultiTapeTM` time and
space (avoiding the quadratic cost of `bitsToNats_degree`). -/
public theorem computableInO_bitsToNats :
    MultiTapeTM.ComputableInO (fun bs : List Bool => bs.map Bool.toNat) encBits (encList encNat)
      (fun bs => bs.length) (fun bs => bs.length) :=
  (((ComputableInDegree.of_transducer closeTruePairsT (encIn := encBits) (encMid := encBits)
    fun _ => rfl).comp (ComputableInDegree.of_transducer bitsDoubleTrueT (encIn := encBits)
    (encMid := encBits) fun _ => rfl)).of_enc_eq (encOut := encList encNat)
    (g := fun bs : List Bool => bs.map Bool.toNat)
    fun bs => (closeTruePairsT_bitsDoubleTrueT bs).symm).inO_one
private theorem getD_fixed_polyTime {α : Type} (enc : α ↪ List Bool) (dflt : α) (n : ℕ) :
    TMPoly (fun l : List α => l.getD n dflt) (encList enc) enc := by
  induction n with
  | zero =>
    exact (ComputableInDegree.listHeadD enc dflt).computableInPolyTime.of_enc_eq fun l => by
      cases l <;> rfl
  | succ n ih =>
    exact (ih.comp (ComputableInDegree.listTail enc).computableInPolyTime).of_enc_eq fun l => by
      cases l <;> simp
private theorem finVec_apply_polyTime {r : ℕ} (i : Fin r) :
    TMPoly (fun f : Fin r → ℕ => f i) (encFinFn r encNat) encNat :=
  ((getD_fixed_polyTime encNat 0 i.val).comp
    (MultiTapeTM.ComputableInPolyTime.of_eq (f := fun f : Fin r → ℕ => List.ofFn f)
      fun _ => rfl)).of_enc_eq fun f => by simp [List.getD_eq_getElem?_getD, i.isLt]
private theorem finVec_ofFn_polyTime {α : Type} {encIn : α ↪ List Bool} {r : ℕ}
    {vals : α → Fin r → ℕ} (hvals : ∀ i : Fin r, TMPoly (fun a => vals a i) encIn encNat) :
    TMPoly vals encIn (encFinFn r encNat) :=
  (MultiTapeTM.ComputableInPolyTime.ofFn hvals).of_enc_eq fun _ => rfl
private theorem finVec_update_polyTime {α : Type} {encIn : α ↪ List Bool} {r : ℕ}
    {vals : α → Fin r → ℕ} {val : α → ℕ} (hvals : TMPoly vals encIn (encFinFn r encNat))
    (hval : TMPoly val encIn encNat) (d : Fin r) :
    TMPoly (fun a => Function.update (vals a) d (val a)) encIn (encFinFn r encNat) :=
  finVec_ofFn_polyTime fun j => if hjd : j = d then hjd ▸ hval.of_enc_eq fun _ => by simp
    else ((finVec_apply_polyTime j).comp hvals).of_enc_eq fun _ => by
      simp [Function.update_of_ne hjd]
/-- Polynomial-time `Fits w v` predicate on encoded naturals. -/
public theorem nat_fits_polyTime {α : Type} {encIn : α ↪ List Bool} {w v : α → ℕ}
    (hw : MultiTapeTM.ComputableInPolyTime w encIn encNat)
    (hv : MultiTapeTM.ComputableInPolyTime v encIn encNat) :
    MultiTapeTM.ComputableInPolyTime (fun a => decide (Fits (w a) (v a))) encIn encBool := by
  open MultiTapeTM.ComputableInPolyTime in
  exact (binary_le' (unary_to_binary.comp (binary_size.comp hv)) hw).of_enc_eq fun _ =>
    congrArg encBool (by
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, fits_iff, Nat.size_le])

private theorem length_getD_frames_le (w : List Bool) (i : ℕ) :
    ((frames w).getD i []).length ≤ w.length := by
  induction w using frames.induct generalizing i with
  | case1 => simp
  | case2 w hne ih =>
    rw [frames_of_ne_nil hne]
    cases i with
    | zero => exact length_undelimit_le w
    | succ i => exact (ih i).trans (length_dropDelimited_le w)
/-- Monotonicity bound `x ≤ c * y → x ^ d ≤ c ^ D * y ^ D` for `1 ≤ c, y` and `d ≤ D`. -/
public theorem pow_scale_le_of_pos {c d D x y : ℕ} (hc : 1 ≤ c) (hy : 1 ≤ y) (hd : d ≤ D)
    (hxy : x ≤ c * y) : x ^ d ≤ c ^ D * y ^ D := by
  calc x ^ d ≤ (c * y) ^ d := Nat.pow_le_pow_left hxy d
    _ = c ^ d * y ^ d := Nat.mul_pow _ _ _
    _ ≤ c ^ D * y ^ D :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hc hd) (Nat.pow_le_pow_right hy hd)
private theorem pow_scale_le {c d D x y : ℕ} (hc : 1 ≤ c) (hd : d ≤ D) (hxy : x ≤ c * (y + 1)) :
    x ^ d ≤ c ^ D * (y + 1) ^ D :=
  pow_scale_le_of_pos hc (Nat.succ_pos y) hd hxy

end Helpers

/-! ### 2. Domain structures and `enc_structure` declarations -/

/-- Query record for verifying a word-output (`WordRAM.Executes`) execution of a fixed additive
word-RAM program: word width `w`, input word list `input`, claimed output word `outVal`, and
instruction budget `stepBound`. -/
public structure AdditiveExecQuery where
  /-- Word width `w` (machine words are below `2 ^ w`). -/
  w : ℕ
  /-- Initial input words (`mem[0] = input.length`, `mem[j + 1] = input[j]`). -/
  input : List ℕ
  /-- Claimed halting output word. -/
  outVal : ℕ
  /-- Instruction count upper bound (including the final `halt`). -/
  stepBound : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `AdditiveExecQuery`: binary width, framed binary input list, binary
output word, and binary step budget. -/
public enc_structure encAdditiveExecQuery : AdditiveExecQuery where
  w : encNat, input : (encList encNat), outVal : encNat, stepBound : encNat

/-- Query record for verifying a list-output (`WordRAM.ExecutesList`) execution of a fixed additive
word-RAM program: word width `w`, input word list `input`, claimed output word list `outList`, and
instruction budget `stepBound`. -/
public structure AdditiveExecListQuery where
  /-- Word width `w` (machine words and output array addresses lie below `2 ^ w`). -/
  w : ℕ
  /-- Initial input words. -/
  input : List ℕ
  /-- Claimed halting output list `outputList mem v`. -/
  outList : List ℕ
  /-- Instruction count upper bound (including the final `halt`). -/
  stepBound : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `AdditiveExecListQuery`: binary width, framed binary input list,
framed binary output list, and binary step budget. -/
public enc_structure encAdditiveExecListQuery : AdditiveExecListQuery where
  w : encNat, input : (encList encNat), outList : (encList encNat), stepBound : encNat

/-- Paired encoding of an `AdditiveExecQuery` with a raw bitstring certificate `List Bool`. -/
public abbrev encAdditiveExecQueryCert : (AdditiveExecQuery × List Bool) ↪ List Bool :=
  encProd encAdditiveExecQuery encBits

/-- Paired encoding of an `AdditiveExecListQuery` with a raw bitstring certificate `List Bool`. -/
public abbrev encAdditiveExecListQueryCert : (AdditiveExecListQuery × List Bool) ↪ List Bool :=
  encProd encAdditiveExecListQuery encBits

/-- Register-and-PC snapshot of a word-RAM execution state (omitting memory). -/
private structure TraceSnap (r : ℕ) where
  pc : ℕ
  regs : Fin r → ℕ
private enc_structure encTraceSnap (r : ℕ) : TraceSnap r where
  pc : encNat, regs : (encFinFn r encNat)

/-- A single memory access event at address `addr` and timestamp `time`. -/
public structure MemEvent where
  /-- Accessed memory address. -/
  addr : ℕ
  /-- Chronological timestamp of the access. -/
  time : ℕ
  /-- `true` for a write event, `false` for a read event. -/
  isWrite : Bool
  /-- Value written or read. -/
  val : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `MemEvent`. -/
public enc_structure encMemEvent : MemEvent where
  addr : encNat, time : encNat, isWrite : encBool, val : encNat

/-- Bit-length upper bound on a single encoded `TraceSnap r` with `pc ≤ pLen` and `w`-bit words. -/
@[expose] public def additiveTraceSnapBound (pLen r w : ℕ) : ℕ :=
  2 * Nat.size pLen + r * (2 * w + 1) + 4

/-- Exact padded bit-length bound for a valid trace certificate of at most `stepBound` snapshots
at word width `w` for a program of length `pLen` with `r` registers. -/
@[expose] public def additiveCertLen (pLen r w stepBound : ℕ) : ℕ :=
  2 * stepBound * (2 * additiveTraceSnapBound pLen r w + 1) + 1

/-- Binary polynomial-time computability of `additiveCertLen pLen r` in `(w, stepBound)`. -/
public theorem additiveCertLen_polyTime (pLen r : ℕ) :
    MultiTapeTM.ComputableInPolyTime (fun q : ℕ × ℕ => additiveCertLen pLen r q.1 q.2)
      (encProd encNat encNat) encNat := by
  open MultiTapeTM.ComputableInPolyTime in
  unfold additiveCertLen additiveTraceSnapBound
  have hsnap := binary_add' (binary_add' (const (2 * Nat.size pLen))
    (binary_mul' (const r) (binary_add' (binary_mul' (const 2) (fst encNat encNat)) (const 1))))
    (const 4)
  exact binary_add' (binary_mul' (binary_mul' (const 2) (snd encNat encNat))
    (binary_add' (binary_mul' (const 2) hsnap) (const 1))) (const 1)
private theorem length_encTraceSnap_le {pLen r w : ℕ} (snap : TraceSnap r)
    (hpc : snap.pc ≤ pLen) (hregs : ∀ i, snap.regs i < 2 ^ w) :
    (encTraceSnap r snap).length ≤ additiveTraceSnapBound pLen r w := by
  have hpc_len : (encNat snap.pc).length ≤ Nat.size pLen := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hpc
  have hregs_len : (encFinFn r encNat snap.regs).length ≤ r * (2 * w + 1) :=
    length_encFinFn_le r encNat snap.regs fun i => length_encNat_le_of_lt_two_pow (hregs i)
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  dsimp only [additiveTraceSnapBound]; omega

/-! ### 3. Bit-streaming frame prefilter (`prefilterFrames`) -/

section Prefilter

/-- State of the bit-streaming prefilter checking that `raw` is a concatenation of at most
`maxCount` framed blocks of bit length at most `maxBits`. -/
public structure FrameCheckState where
  /-- Whether all processed bits so far obey the framing and bound constraints. -/
  ok : Bool
  /-- Whether the scanner is currently expecting the payload bit following a `true` marker. -/
  inMarker : Bool
  /-- Payload bit length accumulated in the current frame. -/
  curLen : ℕ
  /-- Number of completed frames seen so far. -/
  count : ℕ
  /-- Maximum permitted payload bit length per frame. -/
  maxBits : ℕ
  /-- Maximum permitted number of completed frames. -/
  maxCount : ℕ
  deriving DecidableEq
/-- Framed tuple encoding of `FrameCheckState`. -/
public enc_structure encFrameCheckState : FrameCheckState where
  ok : encBool, inMarker : encBool, curLen : encNat, count : encNat, maxBits : encNat,
  maxCount : encNat
/-- Single-bit transition of the framed-list length/count prefilter. -/
@[expose] public def frameCheckStep (st : FrameCheckState) (b : Bool) : FrameCheckState :=
  if !st.ok then st
  else if !st.inMarker then
    if b then { st with inMarker := true }
    else if st.count < st.maxCount then { st with curLen := 0, count := st.count + 1 }
    else { st with ok := false, curLen := 0 }
  else
    if st.curLen < st.maxBits then { st with inMarker := false, curLen := st.curLen + 1 }
    else { st with ok := false, inMarker := false, curLen := 0 }
/-- Initial state of the framed-list length/count prefilter. -/
@[expose] public def frameCheckInit (maxBits maxCount : ℕ) : FrameCheckState :=
  ⟨true, false, 0, 0, maxBits, maxCount⟩

/-- Bit-streaming prefilter checking that `raw` is a concatenation of at most `maxCount` complete
`frame u` blocks, each with `u.length ≤ maxBits`. -/
@[expose] public def prefilterFrames (maxBits maxCount : ℕ) (raw : List Bool) : Bool :=
  let final := raw.foldl frameCheckStep (frameCheckInit maxBits maxCount)
  final.ok && !final.inMarker && decide (final.curLen = 0)
/-- Invariant preservation for `frameCheckStep`. -/
public theorem frameCheckStep_preserves (st : FrameCheckState) (b : Bool)
    (h1 : st.curLen ≤ st.maxBits) (h2 : st.count ≤ st.maxCount) :
    (frameCheckStep st b).curLen ≤ (frameCheckStep st b).maxBits ∧
      (frameCheckStep st b).count ≤ (frameCheckStep st b).maxCount ∧
      (frameCheckStep st b).maxBits = st.maxBits ∧
      (frameCheckStep st b).maxCount = st.maxCount := by
  unfold frameCheckStep; split_ifs <;> simp_all
private theorem foldl_frameCheckStep_false (raw : List Bool) (st : FrameCheckState)
    (hok : st.ok = false) : (raw.foldl frameCheckStep st).ok = false := by
  induction raw generalizing st with
  | nil => exact hok
  | cons b t ih =>
    rw [List.foldl_cons, show frameCheckStep st b = st by simp [frameCheckStep, hok]]
    exact ih st hok
private theorem foldl_frameCheckStep_frame (u : List Bool) (cur count maxBits maxCount : ℕ)
    (hu : cur + u.length ≤ maxBits) (hc : count < maxCount) :
    (delimit u).foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩ =
      ⟨true, false, 0, count + 1, maxBits, maxCount⟩ := by
  induction u generalizing cur with
  | nil => simp [delimit, frameCheckStep, hc]
  | cons b t ih =>
    rw [delimit_cons, List.foldl_cons, List.foldl_cons]
    have hlt : cur < maxBits := by simp only [List.length_cons] at hu; omega
    simp only [frameCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hlt]
    exact ih (cur + 1) (by simp only [List.length_cons] at hu; omega)
/-- Completeness of `prefilterFrames` on valid `encList`. -/
public theorem prefilterFrames_encList {maxBits maxCount : ℕ} (L : List (List Bool))
    (hlen : L.length ≤ maxCount) (helem : ∀ u ∈ L, u.length ≤ maxBits) :
    prefilterFrames maxBits maxCount (encList encBits L) = true := by
  have haux : ∀ (xs : List (List Bool)) (c : ℕ),
      c + xs.length ≤ maxCount → (∀ u ∈ xs, u.length ≤ maxBits) →
      (encList encBits xs).foldl frameCheckStep ⟨true, false, 0, c, maxBits, maxCount⟩ =
        ⟨true, false, 0, c + xs.length, maxBits, maxCount⟩ := by
    intro xs; induction xs with
    | nil => intro _ _ _; simp [encList_nil]
    | cons u rest ih =>
      intro c hc hel; rw [encList_cons, encBits_apply, List.foldl_append]
      rw [foldl_frameCheckStep_frame u 0 c maxBits maxCount
        (by simpa using hel u (List.mem_cons_self ..)) (by simp at hc; omega),
        ih (c + 1) (by simp at hc; omega) fun v hv => hel v (List.mem_cons_of_mem _ hv)]
      congr 1; simp only [List.length_cons]; omega
  unfold prefilterFrames frameCheckInit; rw [haux L 0 (by omega) helem]; simp
private theorem prefilterFrames_sound_aux : ∀ (n : ℕ) (raw : List Bool), raw.length ≤ n →
    ∀ (cur count maxBits maxCount : ℕ), cur ≤ maxBits → count ≤ maxCount →
    (raw.foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩).ok = true →
    (raw.foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩).inMarker = false →
    (raw.foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩).curLen = 0 →
    (frames raw).length + count ≤ maxCount ∧ (∀ u ∈ frames raw, u.length ≤ maxBits) ∧
      (raw ≠ [] → cur + (undelimit raw).length ≤ maxBits)
  | 0, [], _, _, count, _, _, _, hcnt, _, _, _ =>
    ⟨by simp [hcnt], fun _ hu => by simp at hu, fun h => absurd rfl h⟩
  | 0, _ :: _, hraw, _, _, _, _, _, _, _, _, _ => by simp at hraw
  | _ + 1, [], _, _, count, _, _, _, hcnt, _, _, _ =>
    ⟨by simp [hcnt], fun _ hu => by simp at hu, fun h => absurd rfl h⟩
  | n + 1, false :: rest, hraw, cur, count, maxBits, maxCount, hcur, hcnt, hok, hmark, hlen => by
    rw [List.foldl_cons] at hok hmark hlen
    simp only [frameCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false] at hok hmark hlen
    by_cases hc : count < maxCount
    · simp only [hc, ↓reduceIte] at hok hmark hlen
      obtain ⟨h1, h2, _⟩ := prefilterFrames_sound_aux n rest (by simp at hraw; omega)
        0 (count + 1) maxBits maxCount (Nat.zero_le _) (by omega) hok hmark hlen
      rw [frames_of_ne_nil (List.cons_ne_nil false rest)]
      simp only [undelimit, dropDelimited, List.length_cons, List.mem_cons]
      exact ⟨by omega, fun u hu => hu.elim (fun h => h ▸ Nat.zero_le _) (h2 u),
        fun _ => by simp [hcur]⟩
    · simp only [hc, ↓reduceIte] at hok
      rw [foldl_frameCheckStep_false rest _ rfl] at hok; cases hok
  | _ + 1, [true], _, _, _, _, _, _, _, _, hmark, _ => by simp [frameCheckStep] at hmark
  | n + 1, true :: b1 :: rest', hraw, cur, count, maxBits, maxCount, hcur, hcnt, hok, hmark,
      hlen => by
    rw [List.foldl_cons, List.foldl_cons] at hok hmark hlen
    simp only [frameCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false] at hok hmark hlen
    by_cases hlt : cur < maxBits
    · simp only [hlt, ↓reduceIte] at hok hmark hlen
      have hne : rest' ≠ [] := by rintro rfl; simp at hlen
      obtain ⟨h1, h2, h3⟩ := prefilterFrames_sound_aux n rest' (by simp at hraw; omega)
        (cur + 1) count maxBits maxCount (by omega) hcnt hok hmark hlen
      have hunf := h3 hne; have hfr := frames_of_ne_nil hne
      rw [frames_of_ne_nil (List.cons_ne_nil true (b1 :: rest'))]
      simp only [undelimit, dropDelimited]
      refine ⟨by rw [hfr] at h1; simpa only [List.length_cons] using h1, fun u hu => ?_,
        fun _ => by simp only [List.length_cons]; omega⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp only [List.length_cons]; omega
      · exact h2 u (hfr ▸ List.mem_cons_of_mem _ hu')
    · simp only [hlt, ↓reduceIte] at hok
      rw [foldl_frameCheckStep_false rest' _ rfl] at hok; cases hok
/-- Soundness of `prefilterFrames` on arbitrary bitstrings. -/
public theorem prefilterFrames_sound {maxBits maxCount : ℕ} {raw : List Bool}
    (h : prefilterFrames maxBits maxCount raw = true) :
    (frames raw).length ≤ maxCount ∧ ∀ u ∈ frames raw, u.length ≤ maxBits := by
  unfold prefilterFrames frameCheckInit at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨h1, h2, _⟩ := prefilterFrames_sound_aux raw.length raw le_rfl 0 0 maxBits maxCount
    (Nat.zero_le _) (Nat.zero_le _) h.1.1 h.1.2 h.2
  exact ⟨by omega, h2⟩
/-- Encoded length upper bound on `FrameCheckState`. -/
public theorem length_encFrameCheckState_le (st : FrameCheckState) :
    (encFrameCheckState st).length ≤ 4 * ((encNat st.curLen).length + (encNat st.count).length +
      (encNat st.maxBits).length + (encNat st.maxCount).length + 6) := by
  rw [encFrameCheckState_apply, encFrameCheckStateFields, length_encProd, length_encProd,
    length_encProd, length_encProd, length_encProd]
  have := encBool_length_le_two st.ok; have := encBool_length_le_two st.inMarker; dsimp only; omega
/-- `frameCheckStep` is computable in polynomial time. -/
public theorem frameCheckStep_polyTime :
    MultiTapeTM.ComputableInPolyTime (fun p : FrameCheckState × Bool => frameCheckStep p.1 p.2)
      (encProd encFrameCheckState encBool) encFrameCheckState := by
  open MultiTapeTM.ComputableInPolyTime in
  have hst := fst encFrameCheckState encBool; have hb := snd encFrameCheckState encBool
  have hok := encFrameCheckState_ok_polyTime hst
  have hmk := encFrameCheckState_inMarker_polyTime hst
  have hcl := encFrameCheckState_curLen_polyTime hst
  have hct := encFrameCheckState_count_polyTime hst
  have hmb := encFrameCheckState_maxBits_polyTime hst
  have hmc := encFrameCheckState_maxCount_polyTime hst
  have hbr1 := hb.ite' (encFrameCheckState_mk_polyTime hok (const true) hcl hct hmb hmc)
    ((binary_lt' hct hmc).ite'
      (encFrameCheckState_mk_polyTime hok hmk (const 0) (binary_add' hct (const 1)) hmb hmc)
      (encFrameCheckState_mk_polyTime (const false) hmk (const 0) hct hmb hmc))
  have hbr2 := (binary_lt' hcl hmb).ite'
    (encFrameCheckState_mk_polyTime hok (const false) (binary_add' hcl (const 1)) hct hmb hmc)
    (encFrameCheckState_mk_polyTime (const false) (const false) (const 0) hct hmb hmc)
  exact ((bool_not.comp hok).ite' hst ((bool_not.comp hmk).ite' hbr1 hbr2)).of_enc_eq
    fun ⟨st, b⟩ => congrArg encFrameCheckState (by
      rcases st with ⟨ok, mk, cur, cnt, mb, mc⟩
      cases ok <;> cases mk <;> cases b <;> simp [frameCheckStep])

end Prefilter

/-! ### 4. Snapshot decoding, additive transitions, and trace validation -/

section TraceSteps

/-- Total polynomial-time decoder for a single `TraceSnap r`. -/
private def decodeTraceSnap (r : ℕ) (bs : List Bool) : TraceSnap r :=
  ⟨ofBits (undelimit bs), fun i => ofBits ((frames (dropDelimited bs)).getD i.val [])⟩
private theorem decodeTraceSnap_encTraceSnap (r : ℕ) (snap : TraceSnap r) :
    decodeTraceSnap r (encTraceSnap r snap) = snap := by
  rcases snap with ⟨pc, regs⟩
  unfold decodeTraceSnap
  rw [encTraceSnap_apply, encTraceSnapFields, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, encFinFn_apply, frames_encList]
  have hpc : ofBits (encNat pc) = pc := Nat.foldr_bit_bits pc; congr 1
  funext i
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.map_some, Option.getD_some]
  exact Nat.foldr_bit_bits (regs i)
private theorem length_encTraceSnap_decode_le (r : ℕ) (bs : List Bool) :
    (encTraceSnap r (decodeTraceSnap r bs)).length ≤ (2 * r + 2) * bs.length + r + 1 := by
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  have hpc : (encNat (ofBits (undelimit bs))).length ≤ bs.length :=
    (length_encNat_ofBits_le _).trans (length_undelimit_le bs)
  have hregs : (encFinFn r encNat (decodeTraceSnap r bs).regs).length ≤ r * (2 * bs.length + 1) :=
    length_encFinFn_le r encNat _ fun i => (length_encNat_ofBits_le _).trans
      ((length_getD_frames_le (dropDelimited bs) i.val).trans (length_dropDelimited_le bs))
  dsimp only [decodeTraceSnap] at hregs ⊢; nlinarith
private theorem decodeTraceSnap_polyTime (r : ℕ) :
    TMPoly (decodeTraceSnap r) encBits (encTraceSnap r) := by
  open MultiTapeTM.ComputableInPolyTime in
  have hfr := computableInPolyTime_frames.comp
    (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
      fun _ => rfl).computableInPolyTime
  exact encTraceSnap_mk_polyTime r
    (bitsToNat.comp (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
      fun _ => rfl).computableInPolyTime)
    (finVec_ofFn_polyTime fun i => bitsToNat.comp ((getD_fixed_polyTime encBits [] i.val).comp hfr))
/-- Every primitive operation in `Basis.additive` has arity `2`. -/
public theorem additiveOp_arity (f : Basis.additive.Op) : Basis.additive.Arity f = 2 := by
  rcases f with ⟨op, hop⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> rfl
/-- Evaluate an additive ALU instruction on register values. -/
@[expose] public def additiveOpEval {r : ℕ} (f : Basis.additive.Op)
    (args : Fin (Basis.additive.Arity f) → Fin r) (regs : Fin r → ℕ) : ℕ :=
  let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
  let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
  if f.val = .bin .add then regs (args i0) + regs (args i1) else regs (args i0) - regs (args i1)
/-- Canonical `Basis.additive.interp` agrees with `additiveOpEval`. -/
public theorem additiveOp_interp_eq {r : ℕ} (w : ℕ) (f : Basis.additive.Op)
    (args : Fin (Basis.additive.Arity f) → Fin r) (regs : Fin r → ℕ) :
    Basis.additive.interp w f (regs ∘ args) = some (additiveOpEval f args regs) := by
  rcases f with ⟨op, hop⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> rfl
private def checkInstr {r : ℕ} (w : ℕ) (ins : Instr .additive r) (prev cur : TraceSnap r) : Bool :=
  match ins with
  | .op (.const d v) =>
    decide (Fits w v) && decide (cur.pc = prev.pc + 1) &&
      decide (cur.regs = Function.update prev.regs d v)
  | .op (.copy d s) =>
    decide (cur.pc = prev.pc + 1) && decide (cur.regs = Function.update prev.regs d (prev.regs s))
  | .op (.alu f d args) =>
    let val := additiveOpEval f args prev.regs
    decide (Fits w val) && decide (cur.pc = prev.pc + 1) &&
      decide (cur.regs = Function.update prev.regs d val)
  | .op (.load d a) =>
    decide (Fits w (prev.regs a)) && decide (cur.pc = prev.pc + 1) &&
      decide (cur.regs = Function.update prev.regs d (cur.regs d))
  | .op (.store a _) =>
    decide (Fits w (prev.regs a)) && decide (cur.pc = prev.pc + 1) && decide (cur.regs = prev.regs)
  | .jump t => decide (cur.pc = t) && decide (cur.regs = prev.regs)
  | .branch (.eq i j) t =>
    decide (cur.pc = if prev.regs i = prev.regs j then t else prev.pc + 1) &&
      decide (cur.regs = prev.regs)
  | .branch (.lt i j) t =>
    decide (cur.pc = if prev.regs i < prev.regs j then t else prev.pc + 1) &&
      decide (cur.regs = prev.regs)
  | .halt _ | .rand _ _ => false
private def stepMemEvents {r : ℕ} (time : ℕ) (ins : Instr .additive r)
    (prev cur : TraceSnap r) : List MemEvent :=
  match ins with
  | .op (.load d a) => [⟨prev.regs a, time, false, cur.regs d⟩]
  | .op (.store a s) => [⟨prev.regs a, time, true, prev.regs s⟩]
  | _ => []
private def dispatchInstrAt {r : ℕ} {β : Type} (pc : ℕ) (dflt : β)
    (f : Instr .additive r → β) : ℕ → List (Instr .additive r) → β
  | _, [] => dflt
  | idx, ins :: rest => if pc = idx then f ins else dispatchInstrAt pc dflt f (idx + 1) rest
private theorem dispatchInstrAt_eq {r : ℕ} {β : Type} (pc : ℕ) (dflt : β)
    (f : Instr .additive r → β) : ∀ (idx : ℕ) (p : List (Instr .additive r)),
    dispatchInstrAt pc dflt f idx p =
      if idx ≤ pc then match p[pc - idx]? with | none => dflt | some ins => f ins else dflt
  | _, [] => by simp [dispatchInstrAt]
  | idx, ins :: rest => by
    unfold dispatchInstrAt; by_cases hpc : pc = idx
    · subst hpc; simp
    · simp only [hpc, ↓reduceIte, dispatchInstrAt_eq pc dflt f (idx + 1) rest]
      by_cases hle : idx ≤ pc
      · have : idx + 1 ≤ pc := by omega
        have hsub : pc - idx = (pc - (idx + 1)) + 1 := by omega
        simp [hle, this, hsub]
      · simp [hle, show ¬ (idx + 1 ≤ pc) by omega]
private theorem dispatchInstrAt_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {r : ℕ} {pc : α → ℕ}
    (hpc : TMPoly pc encIn encNat) (dflt : β) {f : Instr .additive r → α → β}
    (hf : ∀ ins, TMPoly (f ins) encIn encOut) (idx : ℕ) (p : List (Instr .additive r)) : TMPoly
      (fun a => dispatchInstrAt (pc a) dflt (fun ins => f ins a) idx p) encIn encOut := by
  induction p generalizing idx with
  | nil => exact MultiTapeTM.ComputableInPolyTime.const dflt
  | cons ins rest ih =>
    exact ((eq_polyTime hpc (MultiTapeTM.ComputableInPolyTime.const idx)).ite' (hf ins)
      (ih (idx + 1))).of_enc_eq fun a => congrArg encOut
        (by rw [dispatchInstrAt]; by_cases h : pc a = idx <;> simp [h])
private abbrev checkInstrAt {r : ℕ} (w : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : Bool :=
  dispatchInstrAt prev.pc false (fun ins => checkInstr w ins prev cur) idx p
private abbrev stepMemEventsAt {r : ℕ} (time : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : List MemEvent :=
  dispatchInstrAt prev.pc [] (fun ins => stepMemEvents time ins prev cur) idx p
private abbrev haltOutputRegAt {r : ℕ} (last : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : Option ℕ :=
  dispatchInstrAt last.pc none
    (fun ins => match ins with | .halt i => some (last.regs i) | _ => none) idx p
private theorem checkInstrAt_eq {r : ℕ} (w : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : checkInstrAt w prev cur idx p =
      if idx ≤ prev.pc then match p[prev.pc - idx]? with
        | none => false | some ins => checkInstr w ins prev cur else false :=
  dispatchInstrAt_eq prev.pc false _ idx p
private theorem stepMemEventsAt_eq {r : ℕ} (time : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : stepMemEventsAt time prev cur idx p =
      if idx ≤ prev.pc then match p[prev.pc - idx]? with
        | none => [] | some ins => stepMemEvents time ins prev cur else [] :=
  dispatchInstrAt_eq prev.pc [] _ idx p
private theorem haltOutputRegAt_eq {r : ℕ} (last : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : haltOutputRegAt last idx p =
      if idx ≤ last.pc then match p[last.pc - idx]? with
        | some (.halt i) => some (last.regs i) | _ => none else none := by
  rw [haltOutputRegAt, dispatchInstrAt_eq]; split_ifs with h
  · cases p[last.pc - idx]? with | none => rfl | some ins => cases ins <;> rfl
  · rfl
private theorem checkInstr_polyTime {r : ℕ} (ins : Instr .additive r) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => checkInstr q.1 ins q.2.1 q.2.2)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) encBool := by
  open MultiTapeTM.ComputableInPolyTime in
  let encQ := encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hw := fst encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hps := snd encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hprev := (fst (encTraceSnap r) (encTraceSnap r)).comp hps
  have hcur := (snd (encTraceSnap r) (encTraceSnap r)).comp hps
  have hppc := encTraceSnap_pc_polyTime r hprev; have hpregs := encTraceSnap_regs_polyTime r hprev
  have hcpc := encTraceSnap_pc_polyTime r hcur; have hcregs := encTraceSnap_regs_polyTime r hcur
  have hpc_succ := eq_polyTime hcpc (binary_add' hppc (const 1))
  have hreg_eq := eq_polyTime hcregs hpregs
  have getP : ∀ i : Fin r, TMPoly (fun q => q.2.1.regs i) encQ encNat :=
    fun i => (finVec_apply_polyTime i).comp hpregs
  cases ins with
  | op o =>
    cases o with
    | const d v =>
      exact bool_and' (bool_and' (nat_fits_polyTime hw (const v)) hpc_succ)
        (eq_polyTime hcregs (finVec_update_polyTime hpregs (const v) d))
    | copy d s =>
      exact bool_and' hpc_succ (eq_polyTime hcregs (finVec_update_polyTime hpregs (getP s) d))
    | alu f d args =>
      let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
      let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
      have hval : TMPoly (fun q => additiveOpEval f args q.2.1.regs)
          encQ encNat := by
        unfold additiveOpEval; by_cases hadd : f.val = .bin .add
        · simp only [hadd, ↓reduceIte]; exact binary_add' (getP (args i0)) (getP (args i1))
        · simp only [hadd, ↓reduceIte]; exact binary_sub' (getP (args i0)) (getP (args i1))
      exact bool_and' (bool_and' (nat_fits_polyTime hw hval) hpc_succ)
        (eq_polyTime hcregs (finVec_update_polyTime hpregs hval d))
    | load d a =>
      exact bool_and' (bool_and' (nat_fits_polyTime hw (getP a)) hpc_succ)
        (eq_polyTime hcregs
          (finVec_update_polyTime hpregs ((finVec_apply_polyTime d).comp hcregs) d))
    | store a _ => exact bool_and' (bool_and' (nat_fits_polyTime hw (getP a)) hpc_succ) hreg_eq
  | jump t => exact bool_and' (eq_polyTime hcpc (const t)) hreg_eq
  | branch c t =>
    cases c with
    | eq i j =>
      exact bool_and' (eq_polyTime hcpc (((eq_polyTime (getP i) (getP j)).ite' (const t)
        (binary_add' hppc (const 1))).of_enc_eq fun _ => congrArg encNat (by simp))) hreg_eq
    | lt i j =>
      exact bool_and' (eq_polyTime hcpc (((binary_lt' (getP i) (getP j)).ite' (const t)
        (binary_add' hppc (const 1))).of_enc_eq fun _ => congrArg encNat (by simp))) hreg_eq
  | halt _ | rand _ _ => exact const false
private theorem checkInstrAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => checkInstrAt q.1 q.2.1 q.2.2 idx p)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) encBool :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r (by fun_prop)) false checkInstr_polyTime
    idx p
private theorem stepMemEvents_polyTime {r : ℕ} (ins : Instr .additive r) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => stepMemEvents q.1 ins q.2.1 q.2.2)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) (encList encMemEvent) := by
  open MultiTapeTM.ComputableInPolyTime in
  have ht := fst encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hpregs := encTraceSnap_regs_polyTime r ((fst (encTraceSnap r) (encTraceSnap r)).comp
    (snd encNat (encProd (encTraceSnap r) (encTraceSnap r))))
  have hcregs := encTraceSnap_regs_polyTime r ((snd (encTraceSnap r) (encTraceSnap r)).comp
    (snd encNat (encProd (encTraceSnap r) (encTraceSnap r))))
  cases ins with
  | op o =>
    cases o with
    | load d a => exact (encMemEvent_mk_polyTime ((finVec_apply_polyTime a).comp hpregs) ht
        (const false) ((finVec_apply_polyTime d).comp hcregs)).cons' (const [])
    | store a s => exact (encMemEvent_mk_polyTime ((finVec_apply_polyTime a).comp hpregs) ht
        (const true) ((finVec_apply_polyTime s).comp hpregs)).cons' (const [])
    | _ => exact const []
  | _ => exact const []
private theorem stepMemEventsAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => stepMemEventsAt q.1 q.2.1 q.2.2 idx p)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) (encList encMemEvent) :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r (by fun_prop)) [] stepMemEvents_polyTime
    idx p
private theorem haltOutputRegAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) :
    TMPoly (fun s : TraceSnap r => haltOutputRegAt s idx p) (encTraceSnap r) (encOption encNat) :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r MultiTapeTM.ComputableInPolyTime.id') none
    (fun ins => by
      cases ins with
      | halt i =>
        open MultiTapeTM.ComputableInPolyTime in
        exact ((optionSome encNat).comp ((finVec_apply_polyTime i).comp
          (encTraceSnap_regs_polyTime r id'))).of_enc_eq fun _ => rfl
      | _ => exact MultiTapeTM.ComputableInPolyTime.const none) idx p
private def zeroSnap (r : ℕ) : TraceSnap r := ⟨0, fun _ => 0⟩
/-- Folded list-emitting stream runner. -/
@[expose] public def streamRun {σ α β : Type*} (next : σ × α → σ) (emit : σ × α → List β) :
    σ → List α → List β
  | _, [] => []
  | st, o :: t => emit (st, o) ++ streamRun next emit (next (st, o)) t
private structure StepCheckState (r : ℕ) where
  w : ℕ
  stepBound : ℕ
  ok : Bool
  started : Bool
  stepIdx : ℕ
  prev : TraceSnap r
private enc_structure encStepCheckState (r : ℕ) : StepCheckState r where
  w : encNat, stepBound : encNat, ok : encBool, started : encBool, stepIdx : encNat,
  prev : (encTraceSnap r)
private def stepCheckStep {r : ℕ} (p : Program .additive r)
    (st : StepCheckState r) (cur : TraceSnap r) : StepCheckState r :=
  if !st.started then
    let isInit := decide (cur.pc = 0) && decide (cur.regs = fun _ => 0) &&
      decide (0 < st.stepBound)
    { st with ok := st.ok && isInit, started := true, stepIdx := 0, prev := cur }
  else if st.stepIdx + 1 < st.stepBound then
    let stepOk := checkInstrAt st.w st.prev cur 0 p
    { st with ok := st.ok && stepOk, stepIdx := st.stepIdx + 1, prev := cur }
  else { st with ok := false, prev := cur }
private def checkTraceAndHalt {r : ℕ} (p : Program .additive r) (w stepBound : ℕ)
    (snaps : List (TraceSnap r)) : Option ℕ :=
  let fin := snaps.foldl (stepCheckStep p) ⟨w, stepBound, true, false, 0, zeroSnap r⟩
  if fin.started && fin.ok then haltOutputRegAt fin.prev 0 p else none
private theorem stepCheck_foldl_tail {r : ℕ} (p : Program .additive r) (w stepBound : ℕ) :
    ∀ (rest : List (TraceSnap r)) (ok : Bool) (idx : ℕ) (prev : TraceSnap r), idx < stepBound →
      let fin := rest.foldl (stepCheckStep p) ⟨w, stepBound, ok, true, idx, prev⟩
      fin.started = true ∧ (fin.ok = true ↔ ok = true ∧ idx + rest.length < stepBound ∧
        (∀ k (hk : k < rest.length),
          checkInstrAt w ((prev :: rest)[k]'(by simp; omega)) rest[k] 0 p = true)) ∧
      fin.prev = (prev :: rest).getLast (List.cons_ne_nil prev rest)
  | [], ok, idx, prev, hidx =>
    ⟨rfl, ⟨fun h => ⟨h, by simpa using hidx, fun _ hk => by simp at hk⟩, fun ⟨h, _, _⟩ => h⟩, rfl⟩
  | a :: t, ok, idx, prev, hidx => by
    rw [List.foldl_cons]; by_cases hlt : idx + 1 < stepBound
    · simp only [stepCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
      obtain ⟨hstart, hok_iff, hprev⟩ :=
        stepCheck_foldl_tail p w stepBound t (ok && checkInstrAt w prev a 0 p) (idx + 1) a hlt
      refine ⟨hstart, ?_, by rw [hprev]; simp [List.getLast_cons (List.cons_ne_nil a t)]⟩
      rw [hok_iff]; simp only [Bool.and_eq_true, List.length_cons]
      refine ⟨fun ⟨⟨hok, ha⟩, _, htail⟩ => ⟨hok, by omega, fun k hk => ?_⟩,
        fun ⟨hok, _, hall⟩ => ⟨⟨hok, hall 0 (by omega)⟩, by omega,
          fun k hk => hall (k + 1) (by omega)⟩⟩
      cases k with | zero => exact ha | succ k => exact htail k (by omega)
    · simp only [stepCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
      obtain ⟨hstart, hok_iff, hprev⟩ := stepCheck_foldl_tail p w stepBound t false idx a hidx
      refine ⟨hstart, ?_, by rw [hprev]; simp [List.getLast_cons (List.cons_ne_nil a t)]⟩
      rw [hok_iff]; simp only [Bool.false_eq_true, false_and, false_iff, not_and, List.length_cons]
      intro _ _; omega
private theorem checkTraceAndHalt_eq_some_iff {r : ℕ} (p : Program .additive r)
    (w stepBound : ℕ) (snaps : List (TraceSnap r)) (v : ℕ) :
    checkTraceAndHalt p w stepBound snaps = some v ↔
      ∃ (hne : snaps ≠ []), snaps.length ≤ stepBound ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0 ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = (fun _ => 0) ∧
        (∀ k (hk : k + 1 < snaps.length),
          checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
        haltOutputRegAt (snaps.getLast hne) 0 p = some v := by
  unfold checkTraceAndHalt; cases snaps with
  | nil => simp
  | cons s0 rest =>
    rw [List.foldl_cons]
    let ok0 := decide (s0.pc = 0) && decide (s0.regs = fun _ => 0) && decide (0 < stepBound)
    rw [show stepCheckStep p ⟨w, stepBound, true, false, 0, zeroSnap r⟩ s0 =
      ⟨w, stepBound, ok0, true, 0, s0⟩ by simp [stepCheckStep, ok0]]
    by_cases hpos : 0 < stepBound
    · obtain ⟨hstart, hok_iff, hprev⟩ := stepCheck_foldl_tail p w stepBound rest ok0 0 s0 hpos
      simp only [hstart, Bool.true_and, hprev]
      by_cases hok : (rest.foldl (stepCheckStep p) ⟨w, stepBound, ok0, true, 0, s0⟩).ok = true
      · simp only [hok, ↓reduceIte]; rw [hok_iff] at hok
        simp only [ok0, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at hok
        exact ⟨fun h => ⟨List.cons_ne_nil s0 rest, by simp only [List.length_cons]; omega,
          hok.1.1.1, hok.1.1.2, fun k hk =>
            hok.2.2 k (by simp only [List.length_cons] at hk; omega),
          h⟩, fun ⟨_, _, _, _, _, hh⟩ => hh⟩
      · simp only [hok, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨_, hlen, hpc0, hregs0, hsteps, _⟩
        simp only [List.getElem_cons_zero] at hpc0 hregs0
        exact hok (hok_iff.mpr ⟨by simp [ok0, hpc0, hregs0, hpos],
          by simp only [List.length_cons] at hlen; omega,
          fun k hk => hsteps k (by simp only [List.length_cons]; omega)⟩)
    · have hok_false : ∀ (xs : List (TraceSnap r)) (st : StepCheckState r),
          st.ok = false → (xs.foldl (stepCheckStep p) st).ok = false := by
        intro xs; induction xs with
        | nil => exact fun _ h => h
        | cons _ _ ih =>
          intro st h; rw [List.foldl_cons]
          exact ih _ (by simp only [stepCheckStep]; split_ifs <;> simp [h])
      have hf := hok_false rest ⟨w, stepBound, ok0, true, 0, s0⟩ (by simp [ok0, hpos])
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        not_exists, not_and]; intro _ hlen; simp at hlen; omega

end TraceSteps

/-! ### 5. Memory event streams, LSB radix sort, and memory-consistency scan -/

section MemConsistency

private def memBlockEvents (base time : ℕ) (isWrite : Bool) (xs : List ℕ) : List MemEvent :=
  (xs.zipIdx 0).map (fun p => ⟨base + 1 + p.2, time, isWrite, p.1⟩) ++
    [⟨base, time, isWrite, xs.length⟩]
private abbrev initMemEvents (input : List ℕ) : List MemEvent := memBlockEvents 0 0 true input
private abbrev listOutEvents (v time : ℕ) (outList : List ℕ) : List MemEvent :=
  memBlockEvents v time false outList
private def traceMemEventsAux {r : ℕ} (p : Program .additive r) :
    Bool → ℕ → TraceSnap r → List (TraceSnap r) → List MemEvent
  | _, _, _, [] => []
  | false, _, _, cur :: rest => traceMemEventsAux p true 0 cur rest
  | true, idx, prev, cur :: rest =>
    stepMemEventsAt (idx + 1) prev cur 0 p ++ traceMemEventsAux p true (idx + 1) cur rest
private def traceMemEvents {r : ℕ} (p : Program .additive r) (snaps : List (TraceSnap r)) :
    List MemEvent :=
  traceMemEventsAux p false 0 (zeroSnap r) snaps
/-- Truncate or zero-pad a bit string on the right to exact length `bt`. -/
@[expose] public def padBits (bt : ℕ) (bs : List Bool) : List Bool :=
  bs.take bt ++ List.replicate (bt - bs.length) false

/-- `padBits bt bs` always has length `bt`. -/
public theorem length_padBits (bt : ℕ) (bs : List Bool) : (padBits bt bs).length = bt := by
  simp [padBits]; omega

/-- Evaluating `bt` LSB bits of `padBits bt (Nat.bits t)` recovers `t` when `t < 2 ^ bt`. -/
public theorem evalBits_padBits_bits (bt t : ℕ) (ht : t < 2 ^ bt) :
    evalBits bt (padBits bt (Nat.bits t)) = t := by
  have hsz_eq : (Nat.bits t).length = t.size := Nat.size_eq_bits_len t
  have hlen : (Nat.bits t).length ≤ bt := hsz_eq ▸ Nat.size_le.mpr ht
  have hz : ∀ k m : ℕ, evalBits k (List.replicate m false) = 0 := fun k m => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [evalBits, ih]
      have hget : (List.replicate m false).getD k false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
      simp only [hget, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [padBits, List.take_of_length_le hlen]
  conv_lhs => rw [show bt = (Nat.bits t).length + (bt - (Nat.bits t).length) by omega]
  rw [evalBits_append (bt - (Nat.bits t).length) rfl, hz, Nat.mul_zero, Nat.add_zero]
  exact evalBits_bits _ t (hsz_eq.symm ▸ Nat.lt_size_self t)

/-- LSB radix-sort key `(time, addr)` for a memory event with `bt`-bit padded timestamp. -/
@[expose] public def memEventKey (bt : ℕ) (e : MemEvent) : List Bool :=
  padBits bt (Nat.bits e.time) ++ Nat.bits e.addr

/-- Value of `memEventKey bt e` under `evalBits (bt + w)` is `e.time + 2 ^ bt * e.addr`. -/
public theorem evalBits_memEventKey {bt w : ℕ} {e : MemEvent}
    (ht : e.time < 2 ^ bt) (ha : e.addr < 2 ^ w) :
    evalBits (bt + w) (memEventKey bt e) = e.time + 2 ^ bt * e.addr := by
  rw [memEventKey, evalBits_append w (length_padBits bt _), evalBits_padBits_bits bt e.time ht,
    evalBits_bits w e.addr ha]

/-- Sort memory events stably by `(addr, time)` via LSB radix sort on `bt + w` bits. -/
@[expose] public def sortMemEvents (bt w : ℕ) (events : List MemEvent) : List MemEvent :=
  (radixSortLSB (bt + w) (events.map fun e => (memEventKey bt e, e))).map Prod.snd
private structure MemScanState where
  ok : Bool
  hasPrev : Bool
  prevAddr : ℕ
  prevVal : ℕ
  deriving DecidableEq
private enc_structure encMemScanState : MemScanState where
  ok : encBool, hasPrev : encBool, prevAddr : encNat, prevVal : encNat
private def memScanNext (st : MemScanState) (e : MemEvent) : MemScanState :=
  let curVal := if st.hasPrev && decide (st.prevAddr = e.addr) then st.prevVal else 0
  if e.isWrite then ⟨st.ok, true, e.addr, e.val⟩
  else ⟨st.ok && decide (e.val = curVal), true, e.addr, curVal⟩
private def checkMemSorted (events : List MemEvent) : Bool :=
  (events.foldl memScanNext ⟨true, false, 0, 0⟩).ok

/-- Core unified trace-sort verifier for both `Executes` (`Sum.inl outVal`) and `ExecutesList`
(`Sum.inr outList`). -/
private def verifyAdditiveCore {r : ℕ} (p : Program .additive r)
    (w : ℕ) (input : List ℕ) (stepBound : ℕ) (outSpec : ℕ ⊕ List ℕ) (cert : List Bool) : Bool :=
  let raw := undelimit cert; let maxSnapBits := additiveTraceSnapBound p.length r w
  if prefilterFrames maxSnapBits stepBound raw then
    if decide (Fits w input.length) then
      let snaps := (frames raw).map (decodeTraceSnap r)
      match checkTraceAndHalt p w stepBound snaps with
      | none => false
      | some v =>
        let bt := Nat.size (stepBound + 1)
        match outSpec with
        | .inl outVal =>
          if decide (v = outVal) then
            let events := initMemEvents input ++ traceMemEvents p snaps
            checkMemSorted (sortMemEvents bt w events)
          else false
        | .inr outList =>
          if decide (Fits w (v + outList.length)) then
            let events := initMemEvents input ++ traceMemEvents p snaps ++
              listOutEvents v snaps.length outList
            checkMemSorted (sortMemEvents bt w events)
          else false
    else false
  else false

/-- Total deterministic trace-sort verifier for `WordRAM.Executes` over `Basis.additive`. -/
public def verifyAdditiveExec {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecQuery) (cert : List Bool) : Bool :=
  verifyAdditiveCore p q.w q.input q.stepBound (.inl q.outVal) cert

/-- Total deterministic trace-sort verifier for `WordRAM.ExecutesList` over `Basis.additive`. -/
public def verifyAdditiveExecList {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecListQuery) (cert : List Bool) : Bool :=
  verifyAdditiveCore p q.w q.input q.stepBound (.inr q.outList) cert

/-! #### Exact factorization of `sortMemEvents` and `checkMemSorted` -/
private theorem range_mul_eq_flatMap (A B : ℕ) :
    List.range (A * B) = (List.range A).flatMap fun a => (List.range B).map fun t => t + B * a := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    congr 1
    refine List.map_congr_left fun t _ => by ring
/-- Bucketed specification of `sortMemEvents` when all timestamps and addresses fit in `bt` and `w`
bits respectively. -/
public theorem sortMemEvents_eq {bt w : ℕ} {events : List MemEvent}
    (ht : ∀ e ∈ events, e.time < 2 ^ bt) (ha : ∀ e ∈ events, e.addr < 2 ^ w) :
    sortMemEvents bt w events =
      (List.range (2 ^ w)).flatMap fun a =>
        (List.range (2 ^ bt)).flatMap fun t =>
          events.filter fun e => decide (e.addr = a) && decide (e.time = t) := by
  unfold sortMemEvents
  rw [radixSortLSB_eq, Nat.pow_add, Nat.mul_comm (2 ^ bt), range_mul_eq_flatMap,
    List.flatMap_assoc, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun t ht_mem => ?_
  have ht_lt : t < 2 ^ bt := List.mem_range.mp ht_mem
  have hflt : events.filter
      ((fun p : List Bool × MemEvent => evalBits (bt + w) p.1 == t + 2 ^ bt * a) ∘
        fun e => (memEventKey bt e, e)) =
      events.filter fun e => decide (e.addr = a) && decide (e.time = t) :=
    List.filter_congr fun e he => by
      dsimp only [Function.comp_apply]
      rw [evalBits_memEventKey (ht e he) (ha e he), Bool.eq_iff_iff]
      have het := ht e he; simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
      have hdiv := congrArg (· / 2 ^ bt) heq
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos bt), Nat.div_eq_of_lt het, Nat.zero_add,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos bt), Nat.div_eq_of_lt ht_lt, Nat.zero_add] at hdiv
      exact ⟨hdiv, by nlinarith⟩
  rw [List.filter_map, List.map_map, hflt]; exact List.map_id' _

/-- Per-address memory simulation fold tracking only the current cell value `val` and validity `ok`.
-/
private def addrFoldNext (st : Bool × ℕ) (e : MemEvent) : Bool × ℕ :=
  if e.isWrite then (st.1, e.val) else (st.1 && decide (e.val = st.2), st.2)
private theorem foldl_memScanNext_bucket (a : ℕ) (es : List MemEvent)
    (hes : ∀ e ∈ es, e.addr = a) (st : MemScanState)
    (hinit : st.hasPrev = false ∨ st.prevAddr < a) :
    let fin := es.foldl memScanNext st; let af := es.foldl addrFoldNext (st.ok, 0)
    fin.ok = af.1 ∧ (fin.hasPrev = false ∨ fin.prevAddr ≤ a) ∧
      (es ≠ [] → fin.hasPrev = true ∧ fin.prevAddr = a ∧ fin.prevVal = af.2) := by
  have hstep : ∀ (xs : List MemEvent) (s : MemScanState),
      (∀ e ∈ xs, e.addr = a) → s.hasPrev = true → s.prevAddr = a →
      let fin := xs.foldl memScanNext s; let af := xs.foldl addrFoldNext (s.ok, s.prevVal)
      fin.ok = af.1 ∧ fin.hasPrev = true ∧ fin.prevAddr = a ∧ fin.prevVal = af.2 := by
    intro xs; induction xs with
    | nil => exact fun _ _ hp ha => ⟨rfl, hp, ha, rfl⟩
    | cons e _ ih =>
      intro s hxs hp ha; rw [List.foldl_cons, List.foldl_cons]
      simp only [memScanNext, addrFoldNext, hp, ha, hxs e (List.mem_cons_self ..), decide_true,
        Bool.and_self]
      cases e.isWrite <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) rfl rfl
  cases es with
  | nil => exact ⟨rfl, hinit.imp id Nat.le_of_lt, fun h => absurd rfl h⟩
  | cons e t =>
    have hea := hes e (List.mem_cons_self ..)
    have hneq : (st.hasPrev && decide (st.prevAddr = e.addr)) = false :=
      hinit.elim (fun h => by simp [h]) (fun h => by simp [show st.prevAddr ≠ e.addr by omega])
    rw [List.foldl_cons, List.foldl_cons]; unfold memScanNext; rw [hneq]
    simp only [Bool.false_eq_true, ↓reduceIte, hea, addrFoldNext]
    cases e.isWrite <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨h1, h2, h3, h4⟩ := hstep t ⟨st.ok && decide (e.val = 0), true, a, 0⟩
        (fun x hx => hes x (List.mem_cons_of_mem _ hx)) rfl rfl
      exact ⟨h1, Or.inr (le_of_eq h3), fun _ => ⟨h2, h3, h4⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hstep t ⟨st.ok, true, a, e.val⟩
        (fun x hx => hes x (List.mem_cons_of_mem _ hx)) rfl rfl
      exact ⟨h1, Or.inr (le_of_eq h3), fun _ => ⟨h2, h3, h4⟩⟩
private theorem addrFoldNext_ok_false (xs : List MemEvent) (v : ℕ) :
    (xs.foldl addrFoldNext (false, v)).1 = false := by
  induction xs generalizing v with
  | nil => rfl
  | cons e t ih =>
    rw [List.foldl_cons]; simp only [addrFoldNext]
    split_ifs; · exact ih e.val
    · simp only [Bool.false_and]; exact ih v
private theorem addrFoldNext_ok_iff (xs : List MemEvent) (ok : Bool) (v : ℕ) :
    (xs.foldl addrFoldNext (ok, v)).1 = true ↔
      ok = true ∧ (xs.foldl addrFoldNext (true, v)).1 = true := by
  cases ok <;> simp [addrFoldNext_ok_false]
private theorem checkMemSorted_range_buckets (A : ℕ) (bucket : ℕ → List MemEvent)
    (hb : ∀ a < A, ∀ e ∈ bucket a, e.addr = a) :
    checkMemSorted ((List.range A).flatMap bucket) = true ↔
      ∀ a < A, ((bucket a).foldl addrFoldNext (true, 0)).1 = true := by
  have haux : ∀ k ≤ A,
      let fin := ((List.range k).flatMap bucket).foldl memScanNext ⟨true, false, 0, 0⟩
      (fin.hasPrev = false ∨ fin.prevAddr < k) ∧
      (fin.ok = true ↔ ∀ a < k, ((bucket a).foldl addrFoldNext (true, 0)).1 = true) := by
    intro k; induction k with
    | zero => intro _; exact ⟨Or.inl rfl, by simp⟩
    | succ k ih =>
      intro hk; obtain ⟨hprev, hok_iff⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
      obtain ⟨hok_b, hprev_b, _⟩ := foldl_memScanNext_bucket k (bucket k) (hb k hk) _ hprev
      refine ⟨hprev_b.imp id fun h => by omega, ?_⟩
      rw [hok_b, addrFoldNext_ok_iff, hok_iff]
      exact ⟨fun ⟨h1, h2⟩ a ha => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl; exacts [h1 a hlt, h2],
        fun hall => ⟨fun a ha => hall a (by omega), hall k (Nat.lt_succ_self k)⟩⟩
  exact (haux A le_rfl).2

/-! ### 6. Exact soundness, completeness, and single-valuedness -/
private theorem memBlockEvents_filter_eq (base time : ℕ) (isWrite : Bool) (xs : List ℕ) (a t : ℕ) :
    (memBlockEvents base time isWrite xs).filter
        (fun e => decide (e.addr = a) && decide (e.time = t)) =
      if t = time then
        if a = base then [⟨base, time, isWrite, xs.length⟩]
        else if h : base + 1 ≤ a ∧ a - (base + 1) < xs.length then
          [⟨a, time, isWrite, xs[a - (base + 1)]'h.2⟩]
        else []
      else [] := by
  by_cases htt : t = time
  · subst htt; unfold memBlockEvents; rw [List.filter_append, List.filter_map]
    have hzip : ∀ (l : List ℕ) (k : ℕ),
        ((l.zipIdx k).filter fun p => decide (base + 1 + p.2 = a)).map
          (fun p => (⟨base + 1 + p.2, t, isWrite, p.1⟩ : MemEvent)) =
        if h : base + 1 + k ≤ a ∧ a - (base + 1 + k) < l.length then
          [(⟨a, t, isWrite, l[a - (base + 1 + k)]'h.2⟩ : MemEvent)]
        else [] := by
      intro l; induction l with
      | nil => exact fun _ => by simp
      | cons x rest ih =>
        intro k; rw [List.zipIdx_cons, List.filter_cons]
        by_cases hka : base + 1 + k = a
        · subst hka
          have htail := ih (k + 1)
          rw [dite_eq_right (by omega)] at htail
          simp only [decide_true, ↓reduceIte, List.map_cons, htail, le_refl, Nat.sub_self,
            List.length_cons, Nat.zero_lt_succ, and_self, ↓reduceDIte, List.getElem_cons_zero]
        · simp only [hka, decide_false, Bool.false_eq_true, ↓reduceIte, ih (k + 1)]
          by_cases h1 : base + 1 + k ≤ a ∧ a - (base + 1 + k) < (x :: rest).length
          · have h2 : base + 1 + (k + 1) ≤ a ∧ a - (base + 1 + (k + 1)) < rest.length := by
              simp only [List.length_cons] at h1; omega
            have hsub : a - (base + 1 + k) = a - (base + 1 + (k + 1)) + 1 := by omega
            rw [dite_eq_left h1, dite_eq_left h2]; simp only [hsub, List.getElem_cons_succ]
          · rw [dite_eq_right h1, dite_eq_right (by simp only [List.length_cons] at h1; omega)]
    have hcongr : (xs.zipIdx 0).filter
        ((fun e : MemEvent => decide (e.addr = a) && decide (e.time = t)) ∘
          fun p => (⟨base + 1 + p.2, t, isWrite, p.1⟩ : MemEvent)) =
        (xs.zipIdx 0).filter (fun p => decide (base + 1 + p.2 = a)) :=
      List.filter_congr fun _ _ => by simp
    rw [hcongr, show ((xs.zipIdx 0).filter fun p => decide (base + 1 + p.2 = a)).map
        (fun p => (⟨base + 1 + p.2, t, isWrite, p.1⟩ : MemEvent)) = _ from by
      simpa only [Nat.add_zero] using hzip xs 0]
    by_cases hab : a = base
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · simp only [htt, ↓reduceIte]
    refine List.filter_eq_nil_iff.mpr fun e he => ?_
    unfold memBlockEvents at he; simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> simp [show time ≠ t by omega]
private theorem memBlockEvents_bounds {base time w : ℕ} {isWrite : Bool} {xs : List ℕ}
    (hfit : Fits w (base + xs.length)) {e : MemEvent}
    (he : e ∈ memBlockEvents base time isWrite xs) : e.time = time ∧ e.addr < 2 ^ w := by
  unfold memBlockEvents at he; simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨⟨_, idx⟩, hzip, rfl⟩ | rfl
  · have hlt : idx < xs.length := by have := List.snd_lt_of_mem_zipIdx hzip; omega
    exact ⟨rfl, lt_of_le_of_lt (by omega : base + 1 + idx ≤ base + xs.length) hfit⟩
  · exact ⟨rfl, lt_of_le_of_lt (Nat.le_add_right base xs.length) hfit⟩
private theorem initMemEvents_filter_time_zero (input : List ℕ) (a : ℕ) :
    (initMemEvents input).filter (fun e => decide (e.addr = a) && decide (e.time = 0)) =
      if a = 0 then [⟨0, 0, true, input.length⟩]
      else if h : a - 1 < input.length then [⟨a, 0, true, input[a - 1]'h⟩]
      else [] := by
  rw [initMemEvents, memBlockEvents_filter_eq]; simp only [↓reduceIte, Nat.zero_add]
  by_cases ha0 : a = 0
  · subst ha0; rfl
  · simp only [ha0, ↓reduceIte, show 1 ≤ a by omega, true_and]
private theorem initMemEvents_filter_time_pos (input : List ℕ) (a t : ℕ) (ht : 0 < t) :
    (initMemEvents input).filter (fun e => decide (e.addr = a) && decide (e.time = t)) = [] := by
  rw [initMemEvents, memBlockEvents_filter_eq]; simp [show t ≠ 0 by omega]
private theorem stepMemEvents_time_eq {r : ℕ} (t : ℕ) (ins : Instr .additive r)
    (prev cur : TraceSnap r) (e : MemEvent) (he : e ∈ stepMemEvents t ins prev cur) :
    e.time = t := by
  cases ins with
  | op o =>
    cases o with
    | load _ _ | store _ _ => simp only [stepMemEvents, List.mem_singleton] at he; subst he; rfl
    | _ => simp [stepMemEvents] at he
  | _ => simp [stepMemEvents] at he
private theorem stepMemEventsAt_time_eq {r : ℕ} (t : ℕ) (prev cur : TraceSnap r)
    (p : Program .additive r) (e : MemEvent) (he : e ∈ stepMemEventsAt t prev cur 0 p) :
    e.time = t := by
  rw [stepMemEventsAt_eq] at he; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at he
  cases h : p[prev.pc]? with
  | none => simp [h] at he
  | some ins => rw [h] at he; exact stepMemEvents_time_eq t ins prev cur e he
private theorem stepMemEventsAt_addr_lt {r : ℕ} {w t : ℕ} {prev cur : TraceSnap r}
    {p : Program .additive r} (hchk : checkInstrAt w prev cur 0 p = true)
    (e : MemEvent) (he : e ∈ stepMemEventsAt t prev cur 0 p) : e.addr < 2 ^ w := by
  rw [checkInstrAt_eq] at hchk; rw [stepMemEventsAt_eq] at he
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hchk he
  cases h : p[prev.pc]? with
  | none => simp [h] at he
  | some ins =>
    rw [h] at hchk he; cases ins with
    | op o =>
      cases o with
      | load _ _ | store _ _ =>
        simp only [stepMemEvents, List.mem_singleton] at he; subst he
        simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq, fits_iff] at hchk
        exact hchk.1.1
      | _ => simp [stepMemEvents] at he
    | _ => simp [stepMemEvents] at he
private theorem traceMemEventsAux_filter_eq {r : ℕ} (p : Program .additive r) :
    ∀ (rest : List (TraceSnap r)) (idx : ℕ) (prev : TraceSnap r) (a t : ℕ),
      (traceMemEventsAux p true idx prev rest).filter
          (fun e => decide (e.addr = a) && decide (e.time = t)) =
        if h : idx < t ∧ t - (idx + 1) < rest.length then
          (stepMemEventsAt t ((prev :: rest)[t - (idx + 1)]'(by simp; omega))
            (rest[t - (idx + 1)]'h.2) 0 p).filter fun e => decide (e.addr = a)
        else []
  | [], _, _, _, _ => by simp [traceMemEventsAux]
  | cur :: tail, idx, prev, a, t => by
    rw [traceMemEventsAux, List.filter_append, traceMemEventsAux_filter_eq p tail (idx + 1) cur a t]
    by_cases ht : t = idx + 1
    · subst ht
      have hleft : (stepMemEventsAt (idx + 1) prev cur 0 p).filter
          (fun e => decide (e.addr = a) && decide (e.time = idx + 1)) =
          (stepMemEventsAt (idx + 1) prev cur 0 p).filter fun e => decide (e.addr = a) :=
        List.filter_congr fun e he => by simp [stepMemEventsAt_time_eq _ _ _ _ e he]
      simp [hleft]
    · have hleft : (stepMemEventsAt (idx + 1) prev cur 0 p).filter
          (fun e => decide (e.addr = a) && decide (e.time = t)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he => by
          have := stepMemEventsAt_time_eq _ _ _ _ e he; simp [show e.time ≠ t by omega]
      rw [hleft, List.nil_append]
      by_cases hgt : idx + 1 < t ∧ t - (idx + 2) < tail.length
      · have hsub : t - (idx + 1) = (t - (idx + 1 + 1)) + 1 := by omega
        rw [dite_eq_left (by simp; omega : idx < t ∧ t - (idx + 1) < (cur :: tail).length),
          dite_eq_left (by omega : idx + 1 < t ∧ t - (idx + 1 + 1) < tail.length)]
        congr 2 <;> simp only [hsub, List.getElem_cons_succ]
      · rw [dite_eq_right (by simp; omega : ¬ (idx < t ∧ t - (idx + 1) < (cur :: tail).length)),
          dite_eq_right (by omega : ¬ (idx + 1 < t ∧ t - (idx + 1 + 1) < tail.length))]
private theorem traceMemEvents_filter_eq {r : ℕ} (p : Program .additive r)
    (snaps : List (TraceSnap r)) (a t : ℕ) :
    (traceMemEvents p snaps).filter (fun e => decide (e.addr = a) && decide (e.time = t)) =
      if h : 0 < t ∧ t < snaps.length then
        (stepMemEventsAt t (snaps[t - 1]'(by omega)) (snaps[t]'h.2) 0 p).filter
          fun e => decide (e.addr = a)
      else [] := by
  cases snaps with
  | nil => simp [traceMemEvents, traceMemEventsAux]
  | cons s0 rest =>
    unfold traceMemEvents; rw [traceMemEventsAux, traceMemEventsAux_filter_eq]
    rcases t with _ | t; · simp
    · by_cases hlt : t < rest.length
      · rw [dite_eq_left (by simp; omega : 0 < t + 1 ∧ t + 1 < (s0 :: rest).length),
          dite_eq_left (by omega : 0 < t + 1 ∧ t + 1 - 1 < rest.length)]
        simp only [Nat.add_sub_cancel, List.getElem_cons_succ]
      · rw [dite_eq_right (by simp; omega : ¬ (0 < t + 1 ∧ t + 1 < (s0 :: rest).length)),
          dite_eq_right (by omega : ¬ (0 < t + 1 ∧ t + 1 - 1 < rest.length))]
private theorem traceMemEvents_mem_bounds {r : ℕ} {w : ℕ} {p : Program .additive r}
    {snaps : List (TraceSnap r)} (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (e : MemEvent) (he : e ∈ traceMemEvents p snaps) :
    e.addr < 2 ^ w ∧ 0 < e.time ∧ e.time < snaps.length := by
  have hflt : e ∈ (traceMemEvents p snaps).filter
      (fun x => decide (x.addr = e.addr) && decide (x.time = e.time)) :=
    List.mem_filter.mpr ⟨he, by simp⟩
  rw [traceMemEvents_filter_eq] at hflt
  split_ifs at hflt with h
  · have hmem := (List.mem_filter.mp hflt).1
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.1) with ⟨k, hk⟩
    have hlt : k + 1 < snaps.length := by omega
    have hchk := hsteps k hlt
    have hmem' : e ∈ stepMemEventsAt (k + 1) (snaps[k]'(by omega)) (snaps[k + 1]'hlt) 0 p := by
      have h1 : snaps[e.time - 1]'(by omega) = snaps[k]'(by omega) := by congr 1; omega
      have h2 : snaps[e.time]'h.2 = snaps[k + 1]'hlt := by congr 1
      rw [h1, h2, hk] at hmem; exact hmem
    exact ⟨stepMemEventsAt_addr_lt hchk e hmem', h.1, h.2⟩
  · simp at hflt

/-- Memory evolution induced by executing store instructions along `snaps`. -/
private def snapMem {r : ℕ} (p : Program .additive r) (input : List ℕ)
    (snaps : List (TraceSnap r)) : ℕ → ℕ → ℕ
  | 0 => (Data.init input : Data r).mem
  | k + 1 =>
    match snaps[k]? with
    | none => snapMem p input snaps k
    | some prev =>
      match p[prev.pc]? with
      | some (.op (.store a s)) =>
        Function.update (snapMem p input snaps k) (prev.regs a) (prev.regs s)
      | _ => snapMem p input snaps k

/-- Single-step memory consistency predicate at step `k` and address `a`. -/
private def LoadMatchesAt {r : ℕ} (p : Program .additive r) (input : List ℕ)
    (snaps : List (TraceSnap r)) (a k : ℕ) : Prop :=
  match snaps[k]?, snaps[k + 1]? with
  | some prev, some cur =>
    match p[prev.pc]? with
    | some (.op (.load d addrReg)) =>
      prev.regs addrReg = a → cur.regs d = snapMem p input snaps k a
    | _ => True
  | _, _ => True
private theorem addrFold_init_eq (input : List ℕ) (a : ℕ) :
    ((initMemEvents input).filter (fun e => decide (e.addr = a) && decide (e.time = 0))).foldl
        addrFoldNext (true, 0) =
      (true, (Data.init input : Data 0).mem a) := by
  rw [initMemEvents_filter_time_zero]
  by_cases ha0 : a = 0
  · subst ha0; simp [addrFoldNext]
  · by_cases hlt : a - 1 < input.length
    · simp [ha0, hlt, addrFoldNext, Data.init, List.getD_eq_getElem?_getD]
    · simp [ha0, hlt, Data.init, List.getD_eq_getElem?_getD]
private theorem addrFold_trace_prefix {r : ℕ} (p : Program .additive r) (input : List ℕ)
    (snaps : List (TraceSnap r)) (a : ℕ) : ∀ t ≤ snaps.length - 1,
      let es := (List.range (t + 1)).flatMap fun j =>
        (initMemEvents input ++ traceMemEvents p snaps).filter
          (fun e => decide (e.addr = a) && decide (e.time = j))
      let res := es.foldl addrFoldNext (true, 0)
      res.2 = snapMem p input snaps t a ∧ (res.1 = true ↔ ∀ k < t, LoadMatchesAt p input snaps a k)
  | 0, _ => by
    simp only [Nat.zero_add, List.range_one, List.flatMap_singleton, List.filter_append,
      traceMemEvents_filter_eq, lt_self_iff_false, false_and, ↓reduceDIte, List.append_nil]
    rw [addrFold_init_eq]; exact ⟨rfl, by simp⟩
  | t + 1, ht => by
    obtain ⟨hval, hok_iff⟩ := addrFold_trace_prefix p input snaps a t (by omega); dsimp only
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
    have hlt_t : t < snaps.length := by omega
    have hlt_t1 : t + 1 < snaps.length := by omega
    have hflt : (initMemEvents input ++ traceMemEvents p snaps).filter
        (fun e => decide (e.addr = a) && decide (e.time = t + 1)) =
        (stepMemEventsAt (t + 1) (snaps[t]'hlt_t) (snaps[t + 1]'hlt_t1) 0 p).filter
          fun e => decide (e.addr = a) := by
      rw [List.filter_append, initMemEvents_filter_time_pos input a (t + 1) (Nat.succ_pos t),
        List.nil_append, traceMemEvents_filter_eq]
      simp [show 0 < t + 1 ∧ t + 1 < snaps.length by omega]
    rw [hflt, stepMemEventsAt_eq]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hprev_eq : snaps[t]? = some (snaps[t]'hlt_t) := List.getElem?_eq_getElem hlt_t
    have hcur_eq : snaps[t + 1]? = some (snaps[t + 1]'hlt_t1) := List.getElem?_eq_getElem hlt_t1
    have htriv : ∀ {P : Prop}, (P ↔ ∀ k < t, LoadMatchesAt p input snaps a k) →
        LoadMatchesAt p input snaps a t → (P ↔ ∀ k < t + 1, LoadMatchesAt p input snaps a k) :=
      fun h hm => h.trans ⟨fun hall k hk =>
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hall k) (fun heq => heq ▸ hm),
        fun hall k hk => hall k (by omega)⟩
    cases hp : p[(snaps[t]'hlt_t).pc]? with
    | none =>
      simp only [List.filter_nil, List.foldl_nil, snapMem, hprev_eq, hp]
      exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
    | some ins =>
      cases ins with
      | op o =>
        cases o with
        | load d addrReg =>
          simp only [stepMemEvents, snapMem, hprev_eq, hp]
          by_cases ha_eq : (snaps[t]'hlt_t).regs addrReg = a
          · simp only [List.filter_cons, ha_eq, decide_true, ↓reduceIte, List.filter_nil,
              List.foldl_cons, List.foldl_nil, addrFoldNext, Bool.false_eq_true, hval]
            refine ⟨trivial, ?_⟩; rw [Bool.and_eq_true, decide_eq_true_eq, hok_iff]
            exact ⟨fun ⟨h1, h2⟩ k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h1 k)
              (fun heq => heq ▸ by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp, h2]),
              fun h => ⟨fun k hk => h k (by omega), by
                have ht' := h t (Nat.lt_succ_self t)
                simp only [LoadMatchesAt, hprev_eq, hcur_eq, hp] at ht'; exact ht' ha_eq⟩⟩
          · simp only [List.filter_cons, ha_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_nil, List.foldl_nil]
            exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp, ha_eq])⟩
        | store addrReg srcReg =>
          simp only [stepMemEvents, snapMem, hprev_eq, hp]
          by_cases ha_eq : (snaps[t]'hlt_t).regs addrReg = a
          · simp only [List.filter_cons, ha_eq, decide_true, ↓reduceIte, List.filter_nil,
              List.foldl_cons, List.foldl_nil, addrFoldNext, Function.update_self]
            exact ⟨trivial, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
          · simp only [List.filter_cons, ha_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_nil, List.foldl_nil, Function.update_of_ne (Ne.symm ha_eq)]
            exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
        | _ =>
          simp only [stepMemEvents, List.filter_nil, List.foldl_nil, snapMem, hprev_eq, hp]
          exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
      | _ =>
        simp only [stepMemEvents, List.filter_nil, List.foldl_nil, snapMem, hprev_eq, hp]
        exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
private theorem next_of_checkInstr_and_load {r : ℕ} {w : ℕ} {p : Program .additive r}
    {input : List ℕ} {snaps : List (TraceSnap r)} {k : ℕ} (hk : k + 1 < snaps.length)
    (hchk : checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (hload : ∀ a < 2 ^ w, LoadMatchesAt p input snaps a k) :
    Next w p ⟨(snaps[k]'(by omega)).pc, ⟨(snaps[k]'(by omega)).regs, snapMem p input snaps k⟩⟩
      ⟨(snaps[k + 1]'hk).pc, ⟨(snaps[k + 1]'hk).regs, snapMem p input snaps (k + 1)⟩⟩ := by
  have hprev_eq : snaps[k]? = some (snaps[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hcur_eq : snaps[k + 1]? = some (snaps[k + 1]'hk) := List.getElem?_eq_getElem hk
  rw [checkInstrAt_eq] at hchk
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hchk
  unfold Next step
  cases hp : p[(snaps[k]'(by omega)).pc]? with
  | none => simp [hp] at hchk
  | some ins =>
    rw [hp] at hchk
    cases ins with
    | op o =>
      cases o with
      | const d v =>
        simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_const, Data.put_of_fits hchk.1.1, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2])
      | copy d s =>
        simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_copy, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1, hchk.2])
      | alu f d args =>
        simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_alu, additiveOp_interp_eq, Option.bind_some, Data.put_of_fits hchk.1.1,
          snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2])
      | load d addrReg =>
        simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hlm := hload ((snaps[k]'(by omega)).regs addrReg) hchk.1.1
        unfold LoadMatchesAt at hlm
        rw [hprev_eq, hcur_eq] at hlm
        dsimp only at hlm
        rw [hp] at hlm
        simp only [Op.eval_load, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2, hlm rfl])
      | store addrReg srcReg =>
        simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_store, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2])
    | jump t =>
      simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [snapMem, hprev_eq, hp]
      exact congrArg Outcome.next (by ext <;> simp [hchk.1, hchk.2])
    | branch c t =>
      cases c <;>
        (simp only [checkInstr, Bool.and_eq_true, decide_eq_true_eq] at hchk
         simp only [Cond.holds_eq, Cond.holds_lt, snapMem, hprev_eq, hp]
         exact congrArg Outcome.next (by ext <;> simp [hchk.1, hchk.2]))
    | halt _ | rand _ _ => simp [checkInstr] at hchk
private theorem runs_of_trace {r : ℕ} {w : ℕ} {p : Program .additive r} {input : List ℕ}
    {snaps : List (TraceSnap r)} (hne : snaps ≠ [])
    (hpc0 : (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0)
    (hregs0 : (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = fun _ => 0)
    (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (hloads : ∀ a < 2 ^ w, ∀ k < snaps.length - 1, LoadMatchesAt p input snaps a k) :
    Runs w p (.init input)
      ⟨(snaps.getLast hne).pc, ⟨(snaps.getLast hne).regs,
        snapMem p input snaps (snaps.length - 1)⟩⟩ (snaps.length - 1) := by
  have haux : ∀ k (hk : k < snaps.length),
      Runs w p (.init input) ⟨(snaps[k]'hk).pc, ⟨(snaps[k]'hk).regs, snapMem p input snaps k⟩⟩ k :=
    fun k => by
      induction k with
      | zero =>
        intro hk
        rw [show (⟨(snaps[0]'hk).pc, ⟨(snaps[0]'hk).regs, snapMem p input snaps 0⟩⟩ : State r) =
          .init input by ext <;> simp [State.init, hpc0, hregs0, snapMem]]; exact .refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).tail _ _ _ _
          (next_of_checkInstr_and_load hk (hsteps k hk) fun a ha => hloads a ha k (by omega))
  have hlast := haux (snaps.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
  rwa [← List.getLast_eq_getElem hne] at hlast
private theorem step_halt_of_haltOutputRegAt {r : ℕ} {w : ℕ} {p : Program .additive r}
    {s : TraceSnap r} {mem : ℕ → ℕ} {v : ℕ} (hh : haltOutputRegAt s 0 p = some v) :
    step w p ⟨s.pc, ⟨s.regs, mem⟩⟩ = .halt v := by
  rw [haltOutputRegAt_eq] at hh; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hh
  unfold step; cases hp : p[s.pc]? with
  | none => simp [hp] at hh
  | some ins =>
    rw [hp] at hh; cases ins with
    | halt i => simp only [Option.some.injEq] at hh; simp [hh]
    | _ => simp at hh
private theorem haltOutputRegAt_of_step_halt {r : ℕ} {w : ℕ} {p : Program .additive r}
    {t : State r} {v : ℕ} (hh : step w p t = .halt v) :
    t.pc < p.length ∧ haltOutputRegAt ⟨t.pc, t.data.regs⟩ 0 p = some v := by
  unfold step at hh; rw [haltOutputRegAt_eq]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases hp : p[t.pc]? with
  | none => simp [hp] at hh
  | some ins =>
    rw [hp] at hh; refine ⟨(List.getElem?_eq_some_iff.mp hp).1, ?_⟩
    cases ins with
    | halt i => simp only [Outcome.halt.injEq] at hh; simp [hh]
    | op _ => simp only at hh; split at hh <;> cases hh
    | _ => cases hh
private theorem filter_bucket_addr_eq (events : List MemEvent) (bt a : ℕ) :
    ∀ e ∈ (List.range (2 ^ bt)).flatMap
      (fun t => events.filter fun e => decide (e.addr = a) && decide (e.time = t)), e.addr = a := by
  intro e he; obtain ⟨_, _, he'⟩ := List.mem_flatMap.mp he
  have hm := (List.mem_filter.mp he').2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1
private theorem base_events_bounds {r : ℕ} {w stepBound : ℕ} {p : Program .additive r}
    {input : List ℕ} {snaps : List (TraceSnap r)}
    (hfit : Fits w input.length) (hlen : snaps.length ≤ stepBound)
    (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) :
    (∀ e ∈ initMemEvents input ++ traceMemEvents p snaps, e.time < 2 ^ Nat.size (stepBound + 1)) ∧
    (∀ e ∈ initMemEvents input ++ traceMemEvents p snaps, e.addr < 2 ^ w) := by
  have hfit0 : Fits w (0 + input.length) := by simpa using hfit
  constructor <;> (intro e he; rw [List.mem_append] at he; rcases he with he | he)
  · rw [(memBlockEvents_bounds hfit0 he).1]; exact Nat.two_pow_pos _
  · obtain ⟨_, _, hlt⟩ := traceMemEvents_mem_bounds hsteps e he
    exact (by omega : e.time < stepBound + 1).trans (Nat.lt_size_self _)
  · exact (memBlockEvents_bounds hfit0 he).2
  · exact (traceMemEvents_mem_bounds hsteps e he).1
private theorem mem_check_with_extra_iff {r : ℕ} {w stepBound : ℕ} {p : Program .additive r}
    {input : List ℕ} {snaps : List (TraceSnap r)} {extra : List MemEvent} (hne : snaps ≠ [])
    (hfit_in : Fits w input.length) (hlen : snaps.length ≤ stepBound)
    (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (hextra : ∀ e ∈ extra, e.time = snaps.length ∧ e.addr < 2 ^ w) :
    checkMemSorted (sortMemEvents (Nat.size (stepBound + 1)) w
      (initMemEvents input ++ traceMemEvents p snaps ++ extra)) = true ↔
      ∀ a < 2 ^ w, (∀ k < snaps.length - 1, LoadMatchesAt p input snaps a k) ∧
        ((extra.filter (fun e => decide (e.addr = a) && decide (e.time = snaps.length))).foldl
          addrFoldNext (true, snapMem p input snaps (snaps.length - 1) a)).1 = true := by
  set bt := Nat.size (stepBound + 1)
  set events := initMemEvents input ++ traceMemEvents p snaps ++ extra
  obtain ⟨ht_base, ha_base⟩ := base_events_bounds hfit_in hlen hsteps
  have ht_bd : ∀ e ∈ events, e.time < 2 ^ bt := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact ht_base e he
    · rw [(hextra e he).1]
      exact (by omega : snaps.length < stepBound + 1).trans (Nat.lt_size_self _)
  have ha_bd : ∀ e ∈ events, e.addr < 2 ^ w := fun e he =>
    (List.mem_append.mp he).elim (ha_base e) fun he => (hextra e he).2
  rw [sortMemEvents_eq ht_bd ha_bd,
    checkMemSorted_range_buckets _ _ fun a _ => filter_bucket_addr_eq _ bt a]
  have hpos := List.length_pos_of_ne_nil hne
  have hle_bt : snaps.length + 1 ≤ 2 ^ bt :=
    (by omega : snaps.length + 1 ≤ stepBound + 1).trans (Nat.lt_size_self _).le
  have hex_ne : ∀ a j, j ≠ snaps.length →
      extra.filter (fun e => decide (e.addr = a) && decide (e.time = j)) = [] := fun a j hj =>
    List.filter_eq_nil_iff.mpr fun e he => by simp [(hextra e he).1, Ne.symm hj]
  refine forall₂_congr fun a _ => ?_
  have hsplit : List.range (2 ^ bt) = (List.range (snaps.length - 1 + 1) ++ [snaps.length]) ++
      (List.range (2 ^ bt - (snaps.length + 1))).map (· + (snaps.length + 1)) := by
    conv_lhs =>
      rw [show 2 ^ bt = (snaps.length + 1) + (2 ^ bt - (snaps.length + 1)) by omega,
        List.range_add, List.range_succ]
    exact congrArg₂ (· ++ ·) (congrArg (· ++ [snaps.length]) (congrArg List.range (by omega)))
      (List.map_congr_left fun _ _ => by omega)
  have htail : ((List.range (2 ^ bt - (snaps.length + 1))).map (· + (snaps.length + 1))).flatMap
      (fun j => events.filter (fun e => decide (e.addr = a) && decide (e.time = j))) = [] :=
    List.flatMap_eq_nil_iff.mpr fun j hj => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      rw [List.filter_append, List.filter_append,
        initMemEvents_filter_time_pos input a _ (by omega),
        traceMemEvents_filter_eq, hex_ne a _ (by omega)]
      simp [show ¬ (k + (snaps.length + 1) < snaps.length) by omega]
  have hpref : (List.range (snaps.length - 1 + 1)).flatMap
      (fun j => events.filter (fun e => decide (e.addr = a) && decide (e.time = j))) =
      (List.range (snaps.length - 1 + 1)).flatMap (fun j =>
        (initMemEvents input ++ traceMemEvents p snaps).filter
          (fun e => decide (e.addr = a) && decide (e.time = j))) :=
    List.flatMap_congr fun j hj => by
      have := List.mem_range.mp hj; rw [List.filter_append, hex_ne a j (by omega), List.append_nil]
  have hout : events.filter (fun e => decide (e.addr = a) && decide (e.time = snaps.length)) =
      extra.filter (fun e => decide (e.addr = a) && decide (e.time = snaps.length)) := by
    rw [List.filter_append, List.filter_append, initMemEvents_filter_time_pos input a _ hpos,
      traceMemEvents_filter_eq]; simp
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
    List.foldl_append, htail, List.foldl_nil, hpref, hout]
  obtain ⟨hval_m, hok_m⟩ := addrFold_trace_prefix p input snaps a (snaps.length - 1) le_rfl
  generalize hpRes : ((List.range (snaps.length - 1 + 1)).flatMap fun j =>
    (initMemEvents input ++ traceMemEvents p snaps).filter
      (fun e => decide (e.addr = a) && decide (e.time = j))).foldl addrFoldNext (true, 0) = pRes
  rcases pRes with ⟨pok, pval⟩; rw [hpRes] at hval_m hok_m
  dsimp only at hval_m hok_m; rw [addrFoldNext_ok_iff, hval_m, hok_m]

/-- Shared soundness unpacking for `verifyAdditiveCore` on both scalar and list outputs. -/
private theorem verifyAdditiveCore_sound {r : ℕ} {p : Program .additive r}
    {w stepBound : ℕ} {input : List ℕ} {outSpec : ℕ ⊕ List ℕ} {cert : List Bool}
    (h : verifyAdditiveCore p w input stepBound outSpec cert = true) :
    let snaps := (frames (undelimit cert)).map (decodeTraceSnap r)
    ∃ (hne : snaps ≠ []) (v : ℕ),
      Fits w input.length ∧ snaps.length ≤ stepBound ∧
      (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0 ∧
      (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = (fun _ => 0) ∧
      (∀ k (hk : k + 1 < snaps.length),
        checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
      haltOutputRegAt (snaps.getLast hne) 0 p = some v ∧
      match outSpec with
      | .inl outVal => v = outVal ∧
          checkMemSorted (sortMemEvents (Nat.size (stepBound + 1)) w
            (initMemEvents input ++ traceMemEvents p snaps)) = true
      | .inr outList => Fits w (v + outList.length) ∧
          checkMemSorted (sortMemEvents (Nat.size (stepBound + 1)) w
            (initMemEvents input ++ traceMemEvents p snaps ++
              listOutEvents v snaps.length outList)) = true := by
  unfold verifyAdditiveCore at h
  dsimp only at h
  split_ifs at h with hpre hfit_in
  · replace hfit_in : Fits w input.length := of_decide_eq_true hfit_in
    set snaps := (frames (undelimit cert)).map (decodeTraceSnap r)
    cases hchk : checkTraceAndHalt p w stepBound snaps with
    | none => simp [hchk] at h
    | some v =>
      rw [hchk] at h
      obtain ⟨hne, hlen, hpc0, hregs0, hsteps, hhalt⟩ :=
        (checkTraceAndHalt_eq_some_iff p w stepBound snaps v).mp hchk
      refine ⟨hne, v, hfit_in, hlen, hpc0, hregs0, hsteps, hhalt, ?_⟩
      cases outSpec with
      | inl outVal =>
        simp only at h
        split_ifs at h with hv
        exact ⟨of_decide_eq_true hv, h⟩
      | inr outList =>
        simp only at h
        split_ifs at h with hfit_out
        exact ⟨of_decide_eq_true hfit_out, h⟩

/-- **Soundness of `verifyAdditiveExec`.** Any accepted certificate witnesses a genuine halting
`WordRAM.Executes` run of at most `q.stepBound` instructions. -/
public theorem verifyAdditiveExec_sound {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecQuery} {cert : List Bool} (h : verifyAdditiveExec p q cert = true) :
    ∃ steps ≤ q.stepBound, Executes q.w p (.init q.input) q.outVal steps := by
  obtain ⟨hne, v, hfit_in, hlen, hpc0, hregs0, hsteps, hhalt, rfl, hmem_chk⟩ :=
    verifyAdditiveCore_sound h
  have hpos := List.length_pos_of_ne_nil hne
  have hmem := (mem_check_with_extra_iff (extra := []) hne hfit_in hlen hsteps
    (by simp)).mp (by simpa using hmem_chk)
  exact ⟨_, hlen, _, _ - 1,
    runs_of_trace hne hpc0 hregs0 hsteps fun a ha => (hmem a ha).1,
    step_halt_of_haltOutputRegAt hhalt, by omega⟩

/-- **Soundness of `verifyAdditiveExecList`.** Any accepted certificate witnesses a genuine halting
`WordRAM.ExecutesList` run of at most `q.stepBound` instructions. -/
public theorem verifyAdditiveExecList_sound {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecListQuery} {cert : List Bool} (h : verifyAdditiveExecList p q cert = true) :
    ∃ steps ≤ q.stepBound, ExecutesList q.w p (.init q.input) q.outList steps := by
  obtain ⟨hne, v, hfit_in, hlen, hpc0, hregs0, hsteps, hhalt, hfit_out, hmem_chk⟩ :=
    verifyAdditiveCore_sound h
  set snaps := (frames (undelimit cert)).map (decodeTraceSnap r)
  have hpos := List.length_pos_of_ne_nil hne
  have hpair_ok := (mem_check_with_extra_iff hne hfit_in hlen hsteps
    fun _ he => memBlockEvents_bounds hfit_out he).mp hmem_chk
  have houtList : outputList (snapMem p q.input snaps (snaps.length - 1)) v = q.outList := by
    rw [outputList_eq_iff]
    refine ⟨?_, fun j => ?_⟩
    · have hv_ok := (hpair_ok v (lt_of_le_of_lt (Nat.le_add_right _ _) hfit_out)).2
      rw [memBlockEvents_filter_eq] at hv_ok
      simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, addrFoldNext,
        Bool.false_eq_true, Bool.true_and, decide_eq_true_eq] at hv_ok
      exact hv_ok.symm
    · have hj_islt : j.val < q.outList.length := j.isLt
      have hj_ok := (hpair_ok (v + 1 + j.val)
        (lt_of_le_of_lt (by omega : v + 1 + j.val ≤ v + q.outList.length) hfit_out)).2
      rw [memBlockEvents_filter_eq, ite_eq_left rfl,
        ite_eq_right (by omega : v + 1 + j.val ≠ v),
        dite_eq_left ⟨by omega, by omega⟩] at hj_ok
      simp only [List.foldl_cons, List.foldl_nil, addrFoldNext, Bool.false_eq_true,
        ↓reduceIte, Bool.true_and, decide_eq_true_eq, Nat.add_sub_cancel_left] at hj_ok
      exact hj_ok.symm
  exact ⟨snaps.length, hlen, _, snaps.length - 1, v,
    runs_of_trace hne hpc0 hregs0 hsteps fun a ha => (hpair_ok a ha).1,
    step_halt_of_haltOutputRegAt hhalt, houtList, hfit_out, by omega⟩

/-! #### Completeness: building the canonical trace certificate from a halting run -/

/-- Single-step completeness for `checkInstrAt`, load consistency, and memory update. -/
private theorem next_checkInstr_and_mem {r : ℕ} {w : ℕ} {p : Program .additive r}
    {u t : State r} (hub : u.data.Bounded w) (hstep : Next w p u t) :
    let sn : TraceSnap r := ⟨t.pc, t.data.regs⟩
    u.pc < p.length ∧ checkInstrAt w ⟨u.pc, u.data.regs⟩ sn 0 p = true ∧
    (∀ a < 2 ^ w, match p[u.pc]? with
      | some (.op (.load d addrReg)) => u.data.regs addrReg = a → sn.regs d = u.data.mem a
      | _ => True) ∧
    (match p[u.pc]? with
      | some (.op (.store a s)) => Function.update u.data.mem (u.data.regs a) (u.data.regs s)
      | _ => u.data.mem) = t.data.mem := by
  dsimp only
  unfold Next step at hstep
  cases hp : p[u.pc]? with
  | none => simp [hp] at hstep
  | some ins =>
    rw [hp] at hstep
    have hupc := (List.getElem?_eq_some_iff.mp hp).1
    rw [checkInstrAt_eq]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hp]
    cases ins with
    | op o =>
      cases o with
      | const d v =>
        simp only [Op.eval_const, Data.put] at hstep
        split_ifs at hstep with hfitv
        cases hstep
        exact ⟨hupc, by simp [checkInstr, hfitv], fun _ _ => trivial, rfl⟩
      | copy d s =>
        simp only [Op.eval_copy] at hstep
        cases hstep
        exact ⟨hupc, by simp [checkInstr], fun _ _ => trivial, rfl⟩
      | alu f d args =>
        simp only [Op.eval_alu, additiveOp_interp_eq, Option.bind_some, Data.put] at hstep
        split_ifs at hstep with hfitv
        cases hstep
        exact ⟨hupc, by simp [checkInstr, hfitv], fun _ _ => trivial, rfl⟩
      | load d addrReg =>
        simp only [Op.eval_load] at hstep
        cases hstep
        exact ⟨hupc, by simp [checkInstr, hub.1 addrReg, Data.set_regs],
          fun _ _ ha => by simp [ha], rfl⟩
      | store addrReg srcReg =>
        simp only [Op.eval_store] at hstep
        cases hstep
        exact ⟨hupc, by simp [checkInstr, hub.1 addrReg], fun _ _ => trivial, rfl⟩
    | jump target =>
      cases hstep
      exact ⟨hupc, by simp [checkInstr], fun _ _ => trivial, rfl⟩
    | branch c target =>
      cases c <;>
        (cases hstep
         exact ⟨hupc, by simp [checkInstr, Cond.holds_eq, Cond.holds_lt], fun _ _ => trivial, rfl⟩)
    | halt _ | rand _ _ => cases hstep

/-- Extract the chronological list of `m + 1` snapshots along a `Runs` derivation. -/
private theorem exists_trace_of_runs {r : ℕ} {w : ℕ} {p : Program .additive r} {input : List ℕ}
    {t : State r} {m : ℕ} (hfit : InputFits w input) (hruns : Runs w p (.init input) t m) :
    ∃ snaps : List (TraceSnap r), ∃ (hne : snaps ≠ []),
        snaps.length = m + 1 ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0 ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = (fun _ => 0) ∧
        (snaps.getLast hne) = ⟨t.pc, t.data.regs⟩ ∧
        snapMem p input snaps m = t.data.mem ∧
        (∀ s ∈ snaps, (∀ i, s.regs i < 2 ^ w)) ∧
        (∀ k (hk : k < snaps.length), k < m → (snaps[k]'hk).pc < p.length) ∧
        (∀ k (hk : k + 1 < snaps.length),
          checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
        (∀ a < 2 ^ w, ∀ k < m, LoadMatchesAt p input snaps a k) := by
  induction m generalizing t with
  | zero =>
    cases hruns
    refine ⟨[zeroSnap r], List.cons_ne_nil _ _, rfl, rfl, rfl, rfl, rfl,
      fun s hs _ => by
        simp only [List.mem_singleton] at hs
        subst hs
        exact Nat.two_pow_pos w,
      fun _ _ hk => by omega, fun _ hk => by simp at hk, fun _ _ _ hk => by omega⟩
  | succ m ih =>
    obtain ⟨u, hpre, hstep⟩ : ∃ u, Runs w p (.init input) u m ∧ Next w p u t := by
      cases hruns
      exact ⟨_, ‹_›, ‹_›⟩
    obtain ⟨snaps, hne, hlen, hpc0, hregs0, hlast, hmem, hregs_lt, hpc_lt, hchk, hloads⟩ := ih hpre
    have hub := Runs.bounded_init hpre hfit
    have htb := Runs.bounded_init hruns hfit
    let sn : TraceSnap r := ⟨t.pc, t.data.regs⟩
    have hsnap_last : snaps[m]'(by omega) = ⟨u.pc, u.data.regs⟩ := by
      simpa only [show snaps.length - 1 = m by omega] using
        (List.getLast_eq_getElem hne).symm.trans hlast
    have hmem_pres : ∀ j ≤ m, snapMem p input (snaps ++ [sn]) j = snapMem p input snaps j := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ihj =>
        intro hj
        simp only [snapMem, ihj (by omega)]
        rw [List.getElem?_append_left (by omega)]
    have hstep_ok := next_checkInstr_and_mem hub hstep
    refine ⟨snaps ++ [sn], by simp, by simp [hlen],
      by rw [List.getElem_append_left (by omega)]; exact hpc0,
      by rw [List.getElem_append_left (by omega)]; exact hregs0, by simp [sn], ?_,
      fun s hs => (List.mem_append.mp hs).elim (hregs_lt s)
        fun h => (List.mem_singleton.mp h) ▸ fun i => htb.1 i,
      fun k _ hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
        (fun hlt => by
          rw [List.getElem_append_left (by omega)]
          exact hpc_lt k (by omega) hlt)
        (fun heq => by
          subst k
          rw [List.getElem_append_left (by omega), hsnap_last]
          exact hstep_ok.1),
      fun k hk => by
        simp only [List.length_append, List.length_singleton, hlen] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : k < m + 1) with hlt | heq
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hchk k (by omega)
        · subst k
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), hsnap_last]
          simpa [show m + 1 - snaps.length = 0 by omega] using hstep_ok.2.1,
      fun a ha k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hl := hloads a ha k hlt
          unfold LoadMatchesAt at hl ⊢
          rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            hmem_pres k (by omega)]
        · subst k
          unfold LoadMatchesAt
          rw [List.getElem?_append_left (by omega : m < snaps.length),
            List.getElem?_eq_getElem (by omega : m < snaps.length), hsnap_last,
            List.getElem?_append_right (by omega : snaps.length ≤ m + 1)]
          simp only [show m + 1 - snaps.length = 0 by omega, List.getElem?_cons_zero,
            hmem_pres m le_rfl, hmem]
          exact hstep_ok.2.2.1 a ha⟩
    simp only [snapMem, hmem_pres m le_rfl, hmem,
      List.getElem?_append_left (by omega : m < snaps.length),
      List.getElem?_eq_getElem (by omega : m < snaps.length), hsnap_last]
    exact hstep_ok.2.2.2

/-- Build the canonical padded trace certificate for a halting `Runs` execution. -/
private theorem canonical_trace_cert {r : ℕ} {w stepBound L m v : ℕ} {p : Program .additive r}
    {input : List ℕ} {t : State r} (hfit : InputFits w input) (hm : m + 1 ≤ stepBound)
    (hruns : Runs w p (.init input) t m) (hhalt : step w p t = .halt v)
    (hL : additiveCertLen p.length r w stepBound ≤ L) :
    ∃ (cert : List Bool) (snaps : List (TraceSnap r)),
      cert.length = L ∧
      prefilterFrames (additiveTraceSnapBound p.length r w) stepBound (undelimit cert) = true ∧
      (frames (undelimit cert)).map (decodeTraceSnap r) = snaps ∧
      checkTraceAndHalt p w stepBound snaps = some v ∧ snaps.length = m + 1 ∧
      snapMem p input snaps m = t.data.mem ∧
      (∀ k (hk : k + 1 < snaps.length),
        checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
      (∀ a < 2 ^ w, ∀ k < m, LoadMatchesAt p input snaps a k) := by
  obtain ⟨snaps, hne, hlen, hpc0, hregs0, hlast, hmem, hregs_lt, hpc_lt, hchk, hloads⟩ :=
    exists_trace_of_runs hfit hruns
  obtain ⟨ht_pc, hhalt_at0⟩ := haltOutputRegAt_of_step_halt hhalt
  have hsnaps_pc : ∀ s ∈ snaps, s.pc ≤ p.length := fun s hs => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    rcases Nat.lt_or_eq_of_le (by omega : k ≤ m) with hlt | rfl
    · exact (hpc_lt k hk hlt).le
    · have hgl := (List.getLast_eq_getElem hne).symm.trans hlast
      rw [show snaps[k]'hk = ⟨t.pc, t.data.regs⟩ by
        simpa only [show snaps.length - 1 = k by omega] using hgl]; exact ht_pc.le
  let raw := encList (encTraceSnap r) snaps
  have hraw_len : (delimit raw).length ≤ L := by
    have hraw_bd := length_encList_le (encTraceSnap r) snaps fun s hs =>
      length_encTraceSnap_le s (hsnaps_pc s hs) (hregs_lt s hs)
    rw [hlen] at hraw_bd; have hfr_len := length_delimit raw
    have hm1 := Nat.mul_le_mul_right (2 * additiveTraceSnapBound p.length r w + 1) hm
    dsimp only [raw, additiveCertLen] at hfr_len hL ⊢; nlinarith
  let cert := delimit raw ++ List.replicate (L - (delimit raw).length) false
  have hunf : undelimit cert = raw := undelimit_delimit_append raw _
  have hdec : (frames raw).map (decodeTraceSnap r) = snaps := by
    rw [frames_encList, List.map_map]; conv_rhs => rw [← List.map_id snaps]
    exact List.map_congr_left fun s _ => decodeTraceSnap_encTraceSnap r s
  have hpre : prefilterFrames (additiveTraceSnapBound p.length r w) stepBound raw = true := by
    rw [show raw = encList encBits (snaps.map (encTraceSnap r)) from
      MultiTapeTM.encList_eq_encList_bits_map (encTraceSnap r) snaps]
    refine prefilterFrames_encList _ (by simp [hlen, hm]) fun u hu => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
    exact length_encTraceSnap_le s (hsnaps_pc s hs) (hregs_lt s hs)
  exact ⟨cert, snaps, by simp only [cert, List.length_append, List.length_replicate]; omega,
    hunf ▸ hpre, hunf ▸ hdec, (checkTraceAndHalt_eq_some_iff p w stepBound snaps v).mpr
      ⟨hne, by omega, hpc0, hregs0, hchk, hlast ▸ hhalt_at0⟩, hlen, hmem, hchk, hloads⟩

/-- **Completeness of `verifyAdditiveExec`.** Every halting run of at most `q.stepBound`
instructions from a fitting input has a verified certificate of every length `L ≥ additiveCertLen`.
-/
public theorem verifyAdditiveExec_complete {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecQuery} (hfit : InputFits q.w q.input)
    {steps : ℕ} (hsteps_le : steps ≤ q.stepBound)
    (hexec : Executes q.w p (.init q.input) q.outVal steps)
    {L : ℕ} (hL : additiveCertLen p.length r q.w q.stepBound ≤ L) :
    ∃ cert : List Bool, cert.length = L ∧ verifyAdditiveExec p q cert = true := by
  obtain ⟨t, m, hruns, hhalt, rfl⟩ := hexec
  obtain ⟨cert, snaps, hcertL, hpre, hdec, htrace, hlen, -, hchk, hloads⟩ :=
    canonical_trace_cert hfit hsteps_le hruns hhalt hL
  refine ⟨cert, hcertL, ?_⟩
  unfold verifyAdditiveExec verifyAdditiveCore; dsimp only
  simp only [hpre, hfit.1, decide_true, ↓reduceIte, hdec, htrace]
  have hne : snaps ≠ [] := by intro h; simp [h] at hlen
  simpa using (mem_check_with_extra_iff (extra := []) hne hfit.1 (by omega) hchk (by simp)).mpr
    fun a ha => ⟨fun k hk => hloads a ha k (by omega), rfl⟩

/-- **Completeness of `verifyAdditiveExecList`.** Every halting list-output run of at most
`q.stepBound` instructions from a fitting input has a verified certificate of every length
`L ≥ additiveCertLen`. -/
public theorem verifyAdditiveExecList_complete {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecListQuery} (hfit : InputFits q.w q.input)
    {steps : ℕ} (hsteps_le : steps ≤ q.stepBound)
    (hexec : ExecutesList q.w p (.init q.input) q.outList steps)
    {L : ℕ} (hL : additiveCertLen p.length r q.w q.stepBound ≤ L) :
    ∃ cert : List Bool, cert.length = L ∧ verifyAdditiveExecList p q cert = true := by
  obtain ⟨t, m, v, hruns, hhalt, houtList, hfit_out, rfl⟩ := hexec
  obtain ⟨cert, snaps, hcertL, hpre, hdec, htrace, hlen, hmem, hchk, hloads⟩ :=
    canonical_trace_cert hfit hsteps_le hruns hhalt hL
  refine ⟨cert, hcertL, ?_⟩
  unfold verifyAdditiveExecList verifyAdditiveCore; dsimp only
  simp only [hpre, hfit.1, hfit_out, decide_true, ↓reduceIte, hdec, htrace]
  have hne : snaps ≠ [] := by intro h; simp [h] at hlen
  refine (mem_check_with_extra_iff hne hfit.1 (by omega) hchk
    fun _ he => memBlockEvents_bounds hfit_out he).mpr fun a ha =>
    ⟨fun k hk => hloads a ha k (by omega), ?_⟩
  rw [show snaps.length - 1 = m by omega, hmem, memBlockEvents_filter_eq]
  obtain ⟨hlen_out, hblock⟩ := outputList_eq_iff.mp houtList; simp only [↓reduceIte]
  by_cases hav : a = v
  · subst hav; simp [addrFoldNext, hlen_out]
  · simp only [hav, ↓reduceIte]; split_ifs with hidx
    · have hget := hblock.get (a - (v + 1)) hidx.2
      rw [show v + 1 + (a - (v + 1)) = a by omega] at hget; simp [addrFoldNext, hget]
    · rfl

/-- **Single-valuedness of `verifyAdditiveExec`.** Two distinct outputs cannot both have valid
certificates for the same program, word width, and input. -/
public theorem verifyAdditiveExec_unique {r : ℕ} {p : Program .additive r}
    {w stepBound₁ stepBound₂ v₁ v₂ : ℕ} {input : List ℕ} {cert₁ cert₂ : List Bool}
    (h₁ : verifyAdditiveExec p ⟨w, input, v₁, stepBound₁⟩ cert₁ = true)
    (h₂ : verifyAdditiveExec p ⟨w, input, v₂, stepBound₂⟩ cert₂ = true) : v₁ = v₂ := by
  obtain ⟨_, _, hex₁⟩ := verifyAdditiveExec_sound h₁
  obtain ⟨_, _, hex₂⟩ := verifyAdditiveExec_sound h₂; exact (hex₁.unique hex₂).1

/-- **Single-valuedness of `verifyAdditiveExecList`.** Two distinct output lists cannot both have
valid certificates for the same program, word width, and input. -/
public theorem verifyAdditiveExecList_unique {r : ℕ} {p : Program .additive r}
    {w stepBound₁ stepBound₂ : ℕ} {input out₁ out₂ : List ℕ} {cert₁ cert₂ : List Bool}
    (h₁ : verifyAdditiveExecList p ⟨w, input, out₁, stepBound₁⟩ cert₁ = true)
    (h₂ : verifyAdditiveExecList p ⟨w, input, out₂, stepBound₂⟩ cert₂ = true) : out₁ = out₂ := by
  obtain ⟨_, _, t₁, m₁, v₁, hr₁, hh₁, hl₁, -, rfl⟩ := verifyAdditiveExecList_sound h₁
  obtain ⟨_, _, t₂, m₂, v₂, hr₂, hh₂, hl₂, -, rfl⟩ := verifyAdditiveExecList_sound h₂
  have hv := Executes.unique ⟨t₁, m₁, hr₁, hh₁, rfl⟩ ⟨t₂, m₂, hr₂, hh₂, rfl⟩
  have hm : m₁ = m₂ := by omega
  subst hm
  have hdet : ∀ k {s t₁ t₂ : State r}, Runs w p s t₁ k → Runs w p s t₂ k → t₁ = t₂ := by
    intro k; induction k with
    | zero => intro _ _ _ r₁ r₂; cases r₁; cases r₂; rfl
    | succ k ih =>
      intro _ _ _ r₁ r₂; cases r₁ with | tail _ _ _ hp₁ hs₁ =>
        cases r₂ with | tail _ _ _ hp₂ hs₂ =>
          cases ih hp₁ hp₂; exact Outcome.next.inj (hs₁.symm.trans hs₂)
  cases hdet m₁ hr₁ hr₂; exact hl₁.symm.trans (hv.1 ▸ hl₂)

end MemConsistency

/-! ### 7. Quasilinear `MultiTapeTM.ComputableInO` bounds -/

section Complexity

open Turing.MultiTapeTM (computableInO_streamMapWith encSum)

/-- Encoded output of `streamRun` equals `streamEmit`. -/
public theorem streamRun_streamEmit {σ α β : Type} (encB : β ↪ List Bool)
    (next : σ × α → σ) (emit : σ × α → List β) (st : σ) (xs : List α) :
    encList encB (streamRun next emit st xs) =
      streamEmit next (fun q => encList encB (emit q)) st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons o t ih => rw [streamRun, streamEmit, encList_append, ih]
private theorem length_encMemEvent_le (e : MemEvent) : (encMemEvent e).length ≤
      4 * ((encNat e.addr).length + (encNat e.time).length + (encNat e.val).length + 4) := by
  rw [encMemEvent_apply, encMemEventFields, length_encProd, length_encProd, length_encProd]
  have := encBool_length_le_two e.isWrite; dsimp only; omega
private structure BlockEvState where
  base : ℕ
  time : ℕ
  isWrite : Bool
  idx : ℕ
  deriving DecidableEq
private enc_structure encBlockEvState : BlockEvState where
  base : encNat, time : encNat, isWrite : encBool, idx : encNat
private theorem length_encStepCheckState_le {r : ℕ} (st : StepCheckState r) :
    (encStepCheckState r st).length ≤
      4 * ((encNat st.w).length + (encNat st.stepBound).length + (encNat st.stepIdx).length +
        (encTraceSnap r st.prev).length + 8) := by
  rw [encStepCheckState_apply, encStepCheckStateFields, length_encProd, length_encProd,
    length_encProd, length_encProd, length_encProd]
  have := encBool_length_le_two st.ok; have := encBool_length_le_two st.started; dsimp only; omega
private theorem length_encTraceSnap_zero (r : ℕ) :
    (encTraceSnap r (zeroSnap r)).length ≤ r + 4 := by
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  have h0 : (encNat 0).length = 0 := by decide
  have hregs :=
    length_encFinFn_le r encNat (zeroSnap r).regs (bound := 0) fun _ => by simp [zeroSnap]
  dsimp only [zeroSnap] at hregs ⊢; rw [h0]; omega
private theorem length_haltOutputRegAt_le {r : ℕ} (p : Program .additive r) (s : TraceSnap r) :
    (encOption encNat (haltOutputRegAt s 0 p)).length ≤ (encTraceSnap r s).length + 2 := by
  rw [haltOutputRegAt_eq]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases p[s.pc]? with
  | none => simp
  | some ins =>
    cases ins with
    | halt i =>
      simp only [encOption_some, List.length_cons]
      have : (encNat (s.regs i)).length ≤ (encFinFn r encNat s.regs).length := by
        rw [encFinFn_apply]
        exact MultiTapeTM.length_le_encList_of_mem encNat (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have := encTraceSnap_regs_length_le r s; omega
    | _ => simp
private structure TraceEvState (r : ℕ) where
  started : Bool
  idx : ℕ
  prev : TraceSnap r
private enc_structure encTraceEvState (r : ℕ) : TraceEvState r where
  started : encBool, idx : encNat, prev : (encTraceSnap r)
private theorem traceMemEventsAux_bounds {r : ℕ} (p : Program .additive r)
    (started : Bool) (idx : ℕ) (prev : TraceSnap r) (snaps : List (TraceSnap r)) :
    (traceMemEventsAux p started idx prev snaps).length ≤ snaps.length ∧
    ∀ e ∈ traceMemEventsAux p started idx prev snaps, e.time ≤ idx + snaps.length ∧
      (encNat e.addr).length ≤ max (encTraceSnap r prev).length
        (listMax (fun s => (encTraceSnap r s).length) snaps) ∧
      (encNat e.val).length ≤ max (encTraceSnap r prev).length
        (listMax (fun s => (encTraceSnap r s).length) snaps) := by
  induction snaps generalizing started idx prev with
  | nil => exact ⟨by simp [traceMemEventsAux], fun _ h => by simp [traceMemEventsAux] at h⟩
  | cons cur rest ih =>
    have hcur_le := le_listMax (f := fun s => (encTraceSnap r s).length)
      (List.mem_cons_self (a := cur) (l := rest))
    have hrest_max : listMax (fun s => (encTraceSnap r s).length) rest ≤
        listMax (fun s => (encTraceSnap r s).length) (cur :: rest) :=
      listMax_le fun s hs =>
        le_listMax (f := fun s => (encTraceSnap r s).length) (List.mem_cons_of_mem cur hs)
    cases started
    · obtain ⟨hl, hm⟩ := ih true 0 cur
      exact ⟨by simp only [traceMemEventsAux, List.length_cons]; omega, fun e he => by
        obtain ⟨h1, h2, h3⟩ := hm e he
        exact ⟨by simp only [List.length_cons]; omega, by omega, by omega⟩⟩
    · obtain ⟨hl, hm⟩ := ih true (idx + 1) cur
      have hstep_len : (stepMemEventsAt (idx + 1) prev cur 0 p).length ≤ 1 := by
        rw [stepMemEventsAt_eq]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        cases p[prev.pc]? with
        | none => simp
        | some ins =>
          cases ins with | op o => cases o <;> simp [stepMemEvents] | _ => simp [stepMemEvents]
      refine ⟨by simp only [traceMemEventsAux, List.length_append, List.length_cons]; omega,
        fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · rw [stepMemEventsAt_eq] at he; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at he
        cases hp : p[prev.pc]? with
        | none => simp [hp] at he
        | some ins =>
          rw [hp] at he
          have hreg : ∀ (s : TraceSnap r) (i : Fin r),
              (encNat (s.regs i)).length ≤ (encTraceSnap r s).length := fun s i =>
            (MultiTapeTM.length_le_encList_of_mem encNat (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans
              (encTraceSnap_regs_length_le r s)
          cases ins with
          | op o =>
            cases o with
            | load d a =>
              simp only [stepMemEvents, List.mem_singleton] at he; subst he
              exact ⟨by simp only [List.length_cons]; omega, (hreg prev a).trans (le_max_left _ _),
                ((hreg cur d).trans hcur_le).trans (le_max_right _ _)⟩
            | store a s =>
              simp only [stepMemEvents, List.mem_singleton] at he; subst he
              exact ⟨by simp only [List.length_cons]; omega, (hreg prev a).trans (le_max_left _ _),
                (hreg prev s).trans (le_max_left _ _)⟩
            | _ => simp [stepMemEvents] at he
          | _ => simp [stepMemEvents] at he
      · obtain ⟨h1, h2, h3⟩ := hm e he
        exact ⟨by simp only [List.length_cons]; omega, by omega, by omega⟩
/-- Polynomial-time computability of `padBits` with unary target length. -/
public theorem padBits_polyTime :
    MultiTapeTM.ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encProd encUnary encBits) encBits := by
  open MultiTapeTM.ComputableInPolyTime in
  have hbt := fst encUnary encBits; have hbs := snd encUnary encBits
  exact bitsAppend (bitsTakeWithInput hbs hbt)
    ((bitsReplicate false).comp (unary_sub.comp (hbt.prod ((length encBool).comp hbs))))

/-! #### Unified `CoreQuery` complexity calculus (`coreT`) -/
private structure CoreQuery where
  w : ℕ
  input : List ℕ
  stepBound : ℕ
  outSpec : ℕ ⊕ List ℕ
private enc_structure encCoreQuery : CoreQuery where
  w : encNat, input : (encList encNat), stepBound : encNat,
  outSpec : (encSum encNat (encList encNat))
private abbrev CoreIn := CoreQuery × List Bool
private abbrev encCoreIn : CoreIn ↪ List Bool := encProd encCoreQuery encBits
private def outSpecLen : ℕ ⊕ List ℕ → ℕ | .inl _ => 0 | .inr l => l.length
private def outSpecMaxBits : ℕ ⊕ List ℕ → ℕ
  | .inl v => (encNat v).length | .inr l => listMax (fun x => (encNat x).length) l
private def coreN (qc : CoreQuery × List Bool) : ℕ :=
  qc.1.input.length + outSpecLen qc.1.outSpec + qc.1.stepBound + 1
private def coreW (qc : CoreQuery × List Bool) : ℕ :=
  qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + outSpecMaxBits qc.1.outSpec +
    Nat.size (coreN qc) + 1
private def coreT (d : ℕ) (qc : CoreQuery × List Bool) : ℕ :=
  qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d + coreN qc * (coreW qc) ^ d
private abbrev CoreComp {α : Type} (f : CoreIn → α) (encA : α ↪ List Bool) (D : ℕ) : Prop :=
  TMCompO f encCoreIn encA (coreT D) (coreT D)
private theorem length_encCoreIn_le (qc : CoreIn) :
    (encProd encCoreQuery encBits qc).length ≤ 64 * coreT 2 qc := by
  rcases qc with ⟨⟨w, inp, sb, os⟩, cert⟩
  rw [length_encProd, encCoreQuery_apply, encCoreQueryFields, length_encProd, length_encProd,
    length_encProd, encBits_apply]; dsimp only [coreT, coreN, coreW]
  set N := inp.length + outSpecLen os + sb + 1
  set W := w + listMax (fun x => (encNat x).length) inp + outSpecMaxBits os + Nat.size N + 1
  have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
  have h1N : 1 ≤ N := by dsimp only [N]; omega
  have h1W : 1 ≤ W := by dsimp only [W]; omega
  have hw_len : (encNat w).length ≤ W := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_self w).trans (by dsimp only [W]; omega)
  have hsb_len : (encNat sb).length ≤ W := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_size (by omega : sb ≤ N)).trans (by dsimp only [W]; omega)
  have hinp_len : (encList encNat inp).length ≤ 2 * (N * W ^ 2) :=
    (length_encList_le encNat inp fun _ hx =>
      le_listMax (f := fun a => (encNat a).length) hx).trans
      ((Nat.mul_le_mul (by dsimp only [N]; omega : inp.length ≤ N)
        (by dsimp only [W] at hW_sq ⊢; omega :
          2 * listMax (fun x => (encNat x).length) inp + 1 ≤ 2 * W ^ 2)).trans_eq (by ring))
  have hos_len : (encSum encNat (encList encNat) os).length ≤ 2 * (N * W ^ 2) + 1 := by
    have hmul : (outSpecLen os + 1) * (2 * outSpecMaxBits os + 1) ≤ 2 * (N * W ^ 2) :=
      (Nat.mul_le_mul (by dsimp only [N]; omega : outSpecLen os + 1 ≤ N)
        (by dsimp only [W] at hW_sq ⊢; omega : 2 * outSpecMaxBits os + 1 ≤ 2 * W ^ 2)).trans_eq
        (by ring)
    cases os with
    | inl v => simp [outSpecLen, outSpecMaxBits] at hmul ⊢; omega
    | inr l =>
      have hl := length_encList_le encNat l fun _ hx =>
        le_listMax (f := fun a => (encNat a).length) hx
      rw [MultiTapeTM.encSum_inr, List.length_cons]
      dsimp only [outSpecLen, outSpecMaxBits] at hmul ⊢; nlinarith
  have hW_NW : W ≤ N * W ^ 2 := hW_sq.trans (Nat.le_mul_of_pos_left _ h1N)
  have hcert_le : cert.length ≤ cert.length * (Nat.size (w + sb + 1) + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have : 1 ≤ N * W ^ 2 := Nat.mul_pos h1N (Nat.pow_pos h1W); omega
private theorem coreT_mono_exp {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (qc : CoreIn) :
    coreT d₁ qc ≤ coreT d₂ qc :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp only [coreW]; omega) h))
private theorem coreW_pow_le {c d D x : ℕ} (hc : 1 ≤ c) (hd : d ≤ D)
    {qc : CoreIn} (hx : x ≤ c * coreW qc) : x ^ d ≤ c ^ D * (coreW qc) ^ D := by
  have h1W : 1 ≤ coreW qc := by dsimp only [coreW]; omega
  have h := pow_scale_le (x := x) hc hd (y := coreW qc - 1) (by rwa [Nat.sub_add_cancel h1W])
  rwa [Nat.sub_add_cancel h1W] at h
private theorem core_mul_pow_T {cN c d D a x : ℕ} (hc : 1 ≤ c) (hd : d ≤ D)
    {qc : CoreIn} (ha : a ≤ cN * coreN qc) (hx : x ≤ c * coreW qc) :
    a * x ^ d ≤ cN * c ^ D * coreT D qc :=
  ((Nat.mul_le_mul ha (coreW_pow_le hc hd hx)).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
private theorem coreW_pow_le_coreT {D : ℕ} (qc : CoreIn) : (coreW qc) ^ D ≤ coreT D qc :=
  (Nat.le_mul_of_pos_left _ (by dsimp only [coreN]; omega)).trans (Nat.le_add_left _ _)
private theorem coreNW_le_coreT {D : ℕ} (hD : 1 ≤ D) (qc : CoreIn) :
    coreN qc * coreW qc ≤ coreT D qc :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)).trans (Nat.le_add_left _ _)
private theorem core_encList_le {α : Type} (encA : α ↪ List Bool) {D cN K : ℕ}
    (hD : 1 ≤ D) (hK : 1 ≤ K) {L : List α} {qc : CoreIn}
    (hl : L.length ≤ cN * coreN qc) (he : ∀ a ∈ L, (encA a).length ≤ K * coreW qc) :
    (encList encA L).length ≤ 3 * cN * K * coreT D qc := by
  have h1W : 1 ≤ coreW qc := by dsimp only [coreW]; omega
  exact (((length_encList_le encA L he).trans (Nat.mul_le_mul hl
    (by nlinarith : 2 * (K * coreW qc) + 1 ≤ 3 * K * coreW qc))).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ (coreNW_le_coreT hD qc))
/-- Exact-step invariant induction over `streamState`. -/
public theorem streamState_inv_exact {σ α : Type*} {P : σ → ℕ → Prop} {Q : α → Prop}
    {next : σ × α → σ} {s : σ} {xs : List α} (h0 : P s 0) (hQ : ∀ a ∈ xs, Q a)
    (hstep : ∀ t a k, P t k → Q a → P (next (t, a)) (k + 1)) (j : ℕ) :
    P (streamState s next xs j) (min j xs.length) := by
  have hrec : ∀ (l : List α) (t : σ) (k : ℕ), P t k → (∀ a ∈ l, Q a) →
      P (l.foldl (fun a b => next (a, b)) t) (k + l.length) := by
    intro l; induction l with
    | nil => exact fun _ _ h _ => h
    | cons a t ih =>
      intro s k hs hl
      rw [List.foldl_cons, List.length_cons, show k + (t.length + 1) = k + 1 + t.length by omega]
      exact ih _ _ (hstep s a k hs (hl a (List.mem_cons_self ..)))
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
  unfold streamState
  simpa only [List.length_take, Nat.zero_add] using
    hrec (xs.take j) s 0 h0 fun a ha => hQ a (List.mem_of_mem_take ha)
private theorem streamState_inv {σ α : Type*} (P : σ → ℕ → Prop) {Q : α → Prop}
    {next : σ × α → σ} {s : σ} {xs : List α} (h0 : P s 0) (hQ : ∀ a ∈ xs, Q a)
    (hstep : ∀ t a k, P t k → Q a → P (next (t, a)) (k + 1)) (j : ℕ) :
    ∃ k ≤ xs.length, P (streamState s next xs j) k :=
  ⟨min j xs.length, Nat.min_le_right _ _, streamState_inv_exact h0 hQ hstep j⟩
private theorem coreW_pos (qc : CoreIn) : 1 ≤ coreW qc := by dsimp only [coreW]; omega
private theorem coreN_pos (qc : CoreIn) : 1 ≤ coreN qc := by dsimp only [coreN]; omega
private theorem core_in_le {D : ℕ} (hD : 2 ≤ D) (qc : CoreIn) :
    (encCoreIn qc).length ≤ 64 * coreT D qc :=
  (length_encCoreIn_le qc).trans (Nat.mul_le_mul_left 64 (coreT_mono_exp hD qc))
private theorem core_lift {α : Type} {encA : α ↪ List Bool} {f : CoreIn → α} {d D : ℕ} (hd : d ≤ D)
    (hf : CoreComp f encA d) : CoreComp f encA D :=
  weaken_same hf 1 fun qc => (coreT_mono_exp hd qc).trans (by omega)
private theorem core_of_linear {α : Type} {encA : α ↪ List Bool} {f : CoreIn → α}
    (hf : TMCompO f encCoreIn encA (fun qc => (encCoreIn qc).length)
      (fun qc => (encCoreIn qc).length)) {D : ℕ} (hD : 2 ≤ D) : CoreComp f encA D :=
  weaken_same hf 64 fun qc => (core_in_le hD qc).trans (by omega)
private theorem core_const {α : Type} {encA : α ↪ List Bool} (v : α) {D : ℕ} (hD : 2 ≤ D) :
    CoreComp (fun _ : CoreIn => v) encA D :=
  core_of_linear (weaken_same (MultiTapeTM.ComputableInO.const v) 1 fun _ => by omega) hD
private theorem core_ite {α : Type} {encA : α ↪ List Bool} {b : CoreIn → Bool}
    {f g : CoreIn → α} {D : ℕ} (hD : 2 ≤ D) (hb : CoreComp b encBool D) (hf : CoreComp f encA D)
    (hg : CoreComp g encA D) : CoreComp (fun qc => if b qc then f qc else g qc) encA D :=
  weaken_same (hb.ite hf hg) 128 fun qc => by
    have := core_in_le hD qc; cases b qc <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
private theorem core_prod {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : CoreIn → β} {D₁ D₂ : ℕ} (hD₁ : 2 ≤ D₁) (hf : CoreComp f encA D₁)
    (hg : CoreComp g encB D₂) :
    CoreComp (fun qc => (f qc, g qc)) (encProd encA encB) (max D₁ D₂) :=
  weaken_same (hf.prod hg) 128 fun qc => by
    have := coreT_mono_exp (le_max_left D₁ D₂) qc; have := coreT_mono_exp (le_max_right D₁ D₂) qc
    have := core_in_le (hD₁.trans (le_max_left D₁ D₂)) qc; omega
private theorem core_prod_same {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : CoreIn → β} {D : ℕ} (hD : 2 ≤ D) (hf : CoreComp f encA D)
    (hg : CoreComp g encB D) : CoreComp (fun qc => (f qc, g qc)) (encProd encA encB) D := by
  simpa only [max_self] using core_prod hD hf hg
private theorem core_natLen_le_W {k : ℕ} {qc : CoreIn} (hk : k ≤ coreN qc) :
    (encNat k).length ≤ coreW qc := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact (Nat.size_le_size hk).trans (by dsimp only [coreW]; omega)
private theorem core_wLen_le_W (qc : CoreIn) : (encNat qc.1.w).length ≤ coreW qc := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact (Nat.size_le_self _).trans (by dsimp only [coreW]; omega)
private theorem memBlockEvents_encLen_le {base time : ℕ} {isW : Bool} {xs : List ℕ} {K : ℕ}
    {qc : CoreIn} (hb : (encNat base).length ≤ K * coreW qc)
    (ht : (encNat time).length ≤ coreW qc) (hxl : xs.length + 1 ≤ coreN qc)
    (hxm : listMax (fun a => (encNat a).length) xs ≤ coreW qc) :
    (memBlockEvents base time isW xs).length ≤ coreN qc ∧
    ∀ e ∈ memBlockEvents base time isW xs, (encMemEvent e).length ≤ (4 * K + 40) * coreW qc := by
  refine ⟨by simp [memBlockEvents]; omega, fun e he => ?_⟩
  have hlen := length_encMemEvent_le e; unfold memBlockEvents at he
  rw [List.mem_append, List.mem_map, List.mem_singleton] at he; have := coreW_pos qc
  have : (4 * K + 40) * coreW qc = 4 * (K * coreW qc) + 40 * coreW qc := by ring
  rcases he with ⟨⟨x, idx⟩, hzip, rfl⟩ | rfl
  · have hxm' := (le_listMax (f := fun a => (encNat a).length)
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzip))).trans hxm
    have := core_natLen_le_W (k := idx) (qc := qc)
      (by have := List.snd_lt_of_mem_zipIdx hzip; omega)
    have : (encNat (base + 1 + idx)).length ≤ (encNat base).length + (encNat idx).length + 3 := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      have ha1 := Nat.size_add_le (base + 1) idx; have ha2 := Nat.size_add_le base 1
      rw [show (1 : ℕ).size = 1 by decide] at ha2; omega
    dsimp only at hxm' hlen ⊢; omega
  · have := core_natLen_le_W (k := xs.length) (qc := qc) (by omega); dsimp only at hlen ⊢; omega
private theorem core_poly_of_coreW {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : α → β} {D K : ℕ} (hf : CoreComp f encA D)
    (hlen : ∀ qc, (encA (f qc)).length ≤ K * coreW qc) (hg : TMPoly g encA encB) :
    ∃ dg, CoreComp (fun qc => g (f qc)) encB (max D dg) := by
  obtain ⟨dg, _, hgDeg⟩ := hg.exists_degree
  refine ⟨dg, (hgDeg.inO.comp hf).weaken ⟨(K + 1) ^ max D dg + 2, fun qc => ?_⟩
    ⟨(K + 1) ^ max D dg + 2, fun qc => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply]
    have h1W := coreW_pos qc; have hD := coreT_mono_exp (le_max_left D dg) qc
    have hpow := (coreW_pow_le (c := K + 1) (D := max D dg) (by omega) (le_max_right D dg)
      (by have := hlen qc; nlinarith : (encA (f qc)).length + 1 ≤ (K + 1) * coreW qc)).trans
      (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))
    have := Nat.one_le_pow (max D dg) (K + 1) (by omega); nlinarith
private theorem core_streamMap_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {elems : CoreIn → List α} {D cN K : ℕ} (hD : 2 ≤ D) (hK : 1 ≤ K)
    (hA : CoreComp elems (encList encA) D) (f : α → β) (hf : TMPoly f encA encB)
    (hlen : ∀ qc, (elems qc).length + 1 ≤ cN * coreN qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) :
    ∃ dm, CoreComp (fun qc => (elems qc).map f) (encList encB) (max D dm) := by
  obtain ⟨dm, hm⟩ := MultiTapeTM.ComputableInO.streamMap hf
  let D1 := max D dm
  refine ⟨dm, weaken_same (hm.comp hA) (cN * (K + 1) ^ D1 + 3 * cN * K + 4) fun qc => ?_⟩
  have hT : coreT D qc ≤ coreT D1 qc := coreT_mono_exp (le_max_left D dm) qc
  have h1W := coreW_pos qc; have hmax := listMax_le (hel qc)
  have hmul := core_mul_pow_T (cN := cN) (c := K + 1) (D := D1) (by omega) (le_max_right D dm)
    (hlen qc) (by nlinarith : listMax (fun a => (encA a).length) (elems qc) + 1 ≤
      (K + 1) * coreW qc)
  have henc := core_encList_le encA (D := D1) (cN := cN) (K := K) (by omega) hK
    (by have := hlen qc; omega) (hel qc)
  have hsp : (cN * (K + 1) ^ D1 + 3 * cN * K + 4) * (coreT D1 qc + 1) =
      cN * (K + 1) ^ D1 * coreT D1 qc + 3 * cN * K * coreT D1 qc + 4 * coreT D1 qc +
        (cN * (K + 1) ^ D1 + 3 * cN * K + 4) := by ring
  dsimp only [D1] at hT hmul henc hsp ⊢; omega

private theorem streamState_map_some_append_none {α σ : Type*} (step : σ × α → σ)
    (s₀ : σ) (xs : List α) (j : ℕ) (hj : j ≤ xs.length + 1) :
    streamState s₀ (fun p : σ × Option α => p.2.elim p.1 (fun a => step (p.1, a)))
      (xs.map some ++ [none]) j =
      (xs.take (min j xs.length)).foldl (fun s a => step (s, a)) s₀ := by
  unfold streamState
  by_cases hle : j ≤ xs.length
  · rw [Nat.min_eq_left hle, List.take_append_of_le_length (by simp [hle]), ← List.map_take,
      List.foldl_map]
    rfl
  · rw [show j = xs.length + 1 by omega, Nat.min_eq_right (Nat.le_succ _),
      List.take_of_length_le (by simp), List.take_of_length_le le_rfl, List.foldl_append,
      List.foldl_map, List.foldl_cons, List.foldl_nil]
    rfl

private theorem streamRun_option_foldl {α σ β : Type*} (step : σ × α → σ) (finish : σ → β)
    (s₀ : σ) (xs : List α) :
    streamRun (fun p : σ × Option α => p.2.elim p.1 (fun a => step (p.1, a)))
      (fun p : σ × Option α => p.2.elim [finish p.1] (fun _ => []))
      s₀ (xs.map some ++ [none]) =
      [finish (xs.foldl (fun s a => step (s, a)) s₀)] := by
  induction xs generalizing s₀ with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.cons_append, streamRun, List.foldl_cons]
    exact ih (step (s₀, a))

private theorem optFold_polyTime {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} (dfltA : α) (step : σ × α → σ) (finish : σ → β)
    (hstep : TMPoly step (encProd encS encA) encS) (hfin : TMPoly finish encS encB) :
    TMPoly (fun p : σ × Option α => p.2.elim p.1 (fun a => step (p.1, a)))
      (encProd encS (encOption encA)) encS ∧
    TMPoly (fun p : σ × Option α => p.2.elim [finish p.1] (fun _ => []))
      (encProd encS (encOption encA)) (encList encB) := by
  open MultiTapeTM.ComputableInPolyTime in
  have hs := fst encS (encOption encA)
  have ho := snd encS (encOption encA)
  refine ⟨((optionIsSome ho).ite' (hstep.comp (hs.prod
      ((ComputableInDegree.optionGetD encA dfltA).computableInPolyTime.comp ho))) hs).of_enc_eq
      fun ⟨_, o⟩ => by cases o <;> rfl,
    ((optionIsSome ho).ite' (const []) ((hfin.comp hs).cons' (const []))).of_enc_eq
      fun ⟨_, o⟩ => by cases o <;> rfl⟩

/-- Generic single-pass `List.foldl` in `MultiTapeTM.ComputableInO` with state-size and
element-size accounting. -/
public theorem computableInO_listFoldl {α σ : Type} [Inhabited α] [Inhabited σ]
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    (step : σ × α → σ) (hstep : MultiTapeTM.ComputableInPolyTime step (encProd encS encA) encS) :
    ∃ d : ℕ, MultiTapeTM.ComputableInO
      (fun q : σ × List α => q.2.foldl (fun s a => step (s, a)) q.1)
      (encProd encS (encList encA)) encS
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) *
          (listMax (fun j => (encS ((q.2.take j).foldl (fun s a => step (s, a)) q.1)).length)
            (List.range (q.2.length + 1)) +
           listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) *
          (listMax (fun j => (encS ((q.2.take j).foldl (fun s a => step (s, a)) q.1)).length)
            (List.range (q.2.length + 1)) +
           listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  let next : σ × Option α → σ := fun p => p.2.elim p.1 (fun a => step (p.1, a))
  let emit : σ × Option α → List σ := fun p => p.2.elim [id p.1] (fun _ => [])
  obtain ⟨hnext, hemit⟩ := optFold_polyTime default step id hstep
    MultiTapeTM.ComputableInPolyTime.id'
  obtain ⟨d_sf, hsf⟩ := MultiTapeTM.ComputableInO.streamFold
    (encIn := encProd encS (encList (encOption encA))) Prod.fst Prod.snd (fun _ => rfl)
    hnext hemit (g := fun p => streamRun next emit p.1 p.2)
    (fun p => streamRun_streamEmit encS next emit p.1 p.2)
    (lMax := fun p =>
      listMax (fun j => (encS (streamState p.1 next p.2 j)).length)
        (List.range (p.2.length + 1)) +
      listMax (fun o => (encOption encA o).length) p.2)
    (B := fun p => (encList encS (streamRun next emit p.1 p.2)).length) 1
    (fun p j hj => (le_listMax (f := fun k => (encS (streamState p.1 next p.2 k)).length)
      (List.mem_range.mpr (by omega : j < p.2.length + 1))).trans (by omega))
    (fun p j hj => (le_listMax (f := fun o => (encOption encA o).length)
      (List.getElem_mem hj)).trans (by omega))
    ⟨1, fun _ => by omega⟩
  obtain ⟨d_mp, hmp⟩ := MultiTapeTM.ComputableInO.streamMap (encA := encA) (encB := encOption encA)
    (MultiTapeTM.ComputableInPolyTime.optionSome encA)
  have hprep := (MultiTapeTM.ComputableInO.fst encS (encList encA)).prod
    ((hmp.comp (MultiTapeTM.ComputableInO.snd encS (encList encA))).append
      (MultiTapeTM.ComputableInO.const [none]) fun _ => encList_append _ _ _)
  let D := max d_sf d_mp + 2
  refine ⟨D, weaken_ts (((ComputableInDegree.listHeadD encS default).inO_one.comp
    (hsf.comp hprep)).of_enc_eq fun q => congrArg encS
      (by dsimp only [Function.comp_apply, next, emit]; rw [streamRun_option_foldl step id]; rfl))
    (32 * 4 ^ D + 32) fun q => ?_⟩
  dsimp only [Function.comp_apply]
  set M_st := listMax (fun j => (encS ((q.2.take j).foldl (fun s a => step (s, a)) q.1)).length)
    (List.range (q.2.length + 1))
  set M_el := listMax (fun a => (encA a).length) q.2
  set W := M_st + M_el + 1
  set xs' := q.2.map some ++ [none]
  have hW1 : 1 ≤ W := Nat.succ_pos _
  have hlen_opt : xs'.length = q.2.length + 1 := by simp [xs']
  have hst_max : listMax (fun j => (encS (streamState q.1 next xs' j)).length)
      (List.range (xs'.length + 1)) ≤ M_st := listMax_le fun j hj => by
    have hj_lt := List.mem_range.mp hj
    rw [hlen_opt] at hj_lt
    rw [show streamState q.1 next xs' j = _ from
      streamState_map_some_append_none step q.1 q.2 j (by omega)]
    exact le_listMax (f := fun k => (encS ((q.2.take k).foldl (fun s a => step (s, a)) q.1)).length)
      (List.mem_range.mpr (by omega : min j q.2.length < q.2.length + 1))
  have hel_max : listMax (fun o => (encOption encA o).length) xs' ≤ M_el + 1 :=
    listMax_le fun o ho => by
      rcases List.mem_append.mp ho with hm | hn
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        have := le_listMax (f := fun a => (encA a).length) ha
        rw [encOption_some, List.length_cons]
        omega
      · simp [List.mem_singleton.mp hn, encOption_none]
  have hfin_len : (encList encS (streamRun next emit q.1 xs')).length ≤ 2 * W + 1 := by
    have hfin := le_listMax (f := fun k =>
      (encS ((q.2.take k).foldl (fun s a => step (s, a)) q.1)).length)
      (List.mem_range.mpr (by omega : q.2.length < q.2.length + 1))
    rw [List.take_length] at hfin
    dsimp only [xs', next, emit]
    rw [streamRun_option_foldl step id, encList_cons, encList_nil, List.append_nil, length_delimit]
    dsimp only [id, W] at hfin ⊢
    omega
  have hp1 := length_encProd encS (encList encA) q
  have hprep_len : (encProd encS (encList (encOption encA)) (q.1, xs')).length ≤
      2 * (encProd encS (encList encA) q).length + 4 * ((q.2.length + 1) * W) + 4 := by
    have hl := length_encList_le (encOption encA) xs' (b := M_el + 1)
      fun o ho => (le_listMax (f := fun o => (encOption encA o).length) ho).trans hel_max
    have h3 : (q.2.length + 1) * (2 * (M_el + 1) + 1) ≤ 4 * ((q.2.length + 1) * W) :=
      (Nat.mul_le_mul_left _ (show 2 * (M_el + 1) + 1 ≤ 4 * W by dsimp only [W]; omega)).trans_eq
        (by ring)
    rw [length_encProd]
    rw [hlen_opt] at hl
    dsimp only at hp1 ⊢
    omega
  have hpow_sf := pow_scale_le_of_pos (c := 4) (D := D) (d := d_sf) (by decide) hW1
    (by dsimp only [D]; omega)
    (show listMax (fun j => (encS (streamState q.1 next xs' j)).length)
      (List.range (xs'.length + 1)) + listMax (fun o => (encOption encA o).length) xs' + 1 ≤ 4 * W
      by dsimp only [W]; omega)
  have hsf_t := (Nat.mul_le_mul (by rw [hlen_opt]; omega : xs'.length + 1 ≤
      2 * (q.2.length + 1)) hpow_sf).trans_eq
    (by ring : 2 * (q.2.length + 1) * (4 ^ D * W ^ D) = 2 * (4 ^ D * ((q.2.length + 1) * W ^ D)))
  have hmp_t : (q.2.length + 1) * (M_el + 1) ^ d_mp ≤ (q.2.length + 1) * W ^ D :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [W]; omega) d_mp).trans
      (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega)))
  have hW_le : W ≤ W ^ D := Nat.le_self_pow (by dsimp only [D]; omega) W
  have hNW := Nat.mul_le_mul_left (q.2.length + 1) hW_le
  have hW_NW := hW_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos q.2.length))
  have hpow_NW := Nat.mul_le_mul_left (4 ^ D)
    (Nat.le_mul_of_pos_left (W ^ D) (Nat.succ_pos q.2.length))
  have h4pos : 1 ≤ 4 ^ D := Nat.one_le_pow _ _ (by decide)
  dsimp only [xs'] at hfin_len hprep_len hpow_sf hsf_t ⊢
  constructor <;> nlinarith

private theorem frameCheckStep_foldl_encLen_le (mb mc : ℕ) (l : List Bool) :
    (encFrameCheckState (l.foldl frameCheckStep (frameCheckInit mb mc))).length ≤
      16 * (mb.size + mc.size + 1) + 16 := by
  have hpres : ∀ (xs : List Bool) (s : FrameCheckState),
      s.curLen ≤ s.maxBits → s.count ≤ s.maxCount →
      (xs.foldl frameCheckStep s).curLen ≤ s.maxBits ∧
      (xs.foldl frameCheckStep s).count ≤ s.maxCount ∧
      (xs.foldl frameCheckStep s).maxBits = s.maxBits ∧
      (xs.foldl frameCheckStep s).maxCount = s.maxCount := by
    intro xs
    induction xs with
    | nil => intro s h1 h2; exact ⟨h1, h2, rfl, rfl⟩
    | cons b t ih =>
      intro s h1 h2
      rw [List.foldl_cons]
      obtain ⟨a1, a2, a3, a4⟩ := frameCheckStep_preserves s b h1 h2
      obtain ⟨b1, b2, b3, b4⟩ := ih _ a1 a2
      exact ⟨a3 ▸ b1, a4 ▸ b2, b3.trans a3, b4.trans a4⟩
  obtain ⟨hc1, hc2, hm1, hm2⟩ := hpres l (frameCheckInit mb mc) (Nat.zero_le _) (Nat.zero_le _)
  have hl := length_encFrameCheckState_le (l.foldl frameCheckStep (frameCheckInit mb mc))
  rw [hm1, hm2] at hl
  have h1 : (encNat (l.foldl frameCheckStep (frameCheckInit mb mc)).curLen).length ≤ mb.size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hc1
  have h2 : (encNat (l.foldl frameCheckStep (frameCheckInit mb mc)).count).length ≤ mc.size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hc2
  have h3 : (encNat mb).length = mb.size := by rw [encNat_apply, Nat.size_eq_bits_len]
  have h4 : (encNat mc).length = mc.size := by rw [encNat_apply, Nat.size_eq_bits_len]
  dsimp only [frameCheckInit] at hl h1 h2 ⊢
  omega

/-- Quasilinear `MultiTapeTM.ComputableInO` bound for `prefilterFrames` on
`(maxBits, maxCount, raw)`. -/
public theorem computableInO_prefilterFrames :
    ∃ d : ℕ, MultiTapeTM.ComputableInO
      (fun q : (ℕ × ℕ) × List Bool => prefilterFrames q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) encBits) encBool
      (fun q => (encProd (encProd encNat encNat) encBits q).length +
        (q.2.length + 1) * (q.1.1.size + q.1.2.size + 1) ^ d)
      (fun q => (encProd (encProd encNat encNat) encBits q).length +
        (q.2.length + 1) * (q.1.1.size + q.1.2.size + 1) ^ d) := by
  let : Inhabited FrameCheckState := ⟨frameCheckInit 0 0⟩
  let natStep (p : FrameCheckState × ℕ) : FrameCheckState :=
    frameCheckStep p.1 (decide (p.2 = 1))
  have hnatStep : TMPoly natStep (encProd encFrameCheckState encNat) encFrameCheckState := by
    open MultiTapeTM.ComputableInPolyTime in
    exact frameCheckStep_polyTime.comp ((fst _ _).prod (eq_polyTime (snd _ _) (const 1)))
  obtain ⟨df, hf⟩ := computableInO_listFoldl natStep hnatStep
  have hfold_eq : ∀ (s₀ : FrameCheckState) (raw : List Bool),
      (raw.map Bool.toNat).foldl (fun s a => natStep (s, a)) s₀ = raw.foldl frameCheckStep s₀ := by
    intro s₀ raw
    induction raw generalizing s₀ with
    | nil => rfl
    | cons b t ih => cases b <;> simp [natStep, ih]
  have hfin : TMPoly (fun fin : FrameCheckState =>
      fin.ok && !fin.inMarker && decide (fin.curLen = 0)) encFrameCheckState encBool := by
    open MultiTapeTM.ComputableInPolyTime in
    exact bool_and' (bool_and' (encFrameCheckState_ok_polyTime id')
      (bool_not.comp (encFrameCheckState_inMarker_polyTime id')))
      (eq_polyTime (encFrameCheckState_curLen_polyTime id') (const 0))
  obtain ⟨dfin, _, hfin_deg⟩ := hfin.exists_degree
  let encIn := encProd (encProd encNat encNat) encBits
  have h1 := MultiTapeTM.ComputableInO.fst (encProd encNat encNat) encBits
  have hinit : TMCompO (fun q : (ℕ × ℕ) × List Bool => frameCheckInit q.1.1 q.1.2)
      encIn encFrameCheckState (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    weaken_same (encFrameCheckState_mk_inO (MultiTapeTM.ComputableInO.const true)
      (MultiTapeTM.ComputableInO.const false) (MultiTapeTM.ComputableInO.const 0)
      (MultiTapeTM.ComputableInO.const 0)
      ((MultiTapeTM.ComputableInO.fst encNat encNat).comp_linear h1)
      ((MultiTapeTM.ComputableInO.snd encNat encNat).comp_linear h1))
      32 fun _ => by dsimp only [encIn]; omega
  have hnats := computableInO_bitsToNats.comp_linear
    (MultiTapeTM.ComputableInO.snd (encProd encNat encNat) encBits)
  let D := max df dfin + 2
  refine ⟨D, weaken_same ((hfin_deg.inO.comp (hf.comp (hinit.prod hnats))).of_enc_eq fun q =>
    congrArg encBool (by
      dsimp only [Function.comp_apply, prefilterFrames]
      simp only [hfold_eq])) (64 * 64 ^ D + 64) fun q => ?_⟩
  dsimp only [Function.comp_apply]
  set W := q.1.1.size + q.1.2.size + 1
  set L := q.2.map Bool.toNat
  have hW1 : 1 ≤ W := Nat.succ_pos _
  have hmax_st : listMax (fun j => (encFrameCheckState
      ((L.take j).foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length)
      (List.range (L.length + 1)) ≤ 16 * W + 16 :=
    listMax_le fun j _ => by
      dsimp only [L]
      rw [← List.map_take, hfold_eq]
      exact frameCheckStep_foldl_encLen_le q.1.1 q.1.2 _
  have hmax_el : listMax (fun a => (encNat a).length) L ≤ 1 :=
    listMax_le fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
  have hfin_st : (encFrameCheckState (L.foldl (fun s a => natStep (s, a))
      (frameCheckInit q.1.1 q.1.2))).length ≤ 16 * W + 16 := by
    dsimp only [L]
    rw [hfold_eq]
    exact frameCheckStep_foldl_encLen_le q.1.1 q.1.2 q.2
  have hpow_df := pow_scale_le_of_pos (c := 64) (D := D) (d := df) (by decide) hW1
    (by dsimp only [D]; omega) (by omega : listMax (fun j => (encFrameCheckState
      ((L.take j).foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length)
      (List.range (L.length + 1)) + listMax (fun a => (encNat a).length) L + 1 ≤ 64 * W)
  have hpow_fin := pow_scale_le_of_pos (c := 64) (D := D) (d := dfin) (by decide) hW1
    (by dsimp only [D]; omega) (by omega : (encFrameCheckState
      (L.foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length + 1 ≤ 64 * W)
  have hpair_len : (encProd encFrameCheckState (encList encNat)
      (frameCheckInit q.1.1 q.1.2, L)).length ≤ 32 * W + 33 + 3 * q.2.length := by
    rw [length_encProd]
    dsimp only
    have h1 := frameCheckStep_foldl_encLen_le q.1.1 q.1.2 []
    have h2 := length_encList_le encNat L (b := 1) fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
    have hL : L.length = q.2.length := List.length_map _
    dsimp only [List.foldl_nil] at h1
    omega
  have hq2_le : q.2.length ≤ (encIn q).length := by
    dsimp only [encIn]
    rw [length_encProd, encBits_apply]
    omega
  have hW_N : W ≤ (q.2.length + 1) * W ^ D :=
    (Nat.le_self_pow (by dsimp only [D]; omega) W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hterm1 : (L.length + 1) * (listMax (fun j => (encFrameCheckState
      ((L.take j).foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length)
      (List.range (L.length + 1)) + listMax (fun a => (encNat a).length) L + 1) ^ df ≤
      64 ^ D * ((q.2.length + 1) * W ^ D) :=
    (Nat.mul_le_mul (by rw [List.length_map] : L.length + 1 ≤ q.2.length + 1) hpow_df).trans_eq
      (by ring)
  have hterm2 := hpow_fin.trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1)))
  have h64pos : 1 ≤ 64 ^ D := Nat.one_le_pow _ _ (by decide)
  dsimp only [encIn] at hq2_le ⊢
  nlinarith

private theorem core_streamFold {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} {init : CoreIn → σ} {elems : CoreIn → List α} {D cN K cB : ℕ}
    (hD : 2 ≤ D) (hcN : 1 ≤ cN) (hK : 1 ≤ K) (hS : CoreComp init encS D)
    (hA : CoreComp elems (encList encA) D) (next : σ × α → σ) (emit : σ × α → List β)
    (hnext : TMPoly next (encProd encS encA) encS)
    (hemit : TMPoly emit (encProd encS encA) (encList encB)) (g : CoreIn → List β)
    (hg : ∀ qc, g qc = streamRun next emit (init qc) (elems qc))
    (hlen : ∀ qc, (elems qc).length + 1 ≤ cN * coreN qc) (hst : ∀ qc j, j ≤ (elems qc).length →
      (encS (streamState (init qc) next (elems qc) j)).length ≤ K * coreW qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc)
    (hout : ∀ qc, (encList encB (g qc)).length ≤ cB * (coreN qc * coreW qc)) :
    ∃ df, CoreComp g (encList encB) (max D df) := by
  obtain ⟨df, hsf⟩ := MultiTapeTM.ComputableInO.streamFold (encA := encA) (encS := encS)
    (encB := encB) (encIn := encProd encS (encList encA)) Prod.fst Prod.snd (fun _ => rfl)
    hnext hemit
    (g := fun r : σ × List α => streamRun next emit r.1 r.2)
    (fun r => streamRun_streamEmit encB next emit r.1 r.2)
    (lMax := fun r => (encS r.1).length + listMax (fun a => (encA a).length) r.2 +
      listMax (fun j => (encS (streamState r.1 next r.2 j)).length) (List.range (r.2.length + 1)))
    (B := fun r => (encList encB (streamRun next emit r.1 r.2)).length) 1
    (fun r j hj => (le_listMax (f := fun k => (encS (streamState r.1 next r.2 k)).length)
      (List.mem_range.mpr (by omega : j < r.2.length + 1))).trans (by omega))
    (fun r j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      omega)
    ⟨1, fun _ => by omega⟩
  let D' := max D df
  let M := cN * (3 * K + 1) ^ D' + 3 * cN * K + 3 * K + cB + 8
  refine ⟨df, weaken_ts ((hsf.comp (core_prod_same hD hS hA)).of_enc_eq (g := g)
    fun qc => congrArg (encList encB) (hg qc)) M fun qc => ?_⟩
  dsimp only [Function.comp_apply, D', M]
  have hD' : 2 ≤ max D df := hD.trans (le_max_left _ _)
  have hT := coreT_mono_exp (le_max_left D df) qc
  have h1W := coreW_pos qc
  have h1N := coreN_pos qc
  have hs0 : (encS (init qc)).length ≤ K * coreW qc := by
    simpa only [streamState, List.take_zero, List.foldl_nil] using hst qc 0 (Nat.zero_le _)
  have hmaxA := listMax_le (hel qc)
  have hmaxS : listMax (fun j => (encS (streamState (init qc) next (elems qc) j)).length)
      (List.range ((elems qc).length + 1)) ≤ K * coreW qc :=
    listMax_le fun j hj => hst qc j (by have := List.mem_range.mp hj; omega)
  have hsum : (encS (init qc)).length + listMax (fun a => (encA a).length) (elems qc) +
      listMax (fun j => (encS (streamState (init qc) next (elems qc) j)).length)
        (List.range ((elems qc).length + 1)) + 1 ≤ (3 * K + 1) * coreW qc := by nlinarith
  have hNW := coreNW_le_coreT (D := max D df) (by omega) qc
  have hmul := core_mul_pow_T (cN := cN) (c := 3 * K + 1) (D := max D df) (by omega)
    (le_max_right D df) (hlen qc) hsum
  have hpow_cN := ((coreW_pow_le (c := 3 * K + 1) (D := max D df) (by omega) (le_max_right D df)
    hsum).trans (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hcN))
  have hpair : (encProd encS (encList encA) (init qc, elems qc)).length ≤
      (3 * cN * K + 3 * K + 2) * coreT (max D df) qc := by
    rw [length_encProd]
    dsimp only
    have h1 := core_encList_le encA (D := max D df) (cN := cN) (K := K) (by omega) hK
      (by have := hlen qc; omega) (hel qc)
    have h2 := (by nlinarith : 2 * (K * coreW qc) + 1 ≤ (3 * K + 2) * (coreN qc * coreW qc)).trans
      (Nat.mul_le_mul_left _ hNW)
    have : (3 * cN * K + 3 * K + 2) * coreT (max D df) qc =
        3 * cN * K * coreT (max D df) qc + (3 * K + 2) * coreT (max D df) qc := by ring
    omega
  have hB : (encList encB (streamRun next emit (init qc) (elems qc))).length ≤
      cB * coreT (max D df) qc := by
    rw [← hg qc]
    exact (hout qc).trans (Nat.mul_le_mul_left cB hNW)
  have hsp : (cN * (3 * K + 1) ^ max D df + 3 * cN * K + 3 * K + cB + 8) *
      (coreT (max D df) qc + 1) =
      cN * (3 * K + 1) ^ max D df * coreT (max D df) qc +
        (3 * cN * K + 3 * K + 2) * coreT (max D df) qc + cB * coreT (max D df) qc +
        6 * coreT (max D df) qc +
        (cN * (3 * K + 1) ^ max D df + 3 * cN * K + 3 * K + cB + 8) := by ring
  exact ⟨by omega, by omega⟩

private theorem core_foldl_finish {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} {init : CoreIn → σ} {elems : CoreIn → List α} {D cN K : ℕ}
    (hD : 2 ≤ D) (hcN : 1 ≤ cN) (hK : 1 ≤ K) (dfltA : α) (dfltB : β)
    (hS : CoreComp init encS D) (hA : CoreComp elems (encList encA) D)
    (step : σ × α → σ) (finish : σ → β) (hstep : TMPoly step (encProd encS encA) encS)
    (hfin : TMPoly finish encS encB)
    (hlen : ∀ qc, (elems qc).length + 1 ≤ cN * coreN qc) (hst : ∀ qc j, j ≤ (elems qc).length →
      (encS (streamState (init qc) step (elems qc) j)).length ≤ K * coreW qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc)
    (hout : ∀ qc, (encB (finish ((elems qc).foldl (fun s a => step (s, a)) (init qc)))).length ≤
      K * coreW qc) :
    ∃ df, CoreComp (fun qc => finish ((elems qc).foldl (fun s a => step (s, a)) (init qc)))
      encB (max D df) := by
  let next : σ × Option α → σ := fun q => q.2.elim q.1 (fun a => step (q.1, a))
  let emit : σ × Option α → List β := fun q => q.2.elim [finish q.1] (fun _ => [])
  obtain ⟨hnext, hemit⟩ := optFold_polyTime dfltA step finish hstep hfin
  obtain ⟨dm, hmap⟩ := core_streamMap_inO hD hK hA (Option.some (α := α))
    (MultiTapeTM.ComputableInPolyTime.optionSome encA) hlen hel
  let D1 := max D dm
  have hD1 : 2 ≤ D1 := hD.trans (le_max_left _ _)
  have hsent : CoreComp (fun qc => (elems qc).map some ++ [none]) (encList (encOption encA)) D1 :=
    weaken_same (hmap.append (core_const [none] hD1) fun _ => encList_append _ _ _)
      2 fun _ => by dsimp only [D1]; omega
  obtain ⟨df, hsf0⟩ := core_streamFold (cN := 2 * cN) (K := K + 1) (cB := 3 * K) hD1 (by omega)
    (by omega) (core_lift (le_max_left D dm) hS) hsent next emit hnext hemit
    (fun qc => [finish ((elems qc).foldl (fun s a => step (s, a)) (init qc))])
    (fun qc => (streamRun_option_foldl step finish _ _).symm)
    (fun qc => by
      simp only [List.length_append, List.length_map, List.length_singleton]
      have := hlen qc
      have := Nat.mul_pos hcN (coreN_pos qc)
      have : 2 * cN * coreN qc = cN * coreN qc + cN * coreN qc := by ring
      omega)
    (fun qc j hj => by
      simp only [List.length_append, List.length_map, List.length_singleton] at hj
      dsimp only [next]
      rw [streamState_map_some_append_none step _ _ j hj]
      exact (hst qc _ (Nat.min_le_right j _)).trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))
    (fun qc o ho => by
      rw [List.mem_append, List.mem_map, List.mem_singleton] at ho
      have := coreW_pos qc
      rcases ho with ⟨a, ha, rfl⟩ | rfl
      · simp only [encOption_some, List.length_cons]
        have := hel qc a ha
        nlinarith
      · simp)
    (fun qc => by
      rw [encList_cons, encList_nil, List.append_nil, length_delimit]
      have := hout qc
      have := coreN_pos qc
      have := coreW_pos qc
      nlinarith)
  have hsf := core_lift (D := max D (max dm df)) (by dsimp only [D1]; omega) hsf0
  refine ⟨max dm df, weaken_same (((ComputableInDegree.listHeadD encB dfltB).inO_one.comp
    hsf).of_enc_eq (g := fun qc => finish ((elems qc).foldl (fun s a => step (s, a)) (init qc)))
    fun _ => rfl) (3 * K + 2) fun qc => ?_⟩
  have h1 : (encList encB [finish ((elems qc).foldl (fun s a => step (s, a)) (init qc))]).length ≤
      3 * K * coreT (max D (max dm df)) qc := by
    rw [encList_cons, encList_nil, List.append_nil, length_delimit]
    have := hout qc
    have := coreN_pos qc
    have := coreW_pos qc
    exact (by nlinarith : 2 * (encB _).length + 1 ≤ 3 * K * (coreN qc * coreW qc)).trans
      (Nat.mul_le_mul_left _ (coreNW_le_coreT (by omega) qc))
  have hsp : (3 * K + 2) * (coreT (max D (max dm df)) qc + 1) =
      3 * K * coreT (max D (max dm df)) qc + 2 * coreT (max D (max dm df)) qc + (3 * K + 2) := by
    ring
  omega

private theorem core_listLength {α : Type} {encA : α ↪ List Bool} (dflt : α)
    {elems : CoreIn → List α} {D K : ℕ} (hD : 2 ≤ D) (hK : 1 ≤ K)
    (hA : CoreComp elems (encList encA) D) (hlen : ∀ qc, (elems qc).length + 1 ≤ coreN qc)
    (hel : ∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) :
    ∃ dl, CoreComp (fun qc => (elems qc).length) encNat (max D dl) := by
  have hfold : ∀ (L : List α) (s : ℕ), L.foldl (fun c _ => c + 1) s = s + L.length := fun L => by
    induction L with
    | nil => exact fun _ => rfl
    | cons _ _ ih => exact fun s => by rw [List.foldl_cons, ih, List.length_cons]; omega
  obtain ⟨dl, h⟩ := core_foldl_finish (cN := 1) (K := K) hD le_rfl hK dflt (0 : ℕ)
    (core_const (0 : ℕ) hD) hA (fun q : ℕ × α => q.1 + 1) id
    (by open MultiTapeTM.ComputableInPolyTime in exact binary_add' (fst encNat encA) (const 1))
    MultiTapeTM.ComputableInPolyTime.id' (fun qc => by simpa using hlen qc)
    (fun qc j _ => by
      rw [streamState, hfold, Nat.zero_add]
      exact (core_natLen_le_W (qc := qc) (by rw [List.length_take]; have := hlen qc; omega)).trans
        (Nat.le_mul_of_pos_left _ hK))
    hel (fun qc => by
      dsimp only [id]; rw [hfold, Nat.zero_add]
      exact (core_natLen_le_W (qc := qc) (by have := hlen qc; omega)).trans
        (Nat.le_mul_of_pos_left _ hK))
  exact ⟨dl, h.of_enc_eq fun qc => congrArg encNat (by dsimp only [id]; rw [hfold, Nat.zero_add])⟩

private theorem core_memBlock_inO {base time : CoreIn → ℕ} {isW : Bool} {xs : CoreIn → List ℕ}
    {D K : ℕ} (hD : 2 ≤ D) (hK : 1 ≤ K) (hbase : CoreComp base encNat D)
    (htime : CoreComp time encNat D) (hxs : CoreComp xs (encList encNat) D)
    (hxlen : CoreComp (fun qc => (xs qc).length) encNat D)
    (hb_len : ∀ qc, (encNat (base qc)).length ≤ K * coreW qc)
    (ht_len : ∀ qc, (encNat (time qc)).length ≤ coreW qc)
    (hx_len : ∀ qc, (xs qc).length + 1 ≤ coreN qc)
    (hx_max : ∀ qc, listMax (fun a => (encNat a).length) (xs qc) ≤ coreW qc) :
    ∃ dmb, CoreComp (fun qc => memBlockEvents (base qc) (time qc) isW (xs qc))
      (encList encMemEvent) (max D dmb) := by
  let next : BlockEvState × ℕ → BlockEvState := fun q => { q.1 with idx := q.1.idx + 1 }
  let emit : BlockEvState × ℕ → List MemEvent := fun q =>
    [⟨q.1.base + 1 + q.1.idx, q.1.time, q.1.isWrite, q.2⟩]
  have hnext : TMPoly next (encProd encBlockEvState encNat) encBlockEvState := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encBlockEvState encNat
    exact encBlockEvState_mk_polyTime (encBlockEvState_base_polyTime hst)
      (encBlockEvState_time_polyTime hst) (encBlockEvState_isWrite_polyTime hst)
      (binary_add' (encBlockEvState_idx_polyTime hst) (const 1))
  have hemit : TMPoly emit (encProd encBlockEvState encNat) (encList encMemEvent) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encBlockEvState encNat
    exact (encMemEvent_mk_polyTime (binary_add' (binary_add' (encBlockEvState_base_polyTime hst)
      (const 1)) (encBlockEvState_idx_polyTime hst)) (encBlockEvState_time_polyTime hst)
      (encBlockEvState_isWrite_polyTime hst) (snd encBlockEvState encNat)).cons' (const [])
  have hg : ∀ (st : BlockEvState) (L : List ℕ),
      (L.zipIdx st.idx).map (fun p => ⟨st.base + 1 + p.2, st.time, st.isWrite, p.1⟩) =
        streamRun next emit st L := by
    intro st L
    induction L generalizing st with
    | nil => rfl
    | cons x t ih =>
      simp only [List.zipIdx_cons, List.map_cons, streamRun, emit, next, List.singleton_append]
      exact congrArg _ (ih { st with idx := st.idx + 1 })
  have hinit : CoreComp (fun qc => (⟨base qc, time qc, isW, 0⟩ : BlockEvState)) encBlockEvState D :=
    weaken_same (encBlockEvState_mk_inO hbase htime (core_const isW hD) (core_const 0 hD)) 128
      fun qc => by have := core_in_le hD qc; omega
  obtain ⟨dmb, hbody⟩ := core_streamFold (cN := 1) (K := 4 * K + 24) (cB := 16 * K + 128) hD le_rfl
    (by omega) hinit hxs next emit hnext hemit
    (fun qc => ((xs qc).zipIdx 0).map fun p => ⟨base qc + 1 + p.2, time qc, isW, p.1⟩)
    (fun qc => hg ⟨base qc, time qc, isW, 0⟩ (xs qc)) (fun qc => by simpa using hx_len qc)
    (fun qc j _ => by
      let s0 : BlockEvState := ⟨base qc, time qc, isW, 0⟩
      obtain ⟨k, hk, hb, ht, hw, hi⟩ := streamState_inv
        (P := fun s k => s.base = base qc ∧ s.time = time qc ∧ s.isWrite = isW ∧ s.idx ≤ k)
        (Q := fun _ => True) (next := next) (s := s0) (xs := xs qc)
        ⟨rfl, rfl, rfl, le_rfl⟩ (fun _ _ => trivial)
        (fun s _ _ ⟨h1, h2, h3, h4⟩ _ => by dsimp only [next]; exact ⟨h1, h2, h3, by omega⟩) j
      rw [encBlockEvState_apply, encBlockEvStateFields, length_encProd, length_encProd,
        length_encProd, hb, ht, hw]
      have := encBool_length_le_two isW
      have := hb_len qc
      have := ht_len qc
      have := core_natLen_le_W (qc := qc) ((hi.trans hk).trans ((Nat.le_succ _).trans (hx_len qc)))
      have := coreW_pos qc
      dsimp only
      nlinarith)
    (fun qc a ha => ((le_listMax (f := fun x => (encNat x).length) ha).trans (hx_max qc)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
    (fun qc => by
      obtain ⟨_, he⟩ := memBlockEvents_encLen_le (isW := isW) (hb_len qc) (ht_len qc)
        (hx_len qc) (hx_max qc)
      have := coreW_pos qc
      exact ((length_encList_le encMemEvent _ fun e hm => he e (List.mem_append_left _ hm)).trans
        (Nat.mul_le_mul (by simp; have := hx_len qc; omega :
            (((xs qc).zipIdx 0).map fun p =>
              (⟨base qc + 1 + p.2, time qc, isW, p.1⟩ : MemEvent)).length ≤ coreN qc)
          (by nlinarith : 2 * ((4 * K + 40) * coreW qc) + 1 ≤ (16 * K + 128) * coreW qc))).trans_eq
        (by ring))
  have hhdEv : CoreComp (fun qc => (⟨base qc, time qc, isW, (xs qc).length⟩ : MemEvent))
      encMemEvent D :=
    weaken_same (encMemEvent_mk_inO hbase htime (core_const isW hD) hxlen) 256
      fun qc => by have := core_in_le hD qc; omega
  obtain ⟨dhd, hhd⟩ := core_poly_of_coreW hhdEv (K := 4 * K + 40)
    (fun qc => (memBlockEvents_encLen_le (isW := isW) (hb_len qc) (ht_len qc) (hx_len qc)
      (hx_max qc)).2 _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (MultiTapeTM.ComputableInPolyTime.id'.cons' (MultiTapeTM.ComputableInPolyTime.const []))
  exact ⟨max dmb dhd, weaken_same ((core_lift (D := max D (max dmb dhd)) (by omega) hbody).append
    (core_lift (D := max D (max dmb dhd)) (by omega) hhd) fun _ => encList_append _ _ _) 4
    fun _ => by omega⟩

private def corePrePred {r : ℕ} (p : Program .additive r) (qc : CoreIn) : Bool :=
  prefilterFrames (additiveTraceSnapBound p.length r qc.1.w) qc.1.stepBound (undelimit qc.2)
private def coreSafeSnaps {r : ℕ} (p : Program .additive r) (qc : CoreIn) : List (TraceSnap r) :=
  if corePrePred p qc then (frames (undelimit qc.2)).map (decodeTraceSnap r) else []
private def coreHaltFn {r : ℕ} (p : Program .additive r) (qc : CoreIn) : Option ℕ :=
  checkTraceAndHalt p qc.1.w qc.1.stepBound (coreSafeSnaps p qc)
private def coreKsnap (pLen r : ℕ) : ℕ := (2 * r + 2) * (2 * Nat.size pLen + 2 * r + 8) + r + 1

private theorem core_prePred_inO {r : ℕ} (p : Program .additive r) :
    ∃ Dpf : ℕ, 2 ≤ Dpf ∧ CoreComp (corePrePred p) encBool Dpf := by
  have hq := MultiTapeTM.ComputableInO.fst encCoreQuery encBits
  have hw0 := encCoreQuery_w_inO.comp_linear hq
  have hsb0 := encCoreQuery_stepBound_inO.comp_linear hq
  have hraw := (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear (MultiTapeTM.ComputableInO.snd encCoreQuery encBits)
  have hmsbP : TMPoly (additiveTraceSnapBound p.length r) encNat encNat := by
    open MultiTapeTM.ComputableInPolyTime in
    unfold additiveTraceSnapBound
    exact binary_add' (binary_add' (const (2 * Nat.size p.length))
      (binary_mul' (const r) (binary_add' (binary_mul' (const 2) id') (const 1)))) (const 4)
  obtain ⟨dmsb, _, hmsbDeg⟩ := hmsbP.exists_degree
  obtain ⟨dpf, hpf⟩ := computableInO_prefilterFrames
  let Dpf := max (max dmsb dpf) 2
  have hDpf2 : 2 ≤ Dpf := le_max_right _ _
  let Cmsb := 2 * Nat.size p.length + 2 * r + 8
  let Kh := 2 * (Nat.size Cmsb + 4)
  let Kpf := 2 * Kh
  refine ⟨Dpf, hDpf2, weaken_same ((hpf.comp
    (((hmsbDeg.inO.comp hw0).prod hsb0).prod hraw)).of_enc_eq fun _ => rfl)
    (32 * Kpf ^ Dpf + 512) fun qc => ?_⟩
  dsimp only [Function.comp_apply]
  set S := Nat.size (qc.1.w + qc.1.stepBound + 1)
  set mb := additiveTraceSnapBound p.length r qc.1.w
  have hmsz : mb.size ≤ S + Nat.size Cmsb + 2 := by
    have h1 := (Nat.size_le_size (by dsimp only [mb, additiveTraceSnapBound, Cmsb]; nlinarith :
      mb ≤ Cmsb * (qc.1.w + 1))).trans (Nat.size_mul_le _ _)
    have h2 : Nat.size (qc.1.w + 1) ≤ S := Nat.size_le_size (by omega)
    omega
  have hsbsz : qc.1.stepBound.size ≤ S := Nat.size_le_size (by omega)
  have hlen_w : (encNat qc.1.w).length + 1 ≤ S + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.add_le_add_right (Nat.size_le_size (by omega)) 1
  have hpart : (S + 1) ^ Dpf ≤ 2 ^ Dpf * coreT Dpf qc :=
    (coreW_pow_le (c := 2) (D := Dpf) (by decide) le_rfl (by
      dsimp only [S, coreW, coreN]
      have h1 := Nat.size_add_le qc.1.w (qc.1.stepBound + 1)
      rw [← Nat.add_assoc] at h1
      have := Nat.size_le_self qc.1.w
      have := Nat.size_le_size (by omega : qc.1.stepBound + 1 ≤
        qc.1.input.length + outSpecLen qc.1.outSpec + qc.1.stepBound + 1)
      omega)).trans (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))
  have h2K : Kh ^ Dpf * 2 ^ Dpf = Kpf ^ Dpf := by rw [← Nat.mul_pow, Nat.mul_comm]
  have hpow_pf : (mb.size + qc.1.stepBound.size + 1) ^ dpf ≤ Kh ^ Dpf * (S + 1) ^ Dpf :=
    pow_scale_le (c := Kh) (D := Dpf) (y := S) (by dsimp only [Kh]; omega)
      ((le_max_right dmsb dpf).trans (le_max_left _ _)) (by dsimp only [Kh]; nlinarith)
  have hqct : qc.2.length * (S + 1) ^ Dpf ≤ coreT Dpf qc := Nat.le_add_right _ _
  have hpf_mul : ((undelimit qc.2).length + 1) * (mb.size + qc.1.stepBound.size + 1) ^ dpf ≤
      2 * (Kpf ^ Dpf * coreT Dpf qc) := by
    have hK_ge := Nat.mul_le_mul_right (coreT Dpf qc)
      (Nat.pow_le_pow_left (by dsimp only [Kpf]; omega : Kh ≤ Kpf) Dpf)
    have h1 := (Nat.mul_le_mul (Nat.add_le_add_right (length_undelimit_le qc.2) 1) hpow_pf).trans_eq
      (by ring : (qc.2.length + 1) * (Kh ^ Dpf * (S + 1) ^ Dpf) =
        Kh ^ Dpf * (qc.2.length * (S + 1) ^ Dpf) + Kh ^ Dpf * (S + 1) ^ Dpf)
    have h2 := Nat.mul_le_mul_left (Kh ^ Dpf) hqct
    have h3 := (Nat.mul_le_mul_left (Kh ^ Dpf) hpart).trans_eq (by rw [← Nat.mul_assoc, h2K])
    omega
  have hmsb_t : ((encNat qc.1.w).length + 1) ^ dmsb ≤ Kpf ^ Dpf * coreT Dpf qc :=
    ((Nat.pow_le_pow_left hlen_w dmsb).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      ((le_max_left dmsb dpf).trans (le_max_left _ _)))).trans
      (hpart.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by dsimp only [Kpf, Kh]; omega) _)))
  have hpair_len : (encProd (encProd encNat encNat) encBits
      ((mb, qc.1.stepBound), undelimit qc.2)).length ≤
      8 * (Kpf ^ Dpf * coreT Dpf qc) + 128 * coreT Dpf qc := by
    rw [length_encProd, length_encProd, encBits_apply, encNat_apply, encNat_apply,
      Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    dsimp only
    have hin := core_in_le hDpf2 qc
    have hraw_le : (undelimit qc.2).length ≤ (encCoreIn qc).length := by
      have := length_undelimit_le qc.2
      rw [encCoreIn, length_encProd, encBits_apply]
      omega
    have h1 : mb.size + qc.1.stepBound.size + 1 ≤ Kpf ^ Dpf * coreT Dpf qc := by
      have hKh := (by dsimp only [Kh]; nlinarith : mb.size + qc.1.stepBound.size + 1 ≤ Kh * (S + 1))
      have hle := Nat.mul_le_mul (Nat.le_self_pow (by omega : Dpf ≠ 0) Kh)
        (Nat.le_self_pow (by omega : Dpf ≠ 0) (S + 1))
      exact (hKh.trans hle).trans ((Nat.mul_le_mul_left _ hpart).trans_eq
        (by rw [← Nat.mul_assoc, h2K]))
    omega
  have hin_le := core_in_le hDpf2 qc
  have hsp : (32 * Kpf ^ Dpf + 512) * (coreT Dpf qc + 1) =
      32 * (Kpf ^ Dpf * coreT Dpf qc) + 512 * coreT Dpf qc + 32 * Kpf ^ Dpf + 512 := by ring
  dsimp only [encCoreIn] at hin_le ⊢
  rw [encBits_apply]
  omega

private theorem stepCheckStep_polyTime {r : ℕ} (p : Program .additive r) :
    TMPoly (fun q : StepCheckState r × TraceSnap r => stepCheckStep p q.1 q.2)
      (encProd (encStepCheckState r) (encTraceSnap r)) (encStepCheckState r) := by
  open MultiTapeTM.ComputableInPolyTime in
  have hst := fst (encStepCheckState r) (encTraceSnap r)
  have hcur := snd (encStepCheckState r) (encTraceSnap r)
  have hw := encStepCheckState_w_polyTime r hst
  have hsb := encStepCheckState_stepBound_polyTime r hst
  have hok := encStepCheckState_ok_polyTime r hst
  have hstart := encStepCheckState_started_polyTime r hst
  have hidx := encStepCheckState_stepIdx_polyTime r hst
  have hprev := encStepCheckState_prev_polyTime r hst
  have hbr_init := encStepCheckState_mk_polyTime r hw hsb (bool_and' hok
    (bool_and' (bool_and' (eq_polyTime (encTraceSnap_pc_polyTime r hcur) (const 0))
      (eq_polyTime (encTraceSnap_regs_polyTime r hcur) (const (fun _ => 0))))
      (binary_lt' (const 0) hsb))) (const true) (const 0) hcur
  have hbr_step := (binary_lt' (binary_add' hidx (const 1)) hsb).ite'
    (encStepCheckState_mk_polyTime r hw hsb
      (bool_and' hok ((checkInstrAt_polyTime 0 p).comp (hw.prod (hprev.prod hcur))))
      hstart (binary_add' hidx (const 1)) hcur)
    (encStepCheckState_mk_polyTime r hw hsb (const false) hstart hidx hcur)
  exact ((bool_not.comp hstart).ite' hbr_init hbr_step).of_enc_eq
    fun ⟨⟨w, sb, ok, started, idx, prev⟩, cur⟩ => congrArg (encStepCheckState r) (by
      simp only [stepCheckStep]
      cases started
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : idx + 1 < sb <;> simp [h2])

private theorem core_safeSnaps_inO {r : ℕ} (p : Program .additive r) :
    ∃ Dsn : ℕ, 2 ≤ Dsn ∧
      CoreComp (corePrePred p) encBool Dsn ∧
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dsn ∧
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) ∧
      (∀ qc, ∀ s ∈ coreSafeSnaps p qc,
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) := by
  have hraw := (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear (MultiTapeTM.ComputableInO.snd encCoreQuery encBits)
  obtain ⟨Dpf, _, hpfW⟩ := core_prePred_inO p
  let Cmsb := 2 * Nat.size p.length + 2 * r + 8
  have hsafeSnaps_len : ∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound := fun qc => by
    unfold coreSafeSnaps
    split_ifs with h
    · rw [List.length_map]; exact (prefilterFrames_sound h).1
    · exact Nat.zero_le _
  have hsafeSnaps_elem : ∀ qc, ∀ s ∈ coreSafeSnaps p qc,
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc := by
    intro qc s hs
    unfold coreSafeSnaps at hs
    split_ifs at hs with h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      have := (prefilterFrames_sound h).2 u hu
      have := length_encTraceSnap_decode_le r u
      have : additiveTraceSnapBound p.length r qc.1.w ≤ Cmsb * coreW qc := by
        dsimp only [additiveTraceSnapBound, Cmsb, coreW]; nlinarith
      have : 1 ≤ coreW qc := by dsimp only [coreW]; omega
      dsimp only [coreKsnap, Cmsb] at *
      nlinarith
    · simp at hs
  obtain ⟨ddec, hdecMap⟩ := MultiTapeTM.ComputableInO.streamMap (decodeTraceSnap_polyTime r)
  let Dsn := max Dpf (max ddec 2)
  have hDsn2 : 2 ≤ Dsn := le_trans (le_max_right ddec 2) (le_max_right _ _)
  have hsafeSnapsW : CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dsn := by
    refine weaken_same (hpfW.ite (hdecMap.comp (computableInDegree_frames.inO_one.comp_linear hraw))
      (MultiTapeTM.ComputableInO.const [])) (128 * (Cmsb + 2) ^ Dsn + 128) fun qc => ?_
    have hin_le := core_in_le hDsn2 qc
    dsimp only [encCoreIn] at hin_le ⊢
    have hpf_le : coreT Dpf qc ≤ coreT Dsn qc := coreT_mono_exp (le_max_left Dpf (max ddec 2)) qc
    have hsp : (128 * (Cmsb + 2) ^ Dsn + 128) * (coreT Dsn qc + 1) =
        128 * ((Cmsb + 2) ^ Dsn * coreT Dsn qc) + 128 * coreT Dsn qc +
          128 * (Cmsb + 2) ^ Dsn + 128 := by ring
    split_ifs with h
    · obtain ⟨hfr_len, hfr_el⟩ := prefilterFrames_sound h
      have hab : additiveTraceSnapBound p.length r qc.1.w ≤ Cmsb * coreW qc := by
        dsimp only [additiveTraceSnapBound, Cmsb, coreW]; nlinarith
      have hfr_max := listMax_le (f := fun a : List Bool => (encBits a).length)
        fun u hu => (hfr_el u hu).trans hab
      have := coreW_pos qc
      have hfrN : (frames (undelimit qc.2)).length + 1 ≤ 1 * coreN qc := by
        dsimp only [coreN]; omega
      have hmul_dec := core_mul_pow_T (cN := 1) (c := Cmsb + 2) (D := Dsn) (by omega)
        ((le_max_left ddec 2).trans (le_max_right _ _)) hfrN
        (by nlinarith : listMax (fun a : List Bool => (encBits a).length)
          (frames (undelimit qc.2)) + 1 ≤ (Cmsb + 2) * coreW qc)
      have hfr_enc : (encList encBits (frames (undelimit qc.2))).length ≤
          3 * ((Cmsb + 2) ^ Dsn * coreT Dsn qc) := by
        have h1 := core_encList_le encBits (D := Dsn) (cN := 1) (K := Cmsb) (by omega)
          (by dsimp only [Cmsb]; omega) (by omega : (frames (undelimit qc.2)).length ≤ 1 * coreN qc)
          fun u hu => (hfr_el u hu).trans hab
        have hC := (by omega : Cmsb ≤ Cmsb + 2).trans (Nat.le_self_pow (by omega : Dsn ≠ 0) _)
        have h2 := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (coreT Dsn qc) hC)
        rw [Nat.mul_one] at h1
        exact h1.trans (by simpa only [Nat.mul_assoc] using h2)
      simp only [encBits_apply, one_mul] at hmul_dec hfr_enc ⊢
      omega
    · omega
  exact ⟨Dsn, hDsn2, core_lift (le_max_left Dpf _) hpfW, hsafeSnapsW, hsafeSnaps_len,
    hsafeSnaps_elem⟩

private theorem core_pre_snaps_halt {r : ℕ} (p : Program .additive r) : ∃ Dct : ℕ, 2 ≤ Dct ∧
      CoreComp (corePrePred p) encBool Dct ∧
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dct ∧
      CoreComp (coreHaltFn p) (encOption encNat) Dct ∧
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) ∧
      (∀ qc, ∀ s ∈ coreSafeSnaps p qc,
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) ∧
      (∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
        (coreKsnap p.length r + 1) * coreW qc) := by
  have hq := MultiTapeTM.ComputableInO.fst encCoreQuery encBits
  have hw0 := encCoreQuery_w_inO.comp_linear hq
  have hsb0 := encCoreQuery_stepBound_inO.comp_linear hq
  obtain ⟨Dsn, hDsn2, hpfW, hsafeSnapsW, hsafeSnaps_len, hsafeSnaps_elem⟩ := core_safeSnaps_inO p
  have hst_inv : ∀ (qc : CoreIn) (j : ℕ),
      let s0 : StepCheckState r := ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩
      let res := streamState s0 (fun q => stepCheckStep p q.1 q.2) (coreSafeSnaps p qc) j
      res.w = qc.1.w ∧ res.stepBound = qc.1.stepBound ∧ res.stepIdx ≤ qc.1.stepBound ∧
      (res.prev = zeroSnap r ∨ res.prev ∈ coreSafeSnaps p qc) := fun qc j => by
    obtain ⟨_, _, h⟩ := streamState_inv
      (P := fun (s : StepCheckState r) (_ : ℕ) => s.w = qc.1.w ∧ s.stepBound = qc.1.stepBound ∧
        s.stepIdx ≤ qc.1.stepBound ∧ (s.prev = zeroSnap r ∨ s.prev ∈ coreSafeSnaps p qc))
      (Q := fun a => a ∈ coreSafeSnaps p qc) (next := fun q => stepCheckStep p q.1 q.2)
      (s := ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩) (xs := coreSafeSnaps p qc)
      ⟨rfl, rfl, Nat.zero_le _, Or.inl rfl⟩ (fun _ ha => ha)
      (fun s cur _ ⟨hw, hsb, hi, _⟩ hcur => by
        simp only [stepCheckStep]
        split_ifs with _ h2
        · exact ⟨hw, hsb, Nat.zero_le _, Or.inr hcur⟩
        · exact ⟨hw, hsb, hsb ▸ h2.le, Or.inr hcur⟩
        · exact ⟨hw, hsb, hi, Or.inr hcur⟩) j
    exact h
  have hprev_len : ∀ (qc : CoreIn) (s : TraceSnap r),
      s = zeroSnap r ∨ s ∈ coreSafeSnaps p qc →
      (encTraceSnap r s).length ≤ (coreKsnap p.length r + r + 4) * coreW qc := fun qc _ hp => by
    have := coreW_pos qc
    exact hp.elim (fun h => by rw [h]; have := length_encTraceSnap_zero r; nlinarith)
      (fun h => by have := hsafeSnaps_elem qc _ h; nlinarith)
  have hstInit : TMCompO
      (fun qc : CoreIn =>
        (⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩ : StepCheckState r))
      encCoreIn (encStepCheckState r) (coreT Dsn) (coreT Dsn) :=
    weaken_same (encStepCheckState_mk_inO r (core_of_linear hw0 hDsn2) (core_of_linear hsb0 hDsn2)
      (core_const true hDsn2) (core_const false hDsn2) (core_const 0 hDsn2)
      (core_const (zeroSnap r) hDsn2)) 128 fun qc => by have := core_in_le hDsn2 qc; omega
  obtain ⟨dct, hhaltW⟩ := core_foldl_finish (cN := 1)
    (K := 4 * coreKsnap p.length r + 4 * r + 64) hDsn2 le_rfl (by omega) (zeroSnap r)
    (none : Option ℕ) hstInit hsafeSnapsW (fun q => stepCheckStep p q.1 q.2)
    (fun st => if st.started && st.ok then haltOutputRegAt st.prev 0 p else none)
    (stepCheckStep_polyTime p) (by
      open MultiTapeTM.ComputableInPolyTime in
      exact (bool_and' (encStepCheckState_started_polyTime r id')
        (encStepCheckState_ok_polyTime r id')).ite'
        ((haltOutputRegAt_polyTime 0 p).comp (encStepCheckState_prev_polyTime r id')) (const none))
    (fun qc => by have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    (fun qc j _ => by
      obtain ⟨hw, hsb, hi, hp⟩ := hst_inv qc j
      have hlen := length_encStepCheckState_le
        (streamState ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩
          (fun q => stepCheckStep p q.1 q.2) (coreSafeSnaps p qc) j)
      rw [hw, hsb] at hlen
      have := core_wLen_le_W qc
      have := coreW_pos qc
      have := core_natLen_le_W (k := qc.1.stepBound) (qc := qc) (by dsimp only [coreN]; omega)
      have := core_natLen_le_W (qc := qc) (hi.trans (by dsimp only [coreN]; omega))
      have := hprev_len qc _ hp
      nlinarith)
    (fun qc s hs => (hsafeSnaps_elem qc s hs).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun qc => by
      have hp := (hst_inv qc (coreSafeSnaps p qc).length).2.2.2
      rw [streamState, List.take_length] at hp
      set fin := (coreSafeSnaps p qc).foldl (stepCheckStep p)
        ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩
      have hout_le : (encOption encNat
          (if fin.started && fin.ok then haltOutputRegAt fin.prev 0 p else none)).length ≤
          (encTraceSnap r fin.prev).length + 2 := by
        split_ifs
        · exact length_haltOutputRegAt_le p fin.prev
        · simp
      have := coreW_pos qc
      have := hprev_len qc fin.prev hp
      dsimp only [fin] at hout_le ⊢
      nlinarith)
  have hv_len : ∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
      (coreKsnap p.length r + 1) * coreW qc := fun qc => by
    cases h : coreHaltFn p qc with
    | none => simp
    | some v =>
      obtain ⟨hne, _, _, _, _, hhalt⟩ :=
        (checkTraceAndHalt_eq_some_iff p qc.1.w qc.1.stepBound (coreSafeSnaps p qc) v).mp h
      have hl := length_haltOutputRegAt_le p ((coreSafeSnaps p qc).getLast hne)
      rw [hhalt, encOption_some, List.length_cons] at hl
      have := hsafeSnaps_elem qc _ (List.getLast_mem hne)
      have := coreW_pos qc
      simp only [Option.getD_some]
      nlinarith
  exact ⟨max Dsn dct, hDsn2.trans (le_max_left _ _),
    core_lift (le_max_left Dsn dct) hpfW,
    core_lift (le_max_left Dsn dct) hsafeSnapsW, hhaltW.of_enc_eq fun _ => rfl,
    hsafeSnaps_len, hsafeSnaps_elem, hv_len⟩
private theorem core_checkMemSorted {D Kev : ℕ} (hD : 2 ≤ D) (hKev : 1 ≤ Kev)
    {evFn : CoreIn → List MemEvent} (hev : CoreComp evFn (encList encMemEvent) D)
    (hlen : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ dc, CoreComp (fun qc => checkMemSorted (evFn qc)) encBool (max D dc) := by
  have hstep : TMPoly
      (fun q : MemScanState × MemEvent => memScanNext q.1 q.2)
      (encProd encMemScanState encMemEvent) encMemScanState := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encMemScanState encMemEvent; have he := snd encMemScanState encMemEvent
    have hok := encMemScanState_ok_polyTime hst
    have hea := encMemEvent_addr_polyTime he; have hev' := encMemEvent_val_polyTime he
    have hcur := (bool_and' (encMemScanState_hasPrev_polyTime hst)
      (eq_polyTime (encMemScanState_prevAddr_polyTime hst) hea)).ite'
      (encMemScanState_prevVal_polyTime hst) (const 0)
    exact (encMemEvent_isWrite_polyTime he).ite'
      (encMemScanState_mk_polyTime hok (const true) hea hev')
      (encMemScanState_mk_polyTime (bool_and' hok (eq_polyTime hev' hcur)) (const true) hea hcur)
  obtain ⟨dc, h⟩ := core_foldl_finish (cN := 5) (K := 4 * Kev + 32) hD (by decide) (by omega)
    (⟨0, 0, false, 0⟩ : MemEvent) false (core_const (⟨true, false, 0, 0⟩ : MemScanState) hD) hev
    (fun q => memScanNext q.1 q.2) MemScanState.ok hstep
    (encMemScanState_ok_polyTime MultiTapeTM.ComputableInPolyTime.id')
    (fun qc => by have := hlen qc; dsimp only [coreN] at this ⊢; omega)
    (fun qc j _ => by
      let s0 : MemScanState := ⟨true, false, 0, 0⟩
      obtain ⟨_, _, ha, hv⟩ := streamState_inv (P := fun (s : MemScanState) (_ : ℕ) =>
          (encNat s.prevAddr).length ≤ Kev * coreW qc ∧ (encNat s.prevVal).length ≤ Kev * coreW qc)
        (Q := fun e => e ∈ evFn qc) (next := fun q => memScanNext q.1 q.2) (s := s0) (xs := evFn qc)
        ⟨by simp [s0], by simp [s0]⟩ (fun _ he => he)
        (fun s e _ ⟨ha, hv⟩ he => by
          have := hmax qc e he; have := encMemEvent_addr_length_le e
          have := encMemEvent_val_length_le e; have h0 : (encNat 0).length = 0 := by decide
          constructor <;> (simp only [memScanNext]; split_ifs <;> simp only at * <;> omega)) j
      rw [encMemScanState_apply, encMemScanStateFields, length_encProd, length_encProd,
        length_encProd]
      have hb1 :=
        encBool_length_le_two (streamState s0 (fun q => memScanNext q.1 q.2) (evFn qc) j).ok
      have hb2 :=
        encBool_length_le_two (streamState s0 (fun q => memScanNext q.1 q.2) (evFn qc) j).hasPrev
      have h1W := coreW_pos qc
      have : (4 * Kev + 32) * coreW qc = 4 * (Kev * coreW qc) + 32 * coreW qc := by ring
      dsimp only [s0] at hb1 hb2 ha hv ⊢; omega)
    (fun qc e he => (hmax qc e he).trans (Nat.mul_le_mul_right _ (by omega))) (fun qc => by
      have := encBool_length_le_two (((evFn qc).foldl memScanNext ⟨true, false, 0, 0⟩).ok)
      have := coreW_pos qc; nlinarith)
  exact ⟨dc, h.of_enc_eq fun _ => rfl⟩
private theorem core_keyMem_inO {D1 Kev : ℕ} (hD1 : 2 ≤ D1) (hKev : 1 ≤ Kev)
    (hbtW : CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1)
    (evFn : CoreIn → List MemEvent) (hev : CoreComp evFn (encList encMemEvent) D1)
    (hlen_ev : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax_ev : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ dk, CoreComp (fun qc => (evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e))
      (encList (encProd encBits encMemEvent)) (max D1 dk) := by
  obtain ⟨dk, hkeyMap⟩ := computableInO_streamMapWith
    (fun p : ℕ × MemEvent => (memEventKey p.1 p.2, p.2)) (by
      open MultiTapeTM.ComputableInPolyTime in
      have hbt := fst encUnary encMemEvent
      have he := snd encUnary encMemEvent
      exact (bitsAppend (padBits_polyTime.comp
        (hbt.prod (natBits.comp (encMemEvent_time_polyTime he))))
        (natBits.comp (encMemEvent_addr_polyTime he))).prod he)
  let Dk := max D1 dk
  have hDk2 : 2 ≤ Dk := hD1.trans (le_max_left _ _)
  refine ⟨dk, weaken_same (hkeyMap.comp (core_prod_same hD1 hbtW hev))
    (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) fun qc => ?_⟩
  dsimp only
  have hT := coreT_mono_exp (le_max_left D1 dk) qc
  have h1W := coreW_pos qc
  have hbt : (qc.1.stepBound + 1).size ≤ coreW qc :=
    (Nat.size_le_size (by dsimp only [coreN]; omega : qc.1.stepBound + 1 ≤ coreN qc)).trans
      (by dsimp only [coreW]; omega)
  have hm := listMax_le (hmax_ev qc)
  have hlen5 : (evFn qc).length + 1 ≤ 5 * coreN qc := by
    have := hlen_ev qc
    dsimp only [coreN] at this ⊢
    omega
  have hmul := core_mul_pow_T (cN := 5) (c := Kev + 2) (D := Dk) (by omega) (le_max_right D1 dk)
    hlen5 (show (encUnary (qc.1.stepBound + 1).size).length +
        listMax (fun e => (encMemEvent e).length) (evFn qc) + 1 ≤ (Kev + 2) * coreW qc by
      rw [encUnary_apply, List.length_replicate]
      nlinarith)
  have hpair : (encProd encUnary (encList encMemEvent)
      ((qc.1.stepBound + 1).size, evFn qc)).length ≤ (12 * Kev + 4) * coreT Dk qc := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    dsimp only
    have h1 := core_encList_le encMemEvent (D := Dk) (cN := 4) (K := Kev) (by omega) hKev
      (hlen_ev qc) (hmax_ev qc)
    have h2 : 2 * (qc.1.stepBound + 1).size + 1 ≤ 4 * coreT Dk qc :=
      (by have := coreN_pos qc; nlinarith :
        2 * (qc.1.stepBound + 1).size + 1 ≤ 4 * (coreN qc * coreW qc)).trans
        (Nat.mul_le_mul_left 4 (coreNW_le_coreT (by omega) qc))
    have : (12 * Kev + 4) * coreT Dk qc = 3 * 4 * Kev * coreT Dk qc + 4 * coreT Dk qc := by ring
    omega
  have hsp : (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) * (coreT Dk qc + 1) =
      5 * (Kev + 2) ^ Dk * coreT Dk qc + (12 * Kev + 4) * coreT Dk qc + 12 * coreT Dk qc +
        (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) := by ring
  dsimp only [Dk] at hT hmul hpair hsp ⊢
  omega

private theorem memEventKey_pair_len_le {Kev : ℕ} {qc : CoreIn}
    {L : List MemEvent} (hmax : ∀ e ∈ L, (encMemEvent e).length ≤ Kev * coreW qc)
    {p : List Bool × MemEvent}
    (hp : p ∈ L.map fun e => (memEventKey (qc.1.stepBound + 1).size e, e)) :
    (encProd encBits encMemEvent p).length ≤ (3 * Kev + 3) * coreW qc := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  rw [length_encProd, encBits_apply]
  dsimp only
  have hkl : (memEventKey (qc.1.stepBound + 1).size e).length =
      (qc.1.stepBound + 1).size + (encNat e.addr).length := by
    rw [memEventKey, List.length_append, length_padBits, encNat_apply]
  have := encMemEvent_addr_length_le e
  have := hmax e he
  have := coreW_pos qc
  have : (qc.1.stepBound + 1).size ≤ coreW qc :=
    (Nat.size_le_size (by dsimp only [coreN]; omega : qc.1.stepBound + 1 ≤ coreN qc)).trans
      (by dsimp only [coreW]; omega)
  nlinarith

private theorem core_radixSort_memEvents_inO {D1 Kev : ℕ} (hD1 : 2 ≤ D1) (hKev : 1 ≤ Kev)
    (hbtW : CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1)
    (hw : CoreComp (fun qc => qc.1.w) encNat D1)
    (evFn : CoreIn → List MemEvent) (hev : CoreComp evFn (encList encMemEvent) D1)
    (hlen_ev : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax_ev : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ Dr : ℕ, D1 ≤ Dr ∧
      CoreComp (fun qc => radixSortLSB ((qc.1.stepBound + 1).size + qc.1.w)
          ((evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e)))
        (encList (encProd encBits encMemEvent)) Dr := by
  obtain ⟨dk, hkeyed⟩ := core_keyMem_inO hD1 hKev hbtW evFn hev hlen_ev hmax_ev
  have hbt_le : ∀ qc : CoreIn, (qc.1.stepBound + 1).size ≤ coreW qc := fun qc =>
    (Nat.size_le_size (by dsimp only [coreN]; omega : qc.1.stepBound + 1 ≤ coreN qc)).trans
      (by dsimp only [coreW]; omega)
  obtain ⟨db, haddB⟩ := core_poly_of_coreW (core_prod_same hD1 hbtW hw) (K := 4)
    (fun qc => by
      rw [length_encProd, encUnary_apply, List.length_replicate]
      dsimp only
      have := hbt_le qc
      have := core_wLen_le_W qc
      have := coreW_pos qc
      omega)
    (by
      open MultiTapeTM.ComputableInPolyTime in
      exact binary_add.comp ((unary_to_binary.comp (fst encUnary encNat)).prod
        (snd encUnary encNat)))
  obtain ⟨dr, hradix⟩ := computableInO_radixSortLSB (encα := encMemEvent) (encIn := encCoreIn)
    (b := fun qc => (qc.1.stepBound + 1).size + qc.1.w)
    (L := fun qc => (evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e))
    (haddB.of_enc_eq (g := fun qc => (qc.1.stepBound + 1).size + qc.1.w) fun _ => rfl)
    hkeyed (M := fun qc => (3 * Kev + 3) * coreW qc)
    fun qc _ hp => memEventKey_pair_len_le (hmax_ev qc) hp
  let Dr := max (max (max D1 dk) db) (dr + 1)
  have hDk_Dr : max D1 dk ≤ Dr := (le_max_left _ _).trans (le_max_left _ _)
  have hD1_Dr : D1 ≤ Dr := (le_max_left D1 dk).trans hDk_Dr
  have hDr2 : 2 ≤ Dr := hD1.trans hD1_Dr
  have hD1b_Dr : max D1 db ≤ Dr := max_le hD1_Dr ((le_max_right _ _).trans (le_max_left _ _))
  have hdr1_Dr : dr + 1 ≤ Dr := le_max_right _ _
  have hdr_Dr : dr ≤ Dr := (Nat.le_succ _).trans hdr1_Dr
  refine ⟨Dr, hD1_Dr, weaken_ts hradix (16 * (3 * Kev + 6) ^ Dr + 32 * Kev + 128) fun qc => ?_⟩
  have h1W := coreW_pos qc
  have h1N := coreN_pos qc
  have hbt := hbt_le qc
  have hbw : (qc.1.stepBound + 1).size + qc.1.w + 1 ≤ 2 * coreW qc := by
    dsimp only [coreW] at hbt ⊢
    omega
  have hsz_bw : (encNat ((qc.1.stepBound + 1).size + qc.1.w)).length ≤ 2 * coreW qc := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_self _).trans (by omega)
  have hpow := coreW_pow_le (c := 3 * Kev + 6) (D := dr) (by omega) le_rfl
    (show (encNat ((qc.1.stepBound + 1).size + qc.1.w)).length +
      (3 * Kev + 3) * coreW qc + 1 ≤ (3 * Kev + 6) * coreW qc by nlinarith)
  have hNW := coreNW_le_coreT (D := Dr) (by omega) qc
  have hKdr : (3 * Kev + 6) ^ dr ≤ (3 * Kev + 6) ^ Dr := Nat.pow_le_pow_right (by omega) hdr_Dr
  have hlen5 : (evFn qc).length + 1 ≤ 5 * coreN qc := by
    have := hlen_ev qc
    omega
  have h1 : ((evFn qc).length + 1) * ((encNat ((qc.1.stepBound + 1).size + qc.1.w)).length +
      (3 * Kev + 3) * coreW qc + 1) ^ dr + 1 ≤
      6 * ((3 * Kev + 6) ^ dr * (coreN qc * (coreW qc) ^ dr)) := by
    have := Nat.mul_pos (Nat.one_le_pow dr (3 * Kev + 6) (by omega))
      (Nat.mul_pos h1N (Nat.one_le_pow dr (coreW qc) h1W))
    have := Nat.add_le_add_right (Nat.mul_le_mul hlen5 hpow) 1
    nlinarith
  have hrad1 : ((qc.1.stepBound + 1).size + qc.1.w + 1) *
      (((evFn qc).length + 1) * ((encNat ((qc.1.stepBound + 1).size + qc.1.w)).length +
        (3 * Kev + 3) * coreW qc + 1) ^ dr + 1) ≤ 12 * ((3 * Kev + 6) ^ Dr * coreT Dr qc) :=
    ((Nat.mul_le_mul hbw h1).trans_eq (by rw [pow_succ']; ring :
      2 * coreW qc * (6 * ((3 * Kev + 6) ^ dr * (coreN qc * (coreW qc) ^ dr))) =
        12 * ((3 * Kev + 6) ^ dr * (coreN qc * (coreW qc) ^ (dr + 1))))).trans
      (Nat.mul_le_mul_left 12 (Nat.mul_le_mul hKdr ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right h1W hdr1_Dr)).trans (Nat.le_add_left _ _))))
  have hrad2 : ((evFn qc).length + 1) * ((3 * Kev + 3) * coreW qc + 1) ≤
      (32 * Kev + 32) * coreT Dr qc :=
    ((Nat.mul_le_mul hlen5 (by nlinarith : (3 * Kev + 3) * coreW qc + 1 ≤
      (4 * Kev + 4) * coreW qc)).trans_eq (by ring : 5 * coreN qc * ((4 * Kev + 4) * coreW qc) =
          (20 * Kev + 20) * (coreN qc * coreW qc))).trans (Nat.mul_le_mul (by omega) hNW)
  have hrad3 := hpow.trans (Nat.mul_le_mul hKdr
    ((Nat.pow_le_pow_right h1W hdr_Dr).trans (coreW_pow_le_coreT qc)))
  have hin : (encCoreIn qc).length ≤ 64 * coreT Dr qc := core_in_le hDr2 qc
  have hT1 := coreT_mono_exp hD1b_Dr qc
  have hTk := coreT_mono_exp hDk_Dr qc
  have hsp : (16 * (3 * Kev + 6) ^ Dr + 32 * Kev + 128) * (coreT Dr qc + 1) =
      16 * ((3 * Kev + 6) ^ Dr * coreT Dr qc) + (32 * Kev + 32) * coreT Dr qc +
        96 * coreT Dr qc + (16 * (3 * Kev + 6) ^ Dr + 32 * Kev + 128) := by ring
  rw [List.length_map]
  exact ⟨by omega, by omega⟩

private theorem core_sortAndCheck_inO {D1 Kev : ℕ} (hD1 : 2 ≤ D1) (hKev : 1 ≤ Kev)
    (hbtW : CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1)
    (hw : CoreComp (fun qc => qc.1.w) encNat D1)
    (evFn : CoreIn → List MemEvent) (hev : CoreComp evFn (encList encMemEvent) D1)
    (hlen_ev : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax_ev : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ Dfinal : ℕ, D1 ≤ Dfinal ∧
      CoreComp (fun qc => checkMemSorted (sortMemEvents (qc.1.stepBound + 1).size qc.1.w (evFn qc)))
        encBool Dfinal := by
  obtain ⟨Dr, hD1_Dr, hradixW⟩ := core_radixSort_memEvents_inO hD1 hKev hbtW hw evFn hev
    hlen_ev hmax_ev
  have hDr2 : 2 ≤ Dr := hD1.trans hD1_Dr
  obtain ⟨du, hsortedW⟩ := core_streamMap_inO (cN := 5) (K := 3 * Kev + 3) hDr2 (by omega) hradixW
    (Prod.snd : List Bool × MemEvent → MemEvent)
    (MultiTapeTM.ComputableInPolyTime.snd encBits encMemEvent) (fun qc => by
      simp only [radixSortLSB, MultiTapeTM.length_radixStep, List.length_map]
      have := hlen_ev qc
      dsimp only [coreN] at this ⊢
      omega)
    (fun qc _ hp => by
      rw [radixSortLSB, MultiTapeTM.mem_radixStep_iff] at hp
      exact memEventKey_pair_len_le (hmax_ev qc) hp)
  obtain ⟨dc, hchk⟩ := core_checkMemSorted (hDr2.trans (le_max_left Dr du)) hKev
    (hsortedW.of_enc_eq (g := fun qc => sortMemEvents (qc.1.stepBound + 1).size qc.1.w (evFn qc))
      fun _ => rfl)
    (fun qc => by
      simp only [sortMemEvents, radixSortLSB, List.length_map, MultiTapeTM.length_radixStep]
      exact hlen_ev qc)
    (fun qc e he => by
      simp only [sortMemEvents, radixSortLSB, List.mem_map, MultiTapeTM.mem_radixStep_iff] at he
      obtain ⟨_, ⟨e', he', rfl⟩, rfl⟩ := he
      exact hmax_ev qc e' he')
  exact ⟨max (max Dr du) dc, hD1_Dr.trans ((le_max_left Dr du).trans (le_max_left _ _)), hchk⟩

private theorem core_traceMemEvents_inO {r Dct : ℕ} (p : Program .additive r) (hDct2 : 2 ≤ Dct)
    (hsafeSnapsW : CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dct)
    (hsafeSnaps_len : ∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound)
    (hsafeSnaps_elem : ∀ qc s, s ∈ coreSafeSnaps p qc →
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) :
    let Kev := 16 * coreKsnap p.length r + 64
    (∀ qc, (traceMemEvents p (coreSafeSnaps p qc)).length ≤ coreN qc ∧
      ∀ e ∈ traceMemEvents p (coreSafeSnaps p qc), (encMemEvent e).length ≤ Kev * coreW qc) ∧
    ∃ dtr, CoreComp (fun qc => traceMemEvents p (coreSafeSnaps p qc))
      (encList encMemEvent) (max Dct dtr) := by
  intro Kev
  let trNext : TraceEvState r × TraceSnap r → TraceEvState r := fun q =>
    if q.1.started then ⟨true, q.1.idx + 1, q.2⟩ else ⟨true, 0, q.2⟩
  let trEmit : TraceEvState r × TraceSnap r → List MemEvent := fun q =>
    if q.1.started then stepMemEventsAt (q.1.idx + 1) q.1.prev q.2 0 p else []
  have htrNext : TMPoly trNext
      (encProd (encTraceEvState r) (encTraceSnap r)) (encTraceEvState r) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst (encTraceEvState r) (encTraceSnap r)
    have hcur := snd (encTraceEvState r) (encTraceSnap r)
    exact (encTraceEvState_started_polyTime r hst).ite'
      (encTraceEvState_mk_polyTime r (const true)
        (binary_add' (encTraceEvState_idx_polyTime r hst) (const 1)) hcur)
      (encTraceEvState_mk_polyTime r (const true) (const 0) hcur)
  have htrEmit : TMPoly trEmit
      (encProd (encTraceEvState r) (encTraceSnap r)) (encList encMemEvent) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst (encTraceEvState r) (encTraceSnap r)
    have hcur := snd (encTraceEvState r) (encTraceSnap r)
    exact (encTraceEvState_started_polyTime r hst).ite'
      ((stepMemEventsAt_polyTime 0 p).comp
        ((binary_add' (encTraceEvState_idx_polyTime r hst) (const 1)).prod
          ((encTraceEvState_prev_polyTime r hst).prod hcur))) (const [])
  have htrRun : ∀ (st : TraceEvState r) (snaps : List (TraceSnap r)),
      traceMemEventsAux p st.started st.idx st.prev snaps = streamRun trNext trEmit st snaps := by
    intro st snaps
    induction snaps generalizing st with
    | nil => rfl
    | cons cur _ ih =>
      rcases st with ⟨started, idx, prev⟩
      cases started
      · simp only [traceMemEventsAux, streamRun, trEmit, trNext, Bool.false_eq_true, ↓reduceIte,
          List.nil_append]
        exact ih ⟨true, 0, cur⟩
      · simp only [traceMemEventsAux, streamRun, trEmit, trNext, ↓reduceIte]
        exact congrArg (_ ++ ·) (ih ⟨true, idx + 1, cur⟩)
  have htrace_bd : ∀ qc, (traceMemEvents p (coreSafeSnaps p qc)).length ≤ coreN qc ∧
      ∀ e ∈ traceMemEvents p (coreSafeSnaps p qc), (encMemEvent e).length ≤ Kev * coreW qc := by
    intro qc
    obtain ⟨hl, hm⟩ := traceMemEventsAux_bounds p false 0 (zeroSnap r) (coreSafeSnaps p qc)
    refine ⟨hl.trans ((hsafeSnaps_len qc).trans (by dsimp only [coreN]; omega)), fun e he => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hm e he
    have := length_encMemEvent_le e
    have := core_natLen_le_W (k := e.time) (qc := qc)
      (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    have := listMax_le (hsafeSnaps_elem qc)
    have := length_encTraceSnap_zero r
    have h1W := coreW_pos qc
    have : Kev * coreW qc = 16 * (coreKsnap p.length r * coreW qc) + 64 * coreW qc := by
      dsimp only [Kev]
      ring
    have : r + 4 ≤ coreKsnap p.length r * coreW qc :=
      (by dsimp only [coreKsnap]; nlinarith : r + 4 ≤ coreKsnap p.length r).trans
        (Nat.le_mul_of_pos_right _ h1W)
    omega
  refine ⟨htrace_bd, core_streamFold (cN := 1) (K := coreKsnap p.length r + r + 16)
    (cB := 3 * Kev) hDct2 le_rfl (by omega)
    (core_const (⟨false, 0, zeroSnap r⟩ : TraceEvState r) hDct2) hsafeSnapsW trNext trEmit
    htrNext htrEmit (fun qc => traceMemEvents p (coreSafeSnaps p qc))
    (fun qc => htrRun ⟨false, 0, zeroSnap r⟩ (coreSafeSnaps p qc))
    (fun qc => by have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    (fun qc j _ => by
      let s0 : TraceEvState r := ⟨false, 0, zeroSnap r⟩
      obtain ⟨k, hk, hi, hp⟩ := streamState_inv (P := fun (s : TraceEvState r) (k : ℕ) =>
          s.idx ≤ k ∧ (s.prev = zeroSnap r ∨ s.prev ∈ coreSafeSnaps p qc))
        (Q := fun a => a ∈ coreSafeSnaps p qc) (next := trNext) (s := s0)
        (xs := coreSafeSnaps p qc) ⟨le_rfl, Or.inl rfl⟩ (fun _ ha => ha)
        (fun s a _ ⟨hi, _⟩ ha => by
          dsimp only [trNext]
          split_ifs
          · exact ⟨by dsimp only; omega, Or.inr ha⟩
          · exact ⟨Nat.zero_le _, Or.inr ha⟩) j
      rw [encTraceEvState_apply, encTraceEvStateFields, length_encProd, length_encProd]
      have hb := encBool_length_le_two (streamState s0 trNext (coreSafeSnaps p qc) j).started
      have hidx := core_natLen_le_W (k := (streamState s0 trNext (coreSafeSnaps p qc) j).idx)
        (qc := qc) ((hi.trans hk).trans ((hsafeSnaps_len qc).trans (by dsimp only [coreN]; omega)))
      have h1W := coreW_pos qc
      have hplen : (encTraceSnap r (streamState s0 trNext (coreSafeSnaps p qc) j).prev).length ≤
          (coreKsnap p.length r + r + 4) * coreW qc :=
        hp.elim (fun h => by rw [h]; have := length_encTraceSnap_zero r; nlinarith)
          (fun h => by have := hsafeSnaps_elem qc _ h; nlinarith)
      have : (coreKsnap p.length r + r + 16) * coreW qc =
          (coreKsnap p.length r + r + 4) * coreW qc + 12 * coreW qc := by ring
      dsimp only [s0] at hb hidx hplen ⊢
      omega)
    (fun qc s hs => (hsafeSnaps_elem qc s hs).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun qc => by
      have := coreW_pos qc
      have : 1 ≤ Kev := by dsimp only [Kev]; omega
      exact ((length_encList_le encMemEvent _ (htrace_bd qc).2).trans
        (Nat.mul_le_mul (htrace_bd qc).1
          (by nlinarith : 2 * (Kev * coreW qc) + 1 ≤ 3 * Kev * coreW qc))).trans_eq (by ring))⟩

private theorem core_outChecks_inO {r Dct : ℕ} (p : Program .additive r) (hDct2 : 2 ≤ Dct)
    (hw : CoreComp (fun qc => qc.1.w) encNat Dct)
    (hvW : CoreComp (fun qc => (coreHaltFn p qc).getD 0) encNat Dct)
    (houtVal : CoreComp (fun qc => qc.1.outSpec.getLeft?.getD 0) encNat Dct)
    (hlenInpW : CoreComp (fun qc => qc.1.input.length) encNat Dct)
    (hlenOutW : CoreComp (fun qc => (qc.1.outSpec.getRight?.getD []).length) encNat Dct)
    (hv_len : ∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
      (coreKsnap p.length r + 1) * coreW qc)
    (hol_len : ∀ qc : CoreIn, (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc) :
    ∃ d : ℕ,
      CoreComp (fun qc => decide (Fits qc.1.w qc.1.input.length)) encBool (max Dct d) ∧
      CoreComp (fun qc => decide ((coreHaltFn p qc).getD 0 = qc.1.outSpec.getLeft?.getD 0))
        encBool (max Dct d) ∧
      CoreComp (fun qc => decide (Fits qc.1.w
        ((coreHaltFn p qc).getD 0 + (qc.1.outSpec.getRight?.getD []).length)))
        encBool (max Dct d) := by
  obtain ⟨dfit, hfitIn0⟩ := core_poly_of_coreW (core_prod_same hDct2 hw hlenInpW) (K := 4)
    (fun qc => by
      rw [length_encProd]
      dsimp only [Function.comp_apply]
      have := core_wLen_le_W qc
      have := core_natLen_le_W (qc := qc)
        (show qc.1.input.length ≤ coreN qc by dsimp [coreN]; omega)
      have := coreW_pos qc
      omega)
    (nat_fits_polyTime (MultiTapeTM.ComputableInPolyTime.fst encNat encNat)
      (MultiTapeTM.ComputableInPolyTime.snd encNat encNat))
  obtain ⟨deq, hleftCond0⟩ := core_poly_of_coreW (core_prod_same hDct2 hvW houtVal)
    (K := 2 * coreKsnap p.length r + 8) (fun ⟨⟨w, inp, sb, os⟩, cert⟩ => by
      rw [length_encProd]
      dsimp only [Function.comp_apply]
      have := hv_len (⟨w, inp, sb, os⟩, cert)
      have : (encNat (os.getLeft?.getD 0)).length ≤ coreW (⟨w, inp, sb, os⟩, cert) := by
        cases os with
        | inr _ => simp
        | inl _ => dsimp only [coreW, outSpecMaxBits]; simp; omega
      have := coreW_pos (⟨w, inp, sb, os⟩, cert)
      nlinarith)
    (by
      open MultiTapeTM.ComputableInPolyTime in
      exact eq_polyTime (fst encNat encNat) (snd encNat encNat))
  obtain ⟨drc, hrightCond0⟩ := core_poly_of_coreW
    (core_prod_same hDct2 hw (core_prod_same hDct2 hvW hlenOutW))
    (K := 4 * coreKsnap p.length r + 16) (fun qc => by
      rw [length_encProd, length_encProd]
      dsimp only [Function.comp_apply]
      have := core_wLen_le_W qc
      have := hv_len qc
      have := core_natLen_le_W (qc := qc) ((Nat.le_succ _).trans (hol_len qc))
      have := coreW_pos qc
      nlinarith)
    (nat_fits_polyTime (MultiTapeTM.ComputableInPolyTime.fst encNat (encProd encNat encNat))
      (MultiTapeTM.ComputableInPolyTime.binary_add.comp
        (MultiTapeTM.ComputableInPolyTime.snd encNat (encProd encNat encNat))))
  let d := max (max dfit deq) drc
  exact ⟨d,
    core_lift (max_le_max_left Dct ((le_max_left _ _).trans (le_max_left _ _))) hfitIn0,
    core_lift (max_le_max_left Dct ((le_max_right _ _).trans (le_max_left _ _))) hleftCond0,
    core_lift (max_le_max_left Dct (le_max_right _ _)) hrightCond0⟩

private theorem core_allMemEvents_inO {r : ℕ} (p : Program .additive r) {Dl : ℕ} (hDl2 : 2 ≤ Dl)
    (hinp : CoreComp (fun qc => qc.1.input) (encList encNat) Dl)
    (hlenInp : CoreComp (fun qc => qc.1.input.length) encNat Dl)
    (hisLeft : CoreComp (fun qc => qc.1.outSpec.isLeft) encBool Dl)
    (houtList : CoreComp (fun qc => qc.1.outSpec.getRight?.getD []) (encList encNat) Dl)
    (hlenOut : CoreComp (fun qc => (qc.1.outSpec.getRight?.getD []).length) encNat Dl)
    (hsafeSnaps : CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dl)
    (hsnapsLen : CoreComp (fun qc => (coreSafeSnaps p qc).length) encNat Dl)
    (hvW : CoreComp (fun qc => (coreHaltFn p qc).getD 0) encNat Dl)
    (hsafeSnaps_len : ∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound)
    (hsafeSnaps_elem : ∀ qc s, s ∈ coreSafeSnaps p qc →
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc)
    (hv_len : ∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
      (coreKsnap p.length r + 1) * coreW qc)
    (hol_len : ∀ qc, (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc)
    (hol_max : ∀ qc, listMax (fun a => (encNat a).length)
      (qc.1.outSpec.getRight?.getD []) ≤ coreW qc) :
    let Kev := 16 * coreKsnap p.length r + 64
    let allEv := fun qc : CoreIn =>
      initMemEvents qc.1.input ++ traceMemEvents p (coreSafeSnaps p qc) ++
      if qc.1.outSpec.isLeft then [] else
        listOutEvents ((coreHaltFn p qc).getD 0) (coreSafeSnaps p qc).length
          (qc.1.outSpec.getRight?.getD [])
    ∃ D1, Dl ≤ D1 ∧ CoreComp allEv (encList encMemEvent) D1 ∧
      (∀ qc, (allEv qc).length ≤ 4 * coreN qc) ∧
      (∀ qc e, e ∈ allEv qc → (encMemEvent e).length ≤ Kev * coreW qc) := by
  dsimp only
  obtain ⟨dmb1, hinitEv0⟩ := core_memBlock_inO (K := 1) (isW := true) hDl2 le_rfl
    (core_const 0 hDl2) (core_const 0 hDl2) hinp hlenInp
    (fun _ => by simp) (fun _ => by simp)
    (fun qc => by dsimp only [Function.comp_apply, coreN]; omega)
    (fun qc => by dsimp only [Function.comp_apply, coreW]; omega)
  obtain ⟨dmb2, hlistOutEv0⟩ := core_memBlock_inO (K := coreKsnap p.length r + 1) (isW := false)
    hDl2 (by omega) hvW hsnapsLen houtList hlenOut hv_len
    (fun qc => core_natLen_le_W (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega))
    hol_len hol_max
  obtain ⟨htrace_bd, dtr, htraceEv0⟩ := core_traceMemEvents_inO p hDl2 hsafeSnaps
    hsafeSnaps_len hsafeSnaps_elem
  let D1 := max Dl (max dmb1 (max dmb2 dtr))
  have hD1_ge2 : 2 ≤ D1 := hDl2.trans (le_max_left _ _)
  have hextraEvW := core_ite hD1_ge2 (core_lift (le_max_left _ _) hisLeft) (core_const [] hD1_ge2)
    (core_lift (D := D1) (by omega) hlistOutEv0)
  have hevAllW : CoreComp (fun qc =>
        initMemEvents qc.1.input ++ traceMemEvents p (coreSafeSnaps p qc) ++
        if qc.1.outSpec.isLeft then [] else
          listOutEvents ((coreHaltFn p qc).getD 0) (coreSafeSnaps p qc).length
            (qc.1.outSpec.getRight?.getD [])) (encList encMemEvent) D1 :=
    weaken_same ((((core_lift (D := D1) (by omega) hinitEv0).append
      (core_lift (D := D1) (by omega) htraceEv0) fun _ => encList_append _ _ _).append hextraEvW
      fun _ => encList_append _ _ _)) 4 fun _ => by omega
  let Kev := 16 * coreKsnap p.length r + 64
  have hinit_bd := fun qc => memBlockEvents_encLen_le (K := coreKsnap p.length r + 1) (isW := true)
    (base := 0) (time := 0) (xs := qc.1.input) (qc := qc) (by simp) (by simp)
    (by dsimp only [coreN]; omega) (by dsimp only [coreW]; omega)
  have hlo_bd := fun qc => memBlockEvents_encLen_le (K := coreKsnap p.length r + 1) (isW := false)
    (base := (coreHaltFn p qc).getD 0) (time := (coreSafeSnaps p qc).length)
    (xs := qc.1.outSpec.getRight?.getD []) (qc := qc) (hv_len qc)
    (core_natLen_le_W (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega))
    (hol_len qc) (hol_max qc)
  refine ⟨D1, le_max_left _ _, hevAllW, fun qc => ?_, fun qc e he => ?_⟩
  · rw [List.length_append, List.length_append]
    have := (hinit_bd qc).1
    have := (htrace_bd qc).1
    have := (hlo_bd qc).1
    split_ifs
    · simp only [List.length_nil]
      dsimp only [initMemEvents] at *
      omega
    · dsimp only [initMemEvents, listOutEvents] at *
      omega
  · have hKev_ge : (4 * (coreKsnap p.length r + 1) + 40) * coreW qc ≤ Kev * coreW qc :=
      Nat.mul_le_mul_right _ (by dsimp only [Kev]; omega)
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · exact ((hinit_bd qc).2 e he).trans hKev_ge
    · exact (htrace_bd qc).2 e he
    · split_ifs at he with hL
      · simp at he
      · exact ((hlo_bd qc).2 e he).trans hKev_ge

private theorem computableInO_verifyAdditiveCore {r : ℕ} (p : Program .additive r) :
    ∃ d, CoreComp (fun qc =>
        verifyAdditiveCore p qc.1.w qc.1.input qc.1.stepBound qc.1.outSpec qc.2) encBool d := by
  have hq := MultiTapeTM.ComputableInO.fst encCoreQuery encBits
  have hout0 := encCoreQuery_outSpec_inO.comp_linear hq
  obtain ⟨Dct, hDct2, hpfW, hsafeSnapsW, hhaltW, hsafeSnaps_len, hsafeSnaps_elem, hv_len⟩ :=
    core_pre_snaps_halt p
  have hw := core_of_linear (encCoreQuery_w_inO.comp_linear hq) hDct2
  have hinp := core_of_linear (encCoreQuery_input_inO.comp_linear hq) hDct2
  have hsb := core_of_linear (encCoreQuery_stepBound_inO.comp_linear hq) hDct2
  have hisLeft := core_of_linear
    ((MultiTapeTM.ComputableInO.isLeft_deg encNat (encList encNat)).inO_one.comp_linear hout0) hDct2
  have houtVal := core_of_linear (MultiTapeTM.ComputableInO.optionGetD 0
    ((MultiTapeTM.ComputableInO.getLeft? encNat (encList encNat)).comp_linear hout0)) hDct2
  have houtList := core_of_linear (MultiTapeTM.ComputableInO.optionGetD ([] : List ℕ)
    ((MultiTapeTM.ComputableInO.getRight? encNat (encList encNat)).comp_linear hout0)) hDct2
  have hvW := MultiTapeTM.ComputableInO.optionGetD 0 hhaltW
  have hol_len : ∀ qc : CoreIn,
      (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc := fun ⟨⟨_, _, _, os⟩, _⟩ => by
    cases os <;> simp [outSpecLen, coreN]
    omega
  have hol_max : ∀ qc : CoreIn,
      listMax (fun a => (encNat a).length) (qc.1.outSpec.getRight?.getD []) ≤ coreW qc :=
    fun ⟨⟨_, _, _, os⟩, _⟩ => by
      cases os with
      | inl _ => simp [listMax]
      | inr _ => dsimp only [coreW, outSpecMaxBits]; simp; omega
  obtain ⟨dl1, hlenInp0⟩ := core_listLength (0 : ℕ) (K := 1) hDct2 le_rfl hinp
    (fun qc => by dsimp only [Function.comp_apply, coreN]; omega)
    (fun qc a ha => by
      dsimp only [Function.comp_apply] at ha
      have := le_listMax (f := fun x => (encNat x).length) ha
      dsimp only [coreW]
      omega)
  obtain ⟨dl2, hlenOut0⟩ := core_listLength (0 : ℕ) (K := 1) hDct2 le_rfl houtList hol_len
    (fun qc a ha => by
      simpa only [one_mul] using
        (le_listMax (f := fun x => (encNat x).length) ha).trans (hol_max qc))
  obtain ⟨dl3, hsnapsLen0⟩ := core_listLength (zeroSnap r) (K := coreKsnap p.length r) hDct2
    (by dsimp only [coreKsnap]; omega) hsafeSnapsW
    (fun qc => by have := hsafeSnaps_len qc; dsimp only [coreN]; omega) hsafeSnaps_elem
  let Dl := max (max Dct dl1) (max dl2 dl3)
  have hDct_l : Dct ≤ Dl := (le_max_left _ _).trans (le_max_left _ _)
  have hDl2 : 2 ≤ Dl := hDct2.trans hDct_l
  have hlenInpW := core_lift (D := Dl) (le_max_left _ _) hlenInp0
  have hlenOutW := core_lift (D := Dl) (max_le hDct_l ((le_max_left _ _).trans (le_max_right _ _)))
    hlenOut0
  have hsnapsLenW := core_lift (D := Dl)
    (max_le hDct_l ((le_max_right _ _).trans (le_max_right _ _))) hsnapsLen0
  obtain ⟨dbt, hbtW0⟩ := core_poly_of_coreW (core_lift hDct_l hsb) (K := 1)
    (fun qc => by simpa using core_natLen_le_W (qc := qc) (by dsimp only [coreN]; omega))
    (by open MultiTapeTM.ComputableInPolyTime in exact binary_size.comp (binary_add' id' (const 1)))
  obtain ⟨dEv, hDl_ev, hevAll0, hev_len, hev_elem⟩ := core_allMemEvents_inO p hDl2
    (core_lift hDct_l hinp) hlenInpW (core_lift hDct_l hisLeft) (core_lift hDct_l houtList)
    hlenOutW (core_lift hDct_l hsafeSnapsW) hsnapsLenW (core_lift hDct_l hvW)
    hsafeSnaps_len hsafeSnaps_elem hv_len hol_len hol_max
  obtain ⟨doc, hfitIn0, hleftCond0, hrightCond0⟩ := core_outChecks_inO p hDl2
    (core_lift hDct_l hw) (core_lift hDct_l hvW) (core_lift hDct_l houtVal) hlenInpW hlenOutW
    hv_len hol_len
  let D1 := max dEv (max dbt doc)
  have hDct1 : Dct ≤ D1 := hDct_l.trans (hDl_ev.trans (le_max_left _ _))
  have hD1_ge2 : 2 ≤ D1 := hDct2.trans hDct1
  obtain ⟨Dfinal, hD1_fin, hsortAll⟩ := core_sortAndCheck_inO hD1_ge2
    (show 1 ≤ 16 * coreKsnap p.length r + 64 by omega)
    (core_lift (by omega) hbtW0) (core_lift hDct1 hw) _ (core_lift (le_max_left _ _) hevAll0)
    hev_len hev_elem
  have hDf2 : 2 ≤ Dfinal := hD1_ge2.trans hD1_fin
  have hDctF : Dct ≤ Dfinal := hDct1.trans hD1_fin
  have hcf := core_const (encA := encBool) false hDf2
  have hfull := core_ite hDf2 (core_lift hDctF hpfW)
    (core_ite hDf2 (core_lift (by omega) hfitIn0)
      (core_ite hDf2 (core_lift hDctF (MultiTapeTM.ComputableInO.optionIsSome hhaltW))
        (core_ite hDf2 (core_lift hDctF hisLeft)
          (core_ite hDf2 (core_lift (by omega) hleftCond0) hsortAll hcf)
          (core_ite hDf2 (core_lift (by omega) hrightCond0) hsortAll hcf)) hcf) hcf) hcf
  refine ⟨Dfinal, hfull.of_enc_eq (g := fun qc : CoreIn =>
      verifyAdditiveCore p qc.1.w qc.1.input qc.1.stepBound qc.1.outSpec qc.2) fun qc => ?_⟩
  congr 1
  rcases qc with ⟨⟨w, inp, sb, os⟩, cert⟩
  unfold verifyAdditiveCore
  dsimp only [Function.comp_apply, corePrePred, coreSafeSnaps, coreHaltFn]
  by_cases hp : prefilterFrames (additiveTraceSnapBound p.length r w) sb (undelimit cert) = true
  · simp only [hp, ↓reduceIte]
    by_cases hf : decide (Fits w inp.length) = true
    · simp only [hf, ↓reduceIte]
      cases hchk : checkTraceAndHalt p w sb ((frames (undelimit cert)).map (decodeTraceSnap r)) with
      | none => simp
      | some v =>
        cases os <;> simp [initMemEvents, listOutEvents] <;> rfl
    · simp [hf]
  · simp [hp]
private theorem core_of_query_inO {Q : Type} {encQ : Q ↪ List Bool}
    {r : ℕ} (p : Program .additive r) (toCore : Q × List Bool → CoreQuery × List Bool)
    (htoCore : TMCompO toCore (encProd encQ encBits)
      (encProd encCoreQuery encBits) (fun qc => (encProd encQ encBits qc).length)
      (fun qc => (encProd encQ encBits qc).length))
    (hlen : ∀ qc, (encProd encQ encBits qc).length ≤
      2 * (encProd encCoreQuery encBits (toCore qc)).length + 8)
    (g : Q × List Bool → Bool)
    (hg : ∀ qc, g qc = verifyAdditiveCore p (toCore qc).1.w (toCore qc).1.input
      (toCore qc).1.stepBound (toCore qc).1.outSpec (toCore qc).2) :
    ∃ d, TMCompO g (encProd encQ encBits) encBool
      (fun qc => coreT d (toCore qc)) (fun qc => coreT d (toCore qc)) := by
  obtain ⟨d, hcore⟩ := computableInO_verifyAdditiveCore p
  refine ⟨max d 2, weaken_same ((hcore.comp htoCore).of_enc_eq (g := g)
    fun qc => congrArg encBool (hg qc)) 256 fun qc => ?_⟩
  have := hlen qc; have := length_encCoreIn_le (toCore qc)
  have := coreT_mono_exp (le_max_left d 2) (toCore qc)
  have := coreT_mono_exp (le_max_right d 2) (toCore qc); omega

/-- **Quasilinear `MultiTapeTM` complexity of `verifyAdditiveExec`.** Runs unconditionally on
every certificate `cert : List Bool` (valid or malformed) in time and space
`O(|cert| · (log(w + stepBound + 2))^d + (|input| + stepBound + 1) · (w + maxBits(input) +
|outVal| + log(|input| + stepBound + 2))^d)`. -/
public theorem computableInO_verifyAdditiveExec {r : ℕ} (p : Program .additive r) :
    ∃ d, MultiTapeTM.ComputableInO
      (fun qc : AdditiveExecQuery × List Bool => verifyAdditiveExec p qc.1 qc.2)
      encAdditiveExecQueryCert encBool
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + (encNat qc.1.outVal).length +
            Nat.size (qc.1.input.length + qc.1.stepBound + 1) + 1) ^ d)
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + (encNat qc.1.outVal).length +
            Nat.size (qc.1.input.length + qc.1.stepBound + 1) + 1) ^ d) := by
  have hq := MultiTapeTM.ComputableInO.fst encAdditiveExecQuery encBits
  obtain ⟨d, h⟩ := core_of_query_inO p
    (fun qc : AdditiveExecQuery × List Bool =>
      (⟨qc.1.w, qc.1.input, qc.1.stepBound, .inl qc.1.outVal⟩, qc.2))
    (weaken_same ((encCoreQuery_mk_inO (encAdditiveExecQuery_w_inO.comp_linear hq)
      (encAdditiveExecQuery_input_inO.comp_linear hq)
      (encAdditiveExecQuery_stepBound_inO.comp_linear hq)
      ((MultiTapeTM.ComputableInO.inl encNat (encList encNat)).comp_linear
        (encAdditiveExecQuery_outVal_inO.comp_linear hq))).prod
      (MultiTapeTM.ComputableInO.snd encAdditiveExecQuery encBits)) 8 fun _ => by omega)
    (fun qc => by
      simp only [length_encProd, encAdditiveExecQuery_apply, encAdditiveExecQueryFields,
        encCoreQuery_apply, encCoreQueryFields, MultiTapeTM.encSum_inl, List.length_cons]; omega)
    (fun qc => verifyAdditiveExec p qc.1 qc.2) (fun _ => rfl)
  exact ⟨d, weaken_same h 1 fun qc => by
    simp only [coreT, coreN, coreW, outSpecLen, outSpecMaxBits, Nat.add_zero]; omega⟩

/-- **Quasilinear `MultiTapeTM` complexity of `verifyAdditiveExecList`.** Runs unconditionally on
every certificate `cert : List Bool` (valid or malformed) in time and space linear in
`|cert| + |input| + |outList| + stepBound + 1` times `poly(w, maxBits, log(N))`. -/
public theorem computableInO_verifyAdditiveExecList {r : ℕ} (p : Program .additive r) :
    ∃ d, MultiTapeTM.ComputableInO
      (fun qc : AdditiveExecListQuery × List Bool => verifyAdditiveExecList p qc.1 qc.2)
      encAdditiveExecListQueryCert encBool
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input +
            listMax (fun x => (encNat x).length) qc.1.outList +
            Nat.size (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) + 1) ^ d)
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input +
            listMax (fun x => (encNat x).length) qc.1.outList +
            Nat.size (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) + 1) ^ d) := by
  have hq := MultiTapeTM.ComputableInO.fst encAdditiveExecListQuery encBits
  obtain ⟨d, h⟩ := core_of_query_inO p
    (fun qc : AdditiveExecListQuery × List Bool =>
      (⟨qc.1.w, qc.1.input, qc.1.stepBound, .inr qc.1.outList⟩, qc.2))
    (weaken_same ((encCoreQuery_mk_inO (encAdditiveExecListQuery_w_inO.comp_linear hq)
      (encAdditiveExecListQuery_input_inO.comp_linear hq)
      (encAdditiveExecListQuery_stepBound_inO.comp_linear hq)
      ((MultiTapeTM.ComputableInO.inr encNat (encList encNat)).comp_linear
        (encAdditiveExecListQuery_outList_inO.comp_linear hq))).prod
      (MultiTapeTM.ComputableInO.snd encAdditiveExecListQuery encBits)) 8 fun _ => by omega)
    (fun qc => by
      simp only [length_encProd, encAdditiveExecListQuery_apply, encAdditiveExecListQueryFields,
        encCoreQuery_apply, encCoreQueryFields, MultiTapeTM.encSum_inr, List.length_cons]; omega)
    (fun qc => verifyAdditiveExecList p qc.1 qc.2) (fun _ => rfl)
  exact ⟨d, weaken_same h 1 fun qc => by
    simp only [coreT, coreN, coreW, outSpecLen, outSpecMaxBits]; omega⟩

/-! ### 8. Complexity-class corollary: `RAMTIME .additive` inside quasilinear `NTIME ∩ coNTIME` -/
private theorem inputFits_bitsToNats {w : ℕ} {bs : List Bool} (hw : Nat.size bs.length ≤ w)
    (hw1 : 1 ≤ w) : InputFits w (bs.map Bool.toNat) :=
  ⟨by rw [fits_iff, List.length_map]
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hw), fun _ hx => by
     obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; rw [fits_iff]; cases b <;> simp; omega⟩
private theorem ramtime_additive_param_bounds {r : ℕ} (p : Program .additive r)
    (c k ds dw dcl D : ℕ) (hD : max (max ds dw) (max dcl 2) ≤ D) (n Tn : ℕ) :
    let M := n + Tn + 1; let L := Nat.size M + 1
    let sb := (c + 1) * (Tn + 1) + 1; let wb := (k + 1) * (Nat.size n + 1) + 2
    sb ≤ 2 * (c + 1) * M ∧ wb ≤ (k + 3) * L ∧ additiveCertLen p.length r wb sb ≤
      17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L) ∧
    ((encNat n).length + 1) ^ dw ≤ L ^ D ∧ ((encNat Tn).length + 1) ^ ds ≤ L ^ D ∧
    ((encProd encNat encNat (wb, sb)).length + 1) ^ dcl ≤
      (2 * (k + 3) + 2 * (c + 1) + 8) ^ D * L ^ D := by
  set M := n + Tn + 1; set L := Nat.size M + 1
  set sb := (c + 1) * (Tn + 1) + 1; set wb := (k + 1) * (Nat.size n + 1) + 2
  have hL1 : 1 ≤ L := by omega
  have hsz_n := Nat.size_le_size (by dsimp only [M]; omega : n ≤ M)
  have hsz_T := Nat.size_le_size (by dsimp only [M]; omega : Tn ≤ M)
  have hstep_le : sb ≤ 2 * (c + 1) * M := by dsimp only [sb, M]; nlinarith
  have hwidth_le : wb ≤ (k + 3) * L := by dsimp only [wb, L]; nlinarith
  have hcert_le : additiveCertLen p.length r wb sb ≤
      17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L) := by
    have h1kL : 1 ≤ (k + 3) * L := by nlinarith
    have hs1 : additiveTraceSnapBound p.length r wb ≤
        (2 * Nat.size p.length + 2 * r + 8) * (wb + 1) := by
      dsimp only [additiveTraceSnapBound]; nlinarith
    have hs2 : 2 * additiveTraceSnapBound p.length r wb + 1 ≤
        4 * (2 * Nat.size p.length + 2 * r + 8) * ((k + 3) * L) := by nlinarith
    set U := (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L)
    have h1U : 1 ≤ U := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c) (by omega))
      (by omega)) (Nat.mul_pos (by dsimp only [M]; omega) hL1)
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hstep_le) hs2).trans_eq
      (by dsimp only [U]; ring :
        2 * (2 * (c + 1) * M) * (4 * (2 * Nat.size p.length + 2 * r + 8) * ((k + 3) * L)) = 16 * U)
    dsimp only [additiveCertLen]
    have : 17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L) = 17 * U := by
      dsimp only [U]; ring
    omega
  have hpair_le : (encProd encNat encNat (wb, sb)).length + 1 ≤
      (2 * (k + 3) + 2 * (c + 1) + 8) * L := by
    rw [length_encProd, encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    have := (Nat.size_le_self wb).trans hwidth_le
    have := ((Nat.size_le_size hstep_le).trans (Nat.size_mul_le (2 * (c + 1)) M)).trans
      (Nat.add_le_add_right (Nat.size_le_self _) _); dsimp only [L] at *; nlinarith
  have hpowL : ∀ x d, x.size ≤ Nat.size M → d ≤ D → ((encNat x).length + 1) ^ d ≤ L ^ D :=
    fun _ _ hx hd => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hL1 hd)
  exact ⟨hstep_le, hwidth_le, hcert_le, hpowL n dw hsz_n (by omega), hpowL Tn ds hsz_T (by omega),
    pow_scale_le (d := dcl) (c := 2 * (k + 3) + 2 * (c + 1) + 8) (D := D) (y := Nat.size M)
      (by omega) (by omega) hpair_le⟩
private theorem mem_NTIME_target_bound {c k dv D target n Tn mBits sb wb cl C_cert : ℕ}
    (hD : dv + 2 ≤ D) (hmBits : mBits ≤ 1) (hstep_le : sb ≤ 2 * (c + 1) * (n + Tn + 1))
    (hwidth_le : wb ≤ (k + 3) * (Nat.size (n + Tn + 1) + 1))
    (hcert_le : cl ≤ C_cert * ((n + Tn + 1) * (Nat.size (n + Tn + 1) + 1))) :
    let M := n + Tn + 1; let L := Nat.size M + 1
    let C_v := 2 * k + 2 * c + (encNat target).length + 14
    let K := C_cert * C_v ^ D + (2 * c + 4) * C_v ^ D + C_cert + 8
    n + M * L ^ D + (cl + M * L ^ D + (cl * (Nat.size (wb + sb + 1) + 1) ^ dv +
      (n + sb + 1) * (wb + mBits + (encNat target).length + Nat.size (n + sb + 1) + 1) ^ dv)) ≤
      K * (M * L ^ D) + K := by
  dsimp only; set M := n + Tn + 1; set L := Nat.size M + 1
  set C_v := 2 * k + 2 * c + (encNat target).length + 14
  set K := C_cert * C_v ^ D + (2 * c + 4) * C_v ^ D + C_cert + 8
  have hL1 : 1 ≤ L := by omega
  have hMn : n + 1 ≤ M := by dsimp only [M]; omega
  have hL_le_2M : L ≤ 2 * M := by have := Nat.size_le_self M; omega
  have hsz1 : Nat.size (wb + sb + 1) + 1 ≤ C_v * L := by
    have hle : wb + sb + 1 ≤ (2 * (k + 3) + 2 * (c + 1) + 1) * M := by
      have := (Nat.mul_le_mul_left (k + 3) hL_le_2M).trans_eq (by ring :
        (k + 3) * (2 * M) = 2 * (k + 3) * M)
      have : (2 * (k + 3) + 2 * (c + 1) + 1) * M = 2 * (k + 3) * M + 2 * (c + 1) * M + M := by ring
      omega
    have := (Nat.size_le_size hle).trans (Nat.size_mul_le _ M)
    have := Nat.size_le_self (2 * (k + 3) + 2 * (c + 1) + 1)
    have := Nat.le_mul_of_pos_right (2 * k + 2 * c + 10) hL1
    have : (2 * k + 2 * c + 14) * L = (2 * k + 2 * c + 10) * L + 4 * L := by ring
    have := Nat.mul_le_mul_right L (by dsimp only [C_v]; omega : 2 * k + 2 * c + 14 ≤ C_v); omega
  have hst2 : n + sb + 1 ≤ (2 * c + 4) * M := by
    have : (2 * c + 4) * M = 2 * (c + 1) * M + 2 * M := by ring
    omega
  have hsz2 : Nat.size (n + sb + 1) ≤ (2 * c + 5) * L := by
    have := (Nat.size_le_size hst2).trans (Nat.size_mul_le (2 * c + 4) M)
    have := Nat.size_le_self (2 * c + 4); have := Nat.le_mul_of_pos_right (2 * c + 4) hL1
    have : (2 * c + 5) * L = (2 * c + 4) * L + L := by ring
    omega
  have hpow1 := pow_scale_le (d := dv) (c := C_v) (D := D - 1) (y := Nat.size M)
    (by dsimp only [C_v]; omega) (by omega) hsz1
  have hpow2 := pow_scale_le (d := dv) (c := C_v) (D := D) (y := Nat.size M)
    (by dsimp only [C_v]; omega) (by omega) (by
      have := Nat.le_mul_of_pos_right ((encNat target).length + 2) hL1
      have := Nat.mul_le_mul_right L
        (by dsimp only [C_v]; omega : k + 2 * c + (encNat target).length + 10 ≤ C_v)
      have : (k + 2 * c + (encNat target).length + 10) * L =
          (k + 3) * L + (2 * c + 5) * L + ((encNat target).length + 2) * L := by ring
      omega : wb + mBits + (encNat target).length + Nat.size (n + sb + 1) + 1 ≤ C_v * L)
  have hterm1 : cl * (Nat.size (wb + sb + 1) + 1) ^ dv ≤ C_cert * C_v ^ D * (M * L ^ D) :=
    ((Nat.mul_le_mul hcert_le hpow1).trans_eq (by
      rw [show (C_cert * (M * L)) * (C_v ^ (D - 1) * L ^ (D - 1)) =
        C_cert * C_v ^ (D - 1) * (M * (L ^ (D - 1) * L)) by ring, ← pow_succ,
        show D - 1 + 1 = D by omega])).trans
      (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp only [C_v]; omega) (by omega))))
  have hterm2 : (n + sb + 1) *
      (wb + mBits + (encNat target).length + Nat.size (n + sb + 1) + 1) ^ dv ≤
      (2 * c + 4) * C_v ^ D * (M * L ^ D) := (Nat.mul_le_mul hst2 hpow2).trans_eq (by ring)
  have hcert_T := hcert_le.trans
    (Nat.mul_le_mul_left C_cert (Nat.mul_le_mul_left M (Nat.le_self_pow (by omega : D ≠ 0) L)))
  have hn_T : n ≤ M * L ^ D :=
    (by dsimp only [M]; omega : n ≤ M).trans (Nat.le_mul_of_pos_right M (Nat.one_le_pow _ _ hL1))
  have hKsp : K * (M * L ^ D) + K = C_cert * C_v ^ D * (M * L ^ D) +
      (2 * c + 4) * C_v ^ D * (M * L ^ D) + C_cert * (M * L ^ D) + 8 * (M * L ^ D) + K := by
    dsimp only [K]; ring
  omega

/-- **Quasilinear nondeterministic simulation of `RAMTIME .additive`.** For any time-constructible
bound `T`, every problem `A ∈ RAMTIME .additive enc T` lies in `NTIME ∩ coNTIME` at time
`(n + T n + 1) · (Nat.size (n + T n + 1) + 1) ^ d` for a constant `d`, improving on the
deterministic `O((n + T n + 1)^4 · (log n + 1)^3)` overhead of `RAMTIME_additive_subset_DTIME`. -/
public theorem mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive {α : Type} {enc : α ↪ List Bool}
    {T : ℕ → ℕ} (hT : TimeConstructible T) {A : Set α} (hA : A ∈ RAMTIME .additive enc T) :
    ∃ d, A ∈ NTIME enc (fun n => (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d) ∧
      Aᶜ ∈ NTIME enc (fun n => (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d) := by
  obtain ⟨c, k, hk, r, p, hp, _⟩ := hA
  let stepB : α → ℕ := fun a => (c + 1) * (T (enc a).length + 1) + 1
  let widthB : α → ℕ := fun a => (k + 1) * (Nat.size (enc a).length + 1) + 2
  have hencBits : TMCompO (fun a : α => enc a) enc encBits
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    MultiTapeTM.ComputableInO.of_eq fun _ => rfl
  obtain ⟨ds, _, hsDeg⟩ := (open MultiTapeTM.ComputableInPolyTime in
    binary_add' (binary_mul' (const (c + 1)) (binary_add' id' (const 1))) (const 1)).exists_degree
  have hstepB : TMCompO stepB enc encNat
      (fun a => (enc a).length + T (enc a).length + ((encNat (T (enc a).length)).length + 1) ^ ds)
      (fun a => (enc a).length + T (enc a).length +
        ((encNat (T (enc a).length)).length + 1) ^ ds) :=
    hsDeg.inO.comp (hT.computableInO.comp hencBits)
  obtain ⟨dw, _, hwDeg⟩ := (open MultiTapeTM.ComputableInPolyTime in
    binary_add' (binary_mul' (const (k + 1))
      (binary_add' (unary_to_binary.comp binary_size) (const 1))) (const 2)).exists_degree
  have hwidthB : TMCompO widthB enc encNat
      (fun a => (enc a).length + ((encNat (enc a).length).length + 1) ^ dw)
      (fun a => (enc a).length + ((encNat (enc a).length).length + 1) ^ dw) :=
    weaken_same (hwDeg.inO.comp (MultiTapeTM.ComputableInO.lengthNat.comp hencBits))
      2 fun _ => by omega
  obtain ⟨dcl, _, hclDeg⟩ := (additiveCertLen_polyTime p.length r).exists_degree
  obtain ⟨dv, hV⟩ := computableInO_verifyAdditiveExec p
  let D := max (max dv (max ds dw)) (max dcl 2) + 2
  let C_cert := 17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8)
  let C_pair := 2 * (k + 3) + 2 * (c + 1) + 8
  let bnd : ℕ → ℕ := fun n => (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ D
  have hcertL_un : TMCompO (fun a => additiveCertLen p.length r (widthB a) (stepB a))
      enc encUnary (fun a => bnd (enc a).length) (fun a => bnd (enc a).length) := by
    refine weaken_same (MultiTapeTM.ComputableInO.natToUnary.comp
      (hclDeg.inO.comp (hwidthB.prod hstepB))) (C_cert + C_pair ^ D + 8) fun a => ?_
    obtain ⟨_, _, hcert_le, hdw, hds, hdcl_le⟩ := ramtime_additive_param_bounds p c k ds dw dcl D
      (by dsimp only [D]; omega) (enc a).length (T (enc a).length)
    set M := (enc a).length + T (enc a).length + 1
    set L := Nat.size M + 1
    have hM_T := Nat.le_mul_of_pos_right M (Nat.one_le_pow D L (Nat.succ_pos _))
    have hL_T := Nat.le_mul_of_pos_left (L ^ D) (show 0 < M by dsimp only [M]; omega)
    have hcert_T := hcert_le.trans (Nat.mul_le_mul_left C_cert
      (Nat.mul_le_mul_left M (Nat.le_self_pow (by omega : D ≠ 0) L)))
    have hpair_T := hdcl_le.trans (Nat.mul_le_mul_left (C_pair ^ D) hL_T)
    have hsp : (C_cert + C_pair ^ D + 8) * (M * L ^ D + 1) =
        C_cert * (M * L ^ D) + C_pair ^ D * (M * L ^ D) + 8 * (M * L ^ D) +
          (C_cert + C_pair ^ D + 8) := by ring
    change _ ≤ (C_cert + C_pair ^ D + 8) * (M * L ^ D + 1)
    dsimp only [widthB, stepB, additiveCertLen, C_pair] at hcert_T hpair_T hsp ⊢
    omega
  have htarget : ∀ (target : ℕ) (S : Set α),
      (∀ a, a ∈ S ↔ ∃ m ≤ stepB a,
        Executes (widthB a) p (.init ((enc a).map Bool.toNat)) target m) →
      S ∈ NTIME enc bnd := by
    intro target S hS
    have ha := MultiTapeTM.ComputableInO.fst enc encBits
    have hmkQ := weaken_same (T' := fun ac : α × List Bool => ac.2.length + bnd (enc ac.1).length)
      ((encAdditiveExecQuery_mk_inO (hwidthB.comp ha)
        ((computableInO_bitsToNats.comp hencBits).comp ha) (MultiTapeTM.ComputableInO.const target)
        (hstepB.comp ha)).prod (MultiTapeTM.ComputableInO.snd enc encBits)) 32 fun ac => by
      obtain ⟨_, _, _, hdw, hds, _⟩ := ramtime_additive_param_bounds p c k ds dw dcl D
        (by dsimp only [D]; omega) (enc ac.1).length (T (enc ac.1).length)
      set M := (enc ac.1).length + T (enc ac.1).length + 1
      set L := Nat.size M + 1
      have := Nat.le_mul_of_pos_right M (Nat.one_le_pow D L (Nat.succ_pos _))
      have := Nat.le_mul_of_pos_left (L ^ D) (show 0 < M by dsimp only [M]; omega)
      rw [length_encProd, encBits_apply]
      change _ ≤ 32 * (ac.2.length + M * L ^ D + 1)
      omega
    rw [show S = {a | ∃ w : List Bool, w.length = additiveCertLen p.length r (widthB a) (stepB a) ∧
        verifyAdditiveExec p ⟨widthB a, (enc a).map Bool.toNat, target, stepB a⟩ w = true} by
      ext a
      rw [hS a]
      exact ⟨fun ⟨m, hm, hex⟩ => verifyAdditiveExec_complete
          (inputFits_bitsToNats (by dsimp only [widthB]; nlinarith) (by dsimp only [widthB]; omega))
          hm hex le_rfl, fun ⟨_, _, hVw⟩ => verifyAdditiveExec_sound hVw⟩]
    let C_v := 2 * k + 2 * c + (encNat target).length + 14
    refine setOf_exists_mem_NTIME hcertL_un (hV.comp hmkQ)
      (C := C_cert * C_v ^ D + (2 * c + 4) * C_v ^ D + C_cert + 8) fun a w hw => ?_
    dsimp only [Function.comp_apply, widthB, stepB, bnd]
    rw [hw, List.length_map]
    obtain ⟨hstep_le, hwidth_le, hcert_le, _, _, _⟩ :=
      ramtime_additive_param_bounds p c k ds dw dcl D (by dsimp only [D]; omega)
        (enc a).length (T (enc a).length)
    exact mem_NTIME_target_bound (by dsimp only [D]; omega) (listMax_le fun _ hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      cases b <;> simp [encNat_apply]) hstep_le hwidth_le hcert_le
  have hrun_ex : ∀ a : α, ∃ v m, Executes (widthB a) p (.init ((enc a).map Bool.toNat)) v m ∧
      m ≤ stepB a ∧ v ≤ 1 ∧ (v = 1 ↔ a ∈ A) := fun a => by
    obtain ⟨v, m, hex, hm, hvle, hiff⟩ := hp a (widthB a)
      (by have := logWidth_le_mul_size_succ k (enc a).length; dsimp only [widthB]; nlinarith)
      (inputFits_bitsToNats (by dsimp only [widthB]; nlinarith) (by dsimp only [widthB]; omega))
    exact ⟨v, m, hex, hm.trans (by dsimp only [stepB]; nlinarith), hvle, hiff⟩
  refine ⟨D, htarget 1 A fun a => ?_, htarget 0 Aᶜ fun a => ?_⟩
  · obtain ⟨v, m, hex, hm, _, hiff⟩ := hrun_ex a
    exact ⟨fun ha => ⟨m, hm, (hiff.mpr ha) ▸ hex⟩, fun ⟨_, _, hex'⟩ => hiff.mp (hex.unique hex').1⟩
  · obtain ⟨v, m, hex, hm, hvle, hiff⟩ := hrun_ex a
    exact ⟨fun ha => ⟨m, hm, (by have := mt hiff.mp ha; omega : v = 0) ▸ hex⟩,
      fun ⟨_, _, hex'⟩ ha => by have := hiff.mpr ha; have := (hex.unique hex').1; omega⟩

end Complexity

end Cslib.WordRAM
