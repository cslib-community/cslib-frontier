/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FastContractionMachine
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildPolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.FastContractionStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime

/-!
# The components of the native contraction recursion in polynomial time

The scheme `Cslib.Circuits.Frontier.FastContraction.scheme ev mk` of the contraction recursion of
[OpenAI2026ETH] has polynomial-time components (`Cslib.Algorithms.StackRecursion.Scheme.PolyTime`)
for the encodings `FastContraction.encCall encT`, `encFrame` and `encValue` whenever the child
builder `mk` is polynomial-time (`FastContraction.scheme_polyTime`), for every type `T` of root
descriptors with an encoding `encT` and every entry procedure `ev`: the leaf test does not
evaluate an entry, and the descriptors are only copied. The native child builder is
(`FastContraction.nativeMk_polyTime`), so the scheme of `FastContraction.nativeMk` has
polynomial-time components (`FastContraction.scheme_nativeMk_polyTime`).

**Every call.** The components compute the data of a call on every call and every frame, not only
on the active calls and the cursor's states. The scale `s`, the depth, the edge bound, the
precision and the number `M` of edges are in unary, so the schedule's quantities are polynomial in
the input:
* `a = slotBits s d ≤ ⌊log₂ s⌋ / 32768`, so `2 ^ a ≤ s + 1`
  (`ContractionSchedule.two_pow_slotBits_le`);
* the multiplicity step `h = ⌈3 M / u⌉` is at most `3 M + u`;
* every level is at most `a + 1` (`FastContraction.level_le`), so a node has at most `4 (s + 1)`
  tiles;
* the native packing has at most `M (2 ^ a) ^ 12` packets
  (`NativeChild.numPackets_nativeParentPacking_le`), which bounds the mode weights and the
  cursor's exponent tuples.

The number of rows and the cursor's exponents are stored in binary, so the packing and the child
builder cap them, at the number of vertices (`FastContraction.rowCap`) and at the node's precision.
The caps change nothing on well-formed active calls (`FastContraction.nativeMk_eq`).

## Main results

* `Cslib.Circuits.Frontier.ContractionSchedule.taper_polyTime`,
  `Cslib.Circuits.Frontier.ContractionSchedule.slotBits_polyTime`,
  `Cslib.Circuits.Frontier.ContractionSchedule.taperStep_polyTime`,
  `Cslib.Circuits.Frontier.ContractionSchedule.leafSize_polyTime`,
  `Cslib.Circuits.Frontier.ContractionSchedule.degreeBound_polyTime`: the schedule.
* `Cslib.Circuits.Frontier.FastContraction.active_polyTime`, `nodePrec_polyTime`,
  `packets_polyTime`, `weights_polyTime`, `points_polyTime`, `table_polyTime`: the data of a call.
* `Cslib.Circuits.Frontier.FastContraction.scheme_polyTime`: the components of the scheme, for a
  polynomial-time child builder.
* `Cslib.Circuits.Frontier.FastContraction.nativeMk_polyTime`,
  `Cslib.Circuits.Frontier.FastContraction.scheme_nativeMk_polyTime`: the native child builder and
  the components of its scheme.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH].
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Circuits.Frontier.ContractionSchedule

/-! ### The schedule -/

/-- **The taper is polynomial-time**, in unary from the scale and the depth in unary. -/
theorem taper_polyTime : ComputableInPolyTime (fun q : ℕ × ℕ => taper q.1 q.2)
    (encProd encUnary encUnary) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (by polytime [taper]) (by polytime)
    fun _ => Nat.div_le_self _ _

attribute [local fun_prop] taper_polyTime

/-- **The number of label coordinates is polynomial-time**, in unary from the scale and the depth
in unary. -/
theorem slotBits_polyTime : ComputableInPolyTime (fun q : ℕ × ℕ => slotBits q.1 q.2)
    (encProd encUnary encUnary) encUnary := by
  have hval (q : ℕ × ℕ) : slotBits q.1 q.2 = 2 * ((List.range (q.2 + 1)).map (taper q.1)).sum := by
    simp only [slotBits, prefixBits, List.sum_map_range_eq_sum_range]
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => taper p.1.1 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (g := fun p : (ℕ × ℕ) × ℕ => taper p.1.1 p.2)
      (by polytime)
  rw [show (fun q : ℕ × ℕ => slotBits q.1 q.2) =
      fun q => 2 * ((List.range (q.2 + 1)).map (taper q.1)).sum from funext hval]
  refine ComputableInPolyTime.binary_to_unary_bounded (bound := fun q : ℕ × ℕ => Nat.log 2 q.1)
    ?_ ?_ fun q => ?_
  · polytime
  · polytime
  · rw [← hval]
    exact (slotBits_le q.1 q.2).trans (Nat.div_le_self _ _)

/-- `2 ^ a ≤ s + 1` for the number `a = slotBits s d` of label coordinates. -/
theorem two_pow_slotBits_le (s d : ℕ) : 2 ^ slotBits s d ≤ s + 1 := by
  have ha := slotBits_le s d
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [Nat.log_zero_right, Nat.zero_div, Nat.le_zero] at ha
    simp [ha]
  · calc 2 ^ slotBits s d ≤ 2 ^ Nat.log 2 s :=
          Nat.pow_le_pow_right (by norm_num) (ha.trans (Nat.div_le_self _ _))
      _ ≤ s := Nat.pow_log_le_self 2 hs.ne'
      _ ≤ s + 1 := Nat.le_succ s

/-- **The multiplicity step is polynomial-time**, in unary from the scale, the depth and the number
of edges in unary. -/
theorem taperStep_polyTime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => taperStep q.1 q.2.1 q.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  polytime [taperStep]

/-- **The leaf size is polynomial-time**, in unary from the scale in unary. -/
theorem leafSize_polyTime : ComputableInPolyTime leafSize encUnary encUnary := by
  refine ComputableInPolyTime.binary_to_unary_bounded (bound := id) ?_ (by polytime)
    fun _ => Nat.div_le_self _ _
  have : ComputableInPolyTime (fun s => (Nat.log 2 s).sqrt) encUnary encNat :=
    ComputableInPolyTime.binary_sqrt'
      (ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.unary_log_two)
  polytime [leafSize]

/-- **The degree bound is polynomial-time**: `2 ^ (9 ⌊log₂ s⌋ / 10 + 2)` in binary from `s` in
unary. -/
theorem degreeBound_polyTime : ComputableInPolyTime degreeBound encUnary encNat := by
  polytime [degreeBound]

end Cslib.Circuits.Frontier.ContractionSchedule

namespace Cslib.Circuits.Frontier.FastContraction

open GaloisRingArith ChildCursor NativeRecovery ContractionSchedule NativeChild
  Cslib.GenericRAM Cslib.Algorithms.StackRecursion

attribute [local fun_prop]
  taper_polyTime slotBits_polyTime taperStep_polyTime leafSize_polyTime degreeBound_polyTime
  DescribedNetwork.numEdges_polyTime DescribedNetwork.vertices_polyTime
  GaloisRingArith.computableInPolyTime_zero

variable {T : Type} {encT : T ↪ List Bool}

/-! ### The parameters of a call -/

/-- The scale is polynomial-time. -/
theorem scale_polyTime : ComputableInPolyTime Call.scale (encCall encT) encUnary := by
  polytime [Call.scale]

/-- The edge bound is polynomial-time. -/
theorem bound_polyTime : ComputableInPolyTime Call.bound (encCall encT) encUnary := by
  polytime [Call.bound]

/-- The precision is polynomial-time. -/
theorem prec_polyTime : ComputableInPolyTime Call.prec (encCall encT) encUnary := by
  polytime [Call.prec]

/-- The coefficients of the modulus are polynomial-time. -/
theorem fl_polyTime : ComputableInPolyTime Call.fl (encCall encT) (encList encNat) := by
  polytime [Call.fl]

/-- The number of rows is polynomial-time. -/
theorem rows_polyTime : ComputableInPolyTime Call.rows (encCall encT) encNat := by
  polytime [Call.rows]

/-- The network is polynomial-time. -/
theorem net_polyTime :
    ComputableInPolyTime Call.net (encCall encT)
      (DescribedNetwork.encDescribed (VertexDesc.enc encT)) := by
  polytime [Call.net]

/-- The number of edges is polynomial-time, in unary. -/
theorem edges_polyTime : ComputableInPolyTime Call.edges (encCall encT) encUnary := by
  polytime [Call.edges]

/-- The vertices are polynomial-time. -/
theorem vertices_polyTime : ComputableInPolyTime (fun x : Call T => x.net.vertices) (encCall encT)
    (encList (encProd (encList encNat) (VertexDesc.enc encT))) := by
  polytime

/-! ### The schedule of a call -/

/-- The number of label coordinates is polynomial-time. -/
theorem slots_polyTime : ComputableInPolyTime slots (encCall encT) encUnary := by
  polytime [slots]

attribute [local fun_prop] slots_polyTime

/-- `2 ^ a ≤ s + 1` at every call. -/
theorem two_pow_slots_le (x : Call T) : 2 ^ slots x ≤ x.scale + 1 := two_pow_slotBits_le _ _

/-- The number `2 ^ a` of slots is polynomial-time, in unary. -/
theorem twoPowSlots_polyTime : ComputableInPolyTime (fun x => 2 ^ slots x)
    (encCall encT) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp slots_polyTime) (by polytime) two_pow_slots_le

/-- The number `2 ^ (a + 1)` of grid indices is polynomial-time, in unary. -/
theorem twoPowSlotsSucc_polyTime :
    ComputableInPolyTime (fun x => 2 ^ (slots x + 1)) (encCall encT) encUnary :=
  (ComputableInPolyTime.unary_add' twoPowSlots_polyTime twoPowSlots_polyTime).of_enc_eq fun x => by
    rw [pow_succ, mul_two]

/-- The number of levels is polynomial-time. -/
theorem levels_polyTime : ComputableInPolyTime levels (encCall encT) encUnary := by
  polytime [levels]

/-- The multiplicity step is polynomial-time. -/
theorem step_polyTime : ComputableInPolyTime step (encCall encT) encUnary := by
  polytime [step]

/-- The number of interpolation points is polynomial-time, in unary. -/
theorem numPoints_polyTime : ComputableInPolyTime numPoints (encCall encT) encUnary := by
  have := twoPowSlots_polyTime (encT := encT)
  polytime [numPoints]

attribute [local fun_prop] levels_polyTime step_polyTime numPoints_polyTime

/-- The shift `Δ'` is polynomial-time, in unary. -/
theorem shift_polyTime : ComputableInPolyTime shift (encCall encT) encUnary := by
  have h1 := twoPowSlots_polyTime (encT := encT)
  have h2 := twoPowSlotsSucc_polyTime (encT := encT)
  unfold shift
  generalize he1 : (fun x : Call T => 2 ^ slots x) = L at h1
  generalize he2 : (fun x : Call T => 2 ^ (slots x + 1)) = L2 at h2
  have h : ComputableInPolyTime (fun x : Call T =>
      (slots x + 1) * L2 x * step x * levels x + 8 * step x * L x + 8 * x.edges * (slots x + 1))
      (encCall encT) encUnary := by
    polytime
  simpa only [← he1, ← he2] using h

attribute [local fun_prop] shift_polyTime

/-- The common precision `N = p + Δ'` is polynomial-time, in unary. -/
theorem wide_polyTime : ComputableInPolyTime wide (encCall encT) encUnary := by
  polytime [wide]

attribute [local fun_prop] wide_polyTime

/-! ### Nodes, levels and precisions -/

/-- The capped valuation `twoVal b d` is at most `b`. -/
private theorem twoVal_le (b d : ℕ) : twoVal b d ≤ b := by
  unfold twoVal
  split_ifs
  · exact Nat.zero_le _
  · exact (List.length_filter_le _ _).trans (List.length_range (n := b)).le

/-- Every level is at most `a + 1`. -/
theorem level_le (x : Call T) (k : ℕ) : level x k ≤ slots x + 1 := twoVal_le _ _

/-- The level of a grid index is polynomial-time, in unary. -/
theorem level_polyTime :
    ComputableInPolyTime (fun q : Call T × ℕ => level q.1 q.2) (encProd (encCall encT) encUnary)
      encUnary := by
  have hL : ComputableInPolyTime (fun q : Call T × ℕ => 2 ^ slots q.1)
      (encProd (encCall encT) encUnary) encUnary :=
    twoPowSlots_polyTime.comp (g := Prod.fst) (by polytime)
  polytime [level]

/-- The nodes of positive multiplicity are polynomial-time, as unary grid indices. -/
theorem nodes_polyTime : ComputableInPolyTime nodes (encCall encT) (encList encUnary) := by
  have hL : ComputableInPolyTime (fun q : Call T × ℕ => 2 ^ slots q.1)
      (encProd (encCall encT) encUnary) encUnary :=
    twoPowSlots_polyTime.comp (g := Prod.fst) (by polytime)
  have hmult : ComputableInPolyTime
      (fun q : Call T × ℕ => mult (slots q.1) (levels q.1) (step q.1) q.2)
      (encProd (encCall encT) encUnary) encUnary := by
    refine computableInPolyTime_mult ?_ hL ?_ ?_ ?_
    all_goals polytime
  exact ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp twoPowSlotsSucc_polyTime)
    (ComputableInPolyTime.decide_and (ComputableInPolyTime.decide_ne (by polytime) hL)
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hmult))

attribute [local fun_prop] level_polyTime nodes_polyTime

/-- The grid index of the `i`-th node is polynomial-time, in unary. -/
theorem node_polyTime :
    ComputableInPolyTime (fun q : Call T × ℕ => (nodes q.1).getD q.2 0)
      (encProd (encCall encT) encUnary) encUnary := by
  polytime

/-- The level of the `i`-th node is polynomial-time, in unary. -/
theorem nodeLevel_polyTime :
    ComputableInPolyTime (fun q : Call T × ℕ => level q.1 ((nodes q.1).getD q.2 0))
      (encProd (encCall encT) encUnary) encUnary := by
  polytime

/-- The number `2 ^ (v₂ t + 1)` of tiles of the `i`-th node is polynomial-time, in unary. -/
theorem tiles_polyTime :
    ComputableInPolyTime (fun q : Call T × ℕ => 2 ^ (level q.1 ((nodes q.1).getD q.2 0) + 1))
      (encProd (encCall encT) encUnary) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp
      (g := fun q : Call T × ℕ => level q.1 ((nodes q.1).getD q.2 0) + 1) (by polytime))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
      (twoPowSlots_polyTime.comp (g := Prod.fst) (by polytime)))
    fun q => by
      calc 2 ^ (level q.1 ((nodes q.1).getD q.2 0) + 1) ≤ 2 ^ (slots q.1 + 2) :=
            Nat.pow_le_pow_right (by norm_num)
              (by have := level_le q.1 ((nodes q.1).getD q.2 0); omega)
        _ = 4 * 2 ^ slots q.1 := by rw [pow_add]; ring

/-- **The precision of the `i`-th node is polynomial-time**, in unary. -/
theorem nodePrec_polyTime :
    ComputableInPolyTime (fun q : Call T × ℕ => nodePrec q.1 q.2) (encProd (encCall encT) encUnary)
      encUnary := by
  have hpow : ComputableInPolyTime
      (fun q : Call T × ℕ => 2 ^ (slots q.1 - level q.1 ((nodes q.1).getD q.2 0)))
      (encProd (encCall encT) encUnary) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_two_pow.comp
        (g := fun q : Call T × ℕ => slots q.1 - level q.1 ((nodes q.1).getD q.2 0)) (by polytime))
      (twoPowSlots_polyTime.comp (g := Prod.fst) (by polytime))
      fun _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  unfold nodePrec nodePrecision
  generalize h : (fun q : Call T × ℕ => 2 ^ (slots q.1 - level q.1 ((nodes q.1).getD q.2 0))) = pow
    at hpow
  have hterm : ComputableInPolyTime (fun q : Call T × ℕ =>
      q.1.prec + 8 * step q.1 * pow q + 8 * q.1.edges * (slots q.1 + 1))
      (encProd (encCall encT) encUnary) encUnary := by
    polytime
  simpa only [← h] using hterm

attribute [local fun_prop] nodePrec_polyTime

/-! ### The packing and the weights -/

/-- The capped number of rows is polynomial-time, in unary. -/
theorem rowCap_polyTime : ComputableInPolyTime rowCap (encCall encT) encUnary :=
  (by polytime : ComputableInPolyTime (fun x : Call T => min x.net.vertices.length x.rows)
    (encCall encT) encUnary).of_enc_eq fun x => by simp only [rowCap, min_comm]

attribute [local fun_prop] rowCap_polyTime

/-- **The packing is polynomial-time** on every call. -/
theorem packing_polyTime : ComputableInPolyTime packing
    (encCall encT) PacketPacking.encNativePacking :=
  computableInPolyTime_nativeParentPacking rowCap_polyTime slots_polyTime net_polyTime

/-- **The number of packets is polynomial-time**, in unary, on every call: there are at most
`M (2 ^ a) ^ 12 ≤ M (s + 1) ^ 12` of them (`NativeChild.numPackets_nativeParentPacking_le`). -/
theorem packets_polyTime :
    ComputableInPolyTime (fun x : Call T => (packing x).2.1) (encCall encT) encUnary :=
  computableInPolyTime_numPackets_nativeParentPacking rowCap_polyTime slots_polyTime
    twoPowSlots_polyTime net_polyTime

/-- **The weights of the modes of the `i`-th node are polynomial-time.** -/
theorem weights_polyTime :
    ComputableInPolyTime (fun q : Call T × ℕ => weights q.1 q.2) (encProd (encCall encT) encUnary)
      (encList encNat) := by
  have hlen : ComputableInPolyTime
      (fun q : Call T × ℕ => (packing q.1).2.1 * (2 ^ (level q.1 ((nodes q.1).getD q.2 0) + 1) *
        nodePrec q.1 q.2)) (encProd (encCall encT) encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (packets_polyTime.comp (g := Prod.fst) (by polytime))
      (ComputableInPolyTime.unary_mul' tiles_polyTime nodePrec_polyTime)
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) (by polytime)

attribute [local fun_prop] weights_polyTime

/-- The number of modes of the `i`-th node is polynomial-time, in unary. -/
theorem weightsLength_polyTime :
    ComputableInPolyTime (fun q : Call T × ℕ => (weights q.1 q.2).length)
      (encProd (encCall encT) encUnary) encUnary := by
  polytime

attribute [local fun_prop] weightsLength_polyTime

/-! ### Points and the table -/

/-- The binary digits are polynomial-time, from the length and the number in unary. -/
theorem digits_polyTime :
    ComputableInPolyTime (fun q : ℕ × ℕ => digits q.1 q.2) (encProd encUnary encUnary)
      (encList encNat) := by
  polytime [digits]

attribute [local fun_prop] digits_polyTime

/-- **The interpolation points are polynomial-time.** -/
theorem points_polyTime : ComputableInPolyTime points (encCall encT)
    (encList (encList encNat)) := by
  polytime [points]

attribute [local fun_prop] points_polyTime

/-- **The table of native recovery is polynomial-time**, from a call and the stored values. -/
theorem table_polyTime :
    ComputableInPolyTime (fun q : Call T × List (List ℕ) => table q.1 q.2)
      (encProd (encCall encT) (encList (encList encNat))) (encList (encList (encList encNat))) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (twoPowSlotsSucc_polyTime.comp (g := Prod.fst) (by polytime)))
    (by fun_prop)

attribute [local fun_prop] table_polyTime

/-! ### Active calls -/

/-- Whether a call is active, as a conjunction of tests. -/
theorem active_eq (x : Call T) : active x =
    (decide (leafSize x.scale < x.edges) && decide (1 ≤ levels x) && decide (levels x ≤ x.edges) &&
      decide (levels x ≤ slots x) &&
      x.net.vertices.all (fun v => decide (v.1.length ≤ degreeBound x.scale)) &&
      decide (numPoints x ≤ 2 ^ x.fl.length) && decide (x.edges < x.bound)) := by
  simp only [active, Bool.decide_and, List.all_eq, decide_eq_true_eq, Bool.and_assoc]

/-- **Whether a call is active is polynomial-time.** -/
theorem active_polyTime : ComputableInPolyTime active (encCall encT) encBool := by
  have hpts : ComputableInPolyTime (fun x : Call T => decide (numPoints x ≤ 2 ^ x.fl.length))
      (encCall encT) encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp numPoints_polyTime)
      (ComputableInPolyTime.binary_two_pow.comp (g := fun x : Call T => x.fl.length) (by polytime))
  refine (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (by polytime : ComputableInPolyTime (fun x : Call T =>
      decide (leafSize x.scale < x.edges) && decide (1 ≤ levels x) &&
        decide (levels x ≤ x.edges) && decide (levels x ≤ slots x) &&
        x.net.vertices.all (fun v => decide (v.1.length ≤ degreeBound x.scale)))
      (encCall encT) encBool) hpts)
    (by polytime : ComputableInPolyTime (fun x : Call T => decide (x.edges < x.bound))
      (encCall encT) encBool)).of_enc_eq fun x => by
    rw [active_eq]

attribute [local fun_prop] active_polyTime

/-! ### The components of the scheme -/

section Scheme

variable (ev : T → List Bool → List ℕ) (mk : Call T → State → ℕ × DescribedNetwork (VertexDesc T))

/-- **The leaf test is polynomial-time.** -/
theorem isLeaf_polyTime : ComputableInPolyTime (scheme ev mk).isLeaf (encCall encT) encBool := by
  polytime [scheme]

/-- **The initial accumulator is polynomial-time.** -/
theorem start_polyTime : ComputableInPolyTime (scheme ev mk).start (encCall encT) encFrame := by
  dsimp only [scheme, cursorStart]
  refine ((ComputableInPolyTime.optionSome ChildCursor.encState).comp ?_).prod ?_
  · have hlen : ComputableInPolyTime (fun x : Call T => (weights x 0).length)
        (encCall encT) encUnary :=
      weightsLength_polyTime.comp (g := fun x : Call T => (x, 0)) (by polytime)
    unfold ChildCursor.encState
    polytime
  · polytime

variable {ev mk}

/-- **The child call at a cursor state is polynomial-time**, given a polynomial-time builder. -/
theorem child_polyTime
    (hmk : ComputableInPolyTime (fun q : Call T × State => mk q.1 q.2)
      (encProd (encCall encT) ChildCursor.encState)
      (encProd encNat (DescribedNetwork.encDescribed (VertexDesc.enc encT)))) :
    ComputableInPolyTime (fun q : Call T × State => child q.1 mk q.2)
      (encProd (encCall encT) ChildCursor.encState) (encCall encT) := by
  polytime [child, ChildCursor.encState]

/-- **Child generation is polynomial-time**, given a polynomial-time builder. -/
theorem next_polyTime
    (hmk : ComputableInPolyTime (fun q : Call T × State => mk q.1 q.2)
      (encProd (encCall encT) ChildCursor.encState)
      (encProd encNat (DescribedNetwork.encDescribed (VertexDesc.enc encT)))) :
    ComputableInPolyTime (fun p : Call T × Frame => (scheme ev mk).next p.1 p.2)
      (encProd (encCall encT) encFrame) (encSilentOption (encCall encT)) := by
  have := child_polyTime hmk
  polytime [scheme]

variable (ev mk)

/-- The inputs of `absorb` at a cursor state: the call, its frame, the child's value and the
state. -/
private abbrev AbsorbIn (T : Type) : Type := ((Call T × Frame) × (ℕ × List ℕ)) × State

/-- The encoding of `AbsorbIn`. -/
private abbrev encAbsorbIn (encT : T ↪ List Bool) : AbsorbIn T ↪ List Bool :=
  encProd (encProd (encProd (encCall encT) encFrame) encValue) ChildCursor.encState

/-- The current node's precision on an `absorb` input, in binary. -/
private theorem absorbNodePrec_polyTime :
    ComputableInPolyTime (fun r : AbsorbIn T => nodePrec r.1.1.1 r.2.1)
      (encAbsorbIn encT) encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (g := fun r : AbsorbIn T => nodePrec r.1.1.1 r.2.1)
    (by unfold encAbsorbIn ChildCursor.encState; polytime)

/-- **The cursor step of `absorb` is polynomial-time.** -/
private theorem absorbCursor_polyTime :
    ComputableInPolyTime (fun r : AbsorbIn T => cursorNext (weights r.1.1.1) (nodePrec r.1.1.1)
      (nodes r.1.1.1).length (numPoints r.1.1.1) 64 r.2) (encAbsorbIn encT)
        (encSilentOption encState) := by
  simp_rw [cursorNext_eq_cursorStep]
  have hpt := absorbNodePrec_polyTime (encT := encT)
  refine computableInPolyTime_cursorStep.comp (g := fun r : AbsorbIn T =>
    (((((nodes r.1.1.1).length, numPoints r.1.1.1, 64),
      (weights r.1.1.1 r.2.1, nodePrec r.1.1.1 r.2.1,
        (weights r.1.1.1 (r.2.1 + 1)).length)), r.2) : StepInput)) ?_
  unfold encStepInput encAbsorbIn ChildCursor.encState at hpt ⊢
  polytime

/-- **The accumulator step of `absorb` is polynomial-time.** -/
private theorem absorbAcc_polyTime :
    ComputableInPolyTime (fun r : AbsorbIn T => absorbAt (weights r.1.1.1) (nodePrec r.1.1.1) 64
      (mul (wide r.1.1.1) r.1.1.1.fl) (add (wide r.1.1.1) r.1.1.1.fl) (one r.1.1.1.fl)
      (zero r.1.1.1.fl) r.2 r.1.1.2.2 r.1.2.2) (encAbsorbIn encT)
      (encProd (encList encNat) (encProd (encList encNat) (encList (encList encNat)))) := by
  have hpt := absorbNodePrec_polyTime (encT := encT)
  have hbudget : ComputableInPolyTime (fun r : AbsorbIn T =>
      BudgetTuples.budgetNext (weights r.1.1.1 r.2.1) (nodePrec r.1.1.1 r.2.1) r.2.2.2.1)
      (encAbsorbIn encT) (encSilentOption (encList encNat)) := by
    refine BudgetTuples.computableInPolyTime_budgetNext.comp (g := fun r : AbsorbIn T =>
      (weights r.1.1.1 r.2.1, nodePrec r.1.1.1 r.2.1, r.2.2.2.1)) ?_
    unfold BudgetTuples.encBudgetInput encAbsorbIn ChildCursor.encState at hpt ⊢
    polytime
  unfold encAbsorbIn ChildCursor.encState at hbudget ⊢
  unfold absorbAt
  fun_prop

/-- **Absorbing a child's value is polynomial-time.** -/
theorem absorb_polyTime :
    ComputableInPolyTime
      (fun p : (Call T × Frame) × (ℕ × List ℕ) => (scheme ev mk).absorb p.1.1 p.1.2 p.2)
      (encProd (encProd (encCall encT) encFrame) encValue) encFrame := by
  refine (ComputableInPolyTime.optionElimWithInput
    (value := fun p : (Call T × Frame) × (ℕ × List ℕ) => p.1.2.1)
    (fallback := fun p : (Call T × Frame) × (ℕ × List ℕ) => p.1.2)
    (body := fun (p : (Call T × Frame) × (ℕ × List ℕ)) (c : State) =>
      ((cursorNext (weights p.1.1) (nodePrec p.1.1) (nodes p.1.1).length (numPoints p.1.1) 64 c,
        absorbAt (weights p.1.1) (nodePrec p.1.1) 64 (mul (wide p.1.1) p.1.1.fl)
          (add (wide p.1.1) p.1.1.fl) (one p.1.1.fl) (zero p.1.1.fl) c p.1.2.2 p.2.2) : Frame))
    (by polytime) (by polytime)
    ((absorbCursor_polyTime (encT := encT)).prod (absorbAcc_polyTime (encT := encT)))).of_enc_eq
    fun p => ?_
  rcases p with ⟨⟨x, _ | c, acc⟩, y⟩ <;> rfl

/-- **The value of a call is polynomial-time.** -/
theorem finish_polyTime :
    ComputableInPolyTime (fun p : Call T × Frame => (scheme ev mk).finish p.1 p.2)
      (encProd (encCall encT) encFrame) encValue := by
  have hL : ComputableInPolyTime (fun p : Call T × Frame => 2 ^ slots p.1)
      (encProd (encCall encT) encFrame) encUnary :=
    twoPowSlots_polyTime.comp (g := Prod.fst) (by polytime)
  dsimp only [scheme, finishValue]
  polytime

variable {ev mk}

/-- **The components of the scheme are polynomial-time**, for a polynomial-time child builder. -/
theorem scheme_polyTime
    (hmk : ComputableInPolyTime (fun q : Call T × State => mk q.1 q.2)
      (encProd (encCall encT) ChildCursor.encState)
      (encProd encNat (DescribedNetwork.encDescribed (VertexDesc.enc encT)))) :
    (scheme ev mk).PolyTime (encCall encT) encFrame encValue :=
  ⟨isLeaf_polyTime ev mk, start_polyTime ev mk, next_polyTime hmk, absorb_polyTime ev mk,
    finish_polyTime ev mk⟩

end Scheme

/-! ### The native child builder -/

/-- **The native child builder is polynomial-time** on every call and cursor state
(`NativeChild.computableInPolyTime_nativeChild_nativeParentPacking`). The rows are capped at the
number of vertices and the exponents at the node's precision, so both are polynomial in unary; the
number `2 ^ a` of slots is at most `s + 1` and the number `2 ^ (v₂ t + 1)` of tiles at most
`4 (s + 1)`. -/
theorem nativeMk_polyTime :
    ComputableInPolyTime (fun q : Call T × State => nativeMk q.1 q.2)
      (encProd (encCall encT) ChildCursor.encState)
      (encProd encNat (DescribedNetwork.encDescribed (VertexDesc.enc encT))) := by
  unfold ChildCursor.encState
  let e := encProd (encCall encT)
    (encProd encUnary (encProd encUnary (encProd (encList encNat) encUnary)))
  have hL : ComputableInPolyTime (fun q : Call T × State => 2 ^ slots q.1) e encUnary :=
    twoPowSlots_polyTime.comp (g := Prod.fst) (by polytime)
  have hT : ComputableInPolyTime
      (fun q : Call T × State => 2 ^ (level q.1 ((nodes q.1).getD q.2.1 0) + 1)) e encUnary :=
    tiles_polyTime.comp (g := fun q : Call T × State => (q.1, q.2.1)) (by polytime)
  have hnode : ComputableInPolyTime
      (fun q : Call T × State => node (slots q.1) ((nodes q.1).getD q.2.1 0)) e encIntBin :=
    (ComputableInPolyTime.intBin_sub'
      (by polytime : ComputableInPolyTime
        (fun q : Call T × State => (((nodes q.1).getD q.2.1 0 : ℕ) : ℤ)) e encIntBin)
      (ComputableInPolyTime.intBin_natCast_unary.comp hL)).of_enc_eq fun q => by
        simp only [Function.comp_apply, node, Nat.cast_pow, Nat.cast_ofNat]
  have hcap : ComputableInPolyTime
      (fun q : Call T × State => q.2.2.2.1.map (min · (nodePrec q.1 q.2.1))) e (encList encUnary) :=
    (by polytime : ComputableInPolyTime
      (fun q : Call T × State => q.2.2.2.1.map (min (nodePrec q.1 q.2.1) ·)) e
      (encList encUnary)).of_enc_eq fun q => by
        simp only [min_comm]
  have hg : ComputableInPolyTime (fun q : Call T × State => q.2.2.2.2) e encNat :=
    ComputableInPolyTime.unary_to_binary.comp (g := fun q : Call T × State => q.2.2.2.2)
      (by polytime)
  dsimp only [nativeMk, packing]
  refine (computableInPolyTime_childRows_nativeParentPacking (encT := encT) ?_ ?_ ?_ ?_ hg).prod
    (computableInPolyTime_nativeChild_nativeParentPacking ?_ ?_ hL ?_ hT ?_ hnode ?_ ?_ ?_ hcap hg)
  all_goals polytime

/-- **The components of the native contraction recursion are polynomial-time**: the hypothesis
`hpoly` of `CountingSimulation.contractionAlgorithmOfNative`. -/
theorem scheme_nativeMk_polyTime (ev : T → List Bool → List ℕ) :
    (scheme ev (nativeMk (T := T))).PolyTime (encCall encT) encFrame encValue :=
  scheme_polyTime nativeMk_polyTime

end Cslib.Circuits.Frontier.FastContraction
