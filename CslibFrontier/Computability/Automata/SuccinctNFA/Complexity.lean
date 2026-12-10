/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.SuccinctNFA.Basic
public import CslibFrontier.Algorithms.Reachability.Savitch
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Problems.SPACETM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Card

/-!
# `PSPACE`-Completeness of Succinctly Represented NFA Non-Emptiness

This module proves that the non-emptiness problem `SuccinctNFANonempty` for succinctly represented
nondeterministic finite automata (`Cslib.Automata.SuccinctNFA`) is `PSPACE`-complete under
polynomial-time many-one reductions ([GalperinWigderson1983], [Papadimitriou94]):

* **Membership in `PSPACE` (`mem_PSPACE`)**: Any accepting run shortens by pigeonhole loop removal
  to at most `2 ^ stateWidth` transitions. Decomposing each transition `(q, a, q')` into `symWidth`
  single-bit guessing micro-steps followed by one circuit-evaluation step yields a configuration
  graph of vertex bit-width `2 + stateWidth + 2 * symWidth` and diameter at most
  `2 ^ (stateWidth + symWidth + 3)` whose edge predicate runs in deterministic polynomial time,
  even when the alphabet `BitString symWidth` has exponential size `2 ^ symWidth`. Savitch's
  midpoint reachability algorithm (`Cslib.Reachability.reach`, `ComputableInPolySpace.reach`)
  decides non-emptiness in polynomial space.
* **`PSPACE`-hardness (`pspaceHard`)**: Space-bounded Turing machine acceptance (`SPACETM`) reduces
  in polynomial time to `SuccinctNFANonempty` by encoding padded visited-space universal simulation
  loop states (`Universal.SpaceLoopState`) into fixed-width NFA states over a unary (`symWidth = 0`)
  alphabet and compiling initial, accepting, and transition checks via `exists_paramCircuit`.

## Main definitions

* `Cslib.Automata.SuccinctNFA.savitchWidth`, `Cslib.Automata.SuccinctNFA.savitchDepth`,
  `Cslib.Automata.SuccinctNFA.startVertex`, `Cslib.Automata.SuccinctNFA.acceptVertex`,
  `Cslib.Automata.SuccinctNFA.activeVertex`, `Cslib.Automata.SuccinctNFA.savitchEdge`: the stepwise
  bit-guessing Savitch reachability graph of a `SuccinctNFA`.

## Main results

* `Cslib.Automata.SuccinctNFA.mem_nonempty_iff_savitch`: exact equivalence between
  `SuccinctNFANonempty` and bounded Savitch reachability.
* `Cslib.Automata.SuccinctNFA.mem_PSPACE`: `SuccinctNFANonempty ∈ PSPACE encSuccinctNFA`.
* `Cslib.Automata.SuccinctNFA.pspaceHard`: `PSPACEHard encSuccinctNFA SuccinctNFANonempty`.
* `Cslib.Automata.SuccinctNFA.pspaceComplete`: `PSPACEComplete encSuccinctNFA SuccinctNFANonempty`.

## References

* [H. Galperin and A. Wigderson, *Succinct representations of graphs*][GalperinWigderson1983]
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970]
-/

public section

namespace Cslib.Automata.SuccinctNFA

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Stepwise bit-guessing Savitch graph and `PSPACE` membership -/

/-- Vertex bit-width in the stepwise symbol-guessing Savitch graph of `M`:
`2` tag bits (`00` = start, `10` = active `(q, a_prefix, pos)`, `01` = target), `stateWidth` bits
for `q`, `symWidth` bits for the partial symbol `a`, and `symWidth` unary bits
(`1 ^ pos 0 ^ (aw - pos)`) for `pos ∈ {0, …, symWidth}`. -/
@[expose] def savitchWidth (M : SuccinctNFA) : ℕ :=
  2 + M.stateWidth + 2 * M.symWidth

/-- Depth exponent `D = stateWidth + symWidth + 3` for the `2 ^ D` Savitch walk bound. -/
@[expose] def savitchDepth (M : SuccinctNFA) : ℕ :=
  M.stateWidth + M.symWidth + 3

/-- Virtual start vertex `[false, false] ++ 0 ^ (stateWidth + 2 * symWidth)`. -/
@[expose] def startVertex (M : SuccinctNFA) : List Bool :=
  List.replicate (savitchWidth M) false

/-- Virtual accepting target vertex `[false, true] ++ 0 ^ (stateWidth + 2 * symWidth)`. -/
@[expose] def acceptVertex (M : SuccinctNFA) : List Bool :=
  false :: true :: List.replicate (M.stateWidth + 2 * M.symWidth) false

/-- Encode an active micro-state `(q, aBits, pos)` as a vertex of width `savitchWidth M`. -/
@[expose] def activeVertex (M : SuccinctNFA) (q aBits : List Bool) (pos : ℕ) : List Bool :=
  true :: false ::
    (q ++ aBits ++ (List.replicate pos true ++ List.replicate (M.symWidth - pos) false))

/-- Polynomial-time edge predicate for the Savitch reachability graph of `M`. -/
@[expose] def savitchEdge (M : SuccinctNFA) (u v : List Bool) : Bool :=
  let sw := M.stateWidth
  let aw := M.symWidth
  let W := savitchWidth M
  decide (u.length = W) && decide (v.length = W) &&
    let uTag0 := u.getD 0 false
    let uTag1 := u.getD 1 false
    let vTag0 := v.getD 0 false
    let vTag1 := v.getD 1 false
    let uRest := u.drop 2
    let vRest := v.drop 2
    let uQ := uRest.take sw
    let vQ := vRest.take sw
    let uA := (uRest.drop sw).take aw
    let vA := (vRest.drop sw).take aw
    let uPosField := uRest.drop (sw + aw)
    let vPosField := vRest.drop (sw + aw)
    let uPos := uPosField.count true
    if !uTag0 && !uTag1 then
      (u == startVertex M) && vTag0 && !vTag1 &&
        (vA == List.replicate aw false) &&
        (vPosField == List.replicate aw false) &&
        evalInitList M vQ
    else if uTag0 && !uTag1 then
      decide (uPos ≤ aw) &&
      (uPosField == List.replicate uPos true ++ List.replicate (aw - uPos) false) &&
      if !vTag0 && vTag1 then
        decide (uPos = 0) && (uA == List.replicate aw false) &&
          (v == acceptVertex M) && evalAcceptList M uQ
      else if vTag0 && !vTag1 then
        if uPos < aw then
          (vQ == uQ) &&
          (vPosField ==
            List.replicate (uPos + 1) true ++ List.replicate (aw - (uPos + 1)) false) &&
          (vA.take uPos == uA.take uPos) &&
          (vA.drop (uPos + 1) == List.replicate (aw - (uPos + 1)) false)
        else
          (vA == List.replicate aw false) &&
          (vPosField == List.replicate aw false) &&
          evalTransLists M uQ uA vQ
      else false
    else false

private theorem length_startVertex (M : SuccinctNFA) : (startVertex M).length = savitchWidth M :=
  List.length_replicate

private theorem length_acceptVertex (M : SuccinctNFA) :
    (acceptVertex M).length = savitchWidth M := by
  simp only [acceptVertex, savitchWidth, List.length_cons, List.length_replicate]
  omega

@[fun_prop]
theorem computableInPolyTime_savitchWidth :
    ComputableInPolyTime savitchWidth encSuccinctNFA encUnary := by
  polytime [savitchWidth]

@[fun_prop]
theorem computableInPolyTime_savitchDepth :
    ComputableInPolyTime savitchDepth encSuccinctNFA encUnary := by
  polytime [savitchDepth]

@[fun_prop]
theorem computableInPolyTime_startVertex :
    ComputableInPolyTime startVertex encSuccinctNFA encBits := by
  polytime [startVertex]

@[fun_prop]
theorem computableInPolyTime_acceptVertex :
    ComputableInPolyTime acceptVertex encSuccinctNFA encBits := by
  polytime [acceptVertex]

private theorem computableInPolyTime_savitchEdge :
    ComputableInPolyTime (fun q : (List Bool × List Bool) × SuccinctNFA =>
      savitchEdge q.2 q.1.1 q.1.2) (encProd (encProd encBits encBits) encSuccinctNFA) encBool := by
  polytime [savitchEdge]

private theorem run_to_trace {M : SuccinctNFA} {q₀ qf : BitString M.stateWidth}
    {w : List (BitString M.symWidth)} (hrun : M.RunFrom q₀ w qf) :
    let dQ : BitString M.stateWidth := fun _ => false
    let dA : BitString M.symWidth := fun _ => false
    ∃ qs : List (BitString M.stateWidth),
      qs.length = w.length + 1 ∧ qs.getD 0 dQ = q₀ ∧ qs.getD w.length dQ = qf ∧
      ∀ i < w.length, M.HasTrans (qs.getD i dQ) (w.getD i dA) (qs.getD (i + 1) dQ) := by
  intro dQ dA
  induction hrun with
  | nil q => exact ⟨[q], rfl, rfl, rfl, fun i hi => by simp at hi⟩
  | cons ht _ ih =>
    rename_i qa qb qc a ws _
    obtain ⟨qs, hqlen, hhead, hlast, hstep⟩ := ih
    rcases qs with _ | ⟨qb', qs'⟩
    · simp at hqlen
    · simp only [List.getD_cons_zero] at hhead
      subst hhead
      refine ⟨qa :: qb' :: qs', by simp [hqlen], rfl, by simpa using hlast, fun i hi => ?_⟩
      rcases i with _ | i
      · simpa using ht
      · exact hstep i (by simpa using hi)

private theorem run_of_trace_slice {M : SuccinctNFA} {w : List (BitString M.symWidth)}
    {qs : List (BitString M.stateWidth)}
    (hqlen : qs.length = w.length + 1)
    (hstep : ∀ i < w.length, M.HasTrans (qs.getD i (fun _ => false)) (w.getD i (fun _ => false))
      (qs.getD (i + 1) (fun _ => false))) :
    ∀ a d, a + d < qs.length →
      M.RunFrom (qs.getD a (fun _ => false)) ((w.drop a).take d)
        (qs.getD (a + d) (fun _ => false)) := by
  intro a d
  induction d generalizing a with
  | zero =>
    intro _
    simp only [List.take_zero, Nat.add_zero]
    exact .nil _
  | succ d ih =>
    intro hlt
    have ha : a < w.length := by omega
    have hdrop : (w.drop a).take (d + 1) =
        w.getD a (fun _ => false) :: (w.drop (a + 1)).take d := by
      rw [List.drop_eq_getElem_cons ha, List.take_succ_cons, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem ha, Option.getD_some]
    rw [hdrop]
    exact .cons (hstep a ha)
      (by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using ih (a + 1) (by omega))

/-- Every accepting run shortens to length at most `2 ^ stateWidth` by pigeonhole loop removal. -/
private theorem exists_short_run {M : SuccinctNFA} {q₀ qf : BitString M.stateWidth}
    {w : List (BitString M.symWidth)} (hrun : M.RunFrom q₀ w qf) :
    ∃ w' : List (BitString M.symWidth), w'.length ≤ 2 ^ M.stateWidth ∧ M.RunFrom q₀ w' qf := by
  classical
  generalize hlen : w.length = n
  induction n using Nat.strong_induction_on generalizing q₀ w with
  | ind n ih =>
    by_cases hle : n ≤ 2 ^ M.stateWidth
    · exact ⟨w, hlen ▸ hle, hrun⟩
    · push Not at hle
      obtain ⟨qs, hqlen, hhead, hlast, hstep⟩ := run_to_trace hrun
      have hcard_lt : Fintype.card (BitString M.stateWidth) < qs.length := by
        simp only [BitString, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hqlen, hlen]
        omega
      have hnot_inj :
          ¬Function.Injective (fun i : Fin qs.length => qs.getD i.val (fun _ => false)) :=
        fun hinj => not_lt.mpr (Fintype.card_le_of_injective _ hinj) (by simpa using hcard_lt)
      simp only [Function.Injective, not_forall] at hnot_inj
      obtain ⟨i₁, i₂, heq_state, hne_idx⟩ := hnot_inj
      obtain ⟨j₁, j₂, hjlt, hj2_lt, hjeq⟩ :
          ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ j₂ < qs.length ∧
            qs.getD j₁ (fun _ => false) = qs.getD j₂ (fun _ => false) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_idx) with hlt | hgt
        · exact ⟨i₁.val, i₂.val, hlt, i₂.isLt, heq_state⟩
        · exact ⟨i₂.val, i₁.val, hgt, i₁.isLt, heq_state.symm⟩
      let w_short := w.take j₁ ++ w.drop j₂
      have hw_len : w_short.length < n := by
        simp only [w_short, List.length_append, List.length_take, List.length_drop, hlen] at *
        omega
      have hleft := run_of_trace_slice hqlen hstep 0 j₁ (by omega)
      simp only [Nat.zero_add, List.drop_zero, hhead] at hleft
      have hright := run_of_trace_slice hqlen hstep j₂ (w.length - j₂) (by omega)
      have htd : (w.drop j₂).take (w.length - j₂) = w.drop j₂ :=
        List.take_of_length_le (by simp)
      have hj2_add : j₂ + (w.length - j₂) = w.length := by omega
      rw [htd, hj2_add, hlast, ← hjeq] at hright
      exact ih w_short.length hw_len (hleft.append hright) rfl

private theorem activeVertex_length (M : SuccinctNFA) {q aBits : List Bool} {pos : ℕ}
    (hq : q.length = M.stateWidth) (ha : aBits.length = M.symWidth) (hpos : pos ≤ M.symWidth) :
    (activeVertex M q aBits pos).length = savitchWidth M := by
  simp only [activeVertex, savitchWidth, List.length_cons, List.length_append,
    List.length_replicate, hq, ha]
  omega

private theorem activeVertex_parts (M : SuccinctNFA) {q aBits : List Bool} (pos : ℕ)
    (hq : q.length = M.stateWidth) (ha : aBits.length = M.symWidth) :
    let u := activeVertex M q aBits pos
    (u.drop 2).take M.stateWidth = q ∧
      ((u.drop 2).drop M.stateWidth).take M.symWidth = aBits ∧
      (u.drop 2).drop (M.stateWidth + M.symWidth) =
        List.replicate pos true ++ List.replicate (M.symWidth - pos) false := by
  dsimp only [activeVertex]
  simp only [List.drop_succ_cons, List.drop_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' hq]
  · rw [List.append_assoc, List.drop_left' hq, List.take_left' ha]
  · rw [List.drop_left' (by simp [hq, ha])]

private theorem count_true_unary_field (aw pos : ℕ) :
    (List.replicate pos true ++ List.replicate (aw - pos) false).count true = pos := by
  rw [List.count_append, List.count_replicate_self,
    List.count_eq_zero.mpr (by simp), Nat.add_zero]

private theorem startVertex_getD (M : SuccinctNFA) (i : ℕ) :
    (startVertex M).getD i false = false := by
  simp only [startVertex, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private theorem savitch_step_walk (M : SuccinctNFA) (q q' : BitString M.stateWidth)
    (a : BitString M.symWidth) (htr : M.HasTrans q a q') :
    let E := fun u v : List Bool =>
      u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true
    Relation.RelatesWithinSteps E
      (activeVertex M (List.ofFn q) (List.replicate M.symWidth false) 0)
      (activeVertex M (List.ofFn q') (List.replicate M.symWidth false) 0)
      (M.symWidth + 1) := by
  intro E
  let partialA (pos : ℕ) : List Bool :=
    (List.ofFn a).take pos ++ List.replicate (M.symWidth - pos) false
  have hpart_len (pos : ℕ) (hp : pos ≤ M.symWidth) : (partialA pos).length = M.symWidth := by
    simp only [partialA, List.length_append, List.length_take, List.length_ofFn,
      List.length_replicate]
    omega
  have hmicro : ∀ k ≤ M.symWidth,
      Relation.RelatesWithinSteps E
        (activeVertex M (List.ofFn q) (partialA 0) 0)
        (activeVertex M (List.ofFn q) (partialA k) k) k := by
    intro k hk
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      have hlen_k := activeVertex_length M (q := List.ofFn q) (aBits := partialA k) (pos := k)
        (by simp) (hpart_len k (by omega)) (by omega)
      have hlen_k1 := activeVertex_length M (q := List.ofFn q) (aBits := partialA (k + 1))
        (pos := k + 1) (by simp) (hpart_len (k + 1) hk) hk
      refine (ih (by omega)).trans (.single ⟨hlen_k, hlen_k1, ?_⟩)
      obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M k (q := List.ofFn q)
        (aBits := partialA k) (by simp) (hpart_len k (by omega))
      obtain ⟨hvQ, hvA, hvP⟩ := activeVertex_parts M (k + 1) (q := List.ofFn q)
        (aBits := partialA (k + 1)) (by simp) (hpart_len (k + 1) hk)
      have htk : (partialA (k + 1)).take k = (partialA k).take k := by
        simp only [partialA]
        have hlen1 : k ≤ ((List.ofFn a).take (k + 1)).length := by
          simp only [List.length_take, List.length_ofFn]
          omega
        have hlen2 : k ≤ ((List.ofFn a).take k).length := by
          simp only [List.length_take, List.length_ofFn]
          omega
        rw [List.take_append_of_le_length hlen1, List.take_append_of_le_length hlen2,
          List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_self]
      have hdr : (partialA (k + 1)).drop (k + 1) =
          List.replicate (M.symWidth - (k + 1)) false := by
        simp only [partialA]
        have hlen1 : ((List.ofFn a).take (k + 1)).length = k + 1 := by
          simp only [List.length_take, List.length_ofFn]
          omega
        rw [List.drop_left' hlen1]
      unfold savitchEdge
      simp only [hlen_k, hlen_k1, decide_true, Bool.true_and,
        show (activeVertex M (List.ofFn q) (partialA k) k).getD 0 false = true from rfl,
        show (activeVertex M (List.ofFn q) (partialA k) k).getD 1 false = false from rfl,
        show (activeVertex M (List.ofFn q) (partialA (k + 1)) (k + 1)).getD 0 false =
          true from rfl,
        show (activeVertex M (List.ofFn q) (partialA (k + 1)) (k + 1)).getD 1 false =
          false from rfl,
        huQ, huA, huP, hvQ, hvA, hvP, count_true_unary_field M.symWidth k, htk, hdr]
      simp [show k < M.symWidth by omega, show k ≤ M.symWidth by omega]
  have hwalk1 := hmicro M.symWidth le_rfl
  simp only [partialA, List.take_zero, List.nil_append, Nat.sub_zero,
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn), Nat.sub_self, List.replicate_zero,
    List.append_nil] at hwalk1
  have hlen_aw := activeVertex_length M (q := List.ofFn q) (aBits := List.ofFn a)
    (by simp) (by simp) le_rfl
  have hlen_0q' := activeVertex_length M (q := List.ofFn q')
    (aBits := List.replicate M.symWidth false) (by simp) (by simp) (Nat.zero_le _)
  refine hwalk1.trans (.single ⟨hlen_aw, hlen_0q', ?_⟩)
  obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M M.symWidth (q := List.ofFn q)
    (aBits := List.ofFn a) (by simp) (by simp)
  obtain ⟨hvQ, hvA, hvP⟩ := activeVertex_parts M 0 (q := List.ofFn q')
    (aBits := List.replicate M.symWidth false) (by simp) (by simp)
  unfold savitchEdge
  simp only [hlen_aw, hlen_0q', decide_true, Bool.true_and,
    show (activeVertex M (List.ofFn q) (List.ofFn a) M.symWidth).getD 0 false = true from rfl,
    show (activeVertex M (List.ofFn q) (List.ofFn a) M.symWidth).getD 1 false = false from rfl,
    show (activeVertex M (List.ofFn q') (List.replicate M.symWidth false) 0).getD 0 false =
      true from rfl,
    show (activeVertex M (List.ofFn q') (List.replicate M.symWidth false) 0).getD 1 false =
      false from rfl,
    huQ, huA, huP, hvQ, hvA, hvP, count_true_unary_field M.symWidth M.symWidth,
    evalTransLists_ofFn]
  simpa [HasTrans] using htr

private theorem savitch_complete (M : SuccinctNFA) (h : M ∈ SuccinctNFANonempty) :
    Relation.RelatesWithinSteps
      (fun u v : List Bool =>
        u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true)
      (startVertex M) (acceptVertex M) (2 ^ savitchDepth M) := by
  set E := fun u v : List Bool =>
    u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true
  obtain ⟨w₀, q₀, qf, hinit, hrun₀, hacc⟩ := h
  obtain ⟨w, hw_len, hrun⟩ := exists_short_run hrun₀
  have hrun_walk : ∀ {u : List (BitString M.symWidth)} {qa qb : BitString M.stateWidth},
      M.RunFrom qa u qb →
      Relation.RelatesWithinSteps E
        (activeVertex M (List.ofFn qa) (List.replicate M.symWidth false) 0)
        (activeVertex M (List.ofFn qb) (List.replicate M.symWidth false) 0)
        (u.length * (M.symWidth + 1)) := by
    intro u qa qb hr
    induction hr with
    | nil _ =>
      simp only [List.length_nil, Nat.zero_mul]
      exact .refl _
    | cons ht _ ih =>
      simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm _ (M.symWidth + 1)] using
        (savitch_step_walk M _ _ _ ht).trans ih
  have hlen_0q0 := activeVertex_length M (q := List.ofFn q₀)
    (aBits := List.replicate M.symWidth false) (by simp) (by simp) (Nat.zero_le _)
  have hlen_0qf := activeVertex_length M (q := List.ofFn qf)
    (aBits := List.replicate M.symWidth false) (by simp) (by simp) (Nat.zero_le _)
  have hedge_init : E (startVertex M)
      (activeVertex M (List.ofFn q₀) (List.replicate M.symWidth false) 0) := by
    refine ⟨length_startVertex M, hlen_0q0, ?_⟩
    obtain ⟨hvQ, hvA, hvP⟩ := activeVertex_parts M 0 (q := List.ofFn q₀)
      (aBits := List.replicate M.symWidth false) (by simp) (by simp)
    unfold savitchEdge
    simp only [length_startVertex, hlen_0q0, decide_true, Bool.true_and,
      startVertex_getD M 0, startVertex_getD M 1,
      show (activeVertex M (List.ofFn q₀) (List.replicate M.symWidth false) 0).getD 0 false =
        true from rfl,
      show (activeVertex M (List.ofFn q₀) (List.replicate M.symWidth false) 0).getD 1 false =
        false from rfl,
      hvQ, hvA, hvP, evalInitList_ofFn]
    simpa [IsInitial] using hinit
  have hedge_acc : E
      (activeVertex M (List.ofFn qf) (List.replicate M.symWidth false) 0) (acceptVertex M) := by
    refine ⟨hlen_0qf, length_acceptVertex M, ?_⟩
    obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M 0 (q := List.ofFn qf)
      (aBits := List.replicate M.symWidth false) (by simp) (by simp)
    unfold savitchEdge
    simp only [hlen_0qf, length_acceptVertex, decide_true, Bool.true_and,
      show (activeVertex M (List.ofFn qf) (List.replicate M.symWidth false) 0).getD 0 false =
        true from rfl,
      show (activeVertex M (List.ofFn qf) (List.replicate M.symWidth false) 0).getD 1 false =
        false from rfl,
      show (acceptVertex M).getD 0 false = false from rfl,
      show (acceptVertex M).getD 1 false = true from rfl,
      huQ, huA, huP, count_true_unary_field M.symWidth 0, evalAcceptList_ofFn]
    simpa [IsAccepting] using hacc
  refine (((Relation.RelatesWithinSteps.single hedge_init).trans (hrun_walk hrun)).trans
    (.single hedge_acc)).mono ?_
  have haw_pow : M.symWidth + 1 ≤ 2 ^ (M.symWidth + 1) := Nat.lt_two_pow_self.le
  have h1 : w.length * (M.symWidth + 1) ≤ 2 ^ (M.stateWidth + M.symWidth + 1) := by
    calc w.length * (M.symWidth + 1)
        ≤ 2 ^ M.stateWidth * 2 ^ (M.symWidth + 1) := Nat.mul_le_mul hw_len haw_pow
      _ = 2 ^ (M.stateWidth + M.symWidth + 1) := by rw [← pow_add, Nat.add_assoc]
  have hpos : 1 ≤ 2 ^ (M.stateWidth + M.symWidth + 1) := Nat.one_le_two_pow
  have h4 : 2 ^ savitchDepth M = 4 * 2 ^ (M.stateWidth + M.symWidth + 1) := by
    dsimp only [savitchDepth]
    rw [show M.stateWidth + M.symWidth + 3 = (M.stateWidth + M.symWidth + 1) + 2 by omega, pow_add]
    omega
  omega

private def SavitchInv (M : SuccinctNFA) (v : List Bool) : Prop :=
  v = startVertex M ∨
  (v = acceptVertex M ∧ M.language.Nonempty) ∨
  ∃ (q₀ q : BitString M.stateWidth) (w : List (BitString M.symWidth))
    (aBits : List Bool) (pos : ℕ),
    M.IsInitial q₀ ∧ M.RunFrom q₀ w q ∧
    aBits.length = M.symWidth ∧ pos ≤ M.symWidth ∧
    aBits.drop pos = List.replicate (M.symWidth - pos) false ∧
    v = activeVertex M (List.ofFn q) aBits pos

private theorem savitch_vertex_decomp (M : SuccinctNFA) {v : List Bool}
    (hv : v.length = savitchWidth M) :
    v = v.getD 0 false :: v.getD 1 false ::
      ((v.drop 2).take M.stateWidth ++ ((v.drop 2).drop M.stateWidth).take M.symWidth ++
        (v.drop 2).drop (M.stateWidth + M.symWidth)) := by
  rcases v with _ | ⟨b0, _ | ⟨b1, vrest⟩⟩
  · simp only [List.length_nil, savitchWidth] at hv
    omega
  · simp only [List.length_cons, List.length_nil, savitchWidth] at hv
    omega
  · simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    congr 2
    rw [show vrest.drop (M.stateWidth + M.symWidth) =
      (vrest.drop M.stateWidth).drop M.symWidth by simp [List.drop_drop],
      List.append_assoc, List.take_append_drop, List.take_append_drop]

private theorem savitchInv_step_active (M : SuccinctNFA)
    {q₀ q : BitString M.stateWidth} {w : List (BitString M.symWidth)}
    {aBits v : List Bool} {pos : ℕ}
    (hinit : M.IsInitial q₀) (hrun : M.RunFrom q₀ w q)
    (ha_len : aBits.length = M.symWidth) (hpos_le : pos ≤ M.symWidth)
    (hv_len : v.length = savitchWidth M)
    (hedge : savitchEdge M (activeVertex M (List.ofFn q) aBits pos) v = true) :
    SavitchInv M v := by
  have hu_len := activeVertex_length M (q := List.ofFn q) (aBits := aBits) (pos := pos)
    (by simp) ha_len hpos_le
  have hvQ_len : ((v.drop 2).take M.stateWidth).length = M.stateWidth := by
    simp only [List.length_take, List.length_drop, hv_len, savitchWidth]
    omega
  have hvA_len : (((v.drop 2).drop M.stateWidth).take M.symWidth).length = M.symWidth := by
    simp only [List.length_take, List.length_drop, hv_len, savitchWidth]
    omega
  obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M pos (q := List.ofFn q) (aBits := aBits)
    (by simp) ha_len
  unfold savitchEdge at hedge
  simp only [hu_len, hv_len, decide_true, Bool.true_and,
    show (activeVertex M (List.ofFn q) aBits pos).getD 0 false = true from rfl,
    show (activeVertex M (List.ofFn q) aBits pos).getD 1 false = false from rfl,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    huQ, huA, huP, count_true_unary_field M.symWidth pos, hpos_le, beq_self_eq_true] at hedge
  by_cases hv_acc : (!v.getD 0 false && v.getD 1 false) = true
  · simp only [hv_acc, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, evalAcceptList_ofFn] at hedge
    exact .inr (.inl ⟨hedge.1.2, ⟨w, q₀, q, hinit, hrun, hedge.2⟩⟩)
  · simp only [Bool.not_eq_true] at hv_acc
    simp only [hv_acc, Bool.false_eq_true, ↓reduceIte] at hedge
    by_cases hv_act : (v.getD 0 false && !v.getD 1 false) = true
    · simp only [hv_act, ↓reduceIte] at hedge
      obtain ⟨hv0, hv1_not⟩ := Bool.and_eq_true _ _ |>.mp hv_act
      have hv1 : v.getD 1 false = false := Bool.eq_false_of_not_eq_true (by simpa using hv1_not)
      by_cases hpos_lt : pos < M.symWidth
      · simp only [hpos_lt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hedge
        obtain ⟨⟨⟨hvQ_eq, hvP_eq⟩, _⟩, hvA_drop⟩ := hedge
        refine .inr (.inr ⟨q₀, q, w, ((v.drop 2).drop M.stateWidth).take M.symWidth, pos + 1,
          hinit, hrun, hvA_len, by omega, hvA_drop, ?_⟩)
        nth_rw 1 [savitch_vertex_decomp M hv_len]
        rw [hv0, hv1, hvQ_eq, hvP_eq]
        rfl
      · simp only [hpos_lt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hedge
        obtain ⟨⟨hvA_eq, hvP_eq⟩, htr_eval⟩ := hedge
        let sym : BitString M.symWidth := BitString.ofList M.symWidth aBits
        let q' : BitString M.stateWidth :=
          BitString.ofList M.stateWidth ((v.drop 2).take M.stateWidth)
        have hsym_ofFn : List.ofFn sym = aBits := BitString.ofFn_ofList ha_len
        have hq'_ofFn : List.ofFn q' = (v.drop 2).take M.stateWidth := BitString.ofFn_ofList hvQ_len
        rw [← hsym_ofFn, ← hq'_ofFn, evalTransLists_ofFn] at htr_eval
        refine .inr (.inr ⟨q₀, q', w ++ [sym], List.replicate M.symWidth false, 0,
          hinit, hrun.append (.cons htr_eval (.nil q')), by simp, Nat.zero_le _, by simp, ?_⟩)
        rw [savitch_vertex_decomp M hv_len, hv0, hv1, hq'_ofFn, hvA_eq, hvP_eq]
        simp [activeVertex]
    · simp only [Bool.not_eq_true] at hv_act
      simp only [hv_act, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true] at hedge

private theorem savitch_sound (M : SuccinctNFA)
    (hwalk : Relation.RelatesWithinSteps
      (fun u v : List Bool =>
        u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true)
      (startVertex M) (acceptVertex M) (2 ^ savitchDepth M)) :
    M ∈ SuccinctNFANonempty := by
  have hstep : ∀ {u v : List Bool}, SavitchInv M u →
      (u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true) →
      SavitchInv M v := by
    intro u v hu ⟨hu_len, hv_len, hedge⟩
    rcases hu with rfl | ⟨rfl, _⟩ | ⟨q₀, q, w, aBits, pos, hinit, hrun, ha_len, hpos_le, _, rfl⟩
    · have hvQ_len : ((v.drop 2).take M.stateWidth).length = M.stateWidth := by
        simp only [List.length_take, List.length_drop, hv_len, savitchWidth]
        omega
      unfold savitchEdge at hedge
      simp only [hu_len, hv_len, decide_true, Bool.true_and, startVertex_getD M 0,
        startVertex_getD M 1, Bool.not_false, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hedge
      obtain ⟨⟨⟨⟨hv0, hv1_not⟩, hvA_zero⟩, hvP_zero⟩, hinit_v⟩ := hedge
      have hv1 : v.getD 1 false = false := Bool.eq_false_of_not_eq_true (by simpa using hv1_not)
      let qv : BitString M.stateWidth :=
        BitString.ofList M.stateWidth ((v.drop 2).take M.stateWidth)
      have hqv_ofFn : List.ofFn qv = (v.drop 2).take M.stateWidth := BitString.ofFn_ofList hvQ_len
      rw [← hqv_ofFn, evalInitList_ofFn] at hinit_v
      refine .inr (.inr ⟨qv, qv, [], List.replicate M.symWidth false, 0,
        hinit_v, .nil qv, by simp, Nat.zero_le _, by simp, ?_⟩)
      rw [savitch_vertex_decomp M hv_len, hv0, hv1, hvA_zero, hvP_zero, hqv_ofFn]
      simp [activeVertex]
    · unfold savitchEdge at hedge
      simp [acceptVertex, List.getD_eq_getElem?_getD] at hedge
    · exact savitchInv_step_active M hinit hrun ha_len hpos_le hv_len hedge
  have hinv_end : SavitchInv M (acceptVertex M) := by
    have hgen : ∀ x, Relation.ReflTransGen
        (fun u v : List Bool =>
          u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true)
        (startVertex M) x → SavitchInv M x := by
      intro x hx
      induction hx with
      | refl => exact .inl rfl
      | tail _ hst ih => exact hstep ih hst
    exact hgen (acceptVertex M) hwalk.reflTransGen
  rcases hinv_end with h_eq | ⟨_, hne⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h_eq⟩
  · have h1 := congrArg (fun l => l.getD 1 false) h_eq
    rw [startVertex_getD M 1] at h1
    simp [acceptVertex] at h1
  · exact hne
  · have h0 := congrArg (fun l => l.getD 0 false) h_eq
    simp [acceptVertex, activeVertex] at h0

/-- Exact characterization of Savitch reachability: `M ∈ SuccinctNFANonempty` iff
`Cslib.Reachability.reach` finds a walk of length at most `2 ^ savitchDepth M` from
`startVertex M` to `acceptVertex M`. -/
theorem mem_nonempty_iff_savitch (M : SuccinctNFA) :
    M ∈ SuccinctNFANonempty ↔
      Cslib.Reachability.reach (savitchEdge M) (savitchWidth M) (savitchDepth M)
        (startVertex M) (acceptVertex M) = true := by
  rw [Cslib.Reachability.reach_iff (length_startVertex M) (length_acceptVertex M)]
  exact ⟨savitch_complete M, savitch_sound M⟩

/-- **Non-emptiness of succinctly represented NFAs belongs to `PSPACE`**
([GalperinWigderson1983], [Papadimitriou94], [Savitch1970]). -/
theorem mem_PSPACE : SuccinctNFANonempty ∈ PSPACE encSuccinctNFA :=
  ⟨fun M => Cslib.Reachability.reach (savitchEdge M) (savitchWidth M) (savitchDepth M)
      (startVertex M) (acceptVertex M),
    ComputableInPolySpace.reach
      (ComputableInPolySpace.of_polyTime computableInPolyTime_savitchWidth)
      (ComputableInPolySpace.of_polyTime computableInPolyTime_savitchDepth)
      (ComputableInPolySpace.of_polyTime computableInPolyTime_startVertex)
      (ComputableInPolySpace.of_polyTime computableInPolyTime_acceptVertex)
      (ComputableInPolySpace.of_polyTime computableInPolyTime_savitchEdge)
      fun M => ⟨length_startVertex M, length_acceptVertex M⟩,
    mem_nonempty_iff_savitch⟩

/-! ### `PSPACE`-hardness and completeness -/

private def cfgDecoder : Decoder Universal.eCfg :=
  (Decoder.pair Universal.symDecoder (.pair .nat (.list Universal.tapeDecoder))).map
    (fun ⟨state, inputPos, workTapes⟩ => ⟨state, inputPos, workTapes⟩)
    (fun c => (c.state, c.inputPos, c.workTapes))
    (fun _ => rfl) (fun _ => rfl)

private def spaceLoopStateDecoder : Decoder Universal.eSpaceLoopState :=
  (Decoder.pair Universal.descDecoder
    (.pair (.list .unary)
      (.pair .unary
        (.pair cfgDecoder
          (.pair (.list .unary)
            (.pair (.list (.pair .unary .unary)) .bool)))))).map
    (fun ⟨desc, input, space, cfg, output, bounds, withinSpace⟩ =>
      ⟨desc, input, space, cfg, output, bounds, withinSpace⟩)
    (fun s => (s.desc, s.input, s.space, s.cfg, s.output, s.bounds, s.withinSpace))
    (fun _ => rfl) (fun _ => rfl)

private def spacetmBaseIn (a : SPACETMInstance) : Universal.Desc × List ℕ × ℕ × ℕ :=
  (a.machine, a.input.map Universal.eBit, 0, a.space)

private def spacetmStateWidth (a : SPACETMInstance) : ℕ :=
  2 * (1200 * ((Universal.eInS (spacetmBaseIn a)).length + 1) ^ 2) + 2

private def padSpaceLoopState (W : ℕ) (st : Universal.SpaceLoopState) : List Bool :=
  let f := Cslib.Encoding.delimit (Universal.eSpaceLoopState st)
  f ++ List.replicate (W - f.length) false

private theorem padSpaceLoopState_length {W : ℕ} {st : Universal.SpaceLoopState}
    (hle : (Cslib.Encoding.delimit (Universal.eSpaceLoopState st)).length ≤ W) :
    (padSpaceLoopState W st).length = W := by
  simp only [padSpaceLoopState, List.length_append, List.length_replicate]
  omega

private theorem decode_padSpaceLoopState (W : ℕ) (st : Universal.SpaceLoopState) :
    spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit (padSpaceLoopState W st)) = st := by
  rw [padSpaceLoopState, undelimit_delimit_append, spaceLoopStateDecoder.decode_enc]

private def spacetmInitPred (p : SPACETMInstance × List Bool) : Bool :=
  p.2 == padSpaceLoopState (spacetmStateWidth p.1) (Universal.spaceLoopInit (spacetmBaseIn p.1))

private def spacetmAcceptPred (p : SPACETMInstance × List Bool) : Bool :=
  let st := spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit p.2)
  (p.2 == padSpaceLoopState (spacetmStateWidth p.1) st) &&
    decide (st.output = [Universal.eBit true]) && st.withinSpace && st.cfg.state.isNone

private def spacetmTransPred (p : SPACETMInstance × List Bool) : Bool :=
  let W := spacetmStateWidth p.1
  let q := p.2.take W
  let q' := p.2.drop W
  let st := spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit q)
  (q == padSpaceLoopState W st) &&
    (q' == padSpaceLoopState W (Universal.spaceLoopStep st))

private theorem spacetmPreds_polyTime :
    ComputableInPolyTime spacetmStateWidth encSPACETMInstance encUnary ∧
    ComputableInPolyTime spacetmInitPred (encProd encSPACETMInstance encBits) encBool ∧
    ComputableInPolyTime spacetmAcceptPred (encProd encSPACETMInstance encBits) encBool ∧
    ComputableInPolyTime spacetmTransPred (encProd encSPACETMInstance encBits) encBool := by
  have hbaseIn : ComputableInPolyTime spacetmBaseIn encSPACETMInstance Universal.eInS := by
    have := Universal.computableInPolyTime_map_eBit
    polytime [spacetmBaseIn, Universal.eInS]
  have hsw : ComputableInPolyTime spacetmStateWidth encSPACETMInstance encUnary := by
    have hlen : ComputableInPolyTime
        (fun a : SPACETMInstance => (Universal.eInS (spacetmBaseIn a)).length)
        encSPACETMInstance encUnary :=
      (encoding_length Universal.eInS).comp hbaseIn
    have hsq : ComputableInPolyTime
        (fun a : SPACETMInstance =>
          ((Universal.eInS (spacetmBaseIn a)).length + 1) *
            ((Universal.eInS (spacetmBaseIn a)).length + 1))
        encSPACETMInstance encUnary := by
      polytime
    have h1 : ComputableInPolyTime
        (fun a : SPACETMInstance =>
          2 * (1200 * (((Universal.eInS (spacetmBaseIn a)).length + 1) *
            ((Universal.eInS (spacetmBaseIn a)).length + 1))) + 2)
        encSPACETMInstance encUnary :=
      unary_add' (unary_mul' (const 2) (unary_mul' (const 1200) hsq)) (const 2)
    exact h1.of_enc_eq fun a => by simp [spacetmStateWidth, sq]
  obtain ⟨_, _, hdec_deg⟩ := spaceLoopStateDecoder.computable
  have hdec : ComputableInPolyTime spaceLoopStateDecoder.decode encBits Universal.eSpaceLoopState :=
    hdec_deg.computableInPolyTime
  have hpad : ComputableInPolyTime
      (fun p : ℕ × Universal.SpaceLoopState => padSpaceLoopState p.1 p.2)
      (encProd encUnary Universal.eSpaceLoopState) encBits := by
    have hf : ComputableInPolyTime
        (fun p : ℕ × Universal.SpaceLoopState =>
          Cslib.Encoding.delimit (Universal.eSpaceLoopState p.2))
        (encProd encUnary Universal.eSpaceLoopState) encBits :=
      (bitsFrame Universal.eSpaceLoopState).comp (snd _ _)
    polytime [padSpaceLoopState]
  have hinitSt := Universal.computableInPolyTime_spaceLoopInit
  have hstepSt := Universal.computableInPolyTime_spaceLoopStep
  have hisNone : ComputableInPolyTime (fun o : Option ℕ => o.isNone) Universal.eSym encBool :=
    (bool_not.comp (optionIsSome id')).of_enc_eq fun o => by cases o <;> rfl
  refine ⟨hsw, by polytime [spacetmInitPred], ?_, by polytime [spacetmTransPred]⟩
  have hst_comp : ComputableInPolyTime
      (fun p : SPACETMInstance × List Bool =>
        spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit p.2))
      (encProd encSPACETMInstance encBits) Universal.eSpaceLoopState := by
    polytime
  have hout := Universal.eSpaceLoopState_output_polyTime hst_comp
  have hws := Universal.eSpaceLoopState_withinSpace_polyTime hst_comp
  have hcfg := Universal.eSpaceLoopState_cfg_polyTime hst_comp
  have hst := Universal.eCfg_state_polyTime hcfg
  polytime [spacetmAcceptPred]

/-- **`SuccinctNFANonempty` is `PSPACE`-hard** under polynomial-time many-one reductions
([GalperinWigderson1983], [Papadimitriou94]). -/
theorem pspaceHard : PSPACEHard encSuccinctNFA SuccinctNFANonempty := by
  refine SPACETM.pspaceHard.trans ?_
  obtain ⟨hsw, hpInit, hpAcc, hpTrans⟩ := spacetmPreds_polyTime
  have haw : ComputableInPolyTime (fun _ : SPACETMInstance => 0) encSPACETMInstance encUnary :=
    const 0
  have htw : ComputableInPolyTime
      (fun a : SPACETMInstance => spacetmStateWidth a + 0 + spacetmStateWidth a)
      encSPACETMInstance encUnary := by
    polytime
  obtain ⟨Ci, hCi_poly, hCi_eval⟩ := exists_paramCircuit hsw hpInit
  obtain ⟨Ca, hCa_poly, hCa_eval⟩ := exists_paramCircuit hsw hpAcc
  obtain ⟨Ct, hCt_poly, hCt_eval⟩ := exists_paramCircuit htw hpTrans
  let red (a : SPACETMInstance) : SuccinctNFA := ⟨spacetmStateWidth a, 0, Ci a, Ca a, Ct a⟩
  refine ⟨red, computableInPolyTime_mk hsw haw hCi_poly hCa_poly hCt_poly, fun a => ?_⟩
  have hframe_le (k : ℕ) :
      (Cslib.Encoding.delimit (Universal.eSpaceLoopState
        (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))))).length ≤
      spacetmStateWidth a := by
    rw [length_delimit]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left 2 (Universal.length_eSpaceLoopState_iterate_le (spacetmBaseIn a) k))
      (Nat.le_succ 1)
  have hspace_eq (k : ℕ) :
      Universal.spaceBoundedUniversal (a.machine, a.input.map Universal.eBit, k, a.space) =
        ([Universal.eBit true], true) ↔
      let st := Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))
      (st.output = [Universal.eBit true] ∧ st.withinSpace = true) ∧ st.cfg.state.isNone = true := by
    dsimp only [Universal.spaceBoundedUniversal]
    change (let final := Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))
      (final.output, final.withinSpace && final.cfg.state.isNone) =
        ([Universal.eBit true], true)) ↔ _
    simp only [Prod.mk.injEq, Bool.and_eq_true]
    exact and_assoc.symm
  constructor
  · rintro ⟨t, ht⟩
    rw [SPACETMInstance.accepts_iff_spaceBoundedUniversal, hspace_eq] at ht
    obtain ⟨⟨hout, hws⟩, hnone⟩ := ht
    let stateAt (k : ℕ) : BitString (spacetmStateWidth a) :=
      BitString.ofList (spacetmStateWidth a)
        (padSpaceLoopState (spacetmStateWidth a)
          (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))))
    have hofFn (k : ℕ) : List.ofFn (stateAt k) =
        padSpaceLoopState (spacetmStateWidth a)
          (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))) :=
      BitString.ofFn_ofList (padSpaceLoopState_length (hframe_le k))
    have hrun_k : ∀ k, (red a).RunFrom (stateAt 0) (List.replicate k Fin.elim0) (stateAt k) := by
      intro k
      induction k with
      | zero => exact .nil _
      | succ k ih =>
        rw [List.replicate_succ']
        refine ih.append (.cons ?_ (.nil _))
        dsimp only [HasTrans, red]
        rw [hCt_eval a _]
        simp only [spacetmTransPred, ofFn_packTransInput, hofFn, Function.iterate_succ_apply',
          show List.ofFn (Fin.elim0 : BitString 0) = [] from rfl, List.append_nil,
          List.take_left' (padSpaceLoopState_length (hframe_le k)),
          List.drop_left' (padSpaceLoopState_length (hframe_le k)), decode_padSpaceLoopState]
        simp
    refine ⟨List.replicate t Fin.elim0, stateAt 0, stateAt t, ?_, hrun_k t, ?_⟩
    · dsimp only [IsInitial, red]
      rw [hCi_eval a (stateAt 0)]
      simp [spacetmInitPred, hofFn]
    · dsimp only [IsAccepting, red]
      rw [hCa_eval a (stateAt t)]
      simp [spacetmAcceptPred, hofFn, decode_padSpaceLoopState, hout, hws, hnone]
  · rintro ⟨w, q₀, qf, hi, hr, ha⟩
    dsimp only [IsInitial, red] at hi
    rw [hCi_eval a q₀] at hi
    simp only [spacetmInitPred, beq_iff_eq] at hi
    have htrace : ∀ (u : List (BitString 0)) (qa qb : BitString (spacetmStateWidth a)),
        (red a).RunFrom qa u qb →
        ∀ k, List.ofFn qa =
            padSpaceLoopState (spacetmStateWidth a)
              (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))) →
          List.ofFn qb =
            padSpaceLoopState (spacetmStateWidth a)
              (Universal.spaceLoopStep^[k + u.length]
                (Universal.spaceLoopInit (spacetmBaseIn a))) := by
      intro u
      induction u with
      | nil =>
        intro qa qb hrun k hk
        obtain rfl := runFrom_nil_iff.mp hrun
        simpa using hk
      | cons sym rest ih =>
        intro qa qb hrun k hk
        obtain ⟨qmid, ht, hrest⟩ := runFrom_cons_iff.mp hrun
        dsimp only [HasTrans, red] at ht
        rw [hCt_eval a _] at ht
        have hsym_nil : List.ofFn sym = [] :=
          List.eq_nil_of_length_eq_zero List.length_ofFn
        simp only [spacetmTransPred, ofFn_packTransInput, Bool.and_eq_true, beq_iff_eq,
          hsym_nil, List.append_nil, hk,
          List.take_left' (padSpaceLoopState_length (hframe_le k)),
          List.drop_left' (padSpaceLoopState_length (hframe_le k)),
          decode_padSpaceLoopState] at ht
        simpa only [List.length_cons, show k + (rest.length + 1) = (k + 1) + rest.length by omega]
          using ih qmid qb hrest (k + 1) ((Function.iterate_succ_apply' _ _ _).symm ▸ ht.2)
    have hqf_eq := htrace w q₀ qf hr 0 hi
    simp only [Nat.zero_add] at hqf_eq
    dsimp only [IsAccepting, red] at ha
    rw [hCa_eval a qf] at ha
    simp only [spacetmAcceptPred, hqf_eq, decode_padSpaceLoopState, beq_self_eq_true,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ⟨w.length, (SPACETMInstance.accepts_iff_spaceBoundedUniversal a w.length).mpr
      ((hspace_eq w.length).mpr ha)⟩

/-- **`SuccinctNFANonempty` is `PSPACE`-complete** under polynomial-time many-one reductions
([GalperinWigderson1983], [Papadimitriou94]). -/
theorem pspaceComplete : PSPACEComplete encSuccinctNFA SuccinctNFANonempty :=
  ⟨mem_PSPACE, pspaceHard⟩

end Cslib.Automata.SuccinctNFA
