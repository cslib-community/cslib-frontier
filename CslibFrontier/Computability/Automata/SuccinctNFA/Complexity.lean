/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.SuccinctNFA.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Complexity.Problems.SPACETM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.PolyTime

/-!
# `PSPACE`-Completeness of Succinctly Represented NFA Non-Emptiness

This module proves that the non-emptiness problem `SuccinctNFANonempty` for succinctly represented
nondeterministic finite automata (`Cslib.Automata.SuccinctNFA`) is `PSPACE`-complete under
polynomial-time many-one reductions. This is an original formalization of the folklore extension of
circuit-succinct graph reachability ([GalperinWigderson1983], [Papadimitriou94]) to circuit-succinct
nondeterministic finite automata over arbitrary exponential-size alphabets `BitString symWidth`:

* **Membership in `PSPACE` (`mem_PSPACE`)**: Embeds `(q, a)` state-symbol pairs into
  `(2 + stateWidth + symWidth)`-bit vertices alongside dedicated start and accept vertices, checks
  each NFA transition in a single polynomial-time edge evaluation (letting Savitch reachability
  guess the next symbol as part of the next vertex), and bounds walk length by `2 ^ width` via
  `Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le` and
  `BitString.encard_setOf_length_eq`.
* **`PSPACE`-hardness (`pspaceHard`)**: Reduces from `SPACETM` (`SPACETM.pspaceHard`) by framing
  and padding `Universal.SpaceLoopState` configurations via `BitString.padWord` into fixed-width
  states of a unary (`symWidth = 0`) succinct NFA compiled by
  `CircuitValue.exists_uniformCircuitFamily`.
* **Completeness (`pspaceComplete`)**: Combines `mem_PSPACE` and `pspaceHard`.

## Main results

* `Cslib.Automata.SuccinctNFA.mem_PSPACE`: `SuccinctNFANonempty ∈ PSPACE encSuccinctNFA`.
* `Cslib.Automata.SuccinctNFA.pspaceHard`: `PSPACEHard encSuccinctNFA SuccinctNFANonempty`.
* `Cslib.Automata.SuccinctNFA.pspaceComplete`: `PSPACEComplete encSuccinctNFA SuccinctNFANonempty`.

## References

* [H. Galperin, A. Wigderson, *Succinct Representations of Graphs*][GalperinWigderson1983]
  (background on circuit-succinct representations)
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
  (background on succinct problems and `PSPACE`)
* [W. J. Savitch, *Relationships between Nondeterministic and Deterministic Tape
  Complexities*][Savitch1970] (Savitch's reachability algorithm)
-/

public section

namespace Cslib.Automata.SuccinctNFA

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Savitch reachability graph and `PSPACE` membership -/

private def savitchWidth (M : SuccinctNFA) : ℕ :=
  2 + M.stateWidth + M.symWidth

private def startVertex (M : SuccinctNFA) : List Bool :=
  [false, false] ++ List.replicate (M.stateWidth + M.symWidth) false

private def acceptVertex (M : SuccinctNFA) : List Bool :=
  [true, false] ++ List.replicate (M.stateWidth + M.symWidth) false

private def activeVertex (M : SuccinctNFA) (q : BitString M.stateWidth)
    (a : BitString M.symWidth) : List Bool :=
  [false, true] ++ List.ofFn q ++ List.ofFn a

private theorem length_startVertex (M : SuccinctNFA) :
    (startVertex M).length = savitchWidth M := by
  simp only [startVertex, savitchWidth, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

private theorem length_acceptVertex (M : SuccinctNFA) :
    (acceptVertex M).length = savitchWidth M := by
  simp only [acceptVertex, savitchWidth, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

private theorem length_activeVertex (M : SuccinctNFA) (q : BitString M.stateWidth)
    (a : BitString M.symWidth) :
    (activeVertex M q a).length = savitchWidth M := by
  simp only [activeVertex, savitchWidth, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn]

private theorem eq_activeVertex_of_take_two {M : SuccinctNFA} {u : List Bool}
    (hlen : u.length = savitchWidth M) (htag : u.take 2 = [false, true]) :
    ∃ q a, u = activeVertex M q a := by
  refine ⟨BitString.ofList M.stateWidth (u.drop 2),
    BitString.ofList M.symWidth (u.drop (2 + M.stateWidth)), ?_⟩
  have hdrop1 : (u.drop 2).length = M.stateWidth + M.symWidth := by
    simp only [List.length_drop, hlen, savitchWidth]
    omega
  have htake : ((u.drop 2).take M.stateWidth).length = M.stateWidth := by
    rw [List.length_take]
    omega
  have hdrop2 : (u.drop (2 + M.stateWidth)).length = M.symWidth := by
    simp only [List.length_drop, hlen, savitchWidth]
    omega
  rw [activeVertex, ← BitString.ofList_take, BitString.ofFn_ofList htake,
    BitString.ofFn_ofList hdrop2, ← List.drop_drop, List.append_assoc, List.take_append_drop,
    ← htag, List.take_append_drop]

private def savitchEdge (M : SuccinctNFA) (u v : List Bool) : Bool :=
  let q := (u.drop 2).take M.stateWidth
  let a := (u.drop (2 + M.stateWidth)).take M.symWidth
  let q' := (v.drop 2).take M.stateWidth
  (u == startVertex M && v.take 2 == [false, true] && evalInitList M q') ||
  (u.take 2 == [false, true] && v.take 2 == [false, true] && evalTransLists M q a q') ||
  (u.take 2 == [false, true] && v == acceptVertex M && evalAcceptList M q)

private def CodeStep (M : SuccinctNFA) (u v : List Bool) : Prop :=
  u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true

private theorem drop_activeVertex_q (M : SuccinctNFA) (q : BitString M.stateWidth)
    (a : BitString M.symWidth) :
    ((activeVertex M q a).drop 2).take M.stateWidth = List.ofFn q := by
  simp only [activeVertex, List.append_assoc,
    List.drop_left' (show [false, true].length = 2 from rfl),
    List.take_left' (show (List.ofFn q).length = M.stateWidth from List.length_ofFn)]

private theorem drop_activeVertex_a (M : SuccinctNFA) (q : BitString M.stateWidth)
    (a : BitString M.symWidth) :
    ((activeVertex M q a).drop (2 + M.stateWidth)).take M.symWidth = List.ofFn a := by
  have hlen : ([false, true] ++ List.ofFn q).length = 2 + M.stateWidth := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  simp only [activeVertex, List.drop_left' hlen,
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn)]

private theorem codeStep_start_iff (M : SuccinctNFA) (v : List Bool) :
    CodeStep M (startVertex M) v ↔ ∃ q a, v = activeVertex M q a ∧ M.IsInitial q := by
  have htagS : (startVertex M).take 2 = [false, false] := by
    simp only [startVertex, List.take_left' (show [false, false].length = 2 from rfl)]
  have hneF : ([false, false] == [false, true]) = false := rfl
  constructor
  · rintro ⟨-, hv, he⟩
    simp only [savitchEdge, htagS, hneF, beq_self_eq_true, Bool.true_and, Bool.false_and,
      Bool.or_false, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨q, a, rfl⟩ := eq_activeVertex_of_take_two hv he.1
    rw [drop_activeVertex_q, evalInitList_ofFn] at he
    exact ⟨q, a, rfl, he.2⟩
  · rintro ⟨q, a, rfl, hi⟩
    refine ⟨length_startVertex M, length_activeVertex M q a, ?_⟩
    have hi' : M.init.eval interpretation q 0 = true := hi
    simp only [savitchEdge, beq_self_eq_true, Bool.true_and, activeVertex, List.append_assoc,
      List.take_left' (show [false, true].length = 2 from rfl),
      List.drop_left' (show [false, true].length = 2 from rfl),
      List.take_left' (show (List.ofFn q).length = M.stateWidth from List.length_ofFn),
      evalInitList_ofFn, hi', Bool.true_or]

private theorem codeStep_active_iff (M : SuccinctNFA) (q : BitString M.stateWidth)
    (a : BitString M.symWidth) (v : List Bool) :
    CodeStep M (activeVertex M q a) v ↔
      (v = acceptVertex M ∧ M.IsAccepting q) ∨
        ∃ q' a', v = activeVertex M q' a' ∧ M.HasTrans q a q' := by
  have htag : (activeVertex M q a).take 2 = [false, true] := by
    simp only [activeVertex, List.append_assoc,
      List.take_left' (show [false, true].length = 2 from rfl)]
  have hneS : activeVertex M q a ≠ startVertex M := fun h => by
    have := congrArg (List.take 2) h
    simp only [htag, startVertex, List.take_left' (show [false, false].length = 2 from rfl),
      List.cons.injEq, Bool.true_eq_false, and_false, and_true] at this
  constructor
  · rintro ⟨-, hv, he⟩
    simp only [savitchEdge, htag, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne.mpr hneS,
      Bool.false_and, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      drop_activeVertex_q, drop_activeVertex_a, evalAcceptList_ofFn] at he
    rcases he with ⟨htagv, htr⟩ | ⟨rfl, hacc⟩
    · obtain ⟨q', a', rfl⟩ := eq_activeVertex_of_take_two hv htagv
      rw [drop_activeVertex_q, evalTransLists_ofFn] at htr
      exact .inr ⟨q', a', rfl, htr⟩
    · exact .inl ⟨rfl, hacc⟩
  · rintro (⟨rfl, hacc⟩ | ⟨q', a', rfl, htr⟩)
    · refine ⟨length_activeVertex M q a, length_acceptVertex M, ?_⟩
      have hacc' : M.accept.eval interpretation q 0 = true := hacc
      simp only [savitchEdge, htag, beq_self_eq_true, Bool.true_and, drop_activeVertex_q,
        evalAcceptList_ofFn, hacc', Bool.or_true]
    · refine ⟨length_activeVertex M q a, length_activeVertex M q' a', ?_⟩
      have htag' : (activeVertex M q' a').take 2 = [false, true] := by
        simp only [activeVertex, List.append_assoc,
          List.take_left' (show [false, true].length = 2 from rfl)]
      have htr' : M.trans.eval interpretation (packTransInput q a q') 0 = true := htr
      simp only [savitchEdge, htag, htag', beq_self_eq_true, Bool.true_and, drop_activeVertex_q,
        drop_activeVertex_a, evalTransLists_ofFn, htr', Bool.or_true, Bool.true_or]

private theorem mtr_to_codeReach {M : SuccinctNFA} {q q' : BitString M.stateWidth}
    {w : List (BitString M.symWidth)} (hr : M.toNA.MTr q w q') (a' : BitString M.symWidth) :
    Relation.ReflTransGen (CodeStep M)
      (activeVertex M q (w.headD a')) (activeVertex M q' a') := by
  induction hr with
  | refl => exact .refl
  | @stepL q₁ a q₂ rest q₃ ht _ ih =>
    exact .head ((codeStep_active_iff M q₁ a _).mpr (.inr ⟨q₂, rest.headD a', rfl, ht⟩)) ih

private theorem codeReach_active_to_mtr {M : SuccinctNFA} {u : List Bool}
    (h : Relation.ReflTransGen (CodeStep M) u (acceptVertex M)) :
    ∀ q a, u = activeVertex M q a → ∃ w q', M.toNA.MTr q w q' ∧ M.IsAccepting q' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q a heq
    simp [acceptVertex, activeVertex] at heq
  | @head x y hxy _ ih =>
    intro q a rfl
    rcases (codeStep_active_iff M q a y).mp hxy with ⟨rfl, hacc⟩ | ⟨q', a', rfl, htr⟩
    · exact ⟨[], q, .refl, hacc⟩
    · obtain ⟨w, qf, hmtr, hacc⟩ := ih q' a' rfl
      exact ⟨a :: w, qf, .stepL htr hmtr, hacc⟩

private theorem nonempty_iff_codeReach (M : SuccinctNFA) :
    M ∈ SuccinctNFANonempty ↔
      Relation.ReflTransGen (CodeStep M) (startVertex M) (acceptVertex M) := by
  constructor
  · rintro ⟨w, q₀, hi, qf, ha, hmtr⟩
    let a₀ : BitString M.symWidth := fun _ => false
    exact .head ((codeStep_start_iff M _).mpr ⟨q₀, w.headD a₀, rfl, hi⟩)
      ((mtr_to_codeReach hmtr a₀).tail ((codeStep_active_iff M qf a₀ _).mpr (.inl ⟨rfl, ha⟩)))
  · intro h
    rcases h.cases_head with heq | ⟨y, hxy, hyz⟩
    · simp [startVertex, acceptVertex] at heq
    · obtain ⟨q₀, a₀, rfl, hi⟩ := (codeStep_start_iff M y).mp hxy
      obtain ⟨w, qf, hmtr, ha⟩ := codeReach_active_to_mtr hyz q₀ a₀ rfl
      exact ⟨w, q₀, hi, qf, ha, hmtr⟩

private def solveNonempty (M : SuccinctNFA) : Bool :=
  Cslib.Reachability.reach (savitchEdge M) (savitchWidth M) (savitchWidth M)
    (startVertex M) (acceptVertex M)

private theorem solveNonempty_eq_true_iff (M : SuccinctNFA) :
    solveNonempty M = true ↔ M ∈ SuccinctNFANonempty := by
  have hlen_reach : ∀ v, Relation.ReflTransGen (CodeStep M) (startVertex M) v →
      v.length = savitchWidth M := fun v hv => by
    induction hv with
    | refl => exact length_startVertex M
    | tail _ hstep _ => exact hstep.2.1
  have hcard : {v | Relation.ReflTransGen (CodeStep M) (startVertex M) v}.encard ≤
      2 ^ savitchWidth M + 1 :=
    (Set.encard_le_encard (t := {v | v.length = savitchWidth M}) fun v hv => hlen_reach v hv).trans
      ((BitString.encard_setOf_length_eq _).le.trans le_self_add)
  rw [solveNonempty, Cslib.Reachability.reach_iff (length_startVertex M) (length_acceptVertex M)]
  exact (Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard).symm.trans
    (nonempty_iff_codeReach M).symm

/-- **Non-emptiness of succinctly represented NFAs belongs to `PSPACE`** (via Savitch's
reachability algorithm [Savitch1970] on `(2 + stateWidth + symWidth)`-bit state-symbol vertices). -/
theorem mem_PSPACE : SuccinctNFANonempty ∈ PSPACE encSuccinctNFA := by
  have hwidth : ComputableInPolyTime savitchWidth encSuccinctNFA encUnary := by
    polytime [savitchWidth]
  have hstart : ComputableInPolyTime startVertex encSuccinctNFA encBits := by
    polytime [startVertex]
  have haccept : ComputableInPolyTime acceptVertex encSuccinctNFA encBits := by
    polytime [acceptVertex]
  have hedge : ComputableInPolyTime (fun p : (List Bool × List Bool) × SuccinctNFA =>
      savitchEdge p.2 p.1.1 p.1.2)
      (encProd (encProd encBits encBits) encSuccinctNFA) encBool := by
    polytime [savitchEdge]
  exact ⟨solveNonempty,
    ComputableInPolySpace.reach (.of_polyTime hwidth) (.of_polyTime hwidth)
      (.of_polyTime hstart) (.of_polyTime haccept) (.of_polyTime hedge)
      fun M => ⟨length_startVertex M, length_acceptVertex M⟩,
    fun M => (solveNonempty_eq_true_iff M).symm⟩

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

private def spacetmBudget (a : SPACETMInstance) : ℕ :=
  1200 * ((Universal.eInS (spacetmBaseIn a)).length + 1) ^ 2

private def spacetmStateWidth (a : SPACETMInstance) : ℕ :=
  2 * spacetmBudget a + 1

private def spacetmPad (a : SPACETMInstance) (st : Universal.SpaceLoopState) : List Bool :=
  BitString.padWord (spacetmBudget a) (Universal.eSpaceLoopState st)

private theorem decode_spacetmPad (a : SPACETMInstance) (st : Universal.SpaceLoopState) :
    spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit (spacetmPad a st)) = st := by
  simp only [spacetmPad, BitString.padWord, undelimit_delimit_append,
    spaceLoopStateDecoder.decode_enc]

private def spacetmInitPred (p : SPACETMInstance × List Bool) : Bool :=
  p.2 == spacetmPad p.1 (Universal.spaceLoopInit (spacetmBaseIn p.1))

private def spacetmAcceptPred (p : SPACETMInstance × List Bool) : Bool :=
  let st := spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit p.2)
  (p.2 == spacetmPad p.1 st) &&
    decide (st.output = [Universal.eBit true]) && st.withinSpace && !st.cfg.state.isSome

private def spacetmTransPred (p : SPACETMInstance × List Bool) : Bool :=
  let W := spacetmStateWidth p.1
  let q := p.2.take W
  let q' := p.2.drop W
  let st := spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit q)
  (q == spacetmPad p.1 st) && (q' == spacetmPad p.1 (Universal.spaceLoopStep st))

private theorem spacetmPreds_polyTime :
    ComputableInPolyTime spacetmStateWidth encSPACETMInstance encUnary ∧
    ComputableInPolyTime spacetmInitPred (encProd encSPACETMInstance encBits) encBool ∧
    ComputableInPolyTime spacetmAcceptPred (encProd encSPACETMInstance encBits) encBool ∧
    ComputableInPolyTime spacetmTransPred (encProd encSPACETMInstance encBits) encBool := by
  have hbaseIn : ComputableInPolyTime spacetmBaseIn encSPACETMInstance Universal.eInS := by
    have := Universal.computableInPolyTime_map_eBit
    polytime [spacetmBaseIn, Universal.eInS]
  have hlen : ComputableInPolyTime (fun a => (Universal.eInS (spacetmBaseIn a)).length)
      encSPACETMInstance encUnary := (encoding_length Universal.eInS).comp hbaseIn
  have hbud : ComputableInPolyTime spacetmBudget encSPACETMInstance encUnary := by
    have h1 : ComputableInPolyTime
        (fun a => 1200 * (((Universal.eInS (spacetmBaseIn a)).length + 1) *
          ((Universal.eInS (spacetmBaseIn a)).length + 1))) encSPACETMInstance encUnary := by
      polytime
    exact h1.of_enc_eq fun a => by simp [spacetmBudget, sq]
  have hsw : ComputableInPolyTime spacetmStateWidth encSPACETMInstance encUnary := by
    polytime [spacetmStateWidth]
  obtain ⟨_, _, hdec_deg⟩ := spaceLoopStateDecoder.computable
  have hdec := hdec_deg.computableInPolyTime
  have hinitSt := Universal.computableInPolyTime_spaceLoopInit
  have hstepSt := Universal.computableInPolyTime_spaceLoopStep
  have hpad : ComputableInPolyTime (fun p : SPACETMInstance × Universal.SpaceLoopState =>
      spacetmPad p.1 p.2) (encProd encSPACETMInstance Universal.eSpaceLoopState) encBits := by
    have : ComputableInPolyTime (fun st => Universal.eSpaceLoopState st)
        Universal.eSpaceLoopState encBits := of_eq fun _ => rfl
    polytime [spacetmPad]
  refine ⟨hsw, by polytime [spacetmInitPred], ?_, by polytime [spacetmTransPred]⟩
  have hst_comp : ComputableInPolyTime
      (fun p : SPACETMInstance × List Bool =>
        spaceLoopStateDecoder.decode (Cslib.Encoding.undelimit p.2))
      (encProd encSPACETMInstance encBits) Universal.eSpaceLoopState := by
    polytime
  have := Universal.eSpaceLoopState_output_polyTime hst_comp
  have := Universal.eSpaceLoopState_withinSpace_polyTime hst_comp
  have := Universal.eCfg_state_polyTime (Universal.eSpaceLoopState_cfg_polyTime hst_comp)
  polytime [spacetmAcceptPred]

private theorem spacetm_mtr_iff {a : SPACETMInstance}
    {Ci Ca : Circuit signature (spacetmStateWidth a) 1}
    {Ct : Circuit signature (spacetmStateWidth a + 0 + spacetmStateWidth a) 1}
    (hCt : ∀ (q q' : BitString (spacetmStateWidth a)) (sym : BitString 0),
      (SuccinctNFA.mk (spacetmStateWidth a) 0 Ci Ca Ct).toNA.Tr q sym q' ↔
        spacetmTransPred (a, List.ofFn q ++ List.ofFn q') = true)
    (u : List (BitString 0)) (k : ℕ) (qa qb : BitString (spacetmStateWidth a))
    (hk : List.ofFn qa =
      spacetmPad a (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a)))) :
    (SuccinctNFA.mk (spacetmStateWidth a) 0 Ci Ca Ct).toNA.MTr qa u qb ↔
      List.ofFn qb =
        spacetmPad a
          (Universal.spaceLoopStep^[k + u.length] (Universal.spaceLoopInit (spacetmBaseIn a))) := by
  induction u generalizing k qa with
  | nil =>
    simp only [LTS.MTr.nil_iff, List.length_nil, Nat.add_zero]
    exact ⟨fun h => h ▸ hk, fun h => List.ofFn_injective (hk.trans h.symm)⟩
  | cons sym rest ih =>
    have hlen_k : (spacetmPad a (Universal.spaceLoopStep^[k]
        (Universal.spaceLoopInit (spacetmBaseIn a)))).length = spacetmStateWidth a :=
      BitString.length_padWord (Universal.length_eSpaceLoopState_iterate_le (spacetmBaseIn a) k)
    have hlen_next : (spacetmPad a (Universal.spaceLoopStep^[k + 1]
        (Universal.spaceLoopInit (spacetmBaseIn a)))).length = spacetmStateWidth a :=
      BitString.length_padWord
        (Universal.length_eSpaceLoopState_iterate_le (spacetmBaseIn a) (k + 1))
    rw [LTS.MTr.cons_iff]
    simp only [hCt, spacetmTransPred, hk, List.take_left' hlen_k, List.drop_left' hlen_k,
      decode_spacetmPad, beq_self_eq_true, Bool.true_and, beq_iff_eq,
      ← Function.iterate_succ_apply']
    constructor
    · rintro ⟨qmid, hqmid, hrest⟩
      simpa only [List.length_cons, show k + (rest.length + 1) = (k + 1) + rest.length by omega]
        using (ih (k + 1) qmid hqmid).mp hrest
    · intro hqb
      let qmid := BitString.ofList (spacetmStateWidth a)
        (spacetmPad a (Universal.spaceLoopStep^[k + 1] (Universal.spaceLoopInit (spacetmBaseIn a))))
      have hqmid : List.ofFn qmid =
          spacetmPad a
            (Universal.spaceLoopStep^[k + 1] (Universal.spaceLoopInit (spacetmBaseIn a))) :=
        BitString.ofFn_ofList hlen_next
      refine ⟨qmid, hqmid, (ih (k + 1) qmid hqmid).mpr ?_⟩
      simpa only [List.length_cons, show k + (rest.length + 1) = (k + 1) + rest.length by omega]
        using hqb

/-- **`SuccinctNFANonempty` is `PSPACE`-hard** under polynomial-time many-one reductions, proved
by reducing `SPACETM` (`SPACETM.pspaceHard`) to unary (`symWidth = 0`) succinct NFAs over padded
universal loop states. -/
theorem pspaceHard : PSPACEHard encSuccinctNFA SuccinctNFANonempty := by
  refine SPACETM.pspaceHard.trans ?_
  obtain ⟨hsw, hpInit, hpAcc, hpTrans⟩ := spacetmPreds_polyTime
  have htw : ComputableInPolyTime (fun a => spacetmStateWidth a + 0 + spacetmStateWidth a)
      encSPACETMInstance encUnary := by polytime
  obtain ⟨Ci, hCi_poly, hCi_eval⟩ := CircuitValue.exists_uniformCircuitFamily hsw (const 1)
    (by polytime : ComputableInPolyTime (fun p => [spacetmInitPred p]) _ encBits)
  obtain ⟨Ca, hCa_poly, hCa_eval⟩ := CircuitValue.exists_uniformCircuitFamily hsw (const 1)
    (by polytime : ComputableInPolyTime (fun p => [spacetmAcceptPred p]) _ encBits)
  obtain ⟨Ct, hCt_poly, hCt_eval⟩ := CircuitValue.exists_uniformCircuitFamily htw (const 1)
    (by polytime : ComputableInPolyTime (fun p => [spacetmTransPred p]) _ encBits)
  let red (a : SPACETMInstance) : SuccinctNFA := ⟨spacetmStateWidth a, 0, Ci a, Ca a, Ct a⟩
  refine ⟨red, computableInPolyTime_mk hsw (const 0) hCi_poly hCa_poly hCt_poly, fun a => ?_⟩
  have hCt (q q' : BitString (spacetmStateWidth a)) (sym : BitString 0) :
      (red a).toNA.Tr q sym q' ↔ spacetmTransPred (a, List.ofFn q ++ List.ofFn q') = true := by
    have hnil : List.ofFn sym = [] := List.eq_nil_of_length_eq_zero List.length_ofFn
    simp only [toNA, HasTrans, red, hCt_eval a _ 0, Fin.val_zero, List.getD_cons_zero,
      ofFn_packTransInput, hnil, List.append_nil]
  have hlen (k : ℕ) : (spacetmPad a (Universal.spaceLoopStep^[k]
      (Universal.spaceLoopInit (spacetmBaseIn a)))).length = spacetmStateWidth a :=
    BitString.length_padWord (Universal.length_eSpaceLoopState_iterate_le (spacetmBaseIn a) k)
  have hnone (o : Option ℕ) : (!o.isSome) = o.isNone := by cases o <;> rfl
  have hinit_eq (t : ℕ) :
      Universal.spaceLoopInit (a.machine, a.input.map Universal.eBit, t, a.space) =
        Universal.spaceLoopInit (spacetmBaseIn a) := rfl
  constructor
  · rintro ⟨t, ht⟩
    rw [SPACETMInstance.accepts_iff_spaceBoundedUniversal, Universal.spaceBoundedUniversal,
      hinit_eq t] at ht
    simp only [Prod.mk.injEq, Bool.and_eq_true] at ht
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : BitString (spacetmStateWidth a),
        List.ofFn q₀ = spacetmPad a (Universal.spaceLoopInit (spacetmBaseIn a)) :=
      ⟨BitString.ofList _ _, BitString.ofFn_ofList (hlen 0)⟩
    obtain ⟨qf, hqf⟩ : ∃ qf : BitString (spacetmStateWidth a),
        List.ofFn qf = spacetmPad a
          (Universal.spaceLoopStep^[t] (Universal.spaceLoopInit (spacetmBaseIn a))) :=
      ⟨BitString.ofList _ _, BitString.ofFn_ofList (hlen t)⟩
    refine ⟨List.replicate t Fin.elim0, q₀, ?_, qf, ?_, ?_⟩
    · simp only [toNA, Set.mem_ofPred_eq, IsInitial, red, hCi_eval a q₀ 0, Fin.val_zero,
        List.getD_cons_zero, spacetmInitPred, hq₀, beq_self_eq_true]
    · simp only [toNA, Set.mem_ofPred_eq, IsAccepting, red, hCa_eval a qf 0, Fin.val_zero,
        List.getD_cons_zero, spacetmAcceptPred, hqf, decode_spacetmPad, beq_self_eq_true,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hnone, ht.1, ht.2.1, ht.2.2, and_self]
    · exact (spacetm_mtr_iff hCt (List.replicate t Fin.elim0) 0 q₀ qf hq₀).mpr
        (by simpa only [List.length_replicate, Nat.zero_add] using hqf)
  · rintro ⟨w, q₀, hi, qf, ha, hmtr⟩
    simp only [toNA, Set.mem_ofPred_eq, IsInitial, red, hCi_eval a q₀ 0, Fin.val_zero,
      List.getD_cons_zero, spacetmInitPred, beq_iff_eq] at hi
    have hqf := (spacetm_mtr_iff hCt w 0 q₀ qf hi).mp hmtr
    simp only [Nat.zero_add] at hqf
    simp only [toNA, Set.mem_ofPred_eq, IsAccepting, red, hCa_eval a qf 0, Fin.val_zero,
      List.getD_cons_zero, spacetmAcceptPred, hqf, decode_spacetmPad, beq_self_eq_true,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hnone] at ha
    refine ⟨w.length, (SPACETMInstance.accepts_iff_spaceBoundedUniversal a w.length).mpr ?_⟩
    rw [Universal.spaceBoundedUniversal, hinit_eq w.length]
    simp only [Prod.mk.injEq, Bool.and_eq_true, ha.1.1, ha.1.2, ha.2, and_self]

/-- **`SuccinctNFANonempty` is `PSPACE`-complete** under polynomial-time many-one reductions. -/
theorem pspaceComplete : PSPACEComplete encSuccinctNFA SuccinctNFANonempty :=
  ⟨mem_PSPACE, pspaceHard⟩

end Cslib.Automata.SuccinctNFA
