/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.ArgumentBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.LogSpace

/-!
# Writing a gate-by-gate circuit simulation in logarithmic space

If every replacement has `B > 0` gates and returns the last one, the output of source
gate `i` is always wire `n + (i + 1) * B - 1`, where `n` is the input count. Thus a
writer need not remember the new address of every gate. It can compute each address
again whenever a later gate asks for it. The source basis is finite, so the writer
can keep the replacement templates in its finite control. It reads one source gate,
writes its template with the new wire numbers, and finally rewrites the output list.
An output that directly selects an input keeps its original number.

## Main results

* `Cslib.Circuits.Circuit.computableInLogSpace_simulate_uniform`: for a finite source
  basis, fixed equal-size replacements with last-gate outputs give a logspace map
  on the ordinary circuit encodings. Neither the circuit nor its input count is fixed.

## References

This is a resource bound for `Cslib.Circuits.Circuit.code_simulate_uniform`. It concerns
writing the circuit, independently of the separate semantic condition in
`Cslib.Circuits.Circuit.eval_simulate`.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM ComputableInLogSpace

variable {σ τ : Signature} {m : ℕ} {src : σ.Op ↪ List Bool} {dst : τ.Op ↪ List Bool}
  {α : Type} {enc : α ↪ List Bool} {c : α → Σ n, Circuit σ n m} {i w : α → ℕ}

private theorem readCode (hc : ComputableInLogSpace c enc (encCircuit src m)) :
    ComputableInLogSpace (fun a => ((c a).1, (c a).2.code)) enc
      (encProd encUnary (encCode src)) :=
  hc.congr fun _ => rfl

/-- The source encoding uses binary references. Expanding one to unary is safe here
because the encoding already pays for every input and every gate. -/
private theorem readWire (hc : ComputableInLogSpace c enc (encCircuit src m))
    (hw : ComputableInLogSpace w enc encNat)
    (hle : ∀ a, w a ≤ (c a).1 + (c a).2.size) :
    ComputableInLogSpace w enc encUnary := by
  apply hw.toUnary_of_polyBounded
  exact (hc.polyBounded_length.add hc.polyBounded_length).mono fun a =>
    (hle a).trans (Nat.add_le_add (le_length_encCircuit src _) (size_le_length_encCircuit src _))

private def sourceRow (d : σ.Op) (s : Σ n, Circuit σ n m) (j : ℕ) :=
  s.2.code.1.getD j (d, [])

private theorem argument_le (d : σ.Op) (s : Σ n, Circuit σ n m) (j k : ℕ) :
    (sourceRow d s j).2.getD k 0 ≤ s.1 + s.2.size := by
  unfold sourceRow
  rcases List.getD_mem_or s.2.code.1 j (d, []) with h | h
  · apply List.getD_le_of_forall_le
    intro v hv
    simpa only [Program.length_code] using (s.2.program.code_arguments_lt _ h v hv).le
  · rw [h]
    simp

private theorem readRow (d : σ.Op) (hc : ComputableInLogSpace c enc (encCircuit src m))
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => sourceRow d (c a) (i a)) enc (encGate src) :=
  ((optionGetD (d, [])).comp' (getElem?' (readCode hc).snd'.fst' hi)).congr_fun fun _ =>
    List.getD_eq_getElem?_getD ..

/-- A reference in a replacement block either names a port, which reads an old wire,
or an earlier gate of the same block, which only needs the block's starting address. -/
private def relocate (d : σ.Op) (B : ℕ) (s : Σ n, Circuit σ n m) (j k : ℕ) :=
  let row := sourceRow d s j
  if k < σ.Arity row.1 then simulateWireNumber s.1 B (row.2.getD k 0)
  else s.1 + j * B + (k - σ.Arity row.1)

private theorem relocate_logSpace [Finite σ.Op] (d : σ.Op) (B : ℕ)
    (hc : ComputableInLogSpace c enc (encCircuit src m))
    (hi : ComputableInLogSpace i enc encUnary) (hw : ComputableInLogSpace w enc encUnary) :
    ComputableInLogSpace (fun a => relocate d B (c a) (i a) (w a)) enc encNat := by
  have hn := (readCode hc).fst'
  have hg := readRow d hc hi
  have ha := (of_finite (encMid := encUnary) σ.Arity).comp' hg.fst'
  have href : ComputableInLogSpace
      (fun a => (sourceRow d (c a) (i a)).2.getD (w a) 0) enc encUnary :=
    readWire hc (((optionGetD 0).comp' (getElem?' hg.snd' hw)).congr_fun fun _ =>
      List.getD_eq_getElem?_getD ..) fun _ => argument_le ..
  apply unaryToBinary
  logspace [relocate, simulateWireNumber]

private def emitBlock (d : σ.Op) (B : ℕ) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (s : Σ n, Circuit σ n m) (j : ℕ) :=
  (impl (sourceRow d s j).1).program.code.map fun row =>
    (row.1, row.2.map fun k => relocate d B s j k)

private theorem emitBlock_logSpace [Finite σ.Op] (d : σ.Op) (B : ℕ)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (hc : ComputableInLogSpace c enc (encCircuit src m))
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => emitBlock d B impl (c a) (i a)) enc (encList (encGate dst)) := by
  have htable := (of_finite (encMid := encList (encProd dst (encList encUnary)))
    fun op => (impl op).program.code).comp' (readRow d hc hi).fst'
  unfold emitBlock
  refine mapWithInput htable (pair (by logspace) (mapWithInput (by logspace) ?_))
  exact relocate_logSpace d B (hc.comp' (by logspace)) (hi.comp' (by logspace)) (by logspace)

private theorem writeOutputs (B : ℕ) (hc : ComputableInLogSpace c enc (encCircuit src m)) :
    ComputableInLogSpace (fun a => (c a).2.code.2.map (simulateWireNumber (c a).1 B))
      enc (encList encNat) := by
  have hn := (readCode hc).fst'
  have ho := (readCode hc).snd'.snd'
  have hw : ComputableInLogSpace (fun p : α × ℕ => (c p.1).2.code.2.getD p.2 0)
      (encProd enc encUnary) encUnary := by
    refine readWire (hc.comp' (fst _ _)) (((optionGetD 0).comp'
      (getElem?' (ho.comp' (fst _ _)) (snd _ _))).congr_fun fun _ =>
        List.getD_eq_getElem?_getD ..) ?_
    intro p
    simp only [code, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split
    · exact (Wire.toNat_lt _).le
    · exact Nat.zero_le _
  have hout : ComputableInLogSpace (fun p : α × ℕ =>
      simulateWireNumber (c p.1).1 B ((c p.1).2.code.2.getD p.2 0))
      (encProd enc encUnary) encNat := by
    apply unaryToBinary
    have hn' := hn.comp' (fst enc encUnary)
    logspace [simulateWireNumber]
  refine ((listLength.comp' ho).map_range hout).congr_fun fun a => ?_
  simpa only [List.map_map, Function.comp_def] using congrArg
    (List.map (simulateWireNumber (c a).1 B)) (List.map_getD_range (c a).2.code.2 0).symm

/-- Replace every source gate by a fixed block that returns its last gate, using
logarithmic work space. The source basis is finite, but the input count and
the number of gates can grow. Only operations used by the supplied circuits need
meet the block layout. No semantic assumption on the replacements is required. -/
theorem computableInLogSpace_simulate_uniform [Finite σ.Op]
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) {B : ℕ} (hB : 0 < B)
    (hc : ComputableInLogSpace c enc (encCircuit src m))
    (h : ∀ a, ∀ j : Fin (c a).2.size, let op := ((c a).2.program.lines j).op
      (impl op).size = B ∧ ((impl op).outputs 0).toNat = σ.Arity op + B - 1) :
    ComputableInLogSpace (fun a => ⟨(c a).1, (c a).2.simulate impl⟩)
      enc (encCircuit dst m) := by
  suffices rows : ComputableInLogSpace (fun a => ((c a).2.simulate impl).code.1)
      enc (encList (encGate dst)) by
    refine (pair (readCode hc).fst' (pair rows (writeOutputs B hc))).congr fun a => ?_
    rw [encCircuit_apply, code_simulate_uniform _ impl hB (h a)]
  cases isEmpty_or_nonempty σ.Op with
  | inl he =>
    refine (const []).congr_fun fun a => ?_
    rw [code_simulate_uniform _ impl hB (h a)]
    have hzero : (c a).2.size = 0 := Nat.eq_zero_of_not_pos fun hp =>
      he.false ((c a).2.program.lines ⟨0, hp⟩).op
    simp [List.finRange_eq_nil_iff.mpr hzero]
  | inr hd =>
    obtain ⟨d⟩ := hd
    have count := listLength.comp' (readCode hc).snd'.fst'
    have body := emitBlock_logSpace (dst := dst) d B impl
      (hc.comp' (fst enc encUnary)) (snd enc encUnary)
    refine (count.flatMap_range_of_logSpace body).congr_fun fun a => ?_
    rw [code_simulate_uniform _ impl hB (h a), length_code_fst,
      ← List.map_coe_finRange_eq_range, List.flatMap_map]
    dsimp only
    congr 1
    funext j
    have hrow : sourceRow d (c a) j = ((c a).2.program.lines j).code :=
      (c a).2.program.getD_code j _
    simp only [emitBlock, relocate, hrow, Line.code]
    rw [hrow]
    rfl

end Cslib.Circuits.Circuit
