/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FixedPortNOR
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.CircuitFlip
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Uniform CircuitFlip control words

Four equal-width vectors are followed by two report bits. The control word chooses the
lower-cost input, breaking ties to the left, and uses its padded move to test the other
side's relay. The four result bits are ordered by side, with monitor biases first.
-/

public section

namespace Cslib.Complexity.CircuitFlip

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

private def paddedMove (inst : CircuitFlipInstance) (u : List Bool) : List Bool :=
  improve (inst, u.take inst.inputWidth) ++ u.drop inst.inputWidth

private def monitorNatural (move input relay : List Bool) : Bool :=
  !(decide (move ≠ input) && decide (move = relay))

/-- Parse four vectors of width `n`, in order `x0`, `x1`, `relay0`, `relay1`, followed by
`report0` and `report1`. Emit both monitor biases (`true` for natural), then both inner
preferences. The winner's inner preference is its report; the loser's is the negation
of the winner's report. -/
def controlWord (inst : CircuitFlipInstance) (n : ℕ) (word : List Bool) : List Bool :=
  let x0 := word.take n
  let x1 := (word.drop n).take n
  let relay0 := (word.drop (n + n)).take n
  let relay1 := (word.drop (n + n + n)).take n
  let report0 := word.getD (n + n + n + n) false
  let report1 := word.getD (n + n + n + n + 1) false
  if decide (cost inst (x0.take inst.inputWidth) ≤ cost inst (x1.take inst.inputWidth)) then
    [true, monitorNatural (paddedMove inst x0) x1 relay1, report0, !report0]
  else
    [monitorNatural (paddedMove inst x1) x0 relay0, true, !report1, report1]

/-- Read the four control bits of a packed input, in order `natural0`, `natural1`, `inner0`,
`inner1`. The comparison uses native costs and selects side zero on a tie. -/
theorem controlWord_append (inst : CircuitFlipInstance) (n : ℕ)
    (x0 x1 relay0 relay1 : List Bool) (report0 report1 : Bool)
    (hx0 : x0.length = n) (hx1 : x1.length = n)
    (hr0 : relay0.length = n) (hr1 : relay1.length = n) :
    controlWord inst n (x0 ++ x1 ++ relay0 ++ relay1 ++ [report0, report1]) =
      let move0 := improve (inst, x0.take inst.inputWidth) ++ x0.drop inst.inputWidth
      let move1 := improve (inst, x1.take inst.inputWidth) ++ x1.drop inst.inputWidth
      if decide (cost inst (x0.take inst.inputWidth) ≤ cost inst (x1.take inst.inputWidth)) then
        [true, !(decide (move0 ≠ x1) && decide (move0 = relay1)), report0, !report0]
      else
        [!(decide (move1 ≠ x0) && decide (move1 = relay0)), true, !report1, report1] := by
  let word := x0 ++ x1 ++ relay0 ++ relay1 ++ [report0, report1]
  have h0 : word = x0 ++ (x1 ++ relay0 ++ relay1 ++ [report0, report1]) := by
    simp only [word, List.append_assoc]
  have h1 : word = (x0 ++ x1) ++ (relay0 ++ relay1 ++ [report0, report1]) := by
    simp only [word, List.append_assoc]
  have h2 : word = (x0 ++ x1 ++ relay0) ++ (relay1 ++ [report0, report1]) := by
    simp only [word, List.append_assoc]
  have h01 : (x0 ++ x1).length = n + n := by
    simp only [List.length_append, hx0, hx1]
  have h012 : (x0 ++ x1 ++ relay0).length = n + n + n := by
    simp only [List.length_append, hx0, hx1, hr0]
  have h0123 : (x0 ++ x1 ++ relay0 ++ relay1).length = n + n + n + n := by
    simp only [List.length_append, hx0, hx1, hr0, hr1]
  have hx0' : word.take n = x0 := by rw [h0, List.take_left' hx0]
  have hx1' : (word.drop n).take n = x1 := by
    rw [h0, List.drop_left' hx0]
    simp only [List.append_assoc, List.take_left' hx1]
  have hr0' : (word.drop (n + n)).take n = relay0 := by
    rw [h1, List.drop_left' h01]
    simp only [List.append_assoc, List.take_left' hr0]
  have hr1' : (word.drop (n + n + n)).take n = relay1 := by
    rw [h2, List.drop_left' h012, List.take_left' hr1]
  have hb (i : ℕ) :
      word.getD (n + n + n + n + i) false = [report0, report1].getD i false := by
    have hi : (x0 ++ x1 ++ relay0 ++ relay1).length ≤ n + n + n + n + i := by
      rw [h0123]
      exact Nat.le_add_right _ _
    dsimp only [word]
    rw [List.getD_append_right _ _ _ _ hi, h0123, Nat.add_sub_cancel_left]
  change controlWord inst n word = _
  dsimp only [controlWord, paddedMove, monitorNatural]
  have hb0 : word.getD (n + n + n + n) false = report0 := hb 0
  have hb1 : word.getD (n + n + n + n + 1) false = report1 := hb 1
  rw [hx0', hx1', hr0', hr1', hb0, hb1]

private theorem controlWord_length (inst : CircuitFlipInstance) (n : ℕ) (word : List Bool) :
    (controlWord inst n word).length = 4 := by
  dsimp only [controlWord]
  split <;> rfl

private theorem controlWord_polyTime {n : CircuitFlipInstance → ℕ}
    (hn : ComputableInPolyTime n encCircuitFlip encUnary) :
    ComputableInPolyTime (fun p : CircuitFlipInstance × List Bool => controlWord p.1 (n p.1) p.2)
      (encProd encCircuitFlip encBits) encBits := by
  let encP := encProd encCircuitFlip encBits
  have hi := fst encCircuitFlip encBits
  have hw := snd encCircuitFlip encBits
  have hn := hn.comp hi
  have h2 := unary_add' hn hn
  have h3 := unary_add' h2 hn
  have h4 := unary_add' h3 hn
  have hx0 := bitsTakeWithInput hw hn
  have hx1 := bitsTakeWithInput (bitsDropWithInput hw hn) hn
  have hr0 := bitsTakeWithInput (bitsDropWithInput hw h2) hn
  have hr1 := bitsTakeWithInput (bitsDropWithInput hw h3) hn
  have hb0 := bitsGetDWithInput hw h4 false
  have hb1 := bitsGetDWithInput hw (unary_add' h4 (const 1)) false
  have horig := encCircuitFlip_inputWidth_polyTime hi
  have hcost {x : CircuitFlipInstance × List Bool → List Bool}
      (hx : ComputableInPolyTime x encP encBits) :
      ComputableInPolyTime (fun p => cost p.1 ((x p).take p.1.inputWidth)) encP encNat :=
    cost_polyTime.comp (hi.prod (bitsTakeWithInput hx horig))
  have hmove {x : CircuitFlipInstance × List Bool → List Bool}
      (hx : ComputableInPolyTime x encP encBits) :
      ComputableInPolyTime (fun p => paddedMove p.1 (x p)) encP encBits :=
    bitsAppend (improve_polyTime.comp (hi.prod (bitsTakeWithInput hx horig)))
      (bitsDropWithInput hx horig)
  have hmonitor {move input relay : CircuitFlipInstance × List Bool → List Bool}
      (hm : ComputableInPolyTime move encP encBits)
      (hx : ComputableInPolyTime input encP encBits)
      (hr : ComputableInPolyTime relay encP encBits) :
      ComputableInPolyTime (fun p => monitorNatural (move p) (input p) (relay p)) encP encBool := by
    have hne : ComputableInPolyTime (fun p => decide (move p ≠ input p)) encP encBool := by
      simpa only [ne_eq, decide_not, Function.comp_def] using bool_not.comp (decide_eq' hm hx)
    exact bool_not.comp (bool_and' hne (decide_eq' hm hr))
  exact ite' (binary_le' (hcost hx0) (hcost hx1))
    (bitsCons (const true) (bitsCons (hmonitor (hmove hx0) hx1 hr1)
      (bitsCons hb0 (bitsCons (bool_not.comp hb0) (const [])))))
    (bitsCons (hmonitor (hmove hx1) hx0 hr0) (bitsCons (const true)
      (bitsCons (bool_not.comp hb1) (bitsCons hb1 (const [])))))

/-- Uniformly build a fixed-port NOR circuit for the four preferred colors. The raw code
contains predecessor rows in execution order and output addresses in control-word order
`[natural0, natural1, inner0, inner1]`, not necessarily a fresh suffix. -/
theorem exists_uniformControlNOR {n : CircuitFlipInstance → ℕ}
    (hn : ComputableInPolyTime n encCircuitFlip encUnary) :
    ∃ (c : (inst : CircuitFlipInstance) →
        Circuit Boolean.FixedPortNOR.signature (n inst + n inst + n inst + n inst + 2 + 2) 4)
      (code : CircuitFlipInstance → List (ℕ × ℕ) × List ℕ),
      ComputableInPolyTime code encCircuitFlip
        (encProd (encList (encProd encNat encNat)) (encList encNat)) ∧
      ∀ inst,
        (c inst).code.1 = (code inst).1.map (fun r => ((), [r.1, r.2])) ∧
        (c inst).code.2 = (code inst).2 ∧
        Boolean.FixedPortNOR.primaryReads (c inst).program = List.ofFn id ∧
        Boolean.FixedPortNOR.DistinctPorts (c inst).program ∧
        ∀ x : Fin (n inst + n inst + n inst + n inst + 2) → Bool,
          List.ofFn ((c inst).eval Boolean.FixedPortNOR.interpretation
            (Boolean.FixedPortNOR.pin x)) = controlWord inst (n inst) (List.ofFn x) := by
  have hw := unary_add' (unary_add' (unary_add' (unary_add' hn hn) hn) hn) (const 2)
  obtain ⟨c, _, hc, _, heval⟩ := CircuitValue.exists_uniformCircuitFamily_exact hw (const 4)
    (controlWord_polyTime hn) (fun inst u _ => controlWord_length inst (n inst) u)
  obtain ⟨code, hcode, hnor⟩ := Boolean.FixedPortNOR.exists_uniformLowering c hw hc
  refine ⟨fun inst => Boolean.FixedPortNOR.lower (c inst), code, hcode, fun inst => ?_⟩
  obtain ⟨hrows, houtputs, hreads, hports, hword⟩ := hnor inst
  exact ⟨hrows, houtputs, hreads, hports, fun x =>
    (hword x).trans (heval inst (List.ofFn x) List.length_ofFn)⟩

private def zeroWidth : CircuitFlipInstance := ⟨0, 0, Circuit.wiring Boolean.signature Fin.elim0⟩

private example : controlWord zeroWidth 0 [false, true] = [true, true, false, true] := by
  have hmove : improve (zeroWidth, []) = [] :=
    List.length_eq_zero_iff.mp (length_improve _)
  dsimp only [controlWord, paddedMove]
  erw [hmove]
  decide

private def oneBit : CircuitFlipInstance := ⟨1, 1, Circuit.wiring Boolean.signature id⟩

private theorem oneBit_move (b : Bool) : improve (oneBit, [b]) = [false] := by
  rcases improve_spec oneBit [b] rfl with ⟨hopt, heq⟩ | ⟨i, hi, heq, hlt⟩
  · cases b
    · exact heq
    · exact False.elim ((by decide : ¬ cost oneBit [true] ≤
        cost oneBit (flipInput [true] 0)) (hopt.2 0 (by decide)))
  · have hi' : i = 0 := by
      change i < 1 at hi
      omega
    subst i
    cases b
    · exact False.elim ((by decide : ¬ cost oneBit (flipInput [false] 0) <
        cost oneBit [false]) hlt)
    · exact heq

-- On a tie the left move changes the bit and agrees with the right relay.
private example :
    controlWord oneBit 1 [true, true, true, false, false, false] =
      [true, false, false, true] := by
  dsimp only [controlWord, paddedMove]
  erw [oneBit_move true]
  decide

-- The same relay cannot trigger when the move already equals the loser's word.
private example :
    controlWord oneBit 1 [false, false, true, false, false, false] =
      [true, true, false, true] := by
  dsimp only [controlWord, paddedMove]
  erw [oneBit_move false]
  decide

-- The right winner's move preserves a dummy bit; that bit matters to the relay comparison.
private example :
    controlWord oneBit 2 [true, false, false, true, false, true, false, false, false, true] =
      [false, true, false, true] := by
  dsimp only [controlWord, paddedMove]
  erw [oneBit_move true, oneBit_move false]
  decide

private example :
    controlWord oneBit 2 [true, false, false, true, false, false, false, false, true, true] =
      [true, true, false, true] := by
  dsimp only [controlWord, paddedMove]
  erw [oneBit_move true, oneBit_move false]
  decide

end Cslib.Complexity.CircuitFlip
