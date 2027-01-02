/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Twin
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Printing unbounded fan-in circuits on literals

The twin construction of [Arora and Barak, Exercise 13.1][AroraBarak07] pushes negations to the
inputs. To print `twinCircuit`, replace each gate by two consecutive gates and redirect each
output to its positive rail. The printer needs the input count to distinguish inputs from gates,
but never enumerates the inputs, so a binary count suffices.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.computableCircuitCode_twinCircuit`: the twin construction
  preserves polynomial-time generation of the complete circuit code.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM ComputableInPolyTime

private def twinWireCode (n : ℕ) (b : Bool) (w : ℕ) : ℕ :=
  if w < n then if b then w else n + w
  else 2 * w + if b then 0 else 1

private theorem toNat_twinWire {n g : ℕ} (b : Bool) (w : Wire n g) :
    (twinWire b w).toNat = twinWireCode n b w.toNat := by
  cases w with
  | input i => cases b <;> simp [twinWire, twinWireCode, i.isLt, Nat.add_comm]
  | gate j => simp [twinWire, twinWireCode]; omega

private def twinRows (n : ℕ) (g : Op × List ℕ) : List (Op × List ℕ) :=
  let pos := g.2.map (twinWireCode n true)
  let neg := g.2.map (twinWireCode n false)
  if g.1 = .not then [(.or 1, neg), (.or 1, pos)]
  else
    let dual := if g.1 = .and g.2.length then Op.or g.2.length else Op.and g.2.length
    [(g.1, pos), (dual, neg)]

private theorem twinRows_code {n g : ℕ} (l : Line signature n g) :
    twinRows n l.code =
      [(twinLine true l).code, ((twinLine false l).mapWires Wire.castSucc).code] := by
  obtain ⟨_ | k | k, ws⟩ := l <;>
    simp [twinRows, twinLine, Line.code, Line.mapWires, List.map_ofFn, Function.comp_def,
      toNat_twinWire]

private theorem code_twinProgram {n g : ℕ} (p : Program signature n g) :
    (twinProgram p).code = p.code.flatMap (twinRows n) := by
  induction p with
  | empty => rfl
  | gate p l ih => simp [twinProgram_gate, ih, twinRows_code]

private theorem code_twinCircuit {n m : ℕ} (C : Circuit signature n m) :
    (twinCircuit C).code = (C.code.1.flatMap (twinRows n), C.code.2.map (twinWireCode n true)) := by
  simp only [twinCircuit, Circuit.code, code_twinProgram, List.map_ofFn, Function.comp_def,
    toNat_twinWire]

private theorem computableInPolyTime_twinWireCode (b : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => twinWireCode p.1 b p.2)
      (encProd encNat encNat) encNat := by
  fun_prop [twinWireCode]

private theorem computableInPolyTime_twinRows :
    ComputableInPolyTime (fun p : ℕ × (Op × List ℕ) => twinRows p.1 p.2)
      (encProd encNat (Circuit.encGate encOp)) (encList (Circuit.encGate encOp)) := by
  have hn := fst encNat (Circuit.encGate encOp)
  have hg := snd encNat (Circuit.encGate encOp)
  have hw (b) := mapWith (computableInPolyTime_twinWireCode b) hn hg.snd'
  have ha := computableInPolyTime_and.comp' hg.snd'.length_list'
  have ho := computableInPolyTime_or.comp' hg.snd'.length_list'
  have hd := ite_decide (hg.fst'.decide_eq' ha) ho ha
  have hor (b) := (const (encOut := encOp) (Op.or 1)).prod (hw b)
  exact ite_decide (hg.fst'.decide_eq' (const Op.not))
    ((hor false).cons' ((hor true).cons' (const [])))
    ((hg.fst'.prod (hw true)).cons' ((hd.prod (hw false)).cons' (const [])))

/-- Given polynomial-time printers for the binary input count and the original circuit code,
print the twin circuit code, including every output in its original order. -/
@[fun_prop]
theorem computableCircuitCode_twinCircuit {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ}
    {C : (a : α) → Circuit signature (n a) (m a)}
    (hn : ComputableInPolyTime n enc encNat)
    (hC : Circuit.ComputableCircuitCode C enc encOp) :
    Circuit.ComputableCircuitCode (fun a => twinCircuit (C a)) enc encOp := by
  apply Circuit.computableCircuitCode_of_computableInPolyTime
  simp only [code_twinCircuit]
  have hc := hC.computableInPolyTime
  exact (flatMapWith computableInPolyTime_twinRows hn hc.fst').prod
    (mapWith (computableInPolyTime_twinWireCode true) hn hc.snd')

end Cslib.Circuits.Boolean.Unbounded
