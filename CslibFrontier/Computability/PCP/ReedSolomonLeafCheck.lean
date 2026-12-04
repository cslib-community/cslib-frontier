/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.LinearAlgebra.Lagrange

/-!
# The terminal Reed–Solomon codeword check in coordinates

Given the full leaf word as ordered evaluation-point and value pairs, interpolate from
the first eighth of the pairs and check agreement at every point. This implements the membership
test in the base case of [BenSassonSudan2008], Definition 6.7, which checks the entire word when
the domain has at most 64 points. For a leaf size divisible by eight, the strict cutoff
`size / 8` corresponds to the paper's inclusive degree `size / 8 - 1`.
A multiplication table and the coordinate width are inputs to the machine.
Computing the recursive query plan and assembling the leaf word remain separate steps in #10719.
-/

public section

namespace Cslib.PCP

open BinaryField HardnessEncoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Check a list of point-value pairs against the interpolant of its first eighth.
All values are compared as fixed-width basis words. -/
def reedSolomonLeafCheck (tab : List (List (List Bool))) (w : ℕ)
    (word : List (List Bool × List Bool)) : Bool :=
  let samples := word.take (word.length / 8)
  word.all fun (point, value) => decide (interpolateVal tab w samples point = value)

/-- Over an explicit binary field of width at least two, the check decides Reed–Solomon
membership at cutoff `points.length / 8` from the distinct evaluation points and their
encoded values. An empty interpolation sample gives the zero polynomial. -/
theorem reedSolomonLeafCheck_eq_true {ι : Type*} {w : ℕ} (hw : 2 ≤ w)
    {tab : List (List (List Bool))} (htab : IsMulTable (basis (by omega : w ≠ 0)) tab)
    (α : ι ↪ BinaryField w) (v : ι → BinaryField w)
    (points : List ι) (hn : points.Nodup) (hall : ∀ i, i ∈ points) :
    let bits := equivBits (by omega : w ≠ 0)
    let rows := points.map fun i => (List.ofFn (bits (α i)), List.ofFn (bits (v i)))
    reedSolomonLeafCheck tab w rows = true ↔ v ∈ Code.reedSolomon α (points.length / 8) := by
  classical
  have hw0 : w ≠ 0 := by omega
  let bits := equivBits hw0
  let encode := bits.toEquiv.toEmbedding.trans (encBitString w)
  let decode := fieldOfBits (basis hw0)
  let row (i : ι) := (encode (α i), encode (v i))
  let nodes := points.take (points.length / 8)
  have hnodes : nodes.Nodup := hn.take
  have hsize : nodes.toFinset.card = points.length / 8 := by
    rw [List.toFinset_card_of_nodup hnodes]
    simp only [nodes, List.length_take, min_eq_left (Nat.div_le_self _ _)]
  have hdecode (x : BinaryField w) : decode (encode x) = x := by
    change fieldOfBits (basis hw0) (List.ofFn (bits x)) = x
    rw [fieldOfBits_ofFn, AddEquiv.symm_apply_apply]
  have hencode (b : List Bool) (hlen : b.length = w) : encode (decode b) = b := by
    change List.ofFn (bits (decode b)) = b
    rw [show bits (decode b) = BitString.ofList w b from
      funext fun i => equivBits_fieldOfBits hw0 b i]
    exact BitString.ofFn_ofList hlen
  let interpolant := Lagrange.interpolate nodes.toFinset α v
  have hpoint (i : ι) :
      interpolateVal tab w (nodes.map row) (row i).1 = (row i).2 ↔
        interpolant.eval (α i) = v i := by
    have hx : decode ∘ α.trans encode = α := funext fun j => hdecode (α j)
    have hy : decode ∘ (encode ∘ v) = v := funext fun j => hdecode (v j)
    have heval := fieldOfBits_interpolateVal hw htab (α.trans encode) nodes hnodes
      (encode ∘ v) (row i).1
    dsimp only at heval
    change decode (interpolateVal tab w (nodes.map row) (row i).1) =
      (Lagrange.interpolate nodes.toFinset (decode ∘ α.trans encode) (decode ∘ (encode ∘ v))).eval
        (decode (encode (α i))) at heval
    rw [hx, hy, hdecode] at heval
    constructor
    · intro h
      rw [← heval, h]
      exact hdecode _
    · intro h
      have hinv := hencode (interpolateVal tab w (nodes.map row) (row i).1)
        (by simp [interpolateVal])
      rw [heval, h] at hinv
      exact hinv.symm
  have hcheck : reedSolomonLeafCheck tab w (points.map row) = true ↔
      ∀ i, interpolant.eval (α i) = v i := by
    simp only [reedSolomonLeafCheck, List.length_map, ← List.map_take, List.all_map,
      List.all_eq_true, Function.comp_apply]
    constructor
    · intro h i
      exact (hpoint i).mp (of_decide_eq_true (h i (hall i)))
    · intro h i _
      exact decide_eq_true ((hpoint i).mpr (h i))
  change reedSolomonLeafCheck tab w (points.map row) = true ↔ _
  rw [hcheck, Code.mem_reedSolomon]
  constructor
  · intro h
    exact ⟨interpolant, hsize ▸ Lagrange.degree_interpolate_lt v α.injective.injOn, funext h⟩
  · rintro ⟨p, hp, h⟩ i
    have hinterp : p = interpolant :=
      Lagrange.eq_interpolate_of_eval_eq v α.injective.injOn (hsize.symm ▸ hp)
        (fun j _ => congrFun h j)
    exact hinterp ▸ congrFun h i

/-- The terminal check runs in polynomial time in the table, unary coordinate width,
and the framed list of pairs of raw coordinate words. -/
theorem computableInPolyTime_reedSolomonLeafCheck {γ : Type} {input : γ ↪ List Bool}
    {tab : γ → List (List (List Bool))} {w : γ → ℕ} {word : γ → List (List Bool × List Bool)}
    (htab : ComputableInPolyTime tab input encTable) (hw : ComputableInPolyTime w input encUnary)
    (hword : ComputableInPolyTime word input (encList (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => reedSolomonLeafCheck (tab x) (w x) (word x)) input encBool := by
  let encRow := encProd encBits encBits
  have hsamples := listTakeWithInput hword
    ((unary_div_const 8).comp ((length_list encRow).comp hword))
  have hin := fst input encRow
  have hpoint := (fst encBits encBits).comp (snd input encRow)
  have hvalue := (snd encBits encBits).comp (snd input encRow)
  have hinterp := computableInPolyTime_interpolateVal
    (htab.comp hin) (hw.comp hin) (hsamples.comp hin) hpoint
  exact allWith (decide_eq' hinterp hvalue) id' hword

end Cslib.PCP
