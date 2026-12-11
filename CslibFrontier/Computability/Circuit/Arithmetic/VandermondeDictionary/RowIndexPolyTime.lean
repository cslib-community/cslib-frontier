/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.RowIndex
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial time for integer-budget row indices

For the packed-row indexing algorithm of [OpenAI2026HamiltonianPermanent, Theorem 11.2],
the costs and the remaining budget are unary. The suffix counts and the selected rank are
binary. The packing theorem, the order theorem, the ranking-time bound, and the
retained-index application remain part of #8623.

## Main results

* `Cslib.PartyTensor.RowIndex.count_polyTime`: polynomial-time counting with unary budget and
  costs and a binary suffix count.
* `Cslib.PartyTensor.RowIndex.unrank_polyTime`: polynomial-time unranking with unary budget
  and costs, a binary rank, and a raw bit-string output.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor.RowIndex

open Turing.MultiTapeTM ComputableInPolyTime

private theorem update_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => update p.1.1 p.2 p.1.2)
      (encProd (encProd encUnary (encList encNat)) encUnary) (encList encNat) := by
  unfold update
  polytime

private theorem length_enc_table (A : ℕ) (cs : List ℕ) :
    (encList encNat (table A cs)).length ≤ (A + 1) * (2 * (cs.length + 1) + 1) := by
  have h := length_encList_le encNat (table A cs) (b := cs.length + 1) (fun n hn => by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hn
    apply length_encNat_le_of_le_two_pow
    rw [← he, ← List.getD_eq_getElem _ 0 hi]
    exact table_entry_le cs A i)
  simpa only [length_table] using h

/-- The suffix-count table is polynomial-time in the unary budget and list of costs. -/
private theorem table_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => table p.1 p.2)
      (encProd encUnary (encList encUnary)) (encList encNat) := by
  let encIn := encProd encUnary (encList encUnary)
  let B (p : ℕ × List ℕ) := ((encIn p).length + 1) * (2 * ((encIn p).length + 1) + 1)
  have h := foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encList encNat)
    (encP := encUnary) (encIn := encIn) (par := Prod.fst) (list := fun p => p.2.reverse)
    (init := fun p => List.replicate (p.1 + 1) 1) (step := fun a t c => update a c t)
    (by polytime) (by polytime) (by polytime) update_polyTime (B := B) (by growth_poly)
    (fun p i _ => ?_)
  · convert h using 1
    funext p
    simp [table, List.foldl_reverse]
  · let cs := (p.2.reverse.take i).reverse
    have hf : (p.2.reverse.take i).foldl (fun t c => update p.1 c t) (List.replicate (p.1 + 1) 1) =
        table p.1 cs := by simp [cs, table, List.foldr_reverse]
    rw [hf]
    refine (length_enc_table p.1 cs).trans (Nat.mul_le_mul ?_ ?_)
    · enc_len [encIn]
    · have hcs : cs.length ≤ p.2.length := by simp [cs]
      have hlen := length_le_length_encList encUnary p.2
      enc_len [encIn]

/-- The suffix count takes polynomial time with unary budget and costs and a binary result. -/
theorem count_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => count p.2 p.1)
      (encProd encUnary (encList encUnary)) encNat := by
  exact listGetDWithInput table_polyTime (fst _ _) 0

private def suffixes (cs : List ℕ) : List (List ℕ) :=
  (List.range cs.length).map fun i => cs.drop i

private theorem suffixes_cons (c : ℕ) (cs : List ℕ) :
    suffixes (c :: cs) = (c :: cs) :: suffixes cs := by
  simp [suffixes, List.range_succ_eq_map, Function.comp_def]

/-- Running state of the row-mask unranking fold: remaining budget, rank, and emitted bits. -/
private structure DecodeState where
  /-- Remaining unary budget `a`. -/
  budget : ℕ
  /-- Remaining binary rank `k`. -/
  rank : ℕ
  /-- Output bit prefix emitted so far. -/
  output : List Bool

/-- Purely private flat right-nested encoding of `DecodeState`: framed unary `budget`, framed
binary `rank`, then `encBits` `output`. -/
private enc_structure encDecodeState : DecodeState where
  budget : encUnary,
  rank : encNat,
  output : encBits

private def decodeStep (state : DecodeState) (costs : List ℕ) : DecodeState :=
  let z := count costs.tail state.budget
  if state.rank < z then { state with output := state.output ++ [false] }
    else ⟨state.budget - costs.headD 0, state.rank - z, state.output ++ [true]⟩

private theorem fold_decode (cs : List ℕ) (a k : ℕ) (output : List Bool) :
    ((suffixes cs).foldl decodeStep ⟨a, k, output⟩).output = output ++ unrank cs a k := by
  induction cs generalizing a k output with
  | nil => simp [suffixes, unrank]
  | cons c cs ih =>
    rw [suffixes_cons, List.foldl_cons]
    by_cases h : k < count cs a <;> simp [decodeStep, h, unrank, ih]

private theorem decodeStep_polyTime :
    ComputableInPolyTime (fun p : DecodeState × List ℕ => decodeStep p.1 p.2)
      (encProd encDecodeState (encList encUnary)) encDecodeState := by
  have hcount : ComputableInPolyTime (fun p : DecodeState × List ℕ => count p.2.tail p.1.budget)
      (encProd encDecodeState (encList encUnary)) encNat :=
    count_polyTime.comp (g := fun p : DecodeState × List ℕ => (p.1.budget, p.2.tail))
      (by polytime)
  polytime [decodeStep]

/-- With costs and capacity in unary and rank in binary, the row-mask decoder `unrank` runs
in polynomial time on a multitape Turing machine. Its output is the raw bit string. -/
theorem unrank_polyTime :
    ComputableInPolyTime (fun ((a, k), costs) => unrank costs a k)
      (encProd (encProd encUnary encNat) (encList encUnary)) encBits := by
  let encIn := encProd (encProd encUnary encNat) (encList encUnary)
  let step := decodeStep
  have h := foldl_of_bounded_growth (encA := encList encUnary) (encL := encList (encList encUnary))
    (encB := encDecodeState) (encIn := encIn) (list := fun p => suffixes p.2)
    (init := fun p => ⟨p.1.1, p.1.2, []⟩)
    (step := step) (by polytime [suffixes]) (by polytime) decodeStep_polyTime
    (growth := 1) (fun state costs => ?_)
  · have ho := encDecodeState_output_polyTime h
    refine ho.of_enc_eq fun p => ?_
    obtain ⟨⟨a, k⟩, cs⟩ := p
    simp only [step, fold_decode, List.nil_append]
  · obtain ⟨a, k, out⟩ := state
    have hk := length_encNat_mono (Nat.sub_le k (count costs.tail a))
    have ha := Nat.sub_le a (costs.headD 0)
    simp only [step, decodeStep]
    split <;> enc_len [encDecodeState_apply, encDecodeStateFields]

end Cslib.PartyTensor.RowIndex
