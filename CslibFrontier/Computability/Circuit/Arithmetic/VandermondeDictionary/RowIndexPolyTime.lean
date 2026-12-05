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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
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
  apply mapWithInput (encA := encUnary)
  · fun_prop
  · apply binary_add'
    · apply listGetDWithInput <;> fun_prop
    · let encIn := encProd (encProd (encProd encUnary (encList encNat)) encUnary) encUnary
      have hc : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × ℕ) × ℕ =>
          decide (p.1.2 ≤ p.2)) encIn encBool := unary_le' (by fun_prop) (by fun_prop)
      simpa only [decide_eq_true_eq] using hc.ite
        (listGetDWithInput (by fun_prop : ComputableInPolyTime
          (fun p : ((ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2) encIn (encList encNat))
          (unary_sub' (by fun_prop : ComputableInPolyTime Prod.snd encIn encUnary)
            (by fun_prop : ComputableInPolyTime (fun p => p.1.2) encIn encUnary)) 0) (const 0)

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
    (fst _ _) ((listReverse encUnary).comp (snd _ _))
    (replicate (unary_succ.comp (fst _ _)) (const _)) update_polyTime (B := B)
    ((PolyBounded.self.add (.const 1)).mul
      (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add (.const 1)))
    (fun p i _ => ?_)
  · convert h using 1
    funext p
    simp [table, List.foldl_reverse]
  · let cs := (p.2.reverse.take i).reverse
    have hf : (p.2.reverse.take i).foldl (fun t c => update p.1 c t) (List.replicate (p.1 + 1) 1) =
        table p.1 cs := by simp [cs, table, List.foldr_reverse]
    rw [hf]
    refine (length_enc_table p.1 cs).trans (Nat.mul_le_mul ?_ ?_)
    · simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]
      omega
    · have hcs : cs.length ≤ p.2.length := by simp [cs]
      have hlen := length_le_length_encList encUnary p.2
      simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]
      omega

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

private abbrev DecodeState := (ℕ × ℕ) × List Bool

private def decodeStep (state : DecodeState) (costs : List ℕ) : DecodeState :=
  let ((a, k), output) := state
  let z := count costs.tail a
  if k < z then ((a, k), output ++ [false])
    else ((a - costs.headD 0, k - z), output ++ [true])

private theorem fold_decode (cs : List ℕ) (a k : ℕ) (output : List Bool) :
    ((suffixes cs).foldl decodeStep ((a, k), output)).2 = output ++ unrank cs a k := by
  induction cs generalizing a k output with
  | nil => simp [suffixes, unrank]
  | cons c cs ih =>
    rw [suffixes_cons, List.foldl_cons]
    by_cases h : k < count cs a <;> simp [decodeStep, h, unrank, ih]

/-- Frame the remaining unary budget and binary rank, followed by the output bits. -/
private abbrev encState := encProd (encProd encUnary encNat) encBits
/-- Frame the decoder state, followed by the list of remaining unary costs. -/
private abbrev encStep := encProd encState (encList encUnary)

private theorem decodeStep_polyTime :
    ComputableInPolyTime (fun p : DecodeState × List ℕ => decodeStep p.1 p.2) encStep encState := by
  let st := fst encState (encList encUnary)
  let costs := snd encState (encList encUnary)
  let a := st.fst'.fst'
  let k := st.fst'.snd'
  let out := st.snd'
  have z := count_polyTime.comp (a.prod ((tail (encA := encUnary)).comp costs))
  have test := binary_lt' k z
  have hfalse := (a.prod k).prod (bitsAppend out (const [false]))
  have htrue := ((unary_sub' a ((headD (encA := encUnary) 0).comp costs)).prod
    (binary_sub' k z)).prod (bitsAppend out (const [true]))
  simpa only [decodeStep, Function.comp_apply, decide_eq_true_eq] using test.ite hfalse htrue

/-- With costs and capacity in unary and rank in binary, the row-mask decoder `unrank` runs
in polynomial time on a multitape Turing machine. Its output is the raw bit string. -/
theorem unrank_polyTime :
    ComputableInPolyTime (fun ((a, k), costs) => unrank costs a k)
      (encProd (encProd encUnary encNat) (encList encUnary)) encBits := by
  let encIn := encProd (encProd encUnary encNat) (encList encUnary)
  let step := decodeStep
  have hsuffix : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => suffixes p.2)
      encIn (encList (encList encUnary)) := by
    unfold suffixes
    apply mapWithInput (encA := encUnary)
    · fun_prop
    · apply listDropWithInput <;> fun_prop
  have h := foldl_of_bounded_growth (encA := encList encUnary) (encL := encList (encList encUnary))
    (encB := encState) (encIn := encIn) (init := fun p => (p.1, [])) (step := step) hsuffix
    ((fst (encProd encUnary encNat) (encList encUnary)).prod (const [])) decodeStep_polyTime
    (growth := 1) (fun state costs => ?_)
  · have ho := (snd (encProd encUnary encNat) encBits).comp h
    refine ho.of_enc_eq fun p => ?_
    obtain ⟨⟨a, k⟩, cs⟩ := p
    simp only [Function.comp_apply, step, fold_decode, List.nil_append]
  · obtain ⟨⟨a, k⟩, out⟩ := state
    have hk := length_encNat_mono (Nat.sub_le k (count costs.tail a))
    have ha := Nat.sub_le a (costs.headD 0)
    simp only [step, decodeStep, encState, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate]
    split <;> simp only [List.length_append, List.length_singleton] <;> omega

end Cslib.PartyTensor.RowIndex
