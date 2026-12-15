/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RoutingValues
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Computability.Circuit.Boolean.ParallelCode
import CslibFrontier.Computability.Circuit.Boolean.Sorting.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Circuit.Boolean.Broadcast.ScanUniform

/-!
# Uniform generation of the shared value broadcast

The scan begins with a false constant. Each subsequent pair of gates checks the incoming
link and combines it with the new source bit. All value positions share the same link bus.

## Main results

* `broadcastCircuit.uniform` produces the code for the shared scan.
* `routeValuesCircuit.uniform` composes the scan with the answer selectors.

## References

* [Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction]
-/

public section

namespace Cslib.Circuits.Boolean.broadcastCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private def rowKey {n k : ℕ} (w : ℕ) (j : Fin n) (b : Fin k) :
    Fin (n * (k+1+w)) := finProdFinEquiv (j, Fin.castAdd w b.castSucc)

private def rowTag {n : ℕ} (k w : ℕ) (j : Fin n) :
    Fin (n * (k+1+w)) := finProdFinEquiv (j, Fin.castAdd w (Fin.last k))

private def rowValue {n w : ℕ} (k : ℕ) (j : Fin n) (b : Fin w) :
    Fin (n * (k+1+w)) := finProdFinEquiv (j, Fin.natAdd (k+1) b)

private theorem sources_uniform {α : Type} {enc : α ↪ List Bool} {n k w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun p => (sources (count := n p) (rowTag (k p) (w p))
      (rowValue (w := w p) (k p))).code) enc encCode := by
  let ei := Circuit.encWithFinUnary enc (fun p => w p * n p)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hsize := unary_add' (unary_add' hk (const 1)) hw
  have hsrc := unary_mul' hn hsize
  have hrow := unary_mod' hi (hn.comp hp)
  have hword := unary_div' hi (hn.comp hp)
  have offset := unary_mul' (hsize.comp hp) hrow
  unfold sources
  apply Circuit.computableInPolyTime_code_pi (unary_to_binary.comp hsrc) (unary_mul' hw hn)
  apply computableInPolyTime_code_and_toCircuit (unary_to_binary.comp (hsrc.comp hp))
  · apply computableInPolyTime_code_not_toCircuit (unary_to_binary.comp (hsrc.comp hp))
    apply computableInPolyTime_code_input_toCircuit
    simp only [rowTag, finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_last]
    exact unary_to_binary.comp (unary_add' (hk.comp hp) offset)
  · apply computableInPolyTime_code_input_toCircuit
    simp only [rowValue, finProdFinEquiv_apply_val, Fin.val_natAdd]
    exact unary_to_binary.comp (unary_add' (unary_add' (unary_add' (hk.comp hp) (const 1)) hword)
      offset)

private theorem links_uniform {α : Type} {enc : α ↪ List Bool} {n k w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun p => (adjacentEqualityCircuit (rowKey (n := n p) (k := k p)
      (w p))).code) enc encCode := by
  let ei := Circuit.encWithFinUnary enc n
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hj := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hsize := unary_add' (unary_add' hk (const 1)) hw
  have hsrc := unary_mul' hn hsize
  let prev := fun q : Σ p, Fin (n p) => (⟨q.2.val-1,by have := q.2.isLt; omega⟩ : Fin (n q.1))
  let el := Circuit.encWithFinUnary ei (fun q => k q.1)
  have hquery := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := el))
  have hbit := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := el))
  have eqs : ComputableInPolyTime (fun q : Σ p, Fin (n p) =>
      (Formula.equalBits (rowKey (w q.1) (prev q))
        (rowKey (k := k q.1) (w q.1) q.2)).toCircuit.code)
      ei encCode := by
    apply equalBits_uniform (unary_to_binary.comp (hsrc.comp hp)) (hk.comp hp)
    · simp only [rowKey, finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_castSucc, prev]
      exact unary_to_binary.comp (unary_add' hbit (unary_mul' ((hsize.comp hp).comp hquery)
        ((unary_sub' hj (const 1)).comp hquery)))
    · simp only [rowKey, finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_castSucc]
      exact unary_to_binary.comp (unary_add' hbit (unary_mul' ((hsize.comp hp).comp hquery)
        (hj.comp hquery)))
  unfold adjacentEqualityCircuit
  apply Circuit.computableInPolyTime_code_pi (unary_to_binary.comp hsrc) hn
  have heq := ite_decide (unary_lt' (const 0) hj) eqs
    (computableInPolyTime_code_const_toCircuit false (unary_to_binary.comp (hsrc.comp hp)))
  apply heq.of_enc_eq
  intro q
  split_ifs <;> rfl

private theorem out_val (n h w : ℕ) (i : Fin (n * (h + w))) : (outputWire n h w i).val =
    if i.val%(h+w) < h then i.val else n*(h+w) + (i.val/(h+w) + n*(i.val%(h+w)-h)) := by
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hd : (finProdFinEquiv (j,b)).val / (h+w) = j.val :=
    congrArg (fun u : Fin n × Fin (h+w) => u.1.val) (finProdFinEquiv.symm_apply_apply (j,b))
  have hm : (finProdFinEquiv (j,b)).val % (h+w) = b.val :=
    congrArg (fun u : Fin n × Fin (h+w) => u.2.val) (finProdFinEquiv.symm_apply_apply (j,b))
  rw [hd,hm]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) b <;>
    simp [outputWire, finProdFinEquiv_apply_val]

/-- Generate the entire broadcast stage used by batched lookup, including comparison of
neighboring keys, masking all source values, shared prefix scans and header restoration. -/
theorem uniform {α : Type} {enc : α ↪ List Bool} {n k w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun p => (broadcastCircuit Fin.castSucc (Fin.last (k p))
      (n p) (w p)).code) enc encCode := by
  have hhead := unary_add' hk (const 1)
  have hsize := unary_add' hhead hw
  have hall := unary_mul' hn hsize
  have hnb := unary_to_binary.comp hall
  unfold broadcastCircuit values
  apply Circuit.computableInPolyTime_code_comp hnb
  · apply Circuit.computableInPolyTime_code_wiring hall
    let ei := Circuit.encWithFinUnary enc (fun p => n p * (k p+1+w p))
    have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    have hm := unary_mod' hi (hsize.comp hp)
    have hd := unary_div' hi (hsize.comp hp)
    simp only [out_val]
    exact unary_to_binary.comp (ite_decide (unary_lt' hm (hhead.comp hp)) hi
      (unary_add' (hall.comp hp) (unary_add' hd (unary_mul' (hn.comp hp)
        (unary_sub' hm (hhead.comp hp))))))
  · exact Circuit.computableInPolyTime_code_append hnb (Circuit.computableInPolyTime_code_id hall)
      (Circuit.computableInPolyTime_code_comp hnb (scans_uniform hn hw)
        (Circuit.computableInPolyTime_code_append hnb (sources_uniform hn hk hw)
          (links_uniform hn hk hw)))

end Cslib.Circuits.Boolean.broadcastCircuit

namespace Cslib.Circuits.Boolean.routeValuesCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private theorem answer_uniform {α : Type} {enc : α ↪ List Bool} {n h w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => (answerWiring (n a) (h a) (w a)).code) enc encCode := by
  unfold answerWiring
  apply Circuit.computableInPolyTime_code_wiring (unary_mul' hn hw)
  let ei := Circuit.encWithFinUnary enc (fun a => n a * w a)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hm := unary_mod' hi (hw.comp hp)
  have hd := unary_div' hi (hw.comp hp)
  simp only [finProdFinEquiv_apply_val, Fin.val_natAdd]
  exact unary_to_binary.comp (unary_add' (unary_add' (hh.comp hp) hm)
    (unary_mul' ((unary_add' hh hw).comp hp) hd))

private theorem matchingSelector_val (k w : ℕ) (i : Fin (k + 1)) :
    (matchingSelector Fin.castSucc (Fin.last k) w i).val = i.val := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [matchingSelector]

/-- Generate the shared routing network from unary dimensions, including the traced sort,
the broadcast, and the inverse network on the values. -/
theorem uniform {α : Type} {enc : α ↪ List Bool} {d k w : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary)
    (hn : ComputableInPolyTime (fun a => BitonicSort.arity (d a)) enc encUnary) :
    ComputableInPolyTime (fun a => (routeValuesCircuit Fin.castSucc (Fin.last (k a)) (d a)
      (w a)).code) enc encCode := by
  have hh := unary_add' hk (const 1)
  have hr := unary_mul' hn (unary_add' hh hw)
  let ei := Circuit.encWithFinUnary enc (fun x => k x + 1)
  have hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x + 1) =>
      (matchingSelector Fin.castSucc (Fin.last (k q.1)) (w q.1) q.2).val) ei encNat := by
    simp only [matchingSelector_val]
    exact Circuit.computableInPolyTime_withFinUnary_val_binary id'
  obtain ⟨hforward, hback⟩ := bitonicSortTraceCircuit.uniform_with_inverse
    (key := fun a => matchingSelector Fin.castSucc (Fin.last (k a)) (w a))
    hn hh (unary_add' hh hw) hw hkey
  have h2 := unary_mul' (bitonicSortTraceCircuit.sortTraceSize_uniform hn) (const 2)
  unfold routeValuesCircuit
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hr) hback
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hr) _ hforward
  simp only [← parallelCode_code]
  exact computableInPolyTime_parallelCode (unary_to_binary.comp h2) (unary_to_binary.comp hr)
    (Circuit.computableInPolyTime_code_id h2)
    (Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hr)
      (answer_uniform hn hh hw) (broadcastCircuit.uniform hn hk hw))

end Cslib.Circuits.Boolean.routeValuesCircuit
