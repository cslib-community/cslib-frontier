/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Native generation of the record wiring of batched Boolean lookup

Given polynomial-time generators for the shared value router and for individual table bits,
`batchLookupCircuit.uniform_of_router` constructs the exact code of the batched lookup circuit.
The request count, value width and source count `2 ^ k` are supplied in unary. The key width
is recovered by taking the base-two logarithm of the source count.
The construction wires each request, source and padding record into the router and selects
only the requested values from its outputs.

This is an original code generation result.
-/

public section

namespace Cslib.Circuits.Boolean.batchLookupCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private def wire (n k requests sources row bit : ℕ) (T : ℕ → ℕ → Bool) : ℕ :=
  let fixed := fun b : Bool => n + if b then 1 else 0
  if row < requests then if bit < k then row * k + bit else fixed (bit == k)
  else if row - requests < sources then
    if bit < k then fixed ((row - requests).testBit bit)
    else if bit = k then n else fixed (T (row - requests) (bit - (k + 1)))
  else fixed (bit == k)

private def rowSubst {k v requests padding d : ℕ} (T : ℕ → ℕ → Bool)
    (h : requests + (2 ^ k + padding) = BitonicSort.arity d) :=
  batchOrCircuit.substitution (input := requests * k)
    (fun source => Sum.inr ∘ (BitString.equivFin k).symm source)
    (fun source (b : Fin v) => Sum.inr (T source.val b.val))
    (fun request bit => Sum.inl (finProdFinEquiv (request, bit))) h

private theorem rowSubst_num {k v requests padding d : ℕ} (T : ℕ → ℕ → Bool)
    (h : requests + (2 ^ k + padding) = BitonicSort.arity d)
    (i : Fin (BitonicSort.arity d * (k + 1 + v))) :
    ((substituteCircuit (rowSubst T h)).outputs i).toNat =
      wire (requests * k) k requests (2 ^ k) (i.val / (k + 1 + v)) (i.val % (k + 1 + v)) T := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [finProdFinEquiv_val_div, finProdFinEquiv_val_mod, toNat_outputs_substituteCircuit]
  simp only [rowSubst, batchOrCircuit.substitution, Equiv.symm_apply_apply]
  let j' := Fin.cast h.symm j
  change (batchOrCircuit.rows _ _ _ j' b).elim _ _ = wire _ _ _ _ j'.val b.val _
  clear_value j'
  refine Fin.addCases (fun q => ?_) (fun u => ?_) j'
  · refine Fin.addCases (fun a => Fin.lastCases ?_ (fun l => ?_) a) (fun l => ?_) b <;>
      simp (disch := omega) [batchOrCircuit.rows, wire, finProdFinEquiv_apply_val,
        Nat.mul_comm, Nat.add_comm]
    grind
  · refine Fin.addCases (fun s => ?_) (fun p => ?_) u
    · refine Fin.addCases (fun a => Fin.lastCases ?_ (fun l => ?_) a) (fun l => ?_) b <;>
        simp (disch := omega) [batchOrCircuit.rows, wire, BitString.equivFin_symm_apply]
      grind
    · refine Fin.addCases (fun a => Fin.lastCases ?_ (fun l => ?_) a) (fun l => ?_) b <;>
        simp (disch := omega) [batchOrCircuit.rows, wire] <;> omega

private theorem wire_uniform {α : Type} {enc : α ↪ List Bool} {n k t sources row bit : α → ℕ}
    {T : α → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hs : ComputableInPolyTime sources enc encUnary)
    (hr : ComputableInPolyTime row enc encUnary) (hb : ComputableInPolyTime bit enc encUnary)
    (hT : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => T p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun p => wire (n p) (k p) (t p) (sources p) (row p) (bit p) (T p))
      enc encUnary := by
  have hrow := unary_sub' hr ht
  have hword := unary_sub' hb (unary_add' hk (const 1))
  have hsrc := binary_testBit (unary_to_binary.comp hrow) hb
  have htab := hT.comp (((id' (encIn := enc)).prod hrow).prod hword)
  have heq := unary_beq hb hk
  have fixed {b : α → Bool} (h : ComputableInPolyTime b enc encBool) :
      ComputableInPolyTime (fun p => n p + if b p then 1 else 0) enc encUnary :=
    unary_add' hn (h.ite' (const 1) (const 0))
  unfold wire
  exact ite_decide (unary_lt' hr ht)
    (ite_decide (unary_lt' hb hk) (unary_add' (unary_mul' hr hk) hb) (fixed heq))
    (ite_decide (unary_lt' hrow hs)
      (ite_decide (unary_lt' hb hk) (fixed hsrc)
        (ite_decide (by fun_prop) hn (fixed htab))) (fixed heq))

private theorem rows_uniform {α : Type} {enc : α ↪ List Bool} {k v t pad d : α → ℕ}
    (T : α → ℕ → ℕ → Bool) (h : ∀ p, t p + (2 ^ k p + pad p) = BitonicSort.arity (d p))
    (hk : ComputableInPolyTime k enc encUnary) (hv : ComputableInPolyTime v enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hs : ComputableInPolyTime (fun p => 2 ^ k p) enc encUnary)
    (ha : ComputableInPolyTime (fun p => BitonicSort.arity (d p)) enc encUnary)
    (hT : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => T p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun p => (substituteCircuit (rowSubst (v := v p) (T p) (h p))).code)
      enc encCode := by
  have hsz := unary_add' (unary_add' hk (const 1)) hv
  have hm := unary_mul' ha hsz
  let ei := Circuit.encWithFinUnary enc (fun p => BitonicSort.arity (d p) * (k p + 1 + v p))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hz := hsz.comp hp
  apply computableInPolyTime_substituteCircuit hm
  simp only [rowSubst_num]
  apply unary_to_binary.comp
  apply wire_uniform ((unary_mul' ht hk).comp hp) (hk.comp hp) (ht.comp hp) (hs.comp hp)
    (unary_div' hi hz) (unary_mod' hi hz)
  let f := fst (encProd ei encUnary) encUnary
  have hparam := (hp.comp (fst ei encUnary)).comp f
  have hrow := (snd ei encUnary).comp f
  exact hT.comp ((hparam.prod hrow).prod (snd (encProd ei encUnary) encUnary))

private theorem outputs_uniform {α : Type} {enc : α ↪ List Bool} {k v t pad d : α → ℕ}
    (h : ∀ p, t p + (2 ^ k p + pad p) = BitonicSort.arity (d p))
    (ht : ComputableInPolyTime t enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun p => (batchOrCircuit.outputs (v := v p) (h p)).code) enc encCode := by
  have hval (p : α) (i : Fin (t p * v p)) :
      (finProdFinEquiv (batchOrCircuit.requestIndex (h p) (finProdFinEquiv.symm i).1,
        (finProdFinEquiv.symm i).2)).val = i.val := by
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp [batchOrCircuit.requestIndex, finProdFinEquiv_apply_val]
  unfold batchOrCircuit.outputs
  apply Circuit.computableInPolyTime_code_wiring (unary_mul' ht hv)
  simp only [hval]
  exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))

/-- Produce all gate codes for the existing batched lookup from the shared router,
the explicit table size and an algorithm for the actual table bits. This includes the
power-of-two padding, all source and destination tags, constants and output references. -/
theorem uniform_of_router {α : Type} {enc : α ↪ List Bool} {k v t : α → ℕ}
    (T : α → ℕ → ℕ → Bool)
    (hv : ComputableInPolyTime v enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hs : ComputableInPolyTime (fun p => 2 ^ k p) enc encUnary)
    (hT : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => T p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encUnary) encBool)
    (hrouter : ComputableInPolyTime (fun p => (routeValuesCircuit Fin.castSucc (Fin.last (k p))
      (depth (t p) (k p)) (v p)).code) enc encCode) :
    ComputableInPolyTime (fun p => (batchLookupCircuit
      (fun a (b : Fin (v p)) => T p (BitString.equivFin (k p) a).val b.val) (t p)).code)
      enc encCode := by
  have hk : ComputableInPolyTime k enc encUnary := by
    simpa only [Function.comp_def, Nat.clog_pow _ _ Nat.one_lt_two] using
      binary_clog_two.comp (unary_to_binary.comp hs)
  have hd := binary_clog_two.comp (unary_to_binary.comp (unary_add' ht hs))
  have hcap : ComputableInPolyTime (fun p => BitonicSort.arity (depth (t p) (k p)))
      enc encUnary := by
    simp only [BitonicSort.arity_eq_two_pow]
    exact binary_to_unary_bounded (binary_two_pow.comp hd)
      (unary_mul' (const 2) (unary_add' (unary_add' ht hs) (const 1)))
      (fun p => BitonicSort.arity_eq_two_pow _ ▸ batchOrCircuit.arity_depth_le (t p) (2 ^ k p))
  have hpad := fun p => add_padding_eq_arity (t p) (k p)
  have hfeed := rows_uniform T hpad hk hv ht hs hcap hT
  have hn := unary_to_binary.comp (unary_mul' ht hk)
  simp only [batchLookupCircuit, withPadding, batchOrCircuit.withPadding, Equiv.apply_symm_apply]
  exact Circuit.computableInPolyTime_code_comp hn (outputs_uniform hpad ht hv)
    (Circuit.computableInPolyTime_code_comp hn hrouter hfeed)

end Cslib.Circuits.Boolean.batchLookupCircuit
