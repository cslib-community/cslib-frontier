/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Foundations.Data.Fin.Prod
public import CslibFrontier.Computability.Circuit.Boolean.SortingTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Native generation of forward and inverse bitonic layers

The forward layer pairs records across the two halves and retains both polarities of every
comparison flag. The inverse layer uses those saved controls to switch new payloads.

## References

* [Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.Circuits.Boolean.bitonicSortTraceCircuit

open Turing.MultiTapeTM ComputableInPolyTime compareSwapCircuit bitonicLayerCircuit

private theorem swap_val (r : ℕ) (j : Fin (r + r)) :
    (swapInput r j).val = if j.val < r then r + j.val else j.val-r := by
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j <;>
    simp [swapInput, -Fin.natAdd_eq_addNat]

/-- Generate one shared-control switch for two supplied records. -/
theorem switch_uniform {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (switch (r x)).code) enc encCode := by
  have hd := unary_add' hr hr
  have hn := unary_to_binary.comp (unary_add' (const 2) hd)
  let ei := Circuit.encWithFinUnary enc (fun x => r x + r x)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hh := hr.comp hp
  have hs := ite_decide (unary_lt' hi hh) (unary_add' hh hi) (unary_sub' hi hh)
  unfold switch
  apply Circuit.computableInPolyTime_code_pi hn hd
  unfold selectBit
  apply computableInPolyTime_code_or_toCircuit (hn.comp hp)
  · apply computableInPolyTime_code_and_toCircuit (hn.comp hp)
    · exact computableInPolyTime_code_input_toCircuit (const 0)
    · apply computableInPolyTime_code_input_toCircuit
      simp only [Fin.val_natAdd, swap_val]
      exact unary_to_binary.comp (unary_add' (const 2) hs)
  · exact computableInPolyTime_code_and_toCircuit (hn.comp hp)
      (computableInPolyTime_code_input_toCircuit (const 1))
      (computableInPolyTime_code_input_toCircuit
        (unary_to_binary.comp (unary_add' (const 2) hi)))

/-- Generate both saved controls and all switched record bits from the comparison flag. -/
private theorem record_uniform {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    {flag : (x : α) → Circuit signature (r x + r x) 1}
    (hr : ComputableInPolyTime r enc encUnary)
    (hf : ComputableInPolyTime (fun x => (flag x).code) enc encCode) :
    ComputableInPolyTime (fun x => (record (flag x)).code) enc encCode := by
  have hd := unary_add' hr hr
  have hn := unary_to_binary.comp hd
  have hs := unary_to_binary.comp (unary_add' (const 2) hd)
  unfold record
  apply Circuit.computableInPolyTime_code_comp hn
  · apply Circuit.computableInPolyTime_code_append hs _ (switch_uniform hr)
    apply Circuit.computableInPolyTime_code_wiring (const 2)
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  · exact Circuit.computableInPolyTime_code_append hn
      (Circuit.computableInPolyTime_code_comp hn (const flagPair.code) hf)
      (Circuit.computableInPolyTime_code_id hd)

private theorem flip_val (r : ℕ) (i : Fin (2 + (r + r))) :
    ((Fin.addCases (motive := fun _ : Fin (2 + (r + r)) => Fin (2 + (r + r)))
      (Fin.castAdd (r + r) ∘ Fin.rev)
      (Fin.natAdd 2 ∘ swapInput r)) i : Fin (2 + (r + r))).val =
      if i.val < 2 then 1-i.val else if i.val-2 < r then 2 + (r + (i.val-2))
      else 2 + ((i.val-2)-r) := by
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i
  · fin_cases lo <;> rfl
  · have h : ¬ 2 + hi.val ≤ 1 := by omega
    by_cases he : hi.val < r <;> simp [swap_val, Function.comp_def, h, he]

/-- Generate the ascending or descending pair, including its paired control bits. -/
theorem pair_uniform {α : Type} {enc : α ↪ List Bool} {r : α → ℕ} (up : Bool)
    {flag : (x : α) → Circuit signature (r x + r x) 1}
    (hr : ComputableInPolyTime r enc encUnary)
    (hf : ComputableInPolyTime (fun x => (flag x).code) enc encCode) :
    ComputableInPolyTime (fun x => (pair (flag x) up).code) enc encCode := by
  cases up
  · unfold pair
    simp only [Bool.false_eq_true, ite_false]
    have hd := unary_add' hr hr
    have hn := unary_add' (const 2) hd
    apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hd) _ (record_uniform hr hf)
    apply Circuit.computableInPolyTime_code_wiring hn
    let ei := Circuit.encWithFinUnary enc (fun x => 2 + (r x + r x))
    have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    have h := hr.comp hp
    have j := unary_sub' hi (const 2)
    simp only [flip_val]
    exact unary_to_binary.comp (ite_decide (unary_lt' hi (const 2)) (unary_sub' (const 1) hi)
      (ite_decide (unary_lt' j h) (unary_add' (const 2) (unary_add' h j))
        (unary_add' (const 2) (unary_sub' j h))))
  · exact record_uniform hr hf

private theorem gather_val (n r : ℕ) (i : Fin (n * (r + r))) :
    (gather n r i).val = if i.val%(r + r) < r then i.val%(r + r) + r*(i.val/(r + r))
      else (i.val%(r + r)-r) + r*(n+i.val/(r + r)) := by
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hd := finProdFinEquiv_val_div (j, b)
  have hm := finProdFinEquiv_val_mod (j, b)
  rw [hd,hm]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) b <;>
    simp [gather, pairInput, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

/-- Generate all physical references that gather corresponding records from the two halves. -/
private theorem gather_uniform {α : Type} {enc : α ↪ List Bool} {n r : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (Circuit.wiring signature (gather (n x) (r x))).code)
      enc encCode := by
  have hd := unary_add' hr hr
  apply Circuit.computableInPolyTime_code_wiring (unary_mul' hn hd)
  let ei := Circuit.encWithFinUnary enc (fun x => n x * (r x + r x))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have m := unary_mod' hi (hd.comp hp)
  have d := unary_div' hi (hd.comp hp)
  have h := hr.comp hp
  simp only [gather_val]
  exact unary_to_binary.comp (ite_decide (unary_lt' m h) (unary_add' m (unary_mul' h d))
    (unary_add' (unary_sub' m h) (unary_mul' h (unary_add' (hn.comp hp) d))))

/-- Wire index for a control or payload bit in the forward layer. -/
theorem scatterTrace_val (n r : ℕ) (i : Fin (n * 2 + (n + n) * r)) :
    (Fin.addCases (motive := fun _ => Fin (n * (2 + (r + r))))
      (fun j => let p := finProdFinEquiv.symm j
        finProdFinEquiv (p.1, Fin.castAdd (r + r) p.2))
      (fun j => let p := finProdFinEquiv.symm j
        Fin.addCases
          (fun a => finProdFinEquiv (a, Fin.natAdd 2 (Fin.castAdd r p.2)))
          (fun a => finProdFinEquiv (a, Fin.natAdd 2 (Fin.natAdd r p.2))) p.1) i).val =
    if i.val < n * 2 then i.val % 2 + (2 + (r + r)) * (i.val / 2)
    else
      let j := (i.val - n * 2) / r
      let b := (i.val - n * 2) % r
      if j < n then 2 + b + (2 + (r + r)) * j
      else 2 + (r + b) + (2 + (r + r)) * (j - n) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [finProdFinEquiv_apply_val, j.isLt, -Fin.natAdd_eq_addNat]
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hd := finProdFinEquiv_val_div (a, b)
    have hm := finProdFinEquiv_val_mod (a, b)
    simp only [Fin.addCases_right, Fin.val_natAdd, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ite_false, Nat.add_sub_cancel_left, hd, hm, Equiv.symm_apply_apply]
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) a <;>
      simp [finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

/-- Generate the existing traced layer code from unary block dimensions and the key wires. -/
theorem layer_uniform {α : Type} {enc : α ↪ List Bool} {n r k : α → ℕ}
    {key : (x : α) → Fin (k x) → Fin (r x)} (up : Bool)
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x) => (key q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun x => (layer (key x) (n x) up).code) enc encCode := by
  let ekey := Circuit.encWithFinUnary enc k
  have hp : ComputableInPolyTime (fun q : Σ x, Fin (k x) => q.1) ekey enc :=
    Circuit.computableInPolyTime_withFinUnary_fst id'
  have hd := unary_add' hr hr
  have hr' := unary_to_binary.comp (hr.comp hp)
  have hf := lexLt_uniform (l := fun x => Fin.natAdd (r x) ∘ key x)
    (r := fun x => Fin.castAdd (r x) ∘ key x) (unary_to_binary.comp hd) hk (binary_add' hr'
    hkey) hkey
  have hi := unary_to_binary.comp (unary_mul' (unary_add' hn hn) hr)
  unfold layer
  apply Circuit.computableInPolyTime_code_comp hi
  · have hw := unary_add' (unary_mul' hn (const 2)) (unary_mul' (unary_add' hn hn) hr)
    apply Circuit.computableInPolyTime_code_wiring hw
    let ei := Circuit.encWithFinUnary enc (fun x => n x * 2 + (n x + n x) * r x)
    have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    have h := hn.comp hx
    have w := hr.comp hx
    have t := unary_mul' h (const 2)
    have s := unary_add' (const 2) (hd.comp hx)
    have j := unary_div' (unary_sub' i t) w
    have b := unary_mod' (unary_sub' i t) w
    simp only [scatterTrace_val]
    exact unary_to_binary.comp (ite_decide (unary_lt' i t)
      (unary_add' (unary_mod' i (const 2)) (unary_mul' s (unary_div' i (const 2))))
      (ite_decide (unary_lt' j h)
        (unary_add' (unary_add' (const 2) b) (unary_mul' s j))
        (unary_add' (unary_add' (const 2) (unary_add' w b))
          (unary_mul' s (unary_sub' j h)))))
  · exact Circuit.computableInPolyTime_code_comp hi
      (Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp hd) hn
        (pair_uniform up hr hf)) (gather_uniform hn hr)

/-- Payload wire index in the inverse permutation. -/
theorem scatter_val (n r : ℕ) (i : Fin ((n + n) * r)) :
    (scatter n r i).val =
      if i.val / r < n then i.val % r + (r + r) * (i.val / r)
      else r + i.val % r + (r + r) * (i.val / r - n) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hd := finProdFinEquiv_val_div (j, b)
  have hm := finProdFinEquiv_val_mod (j, b)
  rw [hd, hm]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j <;>
    simp [scatter, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

private theorem gatherTrace_val (n r : ℕ) (i : Fin (n * (2 + (r + r)))) :
    ((let jb := finProdFinEquiv.symm i
      Fin.addCases
        (fun bit => Fin.castAdd ((n + n) * r) (finProdFinEquiv (jb.1, bit)))
        (Fin.addCases
          (fun bit => Fin.natAdd (n * 2) (finProdFinEquiv (Fin.castAdd n jb.1, bit)))
          (fun bit => Fin.natAdd (n * 2) (finProdFinEquiv (Fin.natAdd n jb.1, bit)))) jb.2) :
      Fin (n * 2 + (n + n) * r)).val =
    let j := i.val / (2 + (r + r))
    let b := i.val % (2 + (r + r))
    if b < 2 then b + 2 * j
    else if b - 2 < r then n * 2 + (b - 2 + r * j)
    else n * 2 + (b - 2 - r + r * (n + j)) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hd := finProdFinEquiv_val_div (j, b)
  have hm := finProdFinEquiv_val_mod (j, b)
  simp only [Equiv.symm_apply_apply, hd, hm]
  refine Fin.addCases (fun lo => ?_) (Fin.addCases (fun l => ?_) (fun h => ?_)) b
  · simp [finProdFinEquiv_apply_val, lo.isLt, -Fin.natAdd_eq_addNat]
  · simp [finProdFinEquiv_apply_val, l.isLt, -Fin.natAdd_eq_addNat]; omega
  · simp [finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]; omega

/-- Generate the existing reverse comparison layer with its saved controls as inputs. -/
theorem unlayer_uniform {α : Type} {enc : α ↪ List Bool} {n r : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (unlayer (n x) (r x)).code) enc encCode := by
  let hrows := unary_mul' (unary_add' hn hn) hr
  have hd := unary_add' (const 2) (unary_add' hr hr)
  have ht := unary_mul' hn (const 2)
  have hi := unary_to_binary.comp (unary_add' ht hrows)
  unfold unlayer
  apply Circuit.computableInPolyTime_code_comp hi
  · apply Circuit.computableInPolyTime_code_wiring hrows
    let ei := Circuit.encWithFinUnary enc (fun x => (n x + n x) * r x)
    have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    have w := hr.comp hx
    have n' := hn.comp hx
    have j := unary_div' i w
    have b := unary_mod' i w
    have s := unary_add' w w
    simp only [scatter_val]
    exact unary_to_binary.comp (ite_decide (unary_lt' j n')
      (unary_add' b (unary_mul' s j))
      (unary_add' (unary_add' w b) (unary_mul' s (unary_sub' j n'))))
  · apply Circuit.computableInPolyTime_code_comp hi
      (Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp hd) hn (switch_uniform hr))
    apply Circuit.computableInPolyTime_code_wiring (unary_mul' hn hd)
    let ei := Circuit.encWithFinUnary enc (fun x => n x * (2 + (r x + r x)))
    have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    have s := hd.comp hx
    have j := unary_div' i s
    have b := unary_mod' i s
    have v := unary_sub' b (const 2)
    have w := hr.comp hx
    have h := ht.comp hx
    simp only [gatherTrace_val]
    exact unary_to_binary.comp (ite_decide (unary_lt' b (const 2))
      (unary_add' b (unary_mul' (const 2) j))
      (ite_decide (unary_lt' v w) (unary_add' h (unary_add' v (unary_mul' w j)))
        (unary_add' h (unary_add' (unary_sub' v w) (unary_mul' w (unary_add' (hn.comp hx) j))))))

end Cslib.Circuits.Boolean.bitonicSortTraceCircuit
