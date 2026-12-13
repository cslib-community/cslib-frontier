/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Circuit.Boolean.ParallelCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Native code composition for recursive bitonic stages

A split into halves and a sequential stage each wire the saved controls and records using their
flat offsets. These certificates build the exact codes of the forward and reverse combinators.
-/

public section

namespace Cslib.Circuits.Boolean.bitonicSortTraceCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private theorem blockLeft_val {a b r : ℕ} (j : Fin a) (bit : Fin r) :
    (finProdFinEquiv (Fin.castAdd b j, bit)).val = (finProdFinEquiv (j, bit)).val := rfl

private theorem blockRight_val {a b r : ℕ} (j : Fin b) (bit : Fin r) :
    (finProdFinEquiv (Fin.natAdd a j, bit)).val = a * r + (finProdFinEquiv (j, bit)).val := by
  simp only [finProdFinEquiv_apply_val, Fin.val_natAdd]
  rw [Nat.mul_add, Nat.mul_comm r a]
  omega

private theorem firstHalf_val (n r : ℕ) (i : Fin (n * r)) :
    (bitonicMergeCircuit.firstHalf n r i).val = i.val := by
  obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [bitonicMergeCircuit.firstHalf, Equiv.symm_apply_apply, blockLeft_val]

private theorem secondHalf_val (n r : ℕ) (i : Fin (n * r)) :
    (bitonicMergeCircuit.secondHalf n r i).val = n * r + i.val := by
  obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [bitonicMergeCircuit.secondHalf, Equiv.symm_apply_apply, blockRight_val]

private theorem collect_val (a b n m r : ℕ)
    (i : Fin ((a + b) * 2 + (n + m) * r)) :
    ((let src := ((layout a n r).sumCongr (layout b m r)).trans finSumFinEquiv
     let dst := (((finSumFinEquiv.prodCongr (Equiv.refl _)).sumCongr
        (finSumFinEquiv.prodCongr (Equiv.refl _))).trans (layout (a + b) (n + m) r))
     let perm := (((Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)).sumCongr
        (Equiv.sumProdDistrib (Fin n) (Fin m) (Fin r))).trans (Equiv.sumSumSumComm _ _ _ _))
     src (perm (dst.symm i))) : Fin ((a * 2 + n * r) + (b * 2 + m * r))).val =
      if i.val < (a + b) * 2 then
        if i.val < a * 2 then i.val else a * 2 + n * r + (i.val - a * 2)
      else
        let j := i.val - (a + b) * 2
        if j < n * r then a * 2 + j else (a * 2 + n * r) + b * 2 + (j - n * r) := by
  refine Fin.addCases (fun v => ?_) (fun v => ?_) i
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
    · have hl : bit.val + 2 * lo.val < a * 2 := by omega
      have hs : bit.val + 2 * lo.val < (a + b) * 2 := by omega
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, hl, hs]
    · have h : bit.val + 2 * (a + hi.val) < (a + b) * 2 := by omega
      have hl : ¬bit.val + 2 * (a + hi.val) < a * 2 := by omega
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, h, hl]; omega
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
    · have h := (finProdFinEquiv (lo, bit)).isLt
      simp only [finProdFinEquiv_apply_val] at h
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, h]
    · have h : ¬bit.val + (n * r + r * hi.val) < n * r := by omega
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, h, Nat.mul_add, Nat.mul_comm r n]; omega

private theorem collect_uniform {α : Type} {enc : α ↪ List Bool} {input a b n m r : α → ℕ}
    {left : (x : α) → Circuit signature (input x) (a x * 2 + n x * r x)}
    {right : (x : α) → Circuit signature (input x) (b x * 2 + m x * r x)}
    (hi : ComputableInPolyTime input enc encNat)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hl : ComputableInPolyTime (fun x => (left x).code) enc encCode)
    (hh : ComputableInPolyTime (fun x => (right x).code) enc encCode) :
    ComputableInPolyTime (fun x => (collect (left x) (right x)).code) enc encCode := by
  have ht := unary_mul' (unary_add' ha hb) (const 2)
  have hrows := unary_mul' (unary_add' hn hm) hr
  unfold collect Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_comp hi _
    (Circuit.computableInPolyTime_code_append hi hl hh)
  apply Circuit.computableInPolyTime_code_wiring (unary_add' ht hrows)
  let ei := Circuit.encWithFinUnary enc (fun x => (a x + b x) * 2 + (n x + m x) * r x)
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have t := ht.comp hx
  have j := unary_sub' i t
  have al := unary_mul' (ha.comp hx) (const 2)
  have br := unary_mul' (hb.comp hx) (const 2)
  have nl := unary_mul' (hn.comp hx) (hr.comp hx)
  have l := unary_add' al nl
  simp only [Function.comp_def, collect_val]
  exact unary_to_binary.comp (ite_decide (unary_lt' i t)
    (ite_decide (unary_lt' i al) i (unary_add' l (unary_sub' i al)))
    (ite_decide (unary_lt' j nl) (unary_add' al j)
      (unary_add' (unary_add' l br) (unary_sub' j nl))))

/-- Emit the exact code for running two traced circuits on their respective input halves. -/
theorem halves_uniform {α : Type} {enc : α ↪ List Bool} {a b n r : α → ℕ}
    {left : (x : α) → Circuit signature (n x * r x) (a x * 2 + n x * r x)}
    {right : (x : α) → Circuit signature (n x * r x) (b x * 2 + n x * r x)}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hl : ComputableInPolyTime (fun x => (left x).code) enc encCode)
    (hh : ComputableInPolyTime (fun x => (right x).code) enc encCode) :
    ComputableInPolyTime (fun x => (halves (left x) (right x)).code) enc encCode := by
  have hi := unary_to_binary.comp (unary_mul' (unary_add' hn hn) hr)
  have hs := unary_mul' hn hr
  unfold halves
  apply collect_uniform hi ha hb hn hn hr
  · apply Circuit.computableInPolyTime_code_comp hi hl
    apply Circuit.computableInPolyTime_code_wiring hs
    simp only [firstHalf_val]
    exact Circuit.computableInPolyTime_withFinUnary_val_binary id'
  · apply Circuit.computableInPolyTime_code_comp hi hh
    apply Circuit.computableInPolyTime_code_wiring hs
    simp only [secondHalf_val]
    let ei := Circuit.encWithFinUnary enc (fun x => n x * r x)
    exact unary_to_binary.comp (unary_add'
      (hs.comp (Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))))
      (Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))))

private theorem chain_val (a b m r : ℕ) (i : Fin ((a + b) * 2 + m * r)) :
    ((let src := (finProdFinEquiv.sumCongr (layout b m r)).trans finSumFinEquiv
      let dst := (((finSumFinEquiv.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)).trans
        (layout (a + b) m r))
      let perm := (((Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)).sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc _ _ _))
      src (perm (dst.symm i))) : Fin (a * 2 + (b * 2 + m * r))).val = i.val := by
  refine Fin.addCases (fun v => ?_) (fun v => ?_) i
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
    · simp [layout, Equiv.sumAssoc, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]
    · simp [layout, Equiv.sumAssoc, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]; omega
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp [layout, Equiv.sumAssoc, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]; omega

/-- Emit the exact traced composition, preserving the first stage's controls. -/
theorem chain_uniform {α : Type} {enc : α ↪ List Bool} {input a b n m r : α → ℕ}
    {first : (x : α) → Circuit signature (input x) (a x * 2 + n x * r x)}
    {second : (x : α) → Circuit signature (n x * r x) (b x * 2 + m x * r x)}
    (hi : ComputableInPolyTime input enc encNat)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hf : ComputableInPolyTime (fun x => (first x).code) enc encCode)
    (hs : ComputableInPolyTime (fun x => (second x).code) enc encCode) :
    ComputableInPolyTime (fun x => (chain (first x) (second x)).code) enc encCode := by
  have ht := unary_mul' ha (const 2)
  have hparallel := computableInPolyTime_parallelCode ht (unary_mul' hn hr)
    (Circuit.computableInPolyTime_code_id (σ := signature) ht) hs
  simp only [parallelCode_code] at hparallel
  unfold chain Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_comp hi _
    (Circuit.computableInPolyTime_code_comp hi hparallel hf)
  apply Circuit.computableInPolyTime_code_wiring
    (unary_add' (unary_mul' (unary_add' ha hb) (const 2)) (unary_mul' hm hr))
  simp only [Function.comp_def, chain_val]
  exact Circuit.computableInPolyTime_withFinUnary_val_binary id'

private theorem select_val {a t n m r : ℕ} {cs : Fin a → Fin t} {rs : Fin n → Fin m}
    {fc fr : ℕ} (hc : ∀ j, (cs j).val = fc + j.val) (hr : ∀ j, (rs j).val = fr + j.val)
    (i : Fin (a * 2 + n * r)) :
    ((layout t m r) (Sum.map (Prod.map cs id) (Prod.map rs id) ((layout a n r).symm i))).val =
      if i.val < a * 2 then fc * 2 + i.val else t * 2 + fr * r + (i.val - a * 2) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h := (finProdFinEquiv (j, bit)).isLt
    simp only [finProdFinEquiv_apply_val] at h
    simp [layout, -finProdFinEquiv_symm_apply, hc, h]; omega
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp [layout, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat, hr, Nat.mul_add,
      Nat.mul_comm r fr]; omega

private theorem select_uniform {α : Type} {enc : α ↪ List Bool} {a t n m r fc fr : α → ℕ}
    {cs : (x : α) → Fin (a x) → Fin (t x)} {rs : (x : α) → Fin (n x) → Fin (m x)}
    (ha : ComputableInPolyTime a enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hf : ComputableInPolyTime fc enc encUnary) (hg : ComputableInPolyTime fr enc encUnary)
    (hcs : ∀ x j, (cs x j).val = fc x + j.val) (hrs : ∀ x j, (rs x j).val = fr x + j.val) :
    ComputableInPolyTime (fun x => (select (r := r x) (cs x) (rs x)).code) enc encCode := by
  have hs := unary_mul' ha (const 2)
  unfold select Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_wiring (unary_add' hs (unary_mul' hn hr))
  let ei := Circuit.encWithFinUnary enc (fun x => a x * 2 + n x * r x)
  have hx := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have i := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have s := hs.comp hx
  have f := (unary_mul' hf (const 2)).comp hx
  have g := (unary_add' (unary_mul' ht (const 2)) (unary_mul' hg hr)).comp hx
  simp only [Function.comp_def, select_val (hcs _) (hrs _)]
  exact unary_to_binary.comp
    (ite_decide (unary_lt' i s) (unary_add' f i) (unary_add' g (unary_sub' i s)))

private theorem unhalves_val (n r : ℕ) (i : Fin ((n + n) * r)) :
    ((let src := (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv
      let dst := (finSumFinEquiv.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv
      src (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin r) (dst.symm i))) :
        Fin (n * r + n * r)).val = i.val := by
  obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
  · simp [Equiv.sumProdDistrib, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]
  · simp [Equiv.sumProdDistrib, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat,
      Nat.mul_add, Nat.mul_comm r n]; omega

/-- Emit the exact reverse circuit on both halves of the controls and records. -/
theorem unhalves_uniform {α : Type} {enc : α ↪ List Bool} {a b n r : α → ℕ}
    {left : (x : α) → Circuit signature (a x * 2 + n x * r x) (n x * r x)}
    {right : (x : α) → Circuit signature (b x * 2 + n x * r x) (n x * r x)}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hl : ComputableInPolyTime (fun x => (left x).code) enc encCode)
    (hh : ComputableInPolyTime (fun x => (right x).code) enc encCode) :
    ComputableInPolyTime (fun x => (unhalves (left x) (right x)).code) enc encCode := by
  have ht := unary_add' ha hb
  have hrows := unary_mul' (unary_add' hn hn) hr
  have hi := unary_to_binary.comp (unary_add' (unary_mul' ht (const 2)) hrows)
  unfold unhalves Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_comp hi
  · apply Circuit.computableInPolyTime_code_wiring hrows
    simp only [Function.comp_def, unhalves_val]
    exact Circuit.computableInPolyTime_withFinUnary_val_binary id'
  · exact Circuit.computableInPolyTime_code_append hi
      (Circuit.computableInPolyTime_code_comp hi hl
        (select_uniform ha ht hn hr (const 0) (const 0) (fun _ _ => by simp) (fun _ _ => by simp)))
      (Circuit.computableInPolyTime_code_comp hi hh
        (select_uniform hb ht hn hr ha hn (fun _ _ => rfl) (fun _ _ => rfl)))

private theorem unchain_val (a b n r : ℕ) (i : Fin (a * 2)) :
    ((layout (a + b) n r) (Sum.inl (Fin.castAdd b (finProdFinEquiv.symm i).1,
      (finProdFinEquiv.symm i).2))).val = i.val := by
  obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [layout, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

/-- Emit the exact reverse sequential circuit, feeding the first stage its saved decisions. -/
theorem unchain_uniform {α : Type} {enc : α ↪ List Bool} {a b n r : α → ℕ}
    {first : (x : α) → Circuit signature (a x * 2 + n x * r x) (n x * r x)}
    {second : (x : α) → Circuit signature (b x * 2 + n x * r x) (n x * r x)}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hf : ComputableInPolyTime (fun x => (first x).code) enc encCode)
    (hs : ComputableInPolyTime (fun x => (second x).code) enc encCode) :
    ComputableInPolyTime (fun x => (unchain (first x) (second x)).code) enc encCode := by
  have ht := unary_add' ha hb
  have hi := unary_to_binary.comp
    (unary_add' (unary_mul' ht (const 2)) (unary_mul' hn hr))
  unfold unchain
  apply Circuit.computableInPolyTime_code_comp hi hf
  apply Circuit.computableInPolyTime_code_append hi
  · unfold Circuit.wiringOn
    apply Circuit.computableInPolyTime_code_wiring (unary_mul' ha (const 2))
    simp only [Function.comp_def, unchain_val]
    exact Circuit.computableInPolyTime_withFinUnary_val_binary id'
  · exact Circuit.computableInPolyTime_code_comp hi hs
      (select_uniform hb ht hn hr ha (const 0) (fun _ _ => rfl) (fun _ _ => by simp))

end Cslib.Circuits.Boolean.bitonicSortTraceCircuit
