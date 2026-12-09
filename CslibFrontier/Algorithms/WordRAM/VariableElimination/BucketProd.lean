/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Horner
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Bucket Product Evaluation (`evalBucketProd`)

Multiplies the entries of all factor tables in a bucket at a fixed assignment to `outScope` and the
eliminated variable `x`, preserving overflow bounds via `capFactor`.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.evalBucketProd`: bucket-product `Memory.Prog`.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Bucket product evaluation (`evalBucketProd`) -/

/-- Arguments for multiplying all bucket factors at one assignment. -/
structure BucketProdArgs where
  /-- Field `dom` of `BucketProdArgs`. -/
  dom : ℕ
  /-- Field `x` of `BucketProdArgs`. -/
  x : ℕ
  /-- Field `a` of `BucketProdArgs`. -/
  a : ℕ
  /-- Field `outPtr` of `BucketProdArgs`. -/
  outPtr : ℕ
  /-- Field `outLen` of `BucketProdArgs`. -/
  outLen : ℕ
  /-- Field `idx` of `BucketProdArgs`. -/
  idx : ℕ
  /-- Field `bucketPtr` of `BucketProdArgs`. -/
  bucketPtr : ℕ
  /-- Field `bucketLen` of `BucketProdArgs`. -/
  bucketLen : ℕ

/-- Faithful eight-word encoding of `BucketProdArgs`. -/
word_enc_structure encBucketProdArgs : BucketProdArgs where
  dom : wordWords, x : wordWords, a : wordWords, outPtr : wordWords, outLen : wordWords,
  idx : wordWords, bucketPtr : wordWords, bucketLen : wordWords

instance : WordEncoding BucketProdArgs := ⟨8, encBucketProdArgs⟩

private def bucketProdBody (p : (BucketProdArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((a, k), prod) := p
  let curDesc := a.bucketPtr + 4 * k
  let scopePtr ← Memory.read curDesc
  let scopeLen ← Memory.read (curDesc + 1)
  let entriesPtr ← Memory.read (curDesc + 2)
  let entriesLen ← Memory.read (curDesc + 3)
  let fIdx ← evalScopeIdx ⟨a.dom, a.x, a.a, a.outPtr, a.outLen, a.idx, scopePtr, scopeLen⟩
  if fIdx < entriesLen then
    let entry ← Memory.read (entriesPtr + fIdx)
    pure (prod * entry)
  else
    pure 0

/-- Evaluate the product of all factor tables in a bucket at one assignment. -/
def evalBucketProd (args : BucketProdArgs) : Memory.Prog ℕ :=
  forRangeFoldProg bucketProdBody args args.bucketLen 1

private theorem bucketProdBody_state (args : BucketProdArgs) (k prod : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (bucketProdBody ((args, k), prod)) = s := by
  unfold bucketProdBody
  rw [clientState_bind_read, clientState_bind_read, clientState_bind_read, clientState_bind_read,
    StateTransitionSpec.clientState_bind, evalScopeIdx_state]
  split_ifs <;> rfl

theorem evalBucketProd_state (args : BucketProdArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalBucketProd args) = s :=
  forRangeFoldProg_state (bucketProdBody_state args) args.bucketLen 1 s

private theorem bucketProdBody_result (args : BucketProdArgs) (k prod : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (bucketProdBody ((args, k), prod)) =
      let curDesc := args.bucketPtr + 4 * k
      let fIdx := (Memory.spec 0).clientResult s (evalScopeIdx
        ⟨args.dom, args.x, args.a, args.outPtr, args.outLen, args.idx,
          s.mem curDesc, s.mem (curDesc + 1)⟩)
      let entry := if fIdx < s.mem (curDesc + 3) then s.mem (s.mem (curDesc + 2) + fIdx) else 0
      prod * entry := by
  unfold bucketProdBody
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
    clientResult_bind_read, StateTransitionSpec.clientResult_bind, evalScopeIdx_state]
  dsimp only
  split_ifs
  · rw [clientResult_bind_read, StateTransitionSpec.clientResult_pure]
  · rw [StateTransitionSpec.clientResult_pure, Nat.mul_zero]

private theorem holdsFactorList_getElem {base : ℕ} {fs : List (FactorTable ℕ ℕ)}
    {s : Memory.State} (h : HoldsFactorList base fs s) {k : ℕ} (hk : k < fs.length) :
    HoldsFactor (base + 4 * k) fs[k] s := by
  rw [← List.take_append_drop k fs, holdsFactorList_append, List.drop_eq_getElem_cons hk,
    List.length_take_of_le hk.le] at h
  exact h.2.1

theorem evalBucketProd_cost {args : BucketProdArgs} {bucket : List (FactorTable ℕ ℕ)}
    {maxScope : ℕ} {s : Memory.State}
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen)
    (hmax : ∀ f ∈ bucket, f.scope.length ≤ maxScope) :
    memoryCost (evalBucketProd args) s ≤ args.bucketLen * (5 + maxScope * (args.outLen + 1)) := by
  rw [Nat.mul_comm]
  refine memoryCost_forRangeFoldProg_le (fun _ _ t => t = s) rfl fun k hk acc t ht => ?_
  subst t
  have hk' : k < bucket.length := hlen.symm ▸ hk
  have hf := holdsFactorList_getElem hb hk'
  have hev := evalScopeIdx_cost ⟨args.dom, args.x, args.a, args.outPtr, args.outLen, args.idx,
    s.mem (args.bucketPtr + 4 * k), s.mem (args.bucketPtr + 4 * k + 1)⟩ s
  dsimp only at hev
  have hsc_le : s.mem (args.bucketPtr + 4 * k + 1) * (args.outLen + 1) ≤
      maxScope * (args.outLen + 1) :=
    hf.2.1 ▸ Nat.mul_le_mul_right _ (hmax _ (List.getElem_mem hk'))
  refine ⟨?_, bucketProdBody_state args k acc s⟩
  prog_cost [bucketProdBody, StateTransitionSpec.clientState, runClient_read,
    clientResult_read, evalScopeIdx_state]

theorem evalBucketProd_valid {w : ℕ} {args : BucketProdArgs}
    {bucket : List (FactorTable ℕ ℕ)} {s : Memory.State}
    (hout : args.outPtr + args.outLen ≤ s.frontier)
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (evalBucketProd args)) := by
  let maxScope := (bucket.map fun f => f.scope.length).sum
  have hmax : ∀ f ∈ bucket, f.scope.length ≤ maxScope := fun f hf =>
    List.le_sum_of_mem (List.mem_map_of_mem hf)
  exact (forRangeFoldProg_framed_triple (w := w) (s := s) (body := bucketProdBody)
    (c := 5 + maxScope * (args.outLen + 1)) (S := ∅) (env := args) (n := args.bucketLen)
    (init := 1) (fun _ _ t => t = s) rfl
    (fun k hk acc t ht _ => by
      subst t
      have hk' : k < bucket.length := hlen.symm ▸ hk
      obtain ⟨hd, hsl, hel, hsc, hent⟩ := holdsFactorList_getElem hb hk'
      have hev := evalScopeIdx_valid (w := w) ⟨args.dom, args.x, args.a, args.outPtr, args.outLen,
        args.idx, s.mem (args.bucketPtr + 4 * k), s.mem (args.bucketPtr + 4 * k + 1)⟩ hout
        (hsl ▸ hsc.1)
      have hent_le : s.mem (args.bucketPtr + 4 * k + 2) + s.mem (args.bucketPtr + 4 * k + 3) ≤
          s.frontier := hel ▸ hent.1
      have hsc_le : s.mem (args.bucketPtr + 4 * k + 1) * (args.outLen + 1) ≤
          maxScope * (args.outLen + 1) :=
        hsl ▸ Nat.mul_le_mul_right _ (hmax _ (List.getElem_mem hk'))
      have hcost := evalScopeIdx_cost ⟨args.dom, args.x, args.a, args.outPtr, args.outLen, args.idx,
        s.mem (args.bucketPtr + 4 * k), s.mem (args.bucketPtr + 4 * k + 1)⟩ s
      dsimp only at hcost
      refine (Memory.FramedTriple.of_readOnly ?_ (bucketProdBody_state args k acc s) rfl ?_).mono
        le_rfl fun _ _ h => h.2
      · unfold bucketProdBody
        valid_prog [hev] with [evalScopeIdx_state] <;> omega
      · prog_cost [bucketProdBody, StateTransitionSpec.clientState, runClient_read,
          clientResult_read, evalScopeIdx_state])
    fun _ _ _ _ => trivial).validHistory

theorem evalBucketProd_result {args : BucketProdArgs} {outScope : List ℕ}
    {bucket : List (FactorTable ℕ ℕ)} {s : Memory.State}
    (hout : Block.HoldsList args.outPtr outScope s.mem) (hout_len : outScope.length = args.outLen)
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen) :
    (Memory.spec 0).clientResult s (evalBucketProd args) =
      (bucket.map fun f => f.evalAt args.dom fun v =>
        if v = args.x then args.a
        else assignScope outScope (lsbDecode args.dom outScope.length args.idx) v).prod := by
  let σ : ℕ → ℕ := fun v =>
    if v = args.x then args.a
    else assignScope outScope (lsbDecode args.dom outScope.length args.idx) v
  have hinv := (forRangeFoldProg_inv (body := bucketProdBody) (env := args) (n := args.bucketLen)
    (init := 1) (s := s)
    (fun k prod t => t = s ∧ prod = ((bucket.take k).map fun f => f.evalAt args.dom σ).prod)
    ⟨rfl, by simp⟩ fun k hk prod t ⟨ht, hprod⟩ => by
      subst t
      have hk' : k < bucket.length := hlen.symm ▸ hk
      obtain ⟨_, hsl, hel, hsc, hent⟩ := holdsFactorList_getElem hb hk'
      rw [bucketProdBody_state, bucketProdBody_result]
      dsimp only
      rw [evalScopeIdx_result hout hout_len hsc.2 hsl.symm, hprod, List.take_add_one,
        List.getElem?_eq_getElem hk', Option.toList_some, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
      dsimp only
      refine ⟨rfl, congrArg (_ * ·) ?_⟩
      rw [hel, FactorTable.evalAt, Array.getD]
      split_ifs with hlt
      · exact (hent.2.get _ (Array.length_toList ▸ hlt)).trans (Array.getElem_toList _)
      · rfl).2
  simpa [evalBucketProd, ← hlen, σ] using hinv

theorem evalBucketProd_realizes :
    Realizes .exact evalBucketProd WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        0 < args.dom ∧ args.a < args.dom ∧ Fits w 1 ∧
        args.outPtr + args.outLen ≤ s.frontier ∧
        ∃ bucket B maxScope,
          bucket.length = args.bucketLen ∧
          HoldsFactorList args.bucketPtr bucket s ∧
          (∀ f ∈ bucket, f.scope.length ≤ maxScope) ∧
          Fits w (args.dom ^ maxScope) ∧
          (bucket.map capFactor).prod ≤ B ∧
          Fits w B)
      (fun _ _ => 0) := by
  have hbody : Realizes .exact bucketProdBody WordEncoding.encode WordEncoding.encode
      (fun w ((a, k), prod) t =>
        let curDesc := a.bucketPtr + 4 * k
        Fits w (curDesc + 3) ∧
        (0 < a.dom ∧ a.a < a.dom ∧ Fits w 1 ∧ Fits w (a.outPtr + a.outLen) ∧
          Fits w (t.mem curDesc + t.mem (curDesc + 1)) ∧ Fits w (a.dom ^ t.mem (curDesc + 1))) ∧
        let fIdx := (Memory.spec 0).clientResult t (evalScopeIdx
          ⟨a.dom, a.x, a.a, a.outPtr, a.outLen, a.idx, t.mem curDesc, t.mem (curDesc + 1)⟩)
        fIdx < t.mem (curDesc + 3) →
          Fits w (t.mem (curDesc + 2) + fIdx) ∧
          Fits w (prod * t.mem (t.mem (curDesc + 2) + fIdx)))
      (fun _ _ => 0) := by
    unfold bucketProdBody
    realize [evalScopeIdx_realizes]
    all_goals
      obtain ⟨hcd, ⟨hdom, ha, h1, hout, hsc, hpow⟩, hflt⟩ := h
      try rw [evalScopeIdx_state] at *
      first | assumption | exact (hflt (by assumption)).1 | exact (hflt (by assumption)).2 | fits
  have hloop := realizes_forRangeFoldProg hbody fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [bucketProdBody, memoryCost_bind']
    exact Nat.le_add_right 1 _
  unfold evalBucketProd
  realize [hloop]
  · exact h.2.2.1
  · obtain ⟨hdom, ha, h1, hout, bucket, B, maxScope, hblen, hbf, hmax, hdomPow, hcapB, hB⟩ := h
    refine forRangeFoldSafe_of_inv
      (fun k prod t => t = s ∧ prod * ((bucket.drop k).map capFactor).prod ≤ B)
      ⟨rfl, by simpa using hcapB⟩ fun k hk prod t ⟨ht, hprod_le⟩ => ?_
    subst t
    dsimp only
    have hk' : k < bucket.length := hblen.symm ▸ hk
    have hdrop : bucket.drop k = bucket[k] :: bucket.drop (k + 1) := List.drop_eq_getElem_cons hk'
    rw [hdrop, List.map_cons, List.prod_cons, ← Nat.mul_assoc] at hprod_le
    have hf := holdsFactorList_getElem hbf hk'
    have hent_le := holdsFactor_read_entry_le hf
    have hprod_f : prod * capFactor bucket[k] ≤ B :=
      (Nat.le_mul_of_pos_right _ (List.one_le_prod_of_one_le fun _ hx => by
        rcases List.mem_map.mp hx with ⟨f, _, rfl⟩
        exact one_le_capFactor f)).trans hprod_le
    obtain ⟨hd, hsl, hel, hsc, hent⟩ := hf
    have hpow_f : Fits w (d.dom ^ s.mem (d.bucketPtr + 4 * k + 1)) :=
      hsl ▸ hdomPow.of_le (Nat.pow_le_pow_right hdom (hmax _ (List.getElem_mem hk')))
    refine ⟨⟨by fits, ⟨hdom, ha, h1, by fits, by fits [hsc.1], hpow_f⟩, fun hlt => ?_⟩, ?_⟩
    · have hent_sz : s.mem (d.bucketPtr + 4 * k + 2) + s.mem (d.bucketPtr + 4 * k + 3) ≤
          s.frontier := hel ▸ hent.1
      have he := hent_le ((Memory.spec 0).clientResult s (evalScopeIdx
        ⟨d.dom, d.x, d.a, d.outPtr, d.outLen, d.idx,
          s.mem (d.bucketPtr + 4 * k), s.mem (d.bucketPtr + 4 * k + 1)⟩))
      rw [ite_eq_left hlt] at he
      exact ⟨by fits, hB.of_le ((Nat.mul_le_mul_left prod he).trans hprod_f)⟩
    · rw [bucketProdBody_state, bucketProdBody_result]
      exact ⟨rfl, (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left prod (hent_le _))).trans hprod_le⟩

theorem evalBucketProd_le_cap {args : BucketProdArgs} {bucket : List (FactorTable ℕ ℕ)}
    {s : Memory.State} (hb : HoldsFactorList args.bucketPtr bucket s)
    (hlen : bucket.length = args.bucketLen) :
    (Memory.spec 0).clientResult s (evalBucketProd args) ≤ (bucket.map capFactor).prod := by
  have hinv := (forRangeFoldProg_inv (body := bucketProdBody) (env := args) (n := args.bucketLen)
    (init := 1) (s := s)
    (fun k prod t => t = s ∧ prod ≤ ((bucket.take k).map capFactor).prod) ⟨rfl, by simp⟩
    fun k hk prod t ⟨ht, hle⟩ => by
      subst t
      have hk' : k < bucket.length := hlen.symm ▸ hk
      rw [bucketProdBody_state, bucketProdBody_result, List.take_add_one,
        List.getElem?_eq_getElem hk', Option.toList_some, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
      exact ⟨rfl, Nat.mul_le_mul hle (holdsFactor_read_entry_le (holdsFactorList_getElem hb hk') _)⟩
    ).2
  simpa [evalBucketProd, ← hlen] using hinv

end Cslib.Algorithms.WordRAM.VariableElimination
