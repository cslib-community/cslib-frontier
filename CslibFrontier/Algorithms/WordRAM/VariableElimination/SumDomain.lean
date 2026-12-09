/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.BucketProd
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Domain Value Summation (`sumDomainValues`)

Sums the bucket factor product over all values `a : Fin dom` assigned to the eliminated variable `x`
at a fixed outer-scope radix index.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.sumDomainValues`: domain-sum `Memory.Prog`.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Domain summation (`sumDomainValues`) and table materialization (`buildOutEntries`) -/

/-- Arguments for summing `evalBucketProd` over `a ∈ [0, dom)`. -/
structure SumDomainArgs where
  /-- Field `dom` of `SumDomainArgs`. -/
  dom : ℕ
  /-- Field `x` of `SumDomainArgs`. -/
  x : ℕ
  /-- Field `outPtr` of `SumDomainArgs`. -/
  outPtr : ℕ
  /-- Field `outLen` of `SumDomainArgs`. -/
  outLen : ℕ
  /-- Field `idx` of `SumDomainArgs`. -/
  idx : ℕ
  /-- Field `bucketPtr` of `SumDomainArgs`. -/
  bucketPtr : ℕ
  /-- Field `bucketLen` of `SumDomainArgs`. -/
  bucketLen : ℕ

/-- Faithful seven-word encoding of `SumDomainArgs`. -/
word_enc_structure encSumDomainArgs : SumDomainArgs where
  dom : wordWords, x : wordWords, outPtr : wordWords, outLen : wordWords, idx : wordWords,
  bucketPtr : wordWords, bucketLen : wordWords

instance : WordEncoding SumDomainArgs := ⟨7, encSumDomainArgs⟩

private def sumDomainBody (p : (SumDomainArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((a, curA), sumAcc) := p
  let _ ← Memory.read 0
  let prod ← evalBucketProd
    ⟨a.dom, a.x, curA, a.outPtr, a.outLen, a.idx, a.bucketPtr, a.bucketLen⟩
  pure (sumAcc + prod)

/-- Sum `evalBucketProd` across all domain values of the eliminated variable. -/
def sumDomainValues (args : SumDomainArgs) : Memory.Prog ℕ :=
  forRangeFoldProg sumDomainBody args args.dom 0

private theorem sumDomainBody_state (args : SumDomainArgs) (curA sumAcc : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (sumDomainBody ((args, curA), sumAcc)) = s := by
  unfold sumDomainBody
  rw [clientState_bind_read, StateTransitionSpec.clientState_bind, evalBucketProd_state]
  rfl

private theorem sumDomainBody_result (args : SumDomainArgs) (curA sumAcc : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (sumDomainBody ((args, curA), sumAcc)) =
      sumAcc + (Memory.spec 0).clientResult s (evalBucketProd
        ⟨args.dom, args.x, curA, args.outPtr, args.outLen, args.idx,
          args.bucketPtr, args.bucketLen⟩) := by
  unfold sumDomainBody
  rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, evalBucketProd_state]
  rfl

theorem sumDomainValues_state (args : SumDomainArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (sumDomainValues args) = s :=
  forRangeFoldProg_state (sumDomainBody_state args) args.dom 0 s

theorem sumDomainValues_cost {args : SumDomainArgs} {bucket : List (FactorTable ℕ ℕ)}
    {maxScope : ℕ} {s : Memory.State}
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen)
    (hmax : ∀ f ∈ bucket, f.scope.length ≤ maxScope) :
    memoryCost (sumDomainValues args) s ≤
      args.dom * (1 + args.bucketLen * (5 + maxScope * (args.outLen + 1))) := by
  rw [Nat.mul_comm]
  refine memoryCost_forRangeFoldProg_le (fun _ _ t => t = s) rfl fun k _ acc t ht => ?_
  subst t
  refine ⟨?_, sumDomainBody_state args k acc s⟩
  prog_cost [sumDomainBody, evalBucketProd_state]
  exact Nat.add_le_add_left (evalBucketProd_cost hb hlen hmax) 1

theorem sumDomainValues_valid {w : ℕ} {args : SumDomainArgs}
    {bucket : List (FactorTable ℕ ℕ)} {s : Memory.State}
    (hs0 : 0 < s.frontier) (hout : args.outPtr + args.outLen ≤ s.frontier)
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (sumDomainValues args)) := by
  let maxScope := (bucket.map fun f => f.scope.length).sum
  have hmax : ∀ f ∈ bucket, f.scope.length ≤ maxScope := fun f hf =>
    List.le_sum_of_mem (List.mem_map_of_mem hf)
  exact (forRangeFoldProg_framed_triple (w := w) (s := s) (body := sumDomainBody)
    (c := 1 + args.bucketLen * (5 + maxScope * (args.outLen + 1))) (S := ∅)
    (env := args) (n := args.dom) (init := 0) (fun _ _ t => t = s) rfl
    (fun k _ acc t ht _ => by
      subst t
      refine (Memory.FramedTriple.of_readOnly ?_ (sumDomainBody_state args k acc s) rfl ?_).mono
        le_rfl fun _ _ h => h.2
      · unfold sumDomainBody
        valid_prog [evalBucketProd_valid (args := ⟨args.dom, args.x, k, args.outPtr, args.outLen,
          args.idx, args.bucketPtr, args.bucketLen⟩) hout hb hlen] with [evalBucketProd_state]
      · prog_cost [sumDomainBody, evalBucketProd_state]
        exact Nat.add_le_add_left (evalBucketProd_cost hb hlen hmax) 1)
    fun _ _ _ _ => trivial).validHistory

theorem sumDomainValues_le_cap {args : SumDomainArgs} {bucket : List (FactorTable ℕ ℕ)}
    {s : Memory.State} (hb : HoldsFactorList args.bucketPtr bucket s)
    (hlen : bucket.length = args.bucketLen) :
    (Memory.spec 0).clientResult s (sumDomainValues args) ≤
      args.dom * (bucket.map capFactor).prod :=
  (forRangeFoldProg_inv (body := sumDomainBody) (env := args) (n := args.dom) (init := 0) (s := s)
    (fun k acc t => t = s ∧ acc ≤ k * (bucket.map capFactor).prod) ⟨rfl, by simp⟩
    fun k _ acc t ⟨ht, hle⟩ => by
      subst t
      rw [sumDomainBody_state, sumDomainBody_result]
      have hp := evalBucketProd_le_cap (args := ⟨args.dom, args.x, k, args.outPtr, args.outLen,
        args.idx, args.bucketPtr, args.bucketLen⟩) hb hlen
      exact ⟨rfl, (Nat.add_le_add hle hp).trans_eq (by ring)⟩).2

theorem sumDomainValues_result {args : SumDomainArgs} {outScope : List ℕ}
    {bucket : List (FactorTable ℕ ℕ)} {s : Memory.State}
    (hout : Block.HoldsList args.outPtr outScope s.mem) (hout_len : outScope.length = args.outLen)
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen) :
    (Memory.spec 0).clientResult s (sumDomainValues args) =
      ∑ a : Fin args.dom,
        (bucket.map fun f => f.evalAt args.dom fun v =>
          if v = args.x then a.val
          else assignScope outScope (lsbDecode args.dom outScope.length args.idx) v).prod := by
  let term : ℕ → ℕ := fun a =>
    (bucket.map fun f => f.evalAt args.dom fun v =>
      if v = args.x then a
      else assignScope outScope (lsbDecode args.dom outScope.length args.idx) v).prod
  rw [Fin.sum_univ_eq_sum_range term]
  exact (forRangeFoldProg_inv (body := sumDomainBody) (env := args) (n := args.dom) (init := 0)
    (s := s) (fun k acc t => t = s ∧ acc = ∑ i ∈ Finset.range k, term i) ⟨rfl, by simp⟩
    fun k _ acc t ⟨ht, hacc⟩ => by
      subst t
      rw [sumDomainBody_state, sumDomainBody_result, hacc, Finset.sum_range_succ,
        evalBucketProd_result hout hout_len hb hlen]
      exact ⟨rfl, rfl⟩).2

theorem sumDomainValues_realizes :
    Realizes .exact sumDomainValues WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        0 < args.dom ∧ Fits w 1 ∧
        args.outPtr + args.outLen ≤ s.frontier ∧
        ∃ bucket B maxScope,
          bucket.length = args.bucketLen ∧
          HoldsFactorList args.bucketPtr bucket s ∧
          (∀ f ∈ bucket, f.scope.length ≤ maxScope) ∧
          Fits w (args.dom ^ maxScope) ∧
          args.dom * (bucket.map capFactor).prod ≤ B ∧
          Fits w B)
      (fun _ _ => 0) := by
  have hbody : Realizes .exact sumDomainBody WordEncoding.encode WordEncoding.encode
      (fun w ((a, curA), sumAcc) t =>
        (0 < a.dom ∧ curA < a.dom ∧ Fits w 1 ∧ a.outPtr + a.outLen ≤ t.frontier ∧
          ∃ bucket B maxScope, bucket.length = a.bucketLen ∧
            HoldsFactorList a.bucketPtr bucket t ∧ (∀ f ∈ bucket, f.scope.length ≤ maxScope) ∧
            Fits w (a.dom ^ maxScope) ∧ (bucket.map capFactor).prod ≤ B ∧ Fits w B) ∧
        Fits w (sumAcc + (Memory.spec 0).clientResult t (evalBucketProd
          ⟨a.dom, a.x, curA, a.outPtr, a.outLen, a.idx, a.bucketPtr, a.bucketLen⟩)))
      (fun _ _ => 0) := by
    unfold sumDomainBody
    realize [evalBucketProd_realizes]
    all_goals
      obtain ⟨⟨hdom, ha, h1, hout, hex⟩, hadd⟩ := h
      assumption
  have hloop := realizes_forRangeFoldProg hbody
    fun _ _ => by prog_cost [sumDomainBody]
  unfold sumDomainValues
  realize [hloop]
  obtain ⟨hdom, h1, hout, bucket, B, maxScope, hblen, hbf, hmax, hdomPow, hcapB, hB⟩ := h
  have hprod_le_B : (bucket.map capFactor).prod ≤ B := (Nat.le_mul_of_pos_left _ hdom).trans hcapB
  refine forRangeFoldSafe_of_inv
    (fun k acc t => t = s ∧ acc ≤ k * (bucket.map capFactor).prod) ⟨rfl, by simp⟩
    fun k hk acc t ⟨ht, hsum⟩ => ?_
  subst t
  have hp := evalBucketProd_le_cap
    (args := ⟨d.dom, d.x, k, d.outPtr, d.outLen, d.idx, d.bucketPtr, d.bucketLen⟩) hbf hblen
  have hsum_next : acc + (Memory.spec 0).clientResult s (evalBucketProd
      ⟨d.dom, d.x, k, d.outPtr, d.outLen, d.idx, d.bucketPtr, d.bucketLen⟩) ≤
      (k + 1) * (bucket.map capFactor).prod := (Nat.add_le_add hsum hp).trans_eq (by ring)
  have hsum_B : (k + 1) * (bucket.map capFactor).prod ≤ B :=
    (Nat.mul_le_mul_right _ hk).trans hcapB
  rw [sumDomainBody_state, sumDomainBody_result]
  exact ⟨⟨⟨hdom, hk, h1, hout, bucket, B, maxScope, hblen, hbf, hmax, hdomPow,
    hprod_le_B, hB⟩, hB.of_le (hsum_next.trans hsum_B)⟩, rfl, hsum_next⟩

end Cslib.Algorithms.WordRAM.VariableElimination
