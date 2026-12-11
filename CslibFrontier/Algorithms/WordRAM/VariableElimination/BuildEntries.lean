/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.SumDomain
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Output Entry Table Materialization (`buildOutEntries`)

Iterates `sumDomainValues` over all `dom ^ outScopeLen` mixed-radix assignments to materialize the
dense output `FactorTable` entry array on the append-only Word-RAM heap.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.buildOutEntries`: output-entry table builder.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Arguments for materializing the output entry table of an eliminated bucket. -/
structure BuildOutArgs where
  /-- Field `dom` of `BuildOutArgs`. -/
  dom : ℕ
  /-- Field `x` of `BuildOutArgs`. -/
  x : ℕ
  /-- Field `outPtr` of `BuildOutArgs`. -/
  outPtr : ℕ
  /-- Field `outLen` of `BuildOutArgs`. -/
  outLen : ℕ
  /-- Field `bucketPtr` of `BuildOutArgs`. -/
  bucketPtr : ℕ
  /-- Field `bucketLen` of `BuildOutArgs`. -/
  bucketLen : ℕ

/-- Faithful six-word encoding of `BuildOutArgs`. -/
word_enc_structure encBuildOutArgs : BuildOutArgs where
  dom : wordWords, x : wordWords, outPtr : wordWords, outLen : wordWords, bucketPtr : wordWords,
  bucketLen : wordWords

instance : WordEncoding BuildOutArgs := ⟨6, encBuildOutArgs⟩

private structure BuildEntryEnv where
  dom : ℕ
  x : ℕ
  outPtr : ℕ
  outLen : ℕ
  bucketPtr : ℕ
  bucketLen : ℕ
  entriesPtr : ℕ

private word_enc_structure encBuildEntryEnv : BuildEntryEnv where
  dom : wordWords, x : wordWords, outPtr : wordWords, outLen : wordWords, bucketPtr : wordWords,
  bucketLen : wordWords, entriesPtr : wordWords

private instance : WordEncoding BuildEntryEnv := ⟨7, encBuildEntryEnv⟩

private def buildEntryBody (x : (BuildEntryEnv × ℕ) × Unit) : Memory.Prog Unit := do
  let ((env, k), _) := x
  let _ ← Memory.read 0
  let val ← sumDomainValues
    ⟨env.dom, env.x, env.outPtr, env.outLen, k, env.bucketPtr, env.bucketLen⟩
  Memory.write (env.entriesPtr + k) val

/-- Materialize the `dom ^ outScopeLen`-entry array for an eliminated bucket. -/
def buildOutEntries (args : BuildOutArgs) : Memory.Prog (ℕ × ℕ) :=
  if args.dom = 0 then
    if args.outLen = 0 then
      Memory.alloc 1 >>= fun ptr => pure (ptr, 1)
    else
      Memory.alloc 0 >>= fun ptr => pure (ptr, 0)
  else
    powProg args.dom args.outLen >>= fun numEntries =>
    Memory.allocDirty numEntries >>= fun entriesPtr =>
    forRangeFoldProg buildEntryBody
      ⟨args.dom, args.x, args.outPtr, args.outLen, args.bucketPtr, args.bucketLen, entriesPtr⟩
      numEntries () >>= fun _ =>
    pure (entriesPtr, numEntries)

private theorem buildEntryBody_state (env : BuildEntryEnv) (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientState t (buildEntryBody ((env, k), ())) =
      ⟨Function.update t.mem (env.entriesPtr + k)
        ((Memory.spec 0).clientResult t (sumDomainValues
          ⟨env.dom, env.x, env.outPtr, env.outLen, k, env.bucketPtr, env.bucketLen⟩)),
        t.frontier⟩ := by
  unfold buildEntryBody
  rw [clientState_bind_read, StateTransitionSpec.clientState_bind, sumDomainValues_state]
  rfl

theorem buildOutEntries_spec {w : ℕ} {args : BuildOutArgs} {outScope : List ℕ}
    {bucket : List (FactorTable ℕ ℕ)} {B maxScope : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hs0 : 0 < s.frontier)
    (hout : HoldsIn args.outPtr outScope s)
    (hout_eq : outScope = bucketOutScope args.x bucket)
    (hout_len : outScope.length = args.outLen)
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen)
    (hmax : ∀ f ∈ bucket, f.scope.length ≤ maxScope)
    (hfit_fr : Fits w (s.frontier + (max 1 args.dom) ^ args.outLen))
    (hcapB : (max 1 args.dom) * (bucket.map capFactor).prod ≤ B) (hB : Fits w B) :
    let res := (Memory.spec 0).clientResult s (buildOutEntries args)
    let s' := (Memory.spec 0).clientState s (buildOutEntries args)
    let newTab := elimBucketTable args.dom args.x bucket
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (buildOutEntries args)) ∧
      PreservesBelow s.frontier s s' ∧
      s'.frontier ≤ s.frontier + (max 1 args.dom) ^ args.outLen ∧
      s.frontier ≤ res.1 ∧
      res.2 = newTab.entries.size ∧
      HoldsIn res.1 newTab.entries.toList s' ∧
      memoryCost (buildOutEntries args) s ≤
        3 + args.outLen + (max 1 args.dom) ^ args.outLen *
          (3 + args.dom * (1 + args.bucketLen * (5 + maxScope * (args.outLen + 1)))) := by
  dsimp only
  let numEntries := args.dom ^ args.outLen
  let perEntry := 3 + args.dom * (1 + args.bucketLen * (5 + maxScope * (args.outLen + 1)))
  let entryFn (idx : ℕ) := ∑ a : Fin args.dom,
    (bucket.map fun f => f.evalAt args.dom fun v =>
      if v = args.x then a.val
      else assignScope outScope (lsbDecode args.dom outScope.length idx) v).prod
  have htab_len : (bucketOutScope args.x bucket).length = args.outLen := hout_eq ▸ hout_len
  have htab_sz : (elimBucketTable args.dom args.x bucket).entries.size = numEntries := by
    simp [elimBucketTable, htab_len, numEntries]
  have htab_list : (elimBucketTable args.dom args.x bucket).entries.toList =
      (List.range numEntries).map entryFn := by
    subst outScope
    dsimp only [numEntries]
    rw [← hout_len, ← List.map_coe_finRange_eq_range, List.map_map]
    simp only [elimBucketTable, Array.toList_ofFn, List.ofFn_eq_map]
    rfl
  have hft : Memory.FramedTriple w s (buildOutEntries args)
      (3 + args.outLen + numEntries * perEntry) (Set.Ici s.frontier) fun r t =>
        r = (s.frontier, numEntries) ∧ t.frontier = s.frontier + numEntries ∧
        Block.HoldsList s.frontier ((List.range numEntries).map entryFn) t.mem := by
    unfold buildOutEntries
    split_ifs with hd0 hlen0
    · have hfit : Fits w (s.frontier + 1) := by simpa [hd0, hlen0] using hfit_fr
      simp only [numEntries, hlen0, pow_zero]
      framed_triple
      simp [entryFn, hd0, Block.holdsList_cons_iff, Block.holdsList_nil, clear]
    · have hn : numEntries = 0 := by simp [numEntries, hd0, hlen0]
      rw [hn]
      have hfit : Fits w (s.frontier + 0) := by simpa using hwf.frontier_fits
      framed_triple
      exact ⟨rfl, rfl, Block.holdsList_nil _ _⟩
    · have hdom : max 1 args.dom = args.dom := max_eq_right (Nat.pos_of_ne_zero hd0)
      have hfit : Fits w (s.frontier + numEntries) := by simpa [hdom, numEntries] using hfit_fr
      let env : BuildEntryEnv :=
        ⟨args.dom, args.x, args.outPtr, args.outLen, args.bucketPtr, args.bucketLen, s.frontier⟩
      let s₀ : Memory.State := ⟨s.mem, s.frontier + numEntries⟩
      have hloop := forRangeFoldProg_framed_triple (w := w) (s := s₀) (body := buildEntryBody)
        (env := env) (n := numEntries) (init := ()) (c := perEntry) (S := Set.Ici s.frontier)
        (fun k _ t => t.frontier = s.frontier + numEntries ∧
          Block.HoldsList s.frontier ((List.range k).map entryFn) t.mem)
        ⟨rfl, Block.holdsList_nil _ _⟩ (fun k hk _ t ⟨hfr, hlist⟩ hmod => by
          have hpres : PreservesBelow s.frontier s t :=
            preservesBelow_of_modifies hmod ⟨le_rfl, Nat.le_add_right _ _, fun _ _ => rfl⟩
          have hout_t := hout.mono_frontier hpres
          have hb_t := hb.mono_frontier hpres
          let sumArgs : SumDomainArgs :=
            ⟨args.dom, args.x, args.outPtr, args.outLen, k, args.bucketPtr, args.bucketLen⟩
          have hs0_t : 0 < t.frontier := by omega
          have hresult : (Memory.spec 0).clientResult t (sumDomainValues sumArgs) = entryFn k :=
            sumDomainValues_result hout_t.2 hout_len hb_t hlen
          have hsum := Memory.FramedTriple.of_readOnly
            (sumDomainValues_valid (w := w) (args := sumArgs) hs0_t
              (by simpa [sumArgs, ← hout_len] using hout_t.1) hb_t hlen)
            (sumDomainValues_state sumArgs t) hresult (sumDomainValues_cost hb_t hlen hmax)
          have hval : Fits w (entryFn k) := hB.of_le <| hresult ▸
            (sumDomainValues_le_cap (args := sumArgs) hb_t hlen).trans
              (by simpa [sumArgs, hdom] using hcapB)
          unfold buildEntryBody
          dsimp only [env]
          framed_triple
          · refine ⟨hfr, ?_⟩
            rw [List.range_succ, List.map_append, List.map_singleton]
            simpa using hlist.append_one (entryFn k)
          · dsimp only [sumArgs, perEntry]
            omega) fun _ _ h _ => h
      have hpow := powProg_spec (w := w) (base := args.dom) (exp := args.outLen) hs0
      refine (hpow.call_eq (Set.empty_subset _) (Memory.FramedTriple.allocDirty_bind hfit
        (hloop.call (c₂ := 0) subset_rfl fun _ t ⟨hfr, hlist⟩ _ =>
          Memory.FramedTriple.pure ⟨rfl, hfr, hlist⟩))).mono ?_ fun _ _ => id
      rw [Nat.mul_comm perEntry]
      omega
  obtain ⟨hv, hc, hm, hr, hfr, hlist⟩ := framedTriple_iff_realization.mp hft
  have hn : numEntries ≤ (max 1 args.dom) ^ args.outLen :=
    Nat.pow_le_pow_left (le_max_right 1 args.dom) _
  rw [hr]
  exact ⟨hv, preservesBelow_of_modifies hm (.refl le_rfl), hfr.trans_le (Nat.add_le_add_left hn _),
    le_rfl, htab_sz.symm, ⟨by simp [htab_sz, hfr], htab_list ▸ hlist⟩,
    hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right perEntry hn) _)⟩

theorem buildOutEntries_realizes :
    Realizes .exact buildOutEntries WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 1 ∧
        args.outPtr + args.outLen ≤ s.frontier ∧
        Fits w (s.frontier + (max 1 args.dom) ^ args.outLen) ∧
        ∃ bucket B maxScope,
          bucket.length = args.bucketLen ∧
          HoldsFactorList args.bucketPtr bucket s ∧
          (∀ f ∈ bucket, f.scope.length ≤ maxScope) ∧
          Fits w ((max 1 args.dom) ^ maxScope) ∧
          (max 1 args.dom) * (bucket.map capFactor).prod ≤ B ∧
          Fits w B)
      (fun _ _ => 0) := by
  have hbody : Realizes .exact buildEntryBody WordEncoding.encode WordEncoding.encode
      (fun w ((env, k), _) t =>
        Fits w (env.entriesPtr + k) ∧
        0 < env.dom ∧ Fits w 1 ∧ env.outPtr + env.outLen ≤ t.frontier ∧
        ∃ bucket B maxScope,
          bucket.length = env.bucketLen ∧ HoldsFactorList env.bucketPtr bucket t ∧
          (∀ f ∈ bucket, f.scope.length ≤ maxScope) ∧ Fits w (env.dom ^ maxScope) ∧
          env.dom * (bucket.map capFactor).prod ≤ B ∧ Fits w B)
      (fun _ _ => 0) := by
    unfold buildEntryBody
    realize [sumDomainValues_realizes]
    all_goals
      obtain ⟨hf, hdom, h1, hout, hex⟩ := h
      assumption
  have hloop := realizes_forRangeFoldProg hbody fun _ _ => one_le_memoryCost_liftBind _ _ _
  unfold buildOutEntries
  realize [realizes_powProg, hloop]
  · exact h.1
  · exact h.1
  · exact h.2.2.1.of_le
      ((Nat.pow_le_pow_left (le_max_right 1 d.dom) _).trans (Nat.le_add_left _ _))
  · obtain ⟨h1, hout, hfit_fr, bucket, B, maxScope, hblen, hbf, hmax, hdomPow, hcapB, hB⟩ := h
    have hdom : 0 < d.dom := Nat.pos_of_ne_zero ‹_›
    have hmax_dom : max 1 d.dom = d.dom := max_eq_right hdom
    rw [powProg_state, powProg_result]
    have hfit_fr' : Fits w (s.frontier + d.dom ^ d.outLen) := by simpa [hmax_dom] using hfit_fr
    refine forRangeFoldSafe_of_inv
      (fun _ _ t => t.frontier = s.frontier + d.dom ^ d.outLen ∧ PreservesBelow s.frontier s t)
      ⟨rfl, ⟨le_rfl, Nat.le_add_right _ _, fun _ _ => rfl⟩⟩ fun k hk _ t ⟨hfr, hpres⟩ => ?_
    refine ⟨⟨hfit_fr'.of_le (Nat.add_le_add_left hk.le _), hdom, h1, hout.trans hpres.2.1, bucket,
      B, maxScope, hblen, hbf.mono_frontier hpres, hmax, by simpa [hmax_dom] using hdomPow,
      by simpa [hmax_dom] using hcapB, hB⟩, ?_⟩
    rw [buildEntryBody_state]
    exact ⟨hfr, le_rfl, hfr ▸ Nat.le_add_right _ _, fun a ha =>
      (Function.update_of_ne (Nat.ne_of_lt (ha.trans_le (Nat.le_add_right _ _))) _ _).trans
        (hpres.2.2 a ha)⟩

end Cslib.Algorithms.WordRAM.VariableElimination
