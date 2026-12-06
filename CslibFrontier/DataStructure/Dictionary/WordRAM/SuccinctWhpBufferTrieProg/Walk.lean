/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Frame

/-!
# Internal Bounded-Depth `BufTrie` Character Walk (`bufWalkLoopGenProg`)

Internal traversal loop shared privately by `EverPresent`, `Lookup`, and `Delete`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufWalkLoopGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufWalkLoopGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufWalkLoop_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufWalkLoop_root_bind_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufWalkLoop_root_bind`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- Precondition for one step of `bufWalk`. -/
def BufWalkStepPre (w : ℕ) : BufRt × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (rt, (_, (cur, _))), _ => rt.Valid w ∧ cur < rt.maxNodes

/-- One character-walk step on `offChild`. -/
def bufWalkStepProg : BufRt × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (rt, (alive, (cur, r_cur))) => do
    let ch ← pure (r_cur &&& rt.maskBChar)
    let idx ← pure (cur * rt.powBChar + ch)
    let nxt ← readPackedGenProg (((rt.base, rt.offChild), (rt.gBits, rt.w)), idx)
    let r_nxt ← pure (r_cur >>> rt.bChar)
    if alive = 0 then
      pure (0, (0, r_nxt))
    else if nxt = 0 then
      pure (0, (0, r_nxt))
    else
      pure (1, (nxt, r_nxt))

@[simp]
private theorem memoryCost_bufWalkStepProg (p : BufRt × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (bufWalkStepProg p) s = 2 := by
  rcases p with ⟨rt, ⟨alive, ⟨cur, r_cur⟩⟩⟩
  unfold bufWalkStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  rw [memoryCost_bind, memoryCost_readPackedGen]
  split_ifs <;> rfl

private theorem memoryCost_bufWalkStepProg_pos (p : BufRt × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (bufWalkStepProg p) s := by simp

private theorem realizesBounded_bufWalkStep :
    RealizesBounded .exact bufWalkStepProg
      (WordEncoding.encode (α := BufRt × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufWalkStepPre
      (fun _ _ => 0) := by
  unfold bufWalkStepProg
  have hrp := realizesBounded_readPackedGen
  realize
  all_goals
    rcases d with ⟨rt, ⟨alive, ⟨cur, r_cur⟩⟩⟩
    obtain ⟨hv, hcur⟩ := h
    obtain ⟨_, hfit, hsafe⟩ := rt_child_step_safe hv hcur r_cur
    dsimp only at *
    first
    | exact hfit
    | exact hsafe
    | exact hv.fits_const (by omega)

/-- Parameter-free wrapper for `iterate bufWalkStepProg`. -/
def bufWalkLoopGenProg :
    (BufRt × (ℕ × (ℕ × ℕ))) × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((rt, x), rem) => iterate bufWalkStepProg rt rem x

theorem realizesBounded_bufWalkLoopGen :
    RealizesBounded .exact bufWalkLoopGenProg
      (WordEncoding.encode (α := (BufRt × (ℕ × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w ((rt, x), rem) s => iterationSafe bufWalkStepProg BufWalkStepPre w rt rem x s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (WordEncoding.encode (α := BufRt))
    (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
    realizesBounded_bufWalkStep
    memoryCost_bufWalkStepProg_pos

private theorem bufWalkStep_exec {w al cu rc : ℕ} {rt : BufRt} {tr : BufTrie}
    {s : Memory.State} (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem) (hcu_max : cu < rt.maxNodes) :
    let ch := rc % 2 ^ rt.bChar
    (Memory.spec 0).clientState s (bufWalkStepProg (rt, (al, (cu, rc)))) = s ∧
    (Memory.spec 0).clientResult s (bufWalkStepProg (rt, (al, (cu, rc)))) =
      (if al = 0 ∨ tr.trieChild cu ch = 0 then (0, (0, rc / 2 ^ rt.bChar))
      else (1, (tr.trieChild cu ch, rc / 2 ^ rt.bChar))) ∧
    Memory.RWConfined rt.childSet ∅ s (bufWalkStepProg (rt, (al, (cu, rc)))) ∧
    ValidProg w rt.endAddr s (bufWalkStepProg (rt, (al, (cu, rc)))) := by
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  have hch_lt : rc % 2 ^ rt.bChar < 2 ^ rt.bChar := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hidx : cu * rt.powBChar + (rc &&& rt.maskBChar) =
      cu * rt.powBChar + rc % 2 ^ rt.bChar := by
    rw [hv.hmaskBChar, Nat.and_two_pow_sub_one_eq_mod]
  have hnxt : readPacked (rt.base + rt.offChild) rt.gBits rt.w s.mem
      (cu * rt.powBChar + (rc &&& rt.maskBChar)) = tr.trieChild cu (rc % 2 ^ rt.bChar) := by
    rw [hidx]
    exact hrep.2.2.2.2.1 cu hcu_max _ (lt_of_lt_of_eq hch_lt hv.hpowBChar.symm)
  have hidxC := hidx.symm ▸ mul_add_lt_mul_bound hcu_max (lt_of_lt_of_eq hch_lt hv.hpowBChar.symm)
  dsimp only [bufWalkStepProg]
  simp only [pure_bind]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [clientState_bind, clientState_readPackedGen]
    split_ifs <;> rfl
  · rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hnxt,
      Nat.shiftRight_eq_div_pow]
    by_cases ha0 : al = 0 <;> by_cases hn0 : tr.trieChild cu (rc % 2 ^ rt.bChar) = 0 <;>
      simp [ha0, hn0]
  · simp only [← PFunctor.FreeM.bind_eq_bind]
    refine Memory.RWConfined.bind_same (rwConfined_readPackedGen hw hidxC Set.Subset.rfl) ?_
    split_ifs <;> exact Memory.RWConfined.pure _
  · refine validProg_bind (validProg_readPacked hw hidxC hv.child_seg_le_end) ?_
    rw [clientState_readPackedGen]
    split_ifs <;> exact validProg_pure _

private theorem bufWalkStep_spec {w : ℕ} {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem) (halloc : 1 ≤ tr.nodeAlloc)
    (hchild : ∀ v ch, tr.trieChild v ch ≠ 0 → tr.trieChild v ch < tr.nodeAlloc)
    {rem k alive cur r_cur al cu rc : ℕ} {t : Memory.State}
    (hk : k < rem) (ht : t = s) (hcu : cu < tr.nodeAlloc)
    (h0 : alive = 0 → al = 0)
    (h1 : alive = 1 → al = 0 ∧ bufWalk rt.bChar tr.trieChild r_cur rem 0 cur = none ∨
      al = 1 ∧ bufWalk rt.bChar tr.trieChild r_cur rem 0 cur =
        bufWalk rt.bChar tr.trieChild rc (rem - k) 0 cu) :
    BufWalkStepPre w (rt, (al, (cu, rc))) t ∧
    Memory.RWConfined rt.childSet ∅ t (bufWalkStepProg (rt, (al, (cu, rc)))) ∧
    ValidProg w rt.endAddr t (bufWalkStepProg (rt, (al, (cu, rc)))) ∧
    (Memory.spec 0).clientState t (bufWalkStepProg (rt, (al, (cu, rc)))) = s ∧
    ((Memory.spec 0).clientResult t (bufWalkStepProg (rt, (al, (cu, rc))))).2.1 < tr.nodeAlloc ∧
    (alive = 0 →
      ((Memory.spec 0).clientResult t (bufWalkStepProg (rt, (al, (cu, rc))))).1 = 0) ∧
    (alive = 1 →
      ((Memory.spec 0).clientResult t (bufWalkStepProg (rt, (al, (cu, rc))))).1 = 0 ∧
        bufWalk rt.bChar tr.trieChild r_cur rem 0 cur = none ∨
      ((Memory.spec 0).clientResult t (bufWalkStepProg (rt, (al, (cu, rc))))).1 = 1 ∧
        bufWalk rt.bChar tr.trieChild r_cur rem 0 cur =
          bufWalk rt.bChar tr.trieChild
            ((Memory.spec 0).clientResult t (bufWalkStepProg (rt, (al, (cu, rc))))).2.2
            (rem - (k + 1)) 0
            ((Memory.spec 0).clientResult t (bufWalkStepProg (rt, (al, (cu, rc))))).2.1) := by
  subst ht
  have hcu_max : cu < rt.maxNodes := hcu.trans_le hrep.1
  obtain ⟨hst, hres, hrw_step, hvp_step⟩ := bufWalkStep_exec hv hrep hcu_max (al := al) (rc := rc)
  refine ⟨⟨hv, hcu_max⟩, hrw_step, hvp_step, hst, ?_, ?_, fun ha => ?_⟩
  · rw [hres]
    split_ifs with hn0
    · exact halloc
    · exact hchild cu (rc % 2 ^ rt.bChar) (not_or.1 hn0).2
  · intro ha
    rw [hres]
    simp [h0 ha]
  · rw [hres]
    rcases h1 ha with ⟨ha0, hw0⟩ | ⟨ha1, hwk⟩
    · exact .inl ⟨by simp [ha0], hw0⟩
    · rw [hwk, show rem - k = rem - (k + 1) + 1 by omega]
      dsimp only [bufWalk]
      rw [laneGet_zero_eq_mod, bufWalk_add_off]
      by_cases hn0 : tr.trieChild cu (rc % 2 ^ rt.bChar) = 0 <;> simp [ha1, hn0]

theorem bufWalkLoop_spec {w : ℕ} {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (halloc : 1 ≤ tr.nodeAlloc)
    (hchild : ∀ v ch, tr.trieChild v ch ≠ 0 → tr.trieChild v ch < tr.nodeAlloc) :
    ∀ rem alive cur r_cur,
      cur < tr.nodeAlloc →
      let prog := bufWalkLoopGenProg ((rt, (alive, (cur, r_cur))), rem)
      iterationSafe bufWalkStepProg BufWalkStepPre w rt rem (alive, (cur, r_cur)) s ∧
      (Memory.spec 0).clientState s prog = s ∧
      memoryCost prog s = 2 * rem ∧
      ValidProg w rt.endAddr s prog ∧
      Memory.RWConfined rt.childSet ∅ s prog ∧
      (alive = 0 → ((Memory.spec 0).clientResult s prog).1 = 0) ∧
      (alive = 1 →
        match bufWalk rt.bChar tr.trieChild r_cur rem 0 cur with
        | none => ((Memory.spec 0).clientResult s prog).1 = 0
        | some leaf =>
          ∃ r_leaf,
            (Memory.spec 0).clientResult s prog = (1, (leaf, r_leaf)) ∧
            leaf < tr.nodeAlloc) := by
  intro rem alive cur r_cur hcur
  let inv : ℕ → ℕ × (ℕ × ℕ) → Memory.State → Prop := fun k a t =>
    t = s ∧ a.2.1 < tr.nodeAlloc ∧ (alive = 0 → a.1 = 0) ∧
      (alive = 1 → a.1 = 0 ∧ bufWalk rt.bChar tr.trieChild r_cur rem 0 cur = none ∨
        a.1 = 1 ∧ bufWalk rt.bChar tr.trieChild r_cur rem 0 cur =
          bufWalk rt.bChar tr.trieChild a.2.2 (rem - k) 0 a.2.1)
  have hstep : ∀ k < rem, ∀ a t, inv k a t →
      BufWalkStepPre w (rt, a) t ∧
      Memory.RWConfined rt.childSet ∅ t (bufWalkStepProg (rt, a)) ∧
      ValidProg w rt.endAddr t (bufWalkStepProg (rt, a)) ∧
      inv (k + 1) ((Memory.spec 0).clientResult t (bufWalkStepProg (rt, a)))
        ((Memory.spec 0).clientState t (bufWalkStepProg (rt, a))) := by
    rintro k hk ⟨al, cu, rc⟩ t ⟨ht, hcu, h0, h1⟩
    obtain ⟨hpre, hrw, hvp, hst, hlt, h0', h1'⟩ :=
      bufWalkStep_spec hv hrep halloc hchild hk ht hcu h0 h1
    exact ⟨hpre, hrw, hvp, hst, hlt, h0', h1'⟩
  have hrw : Memory.RWConfined rt.childSet ∅ s
      (bufWalkLoopGenProg ((rt, (alive, (cur, r_cur))), rem)) :=
    Memory.RWConfined.iterate inv ⟨rfl, hcur, id, fun ha => .inr ⟨ha, rfl⟩⟩
      fun k hk a t hi => ⟨(hstep k hk a t hi).2.1, (hstep k hk a t hi).2.2.2⟩
  obtain ⟨hsafe, hvp, hst, hlt, h0, h1⟩ := validProg_iterate_of_inv inv
    (fun k hk a t hi => ⟨(hstep k hk a t hi).1, (hstep k hk a t hi).2.2⟩)
    (a := (alive, (cur, r_cur))) ⟨rfl, hcur, id, fun ha => .inr ⟨ha, rfl⟩⟩
  refine ⟨hsafe, hst, memoryCost_iterate_eq_of _ 2 rt (fun a => memoryCost_bufWalkStepProg (rt, a))
    rem _ s, hvp, hrw, h0, fun ha => ?_⟩
  rcases h1 ha with ⟨hr0, hw0⟩ | ⟨hr1, hwk⟩
  · rw [hw0]
    exact hr0
  · rw [hwk, Nat.sub_self]
    exact ⟨_, Prod.ext hr1 rfl, hlt⟩

/-- The shape shared by `bufEverPresentRtProg`, `bufLookupRtProg`, and `bufDeleteRtProg`: walk
`rKey` from the root of a valid trie, then return `dflt` if the walk falls off the trie and run
`leafProg` on the leaf reached otherwise. -/
theorem bufWalkLoop_root_bind_spec {α : Type} (dflt : α) (leafProg : BufRt × ℕ → Memory.Prog α)
    {w rKey : ℕ} {rt : BufRt} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hvb : ValidBufTrie rt.cTab rt.bChar tr mapFn) :
    let prog := bufWalkLoopGenProg ((rt, (1, (0, rKey))), rt.cTab) >>= fun (alive, leafRest) =>
      if alive = 0 then pure dflt else leafProg (rt, leafRest.1)
    (bufWalk rt.bChar tr.trieChild rKey rt.cTab 0 0 = none →
      (Memory.spec 0).clientState s prog = s ∧ (Memory.spec 0).clientResult s prog = dflt ∧
      memoryCost prog s = 2 * rt.cTab ∧
      ValidProg w rt.endAddr s prog ∧
      Memory.RWConfined rt.childSet ∅ s prog) ∧
    ∀ leaf, bufWalk rt.bChar tr.trieChild rKey rt.cTab 0 0 = some leaf →
      leaf < tr.nodeAlloc ∧
      (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s (leafProg (rt, leaf)) ∧
      (Memory.spec 0).clientResult s prog =
        (Memory.spec 0).clientResult s (leafProg (rt, leaf)) ∧
      memoryCost prog s = 2 * rt.cTab + memoryCost (leafProg (rt, leaf)) s ∧
      (ValidProg w rt.endAddr s (leafProg (rt, leaf)) → ValidProg w rt.endAddr s prog) ∧
      (∀ R W, rt.childSet ⊆ R → Memory.RWConfined R W s (leafProg (rt, leaf)) →
        Memory.RWConfined R W s prog) := by
  intro prog
  obtain ⟨-, hw_st, hw_mc, hw_vp, hw_rw, -, hw1⟩ :=
    bufWalkLoop_spec hv hrep hvb.bounds.1 hvb.bounds.2.2.1 rt.cTab 1 0 rKey hvb.bounds.1
  set wres := (Memory.spec 0).clientResult s (bufWalkLoopGenProg ((rt, (1, (0, rKey))), rt.cTab))
  set q := if wres.1 = 0 then pure dflt else leafProg (rt, wres.2.1)
  have hst : (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s q := by
    dsimp only [prog]
    rw [clientState_bind, hw_st]
  have hres : (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s q := by
    dsimp only [prog]
    rw [clientResult_bind, hw_st]
  have hmc : memoryCost prog s = 2 * rt.cTab + memoryCost q s := by
    dsimp only [prog]
    simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [hw_st, hw_mc]
  have hvp (h : ValidProg w rt.endAddr s q) : ValidProg w rt.endAddr s prog := by
    dsimp only [prog]
    refine validProg_bind hw_vp ?_
    rw [hw_st]
    exact h
  have hrw {R W : Set ℕ} (hR : rt.childSet ⊆ R) (h : Memory.RWConfined R W s q) :
      Memory.RWConfined R W s prog := by
    dsimp only [prog]
    simp only [← PFunctor.FreeM.bind_eq_bind]
    refine Memory.RWConfined.bind_same (hw_rw.mono hR (Set.empty_subset _)) ?_
    rw [hw_st]
    exact h
  refine ⟨fun hwk => ?_, fun leaf hwk => ?_⟩ <;> rw [hwk] at hw1
  · have hq : q = pure dflt := ite_eq_left (hw1 rfl)
    rw [hq] at hst hres hmc hvp
    refine ⟨hst, hres, hmc.trans (Nat.add_zero _), hvp (validProg_pure _),
      hrw Set.Subset.rfl ?_⟩
    rw [hq]
    exact Memory.RWConfined.pure _
  · obtain ⟨_, hw_eq, hlf_lt⟩ := hw1 rfl
    have hq : q = leafProg (rt, leaf) := by
      dsimp only [q]
      rw [hw_eq]
      exact ite_eq_right one_ne_zero
    rw [hq] at hst hres hmc hvp
    exact ⟨hlf_lt, hst, hres, hmc, hvp, fun R W hR h => hrw hR (hq ▸ h)⟩

/-- Realization companion to `bufWalkLoop_root_bind_spec`: walking `rKey` from the root of a valid
`BufRt` buffer trie, returning a fitting constant `dflt` if the walk falls off the trie and
otherwise running a realized `leafProg` on `(rt, leaf)`, realizes `BufRtReadPre` with zero local
work. -/
theorem realizesBounded_bufWalkLoop_root_bind {α : Type} {l : ℕ} {encOut : α ↪ (Fin l → ℕ)}
    {dflt : α} {leafProg : BufRt × ℕ → Memory.Prog α}
    {leafPre : ℕ → BufRt × ℕ → Memory.State → Prop}
    (hdflt : ∀ {w : ℕ} {rt : BufRt}, rt.Valid w → ∀ i, Fits w (encOut dflt i))
    (hleaf : RealizesBounded .exact leafProg
      (WordEncoding.encode (α := BufRt × ℕ)) encOut leafPre (fun _ _ => 0))
    (hpre : ∀ {w leaf : ℕ} {rt : BufRt} {tr : BufTrie}
      {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State},
      rt.Valid w → rt.MemRep tr s.mem → ValidBufTrie rt.cTab rt.bChar tr mapFn →
      leaf < tr.nodeAlloc → leafPre w (rt, leaf) s) :
    RealizesBounded .exact
      (fun (p : BufRt × ℕ) =>
        bufWalkLoopGenProg ((p.1, (1, (0, p.2))), p.1.cTab) >>= fun (alive, leafRest) =>
          if alive = 0 then pure dflt else leafProg (p.1, leafRest.1))
      (WordEncoding.encode (α := BufRt × ℕ))
      encOut
      BufRtReadPre
      (fun _ _ => 0) := by
  let dfltProg : Unit → Memory.Prog α := fun _ => pure dflt
  have hdflt' : RealizesBounded .exact dfltProg (WordEncoding.encode (α := Unit)) encOut
      (fun w _ _ => ∀ i, Fits w (encOut dflt i)) (fun _ _ => 0) :=
    (RealizesBounded.pure₀ _ encOut (fun _ => dflt) (fun i _ => encOut dflt i)
      (P := fun _ => True) (bound := fun _ => Finset.univ.sup (encOut dflt))
      (fun w _ => ∀ i, Fits w (encOut dflt i)) (fun _ _ => rfl)
      (fun i => GlueComputable.const (encOut dflt i) fun _ _ => Finset.le_sup (Finset.mem_univ i))
      (fun w _ _ _ hf => (Finset.sup_lt_iff (Nat.two_pow_pos w)).2 fun i _ => hf i)).consequence
      (fun _ _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ => le_rfl)
  change RealizesBounded .exact
    (fun (p : BufRt × ℕ) =>
      bufWalkLoopGenProg ((p.1, (1, (0, p.2))), p.1.cTab) >>= fun (alive, leafRest) =>
        if alive = 0 then dfltProg () else leafProg (p.1, leafRest.1)) _ _ _ _
  have hwl := realizesBounded_bufWalkLoopGen
  realize
  all_goals
    rcases d with ⟨rt, rKey⟩
    dsimp only at *
    obtain ⟨hv, tr, mapFn, hrep, hvb⟩ := h
    obtain ⟨hsafe, hw_st, _, _, _, _, hw_a1⟩ :=
      bufWalkLoop_spec hv hrep hvb.bounds.1 hvb.bounds.2.2.1 rt.cTab 1 0 rKey hvb.bounds.1
    have hw1 := hw_a1 rfl
    first
    | exact hv.fits_const (by omega)
    | exact hsafe
    | exact hdflt hv
    | (rw [hw_st]
       rcases hwk : bufWalk rt.bChar tr.trieChild rKey rt.cTab 0 0 with _ | leaf
       · rw [hwk] at hw1
         omega
       · rw [hwk] at hw1
         obtain ⟨_, hw_eq, hlf_lt⟩ := hw1
         exact (congrArg (fun p => p.2.1) hw_eq) ▸ hpre hv hrep hvb hlf_lt)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
