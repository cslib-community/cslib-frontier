/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking

/-!
# Linearizability of Treiber's Fresh-Node Lock-Free `CAS` Stack

Forward simulation proof showing every reachable configuration of `treiberFreshNodeSystem` has a
linearizable concurrent history with respect to `stackSeqSpec` (`treiberFreshNode_isLinearizable`,
fresh-node step for #7501; after [Treiber1986]; [Hendler, Shavit, and Yerushalmi, §5, Lemma 5.13,
p. 214][HendlerShavitYerushalmi2004]), with linearization points at successful `pushCAS`, empty
`popRead`, and successful `popCAS`.

## Main results

* `Cslib.Distributed.ConcurrentObjects.treiberFreshNode_isLinearizable`: fresh-node step for #7501
  showing every reachable fresh-node Treiber stack configuration has a linearizable concurrent
  history with respect to `stackSeqSpec`.

## References

* [R. K. Treiber, *Systems Programming: Coping with Parallelism*][Treiber1986]
* [D. Hendler, N. Shavit, L. Yerushalmi,
  *A Scalable Lock-Free Stack Algorithm*][HendlerShavitYerushalmi2004]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Spine representation and forward inductive invariant for linearizability -/

section LinearizabilityProof

/-- Exclusive ownership of an unlinked newly allocated node index `node`. -/
private def TreiberPhase.OwnsNode {V : Type u} : TreiberPhase V → ℕ → Prop
  | .pushRead _ n, node => n = node
  | .pushCAS _ n _, node => n = node
  | _, _ => False

/-- `ValidSpine heap ptr spine` holds when traversing `next` pointers starting from `ptr` through
`heap` visits the exact in-bounds node indices `spine : List ℕ` and ends at `none`. -/
private def ValidSpine {V : Type u} (heap : List (StackNode V)) : Option ℕ → List ℕ → Prop
  | none, [] => True
  | some idx, headIdx :: rest =>
    idx = headIdx ∧ idx < heap.length ∧
      ∃ nd : StackNode V, heap[idx]? = some nd ∧ ValidSpine heap nd.next rest
  | _, _ => False

/-- Abstract LIFO stack `List V` read along `spine` in `heap`. -/
private def spineVals {V : Type u} (heap : List (StackNode V)) (spine : List ℕ) : List V :=
  spine.filterMap fun idx => (heap[idx]?).map StackNode.val

private theorem ValidSpine.mem_lt {V : Type u} {heap : List (StackNode V)} {ptr : Option ℕ}
    {spine : List ℕ} (h : ValidSpine heap ptr spine) :
    ∀ i ∈ spine, i < heap.length := by
  induction spine generalizing ptr with
  | nil => simp
  | cons hd rest ih =>
    rcases ptr with _ | idx
    · exact False.elim h
    · obtain ⟨rfl, hlt, _, _, hrest⟩ := h
      simpa only [List.mem_cons, forall_eq_or_imp, hlt, true_and] using ih hrest

private theorem ValidSpine.congr_heap {V : Type u} {heap₁ heap₂ : List (StackNode V)}
    {ptr : Option ℕ} {spine : List ℕ} (h : ValidSpine heap₁ ptr spine)
    (heq : ∀ i ∈ spine, heap₂[i]? = heap₁[i]? ∧ i < heap₂.length) :
    ValidSpine heap₂ ptr spine ∧ spineVals heap₂ spine = spineVals heap₁ spine := by
  induction spine generalizing ptr with
  | nil => cases ptr <;> simp_all [ValidSpine, spineVals]
  | cons hd rest ih =>
    cases ptr with
    | none => exact False.elim h
    | some idx =>
      obtain ⟨rfl, _, nd, hnd₁, hrest⟩ := h
      obtain ⟨hnd₂_eq, hlt₂⟩ := heq idx List.mem_cons_self
      obtain ⟨hsp₂, hvals₂⟩ := ih hrest fun i hi => heq i (List.mem_cons_of_mem _ hi)
      refine ⟨⟨rfl, hlt₂, nd, hnd₂_eq.trans hnd₁, hsp₂⟩, ?_⟩
      dsimp only [spineVals] at hvals₂ ⊢
      simp only [List.filterMap_cons, hnd₂_eq.trans hnd₁, hnd₁, Option.map_some, hvals₂]

/-- `EvalStack stk cs stkOut` holds when executing the completed stack calls `cs` sequentially from
`stk` produces responses matching `cs` and ends in abstract stack `stkOut`. -/
private def EvalStack {P V : Type u} :
    List V → List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)) →
      List V → Prop
  | stk, [], stkOut => stk = stkOut
  | stk, c :: rest, stkOut =>
    c.res = (stackStep stk c.op).2 ∧ EvalStack (stackStep stk c.op).1 rest stkOut

private theorem evalStack_snoc {P V : Type u} {stk stk₁ stk₂ : List V}
    {cs : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V))}
    (p : P) (op : StackOp V) (resp : StackResp V)
    (heval : EvalStack stk cs stk₁) (hstep : stackStep stk₁ op = (stk₂, resp)) :
    EvalStack stk (cs ++ [⟨p, (), op, resp⟩]) stk₂ := by
  induction cs generalizing stk with
  | nil =>
    exact heval ▸ ⟨by rw [hstep], congrArg Prod.fst hstep⟩
  | cons c rest ih =>
    exact ⟨heval.1, ih heval.2⟩

private theorem evalStack_mem_allowed {P V : Type u} {stk stk₁ : List V}
    {cs : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V))}
    (heval : EvalStack stk cs stk₁) :
    SeqSpec.evalMachine () stackStep stk (cs.flatMap OpCall.toEvents) := by
  induction cs generalizing stk with
  | nil => trivial
  | cons c rest ih =>
    rcases c with ⟨p, ⟨⟩, op, res⟩
    exact ⟨rfl, rfl, rfl, heval.1.symm, ih heval.2⟩

private def ProcHistoryMatch {P V : Type u} [DecidableEq P]
    (H R : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V))
    (p : P) : TreiberPhase V → Prop
  | .idle =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents
  | .pushAlloc v | .pushRead v _ | .pushCAS v _ _ =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () (.push v)]
  | .popRead | .popNext _ | .popCAS _ _ _ =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () .pop]
  | .returning resp =>
    History.procSubhistory R p = [.resp p () resp] ∧
      ∃ (cs : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)))
        (op : StackOp V),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () op]

private theorem procHistoryMatch_congr {P V : Type u} [DecidableEq P]
    {H₁ H₂ R₁ R₂ : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)}
    {q : P} {ph : TreiberPhase V}
    (hH : History.procSubhistory H₁ q = History.procSubhistory H₂ q)
    (hR : History.procSubhistory R₁ q = History.procSubhistory R₂ q)
    (h : ProcHistoryMatch H₂ R₂ q ph) :
    ProcHistoryMatch H₁ R₁ q ph := by
  cases ph <;> simpa only [ProcHistoryMatch, hH, hR] using h

private theorem wellFormed_of_procHistoryMatch {P V : Type u} [DecidableEq P]
    {H R : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)}
    {threads : P → TreiberPhase V}
    (hm : ∀ p, ProcHistoryMatch H R p (threads p)) :
    History.WellFormed (H ++ R) := by
  intro p
  rw [History.procSubhistory_append]
  have hp := hm p
  cases hph : threads p with
  | idle =>
    obtain ⟨hR, cs, hH⟩ := hph ▸ hp
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents cs
  | pushAlloc _ | pushRead _ _ | pushCAS _ _ _ | popRead | popNext _ | popCAS _ _ _ =>
    obtain ⟨hR, cs, hH⟩ := hph ▸ hp
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents_append_inv cs p () _
  | returning resp =>
    obtain ⟨hR, cs, op, hH⟩ := hph ▸ hp
    rw [hR, hH]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs)
        (History.length_flatMap_toEvents cs ▸ Nat.mul_mod_right 2 cs.length) p () op resp

/-- Heap and fresh-node ownership invariant relating `heap`, `spine`, and `threads`. -/
private structure NodeOwnershipInv {P V : Type u}
    (heap : List (StackNode V)) (spine : List ℕ) (threads : P → TreiberPhase V) : Prop where
  own_lt : ∀ p node, (threads p).OwnsNode node → node < heap.length
  own_not_spine : ∀ p node, (threads p).OwnsNode node → node ∉ spine
  own_uniq : ∀ p q node, (threads p).OwnsNode node → (threads q).OwnsNode node → p = q
  pushCAS_nd : ∀ p v node exp, threads p = .pushCAS v node exp → heap[node]? = some ⟨v, exp⟩
  popNext_ok : ∀ p top, threads p = .popNext top →
    top < heap.length ∧ ∀ q, ¬ (threads q).OwnsNode top
  popCAS_ok : ∀ p top nxt val, threads p = .popCAS top nxt val →
    top < heap.length ∧ (∀ q, ¬ (threads q).OwnsNode top) ∧ heap[top]? = some ⟨val, nxt⟩

/-- After updating `threads p` to `ph`, a thread owning `n` is either `p`, with `ph` owning `n`, or
another thread that already owned `n`. -/
private theorem ownsNode_update {P V : Type u} [DecidableEq P]
    {threads : P → TreiberPhase V} {p q : P} {ph : TreiberPhase V} {n : ℕ}
    (hq : (Function.update threads p ph q).OwnsNode n) :
    (q = p ∧ ph.OwnsNode n) ∨ (q ≠ p ∧ (threads q).OwnsNode n) := by
  by_cases hqp : q = p <;> simp_all

/-- After updating `threads p` to `ph ≠ x`, a thread in phase `x` is not `p` and was already in
phase `x`. -/
private theorem update_eq_of_ne {P V : Type u} [DecidableEq P]
    {threads : P → TreiberPhase V} {p q : P} {ph x : TreiberPhase V}
    (hq : Function.update threads p ph q = x) (hne : ph ≠ x) : q ≠ p ∧ threads q = x := by
  by_cases hqp : q = p <;> simp_all

/-- Updating `threads p` to a phase `ph` that owns no node and is not a `pushCAS`, `popNext`, or
`popCAS` phase preserves `NodeOwnershipInv`, for any `spine'` avoiding the nodes owned by the other
threads. -/
private theorem NodeOwnershipInv.update_no_own {P V : Type u} [DecidableEq P]
    {heap : List (StackNode V)} {spine spine' : List ℕ} {threads : P → TreiberPhase V}
    {p : P} {ph : TreiberPhase V} (hn : NodeOwnershipInv heap spine threads)
    (hsp : ∀ q n, q ≠ p → (threads q).OwnsNode n → n ∉ spine')
    (hph : ∀ n, ¬ ph.OwnsNode n := by exact nofun)
    (hpc : ∀ w n e, ph ≠ .pushCAS w n e := by exact nofun)
    (hpn : ∀ t, ph ≠ .popNext t := by exact nofun)
    (hpcas : ∀ t nx vl, ph ≠ .popCAS t nx vl := by exact nofun) :
    NodeOwnershipInv heap spine' (Function.update threads p ph) :=
  have hsub {q n} (hq : (Function.update threads p ph q).OwnsNode n) :
      q ≠ p ∧ (threads q).OwnsNode n :=
    (ownsNode_update hq).resolve_left fun h => hph n h.2
  { own_lt := fun q n hq => hn.own_lt q n (hsub hq).2
    own_not_spine := fun q n hq => hsp q n (hsub hq).1 (hsub hq).2
    own_uniq := fun q₁ q₂ n h₁ h₂ => hn.own_uniq q₁ q₂ n (hsub h₁).2 (hsub h₂).2
    pushCAS_nd := fun q w n e hq => hn.pushCAS_nd q w n e (update_eq_of_ne hq (hpc w n e)).2
    popNext_ok := fun q t hq =>
      have ⟨hlt, hno⟩ := hn.popNext_ok q t (update_eq_of_ne hq (hpn t)).2
      ⟨hlt, fun r hr => hno r (hsub hr).2⟩
    popCAS_ok := fun q t nx vl hq =>
      have ⟨hlt, hno, hnd⟩ := hn.popCAS_ok q t nx vl (update_eq_of_ne hq (hpcas t nx vl)).2
      ⟨hlt, fun r hr => hno r (hsub hr).2, hnd⟩ }

/-- Updating `threads p` to a phase owning the same nodes preserves every thread's ownership. -/
private theorem ownsNode_update_iff {P V : Type u} [DecidableEq P]
    {threads : P → TreiberPhase V} {p : P} {ph : TreiberPhase V}
    (hph : ∀ n, ph.OwnsNode n ↔ (threads p).OwnsNode n) (q : P) (n : ℕ) :
    (Function.update threads p ph q).OwnsNode n ↔ (threads q).OwnsNode n := by
  by_cases hqp : q = p <;> simp_all

/-- Updating `threads p` to a phase `ph` owning the same nodes, over a heap of the same length that
changes only at nodes owned by `p`, preserves `NodeOwnershipInv` given the facts it requires of a
`pushCAS`, `popNext`, or `popCAS` phase `ph`. -/
private theorem NodeOwnershipInv.update_owns_iff {P V : Type u} [DecidableEq P]
    {heap heap' : List (StackNode V)} {spine : List ℕ} {threads : P → TreiberPhase V}
    {p : P} {ph : TreiberPhase V} (hn : NodeOwnershipInv heap spine threads)
    (hlen : heap'.length = heap.length) (hown : ∀ n, ph.OwnsNode n ↔ (threads p).OwnsNode n)
    (hheap : ∀ n, ¬ (threads p).OwnsNode n → heap'[n]? = heap[n]?)
    (hpc : ∀ w n e, ph = .pushCAS w n e → heap'[n]? = some ⟨w, e⟩)
    (hpn : ∀ t, ph = .popNext t → t < heap.length ∧ ∀ q, ¬ (threads q).OwnsNode t)
    (hpcas : ∀ t nx vl, ph = .popCAS t nx vl →
      t < heap.length ∧ (∀ q, ¬ (threads q).OwnsNode t) ∧ heap'[t]? = some ⟨vl, nx⟩) :
    NodeOwnershipInv heap' spine (Function.update threads p ph) where
  own_lt q n hq := hlen ▸ hn.own_lt q n ((ownsNode_update_iff hown q n).mp hq)
  own_not_spine q n hq := hn.own_not_spine q n ((ownsNode_update_iff hown q n).mp hq)
  own_uniq q₁ q₂ n h₁ h₂ := hn.own_uniq q₁ q₂ n ((ownsNode_update_iff hown q₁ n).mp h₁)
    ((ownsNode_update_iff hown q₂ n).mp h₂)
  pushCAS_nd q w n exp hq := by
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self] at hq
      exact hpc w n exp hq
    · rw [Function.update_of_ne hqp] at hq
      have hq_own : (threads q).OwnsNode n := by
        rw [hq]
        rfl
      rw [hheap n fun hp => hqp (hn.own_uniq q p n hq_own hp)]
      exact hn.pushCAS_nd q w n exp hq
  popNext_ok q top hq := by
    obtain ⟨hlt, hno⟩ := (eq_or_ne q p).elim
      (fun hqp => hpn top (by simpa [hqp] using hq))
      (fun hqp => hn.popNext_ok q top (by simpa [hqp] using hq))
    exact ⟨hlen ▸ hlt, fun r hr => hno r ((ownsNode_update_iff hown r top).mp hr)⟩
  popCAS_ok q top nxt val hq := by
    obtain ⟨hlt, hno, hnd⟩ := (eq_or_ne q p).elim
      (fun hqp => hpcas top nxt val (by simpa [hqp] using hq))
      (fun hqp =>
        have ⟨hlt, hno, hnd⟩ := hn.popCAS_ok q top nxt val (by simpa [hqp] using hq)
        ⟨hlt, hno, (hheap top (hno p)).trans hnd⟩)
    exact ⟨hlen ▸ hlt, fun r hr => hno r ((ownsNode_update_iff hown r top).mp hr), hnd⟩

/-- Appending a fresh node `[⟨v, none⟩]` at `heap.length` while transitioning `p` into
`.pushRead v heap.length` preserves `NodeOwnershipInv` whenever `spine` lies inside `heap`. -/
private theorem NodeOwnershipInv.alloc {P V : Type u} [DecidableEq P]
    {heap : List (StackNode V)} {spine : List ℕ} {threads : P → TreiberPhase V}
    {p : P} {v : V} (hn : NodeOwnershipInv heap spine threads)
    (hsp_lt : ∀ i ∈ spine, i < heap.length) :
    NodeOwnershipInv (heap ++ [⟨v, none⟩]) spine
      (Function.update threads p (.pushRead v heap.length)) := by
  have hlen : (heap ++ [(⟨v, none⟩ : StackNode V)]).length = heap.length + 1 :=
    List.length_append ..
  have hown {q n}
      (hq : (Function.update threads p (.pushRead v heap.length) q).OwnsNode n) :
      (q = p ∧ n = heap.length) ∨
        (q ≠ p ∧ (threads q).OwnsNode n ∧ n < heap.length) :=
    (ownsNode_update hq).imp (fun h => ⟨h.1, h.2.symm⟩) fun h => ⟨h.1, h.2, hn.own_lt q n h.2⟩
  refine
    { own_lt := fun q n hq => ?_
      own_not_spine := fun q n hq hmem => ?_
      own_uniq := fun q₁ q₂ n h₁ h₂ => ?_
      pushCAS_nd := fun q w n exp hq => ?_
      popNext_ok := fun q top hq => ?_
      popCAS_ok := fun q top nxt val hq => ?_ }
  · rw [hlen]
    rcases hown hq with ⟨-, rfl⟩ | ⟨-, -, h⟩ <;> omega
  · rcases hown hq with ⟨-, rfl⟩ | ⟨-, h, -⟩
    · exact absurd (hsp_lt _ hmem) (Nat.lt_irrefl _)
    · exact hn.own_not_spine q n h hmem
  · rcases hown h₁ with ⟨rfl, rfl⟩ | ⟨-, h₁, hlt₁⟩ <;>
      rcases hown h₂ with ⟨rfl, h⟩ | ⟨-, h₂, hlt₂⟩ <;>
      first | rfl | omega | exact hn.own_uniq q₁ q₂ n h₁ h₂
  · obtain ⟨-, hq⟩ := update_eq_of_ne hq nofun
    rw [List.getElem?_append_left (hn.own_lt q n (hq ▸ rfl))]
    exact hn.pushCAS_nd q w n exp hq
  · obtain ⟨hlt, hno⟩ := hn.popNext_ok q top (update_eq_of_ne hq nofun).2
    exact ⟨hlen ▸ Nat.lt_succ_of_lt hlt, fun r hr =>
      (hown hr).elim (fun h => by omega) fun h => hno r h.2.1⟩
  · obtain ⟨hlt, hno, hnd⟩ := hn.popCAS_ok q top nxt val (update_eq_of_ne hq nofun).2
    exact ⟨hlen ▸ Nat.lt_succ_of_lt hlt, fun r hr =>
      (hown hr).elim (fun h => by omega) fun h => hno r h.2.1,
      (List.getElem?_append_left hlt).trans hnd⟩

/-- Forward inductive invariant of `TreiberFreshNodeState` maintaining the heap spine, fresh-node
ownership disjointness, pending response extension `R` for `.returning` threads, and linearized
call sequence `S_calls`. -/
private def TreiberInv {P V : Type u} [DecidableEq P] (s : TreiberFreshNodeState P V) : Prop :=
  ∃ (spine : List ℕ)
    (R : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V))
    (S_calls : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V))),
    ValidSpine s.heap s.head spine ∧
    NodeOwnershipInv s.heap spine s.threads ∧
    EvalStack ([] : List V) S_calls (spineVals s.heap spine) ∧
    History.IsRespList R ∧
    (∀ p, ProcHistoryMatch s.history R p (s.threads p)) ∧
    History.Equivalent (History.complete (s.history ++ R)) (S_calls.flatMap OpCall.toEvents) ∧
    (∀ e₀ e₁, History.IsCompletedOp (s.history ++ R) e₀ →
      History.IsCompletedOp (s.history ++ R) e₁ →
      History.prec s.history e₀ e₁ → History.prec (S_calls.flatMap OpCall.toEvents) e₀ e₁)

private theorem treiberInv_init (P V : Type u) [DecidableEq P] :
    TreiberInv (treiberFreshNodeInit P V) := by
  exact ⟨[], [], [], trivial, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, rfl, nofun,
    fun _ => ⟨rfl, [], rfl⟩, fun _ => rfl, fun _ _ hc₀ _ _ => by
      simp [treiberFreshNodeInit, History.isCompletedOp_iff_lt_length] at hc₀⟩

private theorem treiberInv_invoke_op {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {p : P} (op : StackOp V) (ph : TreiberPhase V)
    (hinv : TreiberInv s) (hp_idle : s.threads p = .idle)
    (hpm_ph : ∀ H R, ProcHistoryMatch H R p ph = (History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () op]))
    (hph_no_own : ∀ n, ¬ ph.OwnsNode n := by exact nofun)
    (hph_not_pc : ∀ w n e, ph ≠ .pushCAS w n e := by exact nofun)
    (hph_not_pn : ∀ t, ph ≠ .popNext t := by exact nofun)
    (hph_not_popc : ∀ t nx vl, ph ≠ .popCAS t nx vl := by exact nofun) :
    TreiberInv
      { s with
        threads := Function.update s.threads p ph
        history := s.history ++ [.inv p () op] } := by
  obtain ⟨spine, R, S_calls, hsp, hnode, heval, hR_resp, hpm, heqS, hprecS⟩ := hinv
  have hwf' := wellFormed_of_procHistoryMatch hpm
  obtain ⟨hRp_nil, cs_p, hHp⟩ := (hp_idle ▸ hpm p :)
  obtain ⟨_, heq_new, hprec_new⟩ :=
    History.append_pending_inv_extension (Op := fun _ : Unit => StackOp V)
      (Resp := fun _ : Unit => StackResp V) (x := ()) op hwf' heqS hprecS hHp hRp_nil
  refine ⟨spine, R, S_calls, hsp, hnode.update_no_own (fun q n _ => hnode.own_not_spine q n)
    hph_no_own hph_not_pc hph_not_pn hph_not_popc, heval, hR_resp, ?_, heq_new, hprec_new⟩
  intro q
  dsimp only
  by_cases hqp : q = p
  · subst hqp
    rw [Function.update_self, hpm_ph]
    exact ⟨hRp_nil, cs_p, by simp only [History.procSubhistory_append, hHp,
      History.procSubhistory_cons, Event.proc_inv, ↓reduceIte, History.procSubhistory_nil]⟩
  · rw [Function.update_of_ne hqp]
    refine procHistoryMatch_congr ?_ rfl (hpm q)
    simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_inv,
      Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]

private theorem treiberInv_invoke {P V : Type u} [DecidableEq P]
    {s s' : TreiberFreshNodeState P V} {p : P}
    (hinv : TreiberInv s) (htr : treiberFreshNodeInvoke s p s') :
    TreiberInv s' := by
  obtain ⟨hp_idle, ⟨v, rfl⟩ | rfl⟩ := htr
  · exact treiberInv_invoke_op (.push v) (.pushAlloc v) hinv hp_idle fun _ _ => rfl
  · exact treiberInv_invoke_op .pop .popRead hinv hp_idle fun _ _ => rfl

/-- Shared helper updating `(R, S_calls)` when an active unlinearized operation `op` of process `p`
linearizes with response `resp` and new abstract stack `stk'` (without modifying `s.history`). -/
private theorem linearize_step_witness {P V : Type u} [DecidableEq P]
    {H R : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)}
    {S_calls : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V))}
    {threads : P → TreiberPhase V}
    {stk stk' : List V} {p : P} {op : StackOp V} {resp : StackResp V}
    {cs_p : List (OpCall P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V))}
    (heval : EvalStack ([] : List V) S_calls stk)
    (hstep_stk : stackStep stk op = (stk', resp))
    (hR_resp : History.IsRespList R)
    (hpm : ∀ q, ProcHistoryMatch H R q (threads q))
    (heqS : History.Equivalent (History.complete (H ++ R)) (S_calls.flatMap OpCall.toEvents))
    (hprecS : ∀ e₀ e₁, History.IsCompletedOp (H ++ R) e₀ →
      History.IsCompletedOp (H ++ R) e₁ →
      History.prec H e₀ e₁ → History.prec (S_calls.flatMap OpCall.toEvents) e₀ e₁)
    (hHp : History.procSubhistory H p = cs_p.flatMap OpCall.toEvents ++ [.inv p () op])
    (hRp_nil : History.procSubhistory R p = []) :
    let R₁ := R ++ [.resp p () resp]
    let S_calls' := S_calls ++ [⟨p, (), op, resp⟩]
    EvalStack ([] : List V) S_calls' stk' ∧
      History.IsRespList R₁ ∧
      (∀ q, ProcHistoryMatch H R₁ q (Function.update threads p (.returning resp) q)) ∧
      History.Equivalent (History.complete (H ++ R₁)) (S_calls'.flatMap OpCall.toEvents) ∧
      (∀ e₀ e₁, History.IsCompletedOp (H ++ R₁) e₀ →
        History.IsCompletedOp (H ++ R₁) e₁ →
        History.prec H e₀ e₁ → History.prec (S_calls'.flatMap OpCall.toEvents) e₀ e₁) := by
  intro R₁ S_calls'
  have hwf' := wellFormed_of_procHistoryMatch hpm
  have hseqS := History.isSequential_flatMap_toEvents S_calls
  obtain ⟨hR₁_resp, _, _, heqS', hprecS'⟩ :=
    History.linearize_pending_in_extension (Op := fun _ : Unit => StackOp V)
      (Resp := fun _ : Unit => StackResp V) (x := ()) resp hR_resp hwf' hseqS heqS hprecS hHp
      hRp_nil
  have hS'_eq : S_calls'.flatMap OpCall.toEvents =
      S_calls.flatMap OpCall.toEvents ++ [.inv p () op, .resp p () resp] := by
    simp only [S_calls', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, OpCall.toEvents]
  rw [← hS'_eq] at heqS' hprecS'
  refine ⟨evalStack_snoc p op resp heval hstep_stk, hR₁_resp, ?_, heqS', hprecS'⟩
  intro q
  by_cases hqp : q = p
  · subst hqp
    rw [Function.update_self]
    refine ⟨?_, cs_p, op, hHp⟩
    simp only [R₁, History.procSubhistory_append, hRp_nil, List.nil_append,
      History.procSubhistory_cons, Event.proc_resp, ↓reduceIte, History.procSubhistory_nil]
  · rw [Function.update_of_ne hqp]
    have hR₁_q : History.procSubhistory R₁ q = History.procSubhistory R q := by
      simp only [R₁, History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
        Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
    exact procHistoryMatch_congr rfl hR₁_q (hpm q)

private theorem procHistoryMatch_update_same {P V : Type u} [DecidableEq P]
    {H R : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)}
    {threads : P → TreiberPhase V} {p : P} {ph : TreiberPhase V}
    (hpm : ∀ q, ProcHistoryMatch H R q (threads q))
    (hp : ProcHistoryMatch H R p ph) :
    ∀ q, ProcHistoryMatch H R q (Function.update threads p ph q) := by
  intro q
  by_cases hqp : q = p <;> simp_all

private theorem treiberInv_exec {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {p : P}
    (hinv : TreiberInv s) (hact : s.threads p ≠ .idle) :
    TreiberInv (treiberFreshNodeStep s p).1 := by
  obtain ⟨spine, R, S_calls, hsp, hnode, heval, hR_resp, hpm, heqS, hprecS⟩ := hinv
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | pushAlloc v =>
    rw [treiberFreshNodeStep, htp]
    dsimp only
    have hsp_mem_lt := hsp.mem_lt
    have hlen : (s.heap ++ [(⟨v, none⟩ : StackNode V)]).length = s.heap.length + 1 :=
      List.length_append ..
    obtain ⟨hsp', hvals'⟩ := hsp.congr_heap (heap₂ := s.heap ++ [⟨v, none⟩]) fun i hi =>
      ⟨List.getElem?_append_left (hsp_mem_lt i hi), hlen ▸ Nat.lt_succ_of_lt (hsp_mem_lt i hi)⟩
    exact ⟨spine, R, S_calls, hsp', hnode.alloc hsp_mem_lt, hvals'.symm ▸ heval, hR_resp,
      procHistoryMatch_update_same hpm (htp ▸ hpm p :), heqS, hprecS⟩
  | pushRead v node =>
    simp only [treiberFreshNodeStep, htp]
    have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
    have hnode_lt : node < s.heap.length := hnode.own_lt p node hp_own
    have hnode_nsp : node ∉ spine := hnode.own_not_spine p node hp_own
    have hsp_mem_lt := hsp.mem_lt
    obtain ⟨hsp', hvals'⟩ := hsp.congr_heap (heap₂ := s.heap.set node ⟨v, s.head⟩) fun i hi => by
      have hine : node ≠ i := fun h => hnode_nsp (h ▸ hi)
      exact ⟨List.getElem?_set_ne hine, (List.length_set ..).symm ▸ hsp_mem_lt i hi⟩
    refine ⟨spine, R, S_calls, hsp', hnode.update_owns_iff (List.length_set ..)
      (fun _ => htp ▸ Iff.rfl)
      (fun n hn => List.getElem?_set_ne fun (h : node = n) => hn (h ▸ hp_own))
      (fun _ _ _ hq => by
        cases hq
        exact List.getElem?_set_self hnode_lt) nofun nofun,
      hvals'.symm ▸ heval, hR_resp, procHistoryMatch_update_same hpm (htp ▸ hpm p :), heqS,
      hprecS⟩
  | pushCAS v node exp =>
    rw [treiberFreshNodeStep, htp]
    by_cases hc : s.head = exp
    · -- Linearization point 1: `pushCAS` succeeds (`s.head = exp`), pushing `node` onto `spine`.
      simp only [hc, ↓reduceIte]
      have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
      have hnode_lt : node < s.heap.length := hnode.own_lt p node hp_own
      have hnd_eq : s.heap[node]? = some ⟨v, exp⟩ := hnode.pushCAS_nd p v node exp htp
      rw [hc] at hsp
      have hsp_new : ValidSpine s.heap (some node) (node :: spine) :=
        ⟨rfl, hnode_lt, ⟨v, exp⟩, hnd_eq, hsp⟩
      have hvals_new : spineVals s.heap (node :: spine) = v :: spineVals s.heap spine := by
        simp only [spineVals, List.filterMap_cons, hnd_eq, Option.map_some]
      obtain ⟨hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
      obtain ⟨heval', hR₁_resp, hpm', heqS', hprecS'⟩ :=
        linearize_step_witness (resp := .pushAck) (stk' := spineVals s.heap (node :: spine))
          heval (by
            dsimp only [stackStep]
            rw [← hvals_new]) hR_resp hpm heqS hprecS hHp hRp_nil
      refine ⟨node :: spine, _, _, hsp_new, hnode.update_no_own fun q n hqp hq_own hmem => ?_,
        heval', hR₁_resp, hpm', heqS', hprecS'⟩
      rcases List.mem_cons.mp hmem with rfl | hsp_mem
      · exact hqp (hnode.own_uniq q p n hq_own hp_own)
      · exact hnode.own_not_spine q n hq_own hsp_mem
    · simp only [hc, ↓reduceIte]
      exact ⟨spine, R, S_calls, hsp, hnode.update_owns_iff rfl (fun _ => htp ▸ Iff.rfl)
        (fun _ _ => rfl) nofun nofun nofun, heval, hR_resp,
        procHistoryMatch_update_same hpm (htp ▸ hpm p :), heqS, hprecS⟩
  | popRead =>
    rw [treiberFreshNodeStep, htp]
    cases hh : s.head with
    | none =>
      -- Linearization point 2: `popRead` observes `s.head = none`, linearizing empty `pop → none`.
      rw [hh] at hsp
      cases spine with
      | cons _ _ => exact False.elim hsp
      | nil =>
        obtain ⟨hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
        obtain ⟨heval', hR₁_resp, hpm', heqS', hprecS'⟩ :=
          linearize_step_witness heval rfl hR_resp hpm heqS hprecS hHp hRp_nil
        exact ⟨[], _, _, trivial, hnode.update_no_own nofun,
          heval', hR₁_resp, hpm', heqS', hprecS'⟩
    | some top =>
      rw [hh] at hsp
      cases spine with
      | nil => exact False.elim hsp
      | cons hd rest =>
        obtain ⟨rfl, hlt, htl⟩ := hsp
        exact ⟨top :: rest, R, S_calls, ⟨rfl, hlt, htl⟩, hnode.update_owns_iff rfl
          (fun _ => htp ▸ Iff.rfl) (fun _ _ => rfl) nofun (by
            rintro _ ⟨⟩
            exact ⟨hlt, fun r hr => hnode.own_not_spine r top hr List.mem_cons_self⟩)
          nofun, heval, hR_resp, procHistoryMatch_update_same hpm (htp ▸ hpm p :), heqS, hprecS⟩
  | popNext top =>
    obtain ⟨htop_lt, htop_no⟩ := hnode.popNext_ok p top htp
    have hget : s.heap[top]? = some s.heap[top] := List.getElem?_eq_getElem htop_lt
    simp only [treiberFreshNodeStep, htp, hget]
    exact ⟨spine, R, S_calls, hsp, hnode.update_owns_iff rfl (fun _ => htp ▸ Iff.rfl)
      (fun _ _ => rfl) nofun nofun (fun _ _ _ hq => by
        cases hq
        exact ⟨htop_lt, htop_no, hget⟩),
      heval, hR_resp, procHistoryMatch_update_same hpm (htp ▸ hpm p :), heqS, hprecS⟩
  | popCAS top nxt retVal =>
    rw [treiberFreshNodeStep, htp]
    by_cases hc : s.head = some top
    · -- Linearization point 3: `popCAS` succeeds (`s.head = some top`), popping `top` from `spine`.
      simp only [hc, ↓reduceIte]
      obtain ⟨_, _, hnd_top⟩ := hnode.popCAS_ok p top nxt retVal htp
      rw [hc] at hsp
      cases spine with
      | nil => exact False.elim hsp
      | cons hd rest =>
        obtain ⟨rfl, _, nd, hnd', hsp_rest⟩ := hsp
        cases hnd_top.symm.trans hnd'
        have hvals_cons : spineVals s.heap (top :: rest) = retVal :: spineVals s.heap rest := by
          simp only [spineVals, List.filterMap_cons, hnd_top, Option.map_some]
        obtain ⟨hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
        obtain ⟨heval', hR₁_resp, hpm', heqS', hprecS'⟩ :=
          linearize_step_witness (resp := .popRet (some retVal)) heval (by
            rw [hvals_cons]
            rfl) hR_resp hpm heqS hprecS hHp hRp_nil
        exact ⟨rest, _, _, hsp_rest, hnode.update_no_own fun q n _ hq hm =>
          hnode.own_not_spine q n hq (List.mem_cons_of_mem _ hm), heval', hR₁_resp, hpm', heqS',
          hprecS'⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨spine, R, S_calls, hsp, hnode.update_no_own fun q n _ => hnode.own_not_spine q n,
        heval, hR_resp, procHistoryMatch_update_same hpm (htp ▸ hpm p :), heqS, hprecS⟩
  | returning resp =>
    simp only [treiberFreshNodeStep, htp]
    have hwf' := wellFormed_of_procHistoryMatch hpm
    obtain ⟨hRp_eq, cs_p, op_p, hHp⟩ := (htp ▸ hpm p :)
    obtain ⟨hR'_resp, _, _, heq_fl, hprec_fl⟩ :=
      History.flush_resp_from_extension hR_resp hwf' heqS hprecS hRp_eq
    refine ⟨spine, _, S_calls, hsp, hnode.update_no_own fun q n _ => hnode.own_not_spine q n,
      heval, hR'_resp, ?_, heq_fl, hprec_fl⟩
    intro q
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self, ProcHistoryMatch]
      refine ⟨by simp +contextual [History.procSubhistory, List.filter_filter],
        cs_p ++ [⟨q, (), op_p, resp⟩], ?_⟩
      simp only [History.procSubhistory_append, hHp, History.procSubhistory_cons,
        Event.proc_resp, ↓reduceIte, History.procSubhistory_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, OpCall.toEvents,
        List.append_assoc, List.cons_append, List.nil_append]
    · simp only [Function.update_of_ne hqp]
      refine procHistoryMatch_congr (by
        simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
          Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]) ?_ (hpm q)
      simp only [History.procSubhistory, List.filter_filter]
      exact List.filter_congr fun e _ => by by_cases h : e.proc = q <;> simp [h, hqp]

private theorem treiberInv_of_reachable {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} (hs : (treiberFreshNodeSystem P V).Reachable s) :
    TreiberInv s := by
  refine ProgressSystem.Reachable.induction (treiberInv_init P V) ?_ hs
  intro s₁ lbl s₂ _ htr hinv
  cases lbl with
  | invoke p => exact treiberInv_invoke hinv htr
  | exec p done =>
    dsimp only [treiberFreshNodeSystem] at htr
    exact (Prod.mk.inj htr.2).1 ▸ treiberInv_exec hinv htr.1

end LinearizabilityProof

/-- Fresh-node model step for #7501, not the cited endpoint (after [Treiber1986];
[Hendler, Shavit, and Yerushalmi, §5, Lemma 5.13, p. 214][HendlerShavitYerushalmi2004]): for every
reachable configuration `s` of `treiberFreshNodeSystem P V`, the recorded concurrent history
`s.history` is linearizable with respect to the sequential LIFO stack specification
`stackSeqSpec V`, leaving the ABA version-tagged free-list recycling model open in #7501. -/
theorem treiberFreshNode_isLinearizable {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} (hs : (treiberFreshNodeSystem P V).Reachable s) :
    IsLinearizable (fun _ : Unit => stackSeqSpec V) s.history := by
  obtain ⟨spine, R, S_calls, _, _, heval, hR_resp, hpm, heqS, hprecS⟩ :=
    treiberInv_of_reachable hs
  refine ⟨s.history ++ R, ⟨R, hR_resp, rfl, wellFormed_of_procHistoryMatch hpm⟩,
    S_calls.flatMap OpCall.toEvents, History.isSequential_flatMap_toEvents S_calls, ?_,
    heqS, hprecS⟩
  rintro ⟨⟩
  rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl, mem_stackSeqSpec_allowed]
  exact evalStack_mem_allowed heval

end Cslib.Distributed.ConcurrentObjects
