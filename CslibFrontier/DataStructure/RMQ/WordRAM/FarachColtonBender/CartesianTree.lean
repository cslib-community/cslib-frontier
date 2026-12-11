/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.RootedTree

/-!
# Linear-Time Monotonic-Stack Cartesian Tree and RMQ-to-LCA Reduction

This module formalizes the linear-time right-spine monotonic-stack Cartesian tree construction
on an array `A : Fin n → ℕ` (`0 < n`), proves that the resulting tree satisfies both index-BST
and min-heap invariants, and establishes the exact general-array RMQ-to-LCA reduction of Bender
and Farach-Colton (LATIN 2000).

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.CartesianState`: state of the right-spine
  monotonic-stack Cartesian tree builder.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.popWhileGt`, `cartesianStep`,
  `cartesianInit`, `cartesianRun`: functional linear-time Cartesian tree construction.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianChildren`, `cartesianTree`:
  packaging of the final Cartesian tree as a `RootedTree n`.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.cartesianTree_ancestor_le`: min-heap
  monotonicity along ancestor paths in `cartesianTree A hn`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.isRMQ_lca_cartesianTree`: for every
  `l ≤ r < n`, `(cartesianTree A hn).lca l r` is an exact RMQ index of `A` on `[l, r]`.

## Implementation notes

* The prefix invariant `CartesianInv` tracks explicit half-open BST intervals `[lo u, hi u)` for
  every processed vertex `u < k`, with `u ∈ stack ↔ hi u = k`. Sub-invariants (`CartesianInterval`,
  `CartesianLeftInv`, `CartesianRightInv`, `CartesianParentInv`, `CartesianUnproc`) are
  `Prop`-valued structures with named fields to avoid nested conjunction projections.
* Node depth is computed by fuel-bounded parent recursion `cartesianDepthAux st n`, shown
  fuel-independent via strictly increasing interval width `hi u - lo u`.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

/-- State of the linear-time right-spine monotonic-stack Cartesian tree construction on `Fin n`.
`stack` stores the current right spine from deepest (head/top) to root (last). -/
structure CartesianState (n : ℕ) where
  /-- Left child pointer (`none` if absent). -/
  left : Fin n → Option (Fin n)
  /-- Right child pointer (`none` if absent). -/
  right : Fin n → Option (Fin n)
  /-- Parent pointer (`none` for the current root and unprocessed vertices). -/
  parent : Fin n → Option (Fin n)
  /-- Left endpoint of the BST interval `[lo u, hi u)` owned by `u`. -/
  lo : Fin n → ℕ
  /-- Right endpoint (exclusive) of the BST interval `[lo u, hi u)` owned by `u`. -/
  hi : Fin n → ℕ
  /-- Current right spine, with top of stack at the head. -/
  stack : List (Fin n)

/-- Pop elements from `stack` while `A i < A top`, returning `(lastPopped, remainingStack)`. -/
@[expose] def popWhileGt {n : ℕ} (A : Fin n → ℕ) (i : Fin n) :
    List (Fin n) → Option (Fin n) → Option (Fin n) × List (Fin n)
  | [], last => (last, [])
  | top :: rest, last =>
    if A i < A top then popWhileGt A i rest (some top) else (last, top :: rest)

/-- One outer iteration of the monotonic-stack Cartesian tree builder at index `i`. -/
@[expose] def cartesianStep {n : ℕ} (A : Fin n → ℕ) (st : CartesianState n) (i : Fin n) :
    CartesianState n :=
  let (last, rem) := popWhileGt A i st.stack none
  let left' := Function.update st.left i last
  let right' := match rem with
    | [] => st.right
    | p :: _ => Function.update st.right p (some i)
  let parent1 := match rem with
    | [] => Function.update st.parent i none
    | p :: _ => Function.update st.parent i (some p)
  let parent' := match last with
    | none => parent1
    | some c => Function.update parent1 c (some i)
  let lo_i := match last with
    | none => i.val
    | some c => st.lo c
  let lo' := Function.update st.lo i lo_i
  let hi' := fun u =>
    if u = i then i.val + 1
    else if u ∈ rem then i.val + 1
    else st.hi u
  ⟨left', right', parent', lo', hi', i :: rem⟩

/-- Initial empty Cartesian tree state before processing any index. -/
@[expose] def cartesianInit (n : ℕ) : CartesianState n :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun u => u.val, fun u => u.val + 1, []⟩

/-- Run `cartesianStep` sequentially on indices `0, 1, ..., k - 1`. -/
@[expose] def cartesianRun {n : ℕ} (A : Fin n → ℕ) : ∀ k ≤ n, CartesianState n
  | 0, _ => cartesianInit n
  | k + 1, hk => cartesianStep A (cartesianRun A k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

/-- Valid half-open BST interval `[lo u, hi u) ⊆ [0, k)` containing `u`. -/
private structure CartesianInterval {n : ℕ} (st : CartesianState n) (k : ℕ) (u : Fin n) : Prop where
  lo_le : st.lo u ≤ u.val
  lt_hi : u.val < st.hi u
  hi_le : st.hi u ≤ k

/-- Left-child BST interval and parent-link invariant for `st.left u = some l`. -/
private structure CartesianLeftInv {n : ℕ} (st : CartesianState n) (u l : Fin n) : Prop where
  lt : l.val < u.val
  parent_eq : st.parent l = some u
  lo_eq : st.lo l = st.lo u
  hi_eq : st.hi l = u.val

/-- Right-child BST interval and parent-link invariant for `st.right u = some r`. -/
private structure CartesianRightInv {n : ℕ} (st : CartesianState n) (k : ℕ) (u r : Fin n) :
    Prop where
  lt : u.val < r.val
  lt_k : r.val < k
  parent_eq : st.parent r = some u
  lo_eq : st.lo r = u.val + 1
  hi_eq : st.hi r = st.hi u

/-- Parent invariant for a processed node `u` with `st.parent u = some p`. -/
private structure CartesianParentInv {n : ℕ} (A : Fin n → ℕ) (st : CartesianState n) (k : ℕ)
    (u p : Fin n) : Prop where
  lt_k : p.val < k
  val_le : A p ≤ A u
  is_child : st.left p = some u ∨ st.right p = some u

/-- Unprocessed nodes (`k ≤ u.val`) have all child and parent pointers set to `none`. -/
private structure CartesianUnproc {n : ℕ} (st : CartesianState n) (u : Fin n) : Prop where
  left_none : st.left u = none
  right_none : st.right u = none
  parent_none : st.parent u = none

/-- Structural invariant of `CartesianState` after processing prefix `[0, k)`. -/
private structure CartesianInv {n : ℕ} (A : Fin n → ℕ) (k : ℕ) (st : CartesianState n) :
    Prop where
  stack_lt : ∀ u ∈ st.stack, u.val < k
  stack_ne : 0 < k → st.stack ≠ []
  stack_sorted : st.stack.Pairwise (fun a b => b.val < a.val)
  stack_val : st.stack.Pairwise (fun a b => A b ≤ A a)
  stack_links : ∀ j (hj : j + 1 < st.stack.length),
    st.parent st.stack[j] = some st.stack[j + 1] ∧
    st.right st.stack[j + 1] = some st.stack[j]
  stack_head_right : ∀ hne : st.stack ≠ [], st.right (st.stack.head hne) = none
  stack_last_parent : ∀ hne : st.stack ≠ [], st.parent (st.stack.getLast hne) = none
  interval_valid : ∀ u : Fin n, u.val < k → CartesianInterval st k u
  mem_stack_iff : ∀ u : Fin n, u.val < k → (u ∈ st.stack ↔ st.hi u = k)
  left_inv : ∀ u : Fin n, u.val < k →
    match st.left u with
    | none => st.lo u = u.val
    | some l => CartesianLeftInv st u l
  right_inv : ∀ u : Fin n, u.val < k →
    match st.right u with
    | none => st.hi u = u.val + 1
    | some r => CartesianRightInv st k u r
  parent_inv : ∀ u : Fin n, u.val < k →
    match st.parent u with
    | none => ∃ hne : st.stack ≠ [], u = st.stack.getLast hne
    | some p => CartesianParentInv A st k u p
  unproc : ∀ u : Fin n, k ≤ u.val → CartesianUnproc st u

/-- Consequences when `popWhileGt` pops nothing (`last = none`). -/
private structure LastPoppedNone {n : ℕ} (st : CartesianState n) (k : ℕ)
    (popped rem : List (Fin n)) : Prop where
  popped_nil : popped = []
  k_eq_zero : rem = [] → k = 0
  right_head : ∀ p ps, rem = p :: ps → st.right p = none
  hi_head : ∀ p ps, rem = p :: ps → st.hi p = k

/-- Link properties of the last popped node `c` when the remaining stack is `p :: ps`. -/
private structure LastPoppedCons {n : ℕ} (st : CartesianState n) (c p : Fin n) : Prop where
  parent_eq : st.parent c = some p
  right_eq : st.right p = some c
  lo_eq : st.lo c = p.val + 1

/-- Consequences when `popWhileGt` pops a nonempty prefix ending at `c` (`last = some c`). -/
private structure LastPoppedSome {n : ℕ} (A : Fin n → ℕ) (st : CartesianState n) (k : ℕ)
    (i c : Fin n) (popped rem : List (Fin n)) : Prop where
  mem_popped : c ∈ popped
  val_lt : A i < A c
  hi_eq : st.hi c = k
  parent_nil : rem = [] → st.parent c = none
  lo_nil : rem = [] → st.lo c = 0
  of_rem_cons : ∀ p ps, rem = p :: ps → LastPoppedCons st c p

private theorem popWhileGt_spec {n : ℕ} (A : Fin n → ℕ) (i : Fin n) :
    ∀ (stk : List (Fin n)) (acc : Option (Fin n)),
      ∃ popped : List (Fin n),
        stk = popped ++ (popWhileGt A i stk acc).2 ∧
        (∀ x ∈ popped, A i < A x) ∧
        (match (popWhileGt A i stk acc).2 with
         | [] => True
         | p :: _ => A p ≤ A i) ∧
        (popWhileGt A i stk acc).1 =
          match popped.getLast? with
          | none => acc
          | some c => some c := by
  intro stk
  induction stk with
  | nil =>
    intro acc
    exact ⟨[], rfl, by simp, trivial, by simp [popWhileGt]⟩
  | cons top rest ih =>
    intro acc
    dsimp only [popWhileGt]
    split_ifs with hlt
    · obtain ⟨popped, hsplit, hall, hrem, hlast⟩ := ih (some top)
      refine ⟨top :: popped, congrArg (top :: ·) hsplit, ?_, hrem, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact hall x hx'
      · rw [hlast]
        cases popped with
        | nil => rfl
        | cons x xs =>
          simp only [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
    · exact ⟨[], rfl, by simp, Nat.le_of_not_lt hlt, rfl⟩

private theorem cartesianInv_init {n : ℕ} (A : Fin n → ℕ) :
    CartesianInv A 0 (cartesianInit n) where
  stack_lt _ h := by simp [cartesianInit] at h
  stack_ne h := by omega
  stack_sorted := List.Pairwise.nil
  stack_val := List.Pairwise.nil
  stack_links _ hj := by simp [cartesianInit] at hj
  stack_head_right hne := absurd rfl hne
  stack_last_parent hne := absurd rfl hne
  interval_valid _ hu := by omega
  mem_stack_iff _ hu := by omega
  left_inv _ hu := by omega
  right_inv _ hu := by omega
  parent_inv _ hu := by omega
  unproc _ _ := ⟨rfl, rfl, rfl⟩

private theorem cartesianInv_step {n : ℕ} (A : Fin n → ℕ) {k : ℕ} (hk : k < n)
    {st : CartesianState n} (hinv : CartesianInv A k st) :
    CartesianInv A (k + 1) (cartesianStep A st ⟨k, hk⟩) := by
  set i : Fin n := ⟨k, hk⟩
  -- Phase 1: decompose `st.stack = popped ++ rem` via `popWhileGt_spec` and establish
  -- spine membership, disjointness, and boundary properties of `last`.
  obtain ⟨popped, hstk_eq, hpop_gt, hrem_le, hlast_eq⟩ := popWhileGt_spec A i st.stack none
  rcases hpair : popWhileGt A i st.stack none with ⟨last, rem⟩
  rw [hpair] at hstk_eq hrem_le hlast_eq
  dsimp only at hstk_eq hrem_le hlast_eq
  have hrem_sub : ∀ x ∈ rem, x ∈ st.stack := fun x hx => hstk_eq ▸ List.mem_append_right _ hx
  have hpop_sub : ∀ x ∈ popped, x ∈ st.stack := fun x hx => hstk_eq ▸ List.mem_append_left _ hx
  have hnod_stk : st.stack.Nodup :=
    hinv.stack_sorted.imp fun h => Fin.ne_of_gt h
  have hdisj : ∀ x ∈ popped, x ∉ rem := by
    rw [hstk_eq, List.nodup_append] at hnod_stk
    obtain ⟨_, _, hdisj_ab⟩ := hnod_stk
    exact fun x hx hxr => hdisj_ab x hx x hxr rfl
  have hlast_none : last = none → LastPoppedNone st k popped rem := by
    intro hln
    have hpop : popped = [] := by
      by_contra hne_pop
      rw [hln, List.getLast?_eq_some_getLast hne_pop] at hlast_eq
      cases hlast_eq
    refine ⟨hpop, ?_, ?_, ?_⟩
    · intro hrem
      by_contra hk0
      have hne := hinv.stack_ne (by omega)
      rw [hstk_eq, hpop, hrem] at hne
      exact hne rfl
    · intro p ps hrem
      have hstk_p : st.stack = p :: ps := by rw [hstk_eq, hpop, hrem, List.nil_append]
      have hne : st.stack ≠ [] := by
        rw [hstk_p]
        exact List.cons_ne_nil _ _
      have hhd : st.stack.head hne = p := by simp [hstk_p]
      have hrp := hinv.stack_head_right hne
      rwa [hhd] at hrp
    · intro p ps hrem
      have hstk_p : st.stack = p :: ps := by rw [hstk_eq, hpop, hrem, List.nil_append]
      exact (hinv.mem_stack_iff p (hinv.stack_lt p (hstk_p ▸ List.mem_cons_self ..))).mp
        (hstk_p ▸ List.mem_cons_self ..)
  have hlast_some : ∀ c, last = some c → LastPoppedSome A st k i c popped rem := by
    intro c hls
    have hne_pop : popped ≠ [] := by
      intro hpop
      rw [hls, hpop] at hlast_eq
      cases hlast_eq
    have hc_eq : c = popped.getLast hne_pop := by
      rw [hls, List.getLast?_eq_some_getLast hne_pop] at hlast_eq
      exact Option.some.inj hlast_eq
    have hc_mem : c ∈ popped := hc_eq ▸ List.getLast_mem hne_pop
    have hc_stk : c ∈ st.stack := hpop_sub c hc_mem
    have hc_lt : c.val < k := hinv.stack_lt c hc_stk
    have hhic : st.hi c = k := (hinv.mem_stack_iff c hc_lt).mp hc_stk
    have hrem_nil : rem = [] → st.parent c = none ∧ st.lo c = 0 := by
      intro hrem
      have hstk_p : st.stack = popped := by rw [hstk_eq, hrem, List.append_nil]
      have hne_stk : st.stack ≠ [] := by
        rw [hstk_p]
        exact hne_pop
      have hlast_stk : st.stack.getLast hne_stk = c := by
        rw [hc_eq]
        simp [hstk_p]
      have hpc : st.parent c = none := hlast_stk ▸ hinv.stack_last_parent hne_stk
      -- Walk upward from index `0` to the root `c`, preserving `lo = 0` at each parent step.
      have hlo0 : st.lo c = 0 := by
        by_contra hpos
        have h0_lt : 0 < k := by omega
        let z : Fin n := ⟨0, by omega⟩
        have hup : ∀ (fuel : ℕ) (v : Fin n), v.val < k → st.lo v = 0 →
            k - (st.hi v - st.lo v) ≤ fuel → st.lo c = 0 := by
          intro fuel
          induction fuel with
          | zero =>
            intro v hv hlov hgap
            have hiv := hinv.interval_valid v hv
            have hhi := hiv.hi_le
            have hvp := hinv.parent_inv v hv
            cases hpar : st.parent v with
            | none =>
              rw [hpar] at hvp
              obtain ⟨_, hv_last⟩ := hvp
              exact (hv_last.trans hlast_stk) ▸ hlov
            | some p =>
              rw [hpar] at hvp
              have hp_iv := hinv.interval_valid p hvp.lt_k
              have hp_lo := hp_iv.lo_le
              have hp_lt := hp_iv.lt_hi
              have hp_hi := hp_iv.hi_le
              rcases hvp.is_child with hL | hR
              · have hli := hinv.left_inv p hvp.lt_k
                rw [hL] at hli
                have hli_lo := hli.lo_eq
                have hli_hi := hli.hi_eq
                omega
              · have hri := hinv.right_inv p hvp.lt_k
                rw [hR] at hri
                have hri_lo := hri.lo_eq
                omega
          | succ fuel ihf =>
            intro v hv hlov hgap
            have hvp := hinv.parent_inv v hv
            cases hpar : st.parent v with
            | none =>
              rw [hpar] at hvp
              obtain ⟨_, hv_last⟩ := hvp
              exact (hv_last.trans hlast_stk) ▸ hlov
            | some p =>
              rw [hpar] at hvp
              have hp_iv := hinv.interval_valid p hvp.lt_k
              have hp_lt := hp_iv.lt_hi
              rcases hvp.is_child with hL | hR
              · have hli := hinv.left_inv p hvp.lt_k
                rw [hL] at hli
                have hli_lo := hli.lo_eq
                have hli_hi := hli.hi_eq
                exact ihf p hvp.lt_k (by omega) (by omega)
              · have hri := hinv.right_inv p hvp.lt_k
                rw [hR] at hri
                have hri_lo := hri.lo_eq
                omega
        have hz_iv := hinv.interval_valid z h0_lt
        have hz_lo : st.lo z ≤ 0 := hz_iv.lo_le
        have hz_lt : 0 < st.hi z := hz_iv.lt_hi
        have hz_hi : st.hi z ≤ k := hz_iv.hi_le
        exact hpos (hup k z h0_lt (by omega) (by omega))
      exact ⟨hpc, hlo0⟩
    refine ⟨hc_mem, hpop_gt c hc_mem, hhic, fun h => (hrem_nil h).1, fun h => (hrem_nil h).2, ?_⟩
    intro p ps hrem
    have hpop_pos : 0 < popped.length := List.length_pos_of_ne_nil hne_pop
    have hidx_c : popped.length - 1 < popped.length := by omega
    have hidx_p : popped.length - 1 + 1 < st.stack.length := by
      rw [hstk_eq, hrem, List.length_append, List.length_cons]
      omega
    have hget_c : st.stack[popped.length - 1] = c := by
      simp only [hstk_eq, List.getElem_append_left hidx_c]
      rw [hc_eq]
      exact (List.getLast_eq_getElem hne_pop).symm
    have hget_p : st.stack[popped.length - 1 + 1] = p := by
      have heq_len : popped.length - 1 + 1 = popped.length := by omega
      simp only [hstk_eq, hrem, heq_len, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero]
    obtain ⟨hpc, hrp⟩ := hinv.stack_links (popped.length - 1) hidx_p
    rw [hget_c, hget_p] at hpc hrp
    have hp_lt : p.val < k :=
      hinv.stack_lt p (hrem_sub p (by rw [hrem]; exact List.mem_cons_self ..))
    have hri := hinv.right_inv p hp_lt
    rw [hrp] at hri
    exact ⟨hpc, hrp, hri.lo_eq⟩
  -- Phase 2: ordering and field-update equations for `st' := cartesianStep A st i`.
  have hrem_lt : ∀ x ∈ rem, x.val < k := fun x hx => hinv.stack_lt x (hrem_sub x hx)
  have hrem_ne_i : ∀ x ∈ rem, x ≠ i := fun x hx he => by
    have := hrem_lt x hx
    subst he
    simp [i] at this
  have hrem_sorted : rem.Pairwise (fun a b => b.val < a.val) := by
    have hpw := hinv.stack_sorted
    rw [hstk_eq, List.pairwise_append] at hpw
    obtain ⟨_, hrem_pw, _⟩ := hpw
    exact hrem_pw
  have hrem_val : rem.Pairwise (fun a b => A b ≤ A a) := by
    have hpw := hinv.stack_val
    rw [hstk_eq, List.pairwise_append] at hpw
    obtain ⟨_, hrem_pw, _⟩ := hpw
    exact hrem_pw
  have hhead_le : ∀ x ∈ rem, A x ≤ A i := by
    cases hrem : rem with
    | nil => simp
    | cons p ps =>
      rw [hrem] at hrem_le hrem_val
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxp
      · exact hrem_le
      · exact le_trans ((List.pairwise_cons.mp hrem_val).1 x hxp) hrem_le
  set st' := cartesianStep A st i
  have hst'_left : ∀ u, st'.left u = Function.update st.left i last u := fun u => by
    simp [st', cartesianStep, hpair]
  have hst'_right_nil : rem = [] → ∀ u, st'.right u = st.right u := fun hrem u => by
    simp [st', cartesianStep, hpair, hrem]
  have hst'_right_cons : ∀ p ps, rem = p :: ps →
      ∀ u, st'.right u = Function.update st.right p (some i) u := fun p ps hrem u => by
    simp [st', cartesianStep, hpair, hrem]
  have hst'_parent_i : st'.parent i = rem.head? := by
    have hstep : st'.parent i =
        (match last with
         | none => match rem with
             | [] => Function.update st.parent i none
             | p :: _ => Function.update st.parent i (some p)
         | some c => Function.update
             (match rem with
              | [] => Function.update st.parent i none
              | p :: _ => Function.update st.parent i (some p)) c (some i)) i := by
      simp [st', cartesianStep, hpair]
    rw [hstep]
    cases hlast : last with
    | none => cases hrem : rem <;> simp
    | some c =>
      have hci : i ≠ c := fun he => by
        have := hinv.stack_lt c (hpop_sub c (hlast_some c hlast).mem_popped)
        subst he
        simp [i] at this
      dsimp only
      rw [Function.update_of_ne hci]
      cases hrem : rem <;> simp
  have hst'_parent_last : ∀ c, last = some c → st'.parent c = some i := fun c hlast => by
    simp [st', cartesianStep, hpair, hlast]
  have hst'_parent_other : ∀ u, u ≠ i → last ≠ some u → st'.parent u = st.parent u := by
    intro u hui huc
    have hstep : st'.parent u =
        (match last with
         | none => match rem with
             | [] => Function.update st.parent i none
             | p :: _ => Function.update st.parent i (some p)
         | some c => Function.update
             (match rem with
              | [] => Function.update st.parent i none
              | p :: _ => Function.update st.parent i (some p)) c (some i)) u := by
      simp [st', cartesianStep, hpair]
    rw [hstep]
    cases hlast : last with
    | none => cases hrem : rem <;> exact Function.update_of_ne hui _ _
    | some c =>
      have hne_c : u ≠ c := fun he => huc (by rw [hlast, he])
      dsimp only
      rw [Function.update_of_ne hne_c]
      cases hrem : rem <;> exact Function.update_of_ne hui _ _
  have hst'_lo : ∀ u, st'.lo u =
      Function.update st.lo i (last.elim k st.lo) u := fun u => by
    cases hlast : last <;> simp [st', cartesianStep, hpair, hlast, i]
  have hst'_hi : ∀ u, st'.hi u =
      if u = i then k + 1 else if u ∈ rem then k + 1 else st.hi u := fun u => by
    simp [st', cartesianStep, hpair, i]
  have hst'_stack : st'.stack = i :: rem := by
    simp [st', cartesianStep, hpair]
  -- Phase 3: verify all thirteen fields of `CartesianInv A (k + 1) st'`.
  refine
    { stack_lt := fun u hu => by
        rw [hst'_stack] at hu
        rcases List.mem_cons.mp hu with rfl | hur
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hrem_lt u hur)
      stack_ne := fun _ => by
        rw [hst'_stack]
        exact List.cons_ne_nil _ _
      stack_sorted := by
        rw [hst'_stack]
        exact List.pairwise_cons.mpr ⟨fun b hb => hrem_lt b hb, hrem_sorted⟩
      stack_val := by
        rw [hst'_stack]
        exact List.pairwise_cons.mpr ⟨hhead_le, hrem_val⟩
      stack_links := fun j hj => ?_
      stack_head_right := fun hne => ?_
      stack_last_parent := fun hne => ?_
      interval_valid := fun u hu => ?_
      mem_stack_iff := fun u hu => ?_
      left_inv := fun u hu => ?_
      right_inv := fun u hu => ?_
      parent_inv := fun u hu => ?_
      unproc := fun u hu => ?_ }
  · -- `stack_links`: parent/right-child links along `i :: rem`.
    cases hrem : rem with
    | nil =>
      rw [hst'_stack, hrem] at hj
      simp at hj
    | cons p ps =>
      have hst_get : ∀ m (hm : m < st'.stack.length),
          st'.stack[m]'hm = (i :: p :: ps)[m]'(by rwa [hst'_stack, hrem] at hm) := fun m hm => by
        simp [hst'_stack, hrem]
      rw [hst_get j (by omega), hst_get (j + 1) hj]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        refine ⟨?_, ?_⟩
        · rw [hst'_parent_i, hrem]
          rfl
        · rw [hst'_right_cons p ps hrem]
          simp
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj_rem : j + 1 < rem.length := by
          rw [hst'_stack] at hj
          simpa using hj
        have hj_stk : popped.length + j + 1 < st.stack.length := by
          rw [hstk_eq, List.length_append]
          omega
        obtain ⟨hpar_old, hrig_old⟩ := hinv.stack_links (popped.length + j) hj_stk
        have hget1 : st.stack[popped.length + j] = (p :: ps)[j]'(by rw [← hrem]; omega) := by
          simp [hstk_eq, hrem, List.getElem_append_right]
        have hget2 : st.stack[popped.length + j + 1] =
            (p :: ps)[j + 1]'(by rw [← hrem]; exact hj_rem) := by
          have : popped.length + j + 1 = popped.length + (j + 1) := by omega
          simp [hstk_eq, hrem, this, List.getElem_append_right]
        rw [hget1, hget2] at hpar_old hrig_old
        have hj_pps : j < (p :: ps).length := by
          rw [← hrem]
          omega
        have hmem_j : (p :: ps)[j]'hj_pps ∈ rem := by
          let x := (p :: ps)[j]'hj_pps
          have hm : x ∈ p :: ps := List.getElem_mem hj_pps
          change x ∈ rem
          rwa [hrem]
        have hne1 : (p :: ps)[j]'hj_pps ≠ i := hrem_ne_i _ hmem_j
        have hnot_last : last ≠ some ((p :: ps)[j]'hj_pps) := fun hls =>
          hdisj _ (hlast_some _ hls).mem_popped hmem_j
        have hj_ps : j < ps.length := by
          rw [hrem] at hj_rem
          simpa using hj_rem
        have hne2 : ps[j]'hj_ps ≠ p := by
          have hps : (p :: ps).Pairwise (fun a b => b.val < a.val) := by rwa [← hrem]
          exact Fin.ne_of_lt ((List.pairwise_cons.mp hps).1 _ (List.getElem_mem hj_ps))
        constructor
        · rw [hst'_parent_other _ hne1 hnot_last]
          exact hpar_old
        · rw [hst'_right_cons p ps hrem, Function.update_of_ne hne2]
          exact hrig_old
  · -- `stack_head_right`: new top `i` has no right child.
    have hhd : st'.stack.head hne = i := by simp [hst'_stack]
    rw [hhd]
    have hri_none := (hinv.unproc i le_rfl).right_none
    cases hrem : rem with
    | nil =>
      rw [hst'_right_nil hrem]
      exact hri_none
    | cons p ps =>
      have hne_ip : i ≠ p := (hrem_ne_i p (by rw [hrem]; exact List.mem_cons_self ..)).symm
      rw [hst'_right_cons p ps hrem, Function.update_of_ne hne_ip]
      exact hri_none
  · -- `stack_last_parent`: bottom of stack (the root) has `parent = none`.
    cases hrem : rem with
    | nil =>
      have hgl : st'.stack.getLast hne = i := by simp [hst'_stack, hrem]
      rw [hgl, hst'_parent_i, hrem]
      rfl
    | cons p ps =>
      have hne_rem : (p :: ps) ≠ [] := List.cons_ne_nil _ _
      set root := (p :: ps).getLast hne_rem
      have hgl : st'.stack.getLast hne = root := by simp [hst'_stack, hrem, root]
      rw [hgl]
      have hroot_rem : root ∈ rem := by
        rw [hrem]
        exact List.getLast_mem hne_rem
      have hroot_ne_i : root ≠ i := hrem_ne_i root hroot_rem
      have hnot_last : last ≠ some root := fun hls =>
        hdisj root (hlast_some root hls).mem_popped hroot_rem
      have hne_stk : st.stack ≠ [] := by
        rw [hstk_eq, hrem]
        exact List.append_ne_nil_of_right_ne_nil _ hne_rem
      have hroot_stk : st.stack.getLast hne_stk = root := by
        simp [hstk_eq, hrem, List.getLast_append_of_ne_nil _ hne_rem, root]
      rw [hst'_parent_other root hroot_ne_i hnot_last]
      exact hroot_stk ▸ hinv.stack_last_parent hne_stk
  · -- `interval_valid`: `[lo u, hi u) ⊆ [0, k + 1)` contains `u`.
    refine ⟨?_, ?_, ?_⟩
    · rw [hst'_lo]
      by_cases hui : u = i
      · subst hui
        rw [Function.update_self]
        cases hlast : last with
        | none => exact le_rfl
        | some c =>
          have hc_lt : c.val < k := hinv.stack_lt c (hpop_sub c (hlast_some c hlast).mem_popped)
          have hci := hinv.interval_valid c hc_lt
          have hlo := hci.lo_le
          change st.lo c ≤ k
          omega
      · have hu_lt : u.val < k := by
          have : u.val ≠ k := fun h => hui (Fin.ext h)
          omega
        rw [Function.update_of_ne hui]
        exact (hinv.interval_valid u hu_lt).lo_le
    · rw [hst'_hi]
      by_cases hui : u = i
      · subst hui
        simp [i]
      · have hu_lt : u.val < k := by
          have : u.val ≠ k := fun h => hui (Fin.ext h)
          omega
        have hlt := (hinv.interval_valid u hu_lt).lt_hi
        simp only [hui, ↓reduceIte]
        split_ifs <;> omega
    · rw [hst'_hi]
      by_cases hui : u = i
      · simp [hui]
      · have hu_lt : u.val < k := by
          have : u.val ≠ k := fun h => hui (Fin.ext h)
          omega
        have hle := (hinv.interval_valid u hu_lt).hi_le
        simp only [hui, ↓reduceIte]
        split_ifs <;> omega
  · -- `mem_stack_iff`: `u ∈ i :: rem ↔ st'.hi u = k + 1`.
    rw [hst'_stack, hst'_hi]
    by_cases hui : u = i
    · subst hui
      simp
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      have hle := (hinv.interval_valid u hu_lt).hi_le
      simp only [List.mem_cons, hui, false_or, ↓reduceIte]
      split_ifs with hur
      · simp [hur]
      · simp only [hur, false_iff]
        omega
  · -- `left_inv`: left child interval and parent link.
    rw [hst'_left]
    by_cases hui : u = i
    · subst hui
      rw [Function.update_self]
      cases hlast : last with
      | none =>
        rw [hst'_lo, Function.update_self, hlast]
        rfl
      | some c =>
        have hcs := hlast_some c hlast
        have hc_lt : c.val < k := hinv.stack_lt c (hpop_sub c hcs.mem_popped)
        have hc_ne_i : c ≠ i := Fin.ne_of_lt hc_lt
        have hc_not_rem : c ∉ rem := hdisj c hcs.mem_popped
        refine ⟨hc_lt, hst'_parent_last c hlast, ?_, ?_⟩
        · rw [hst'_lo, hst'_lo, Function.update_of_ne hc_ne_i, Function.update_self, hlast]
          rfl
        · rw [hst'_hi]
          simp only [hc_ne_i, hc_not_rem, ↓reduceIte]
          exact hcs.hi_eq
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      rw [Function.update_of_ne hui]
      have hli := hinv.left_inv u hu_lt
      cases hlu : st.left u with
      | none =>
        rw [hlu] at hli
        rw [hst'_lo, Function.update_of_ne hui]
        exact hli
      | some l =>
        rw [hlu] at hli
        have hl_ne_i : l ≠ i := Fin.ne_of_lt (lt_trans hli.lt hu_lt)
        have hl_not_stk : l ∉ st.stack := by
          intro hls
          have hhi_l := (hinv.mem_stack_iff l (lt_trans hli.lt hu_lt)).mp hls
          have := hli.hi_eq
          omega
        have hl_not_rem : l ∉ rem := fun h => hl_not_stk (hrem_sub l h)
        have hl_not_last : last ≠ some l := fun hls =>
          hl_not_stk (hpop_sub l (hlast_some l hls).mem_popped)
        refine ⟨hli.lt, ?_, ?_, ?_⟩
        · rw [hst'_parent_other l hl_ne_i hl_not_last]
          exact hli.parent_eq
        · rw [hst'_lo, hst'_lo, Function.update_of_ne hl_ne_i, Function.update_of_ne hui]
          exact hli.lo_eq
        · rw [hst'_hi]
          simp only [hl_ne_i, hl_not_rem, ↓reduceIte]
          exact hli.hi_eq
  · -- `right_inv`: right child interval and parent link.
    by_cases hui : u = i
    · subst hui
      have hri_none := (hinv.unproc i le_rfl).right_none
      have hru' : st'.right i = none := by
        cases hrem : rem with
        | nil =>
          rw [hst'_right_nil hrem]
          exact hri_none
        | cons p ps =>
          have hne_ip : i ≠ p := (hrem_ne_i p (by rw [hrem]; exact List.mem_cons_self ..)).symm
          rw [hst'_right_cons p ps hrem, Function.update_of_ne hne_ip]
          exact hri_none
      rw [hru', hst'_hi]
      simp [i]
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      cases hrem : rem with
      | nil =>
        rw [hst'_right_nil hrem]
        have hri := hinv.right_inv u hu_lt
        cases hru : st.right u with
        | none =>
          rw [hru] at hri
          rw [hst'_hi]
          simp only [hui, hrem, List.not_mem_nil, ↓reduceIte]
          exact hri
        | some r =>
          rw [hru] at hri
          have hr_ne_i : r ≠ i := Fin.ne_of_lt hri.lt_k
          have hr_not_last : last ≠ some r := fun hls => by
            have hpar := (hlast_some r hls).parent_nil hrem
            have := hri.parent_eq
            rw [hpar] at this
            cases this
          refine ⟨hri.lt, Nat.lt_succ_of_lt hri.lt_k, ?_, ?_, ?_⟩
          · rw [hst'_parent_other r hr_ne_i hr_not_last]
            exact hri.parent_eq
          · rw [hst'_lo, Function.update_of_ne hr_ne_i]
            exact hri.lo_eq
          · rw [hst'_hi, hst'_hi]
            simp only [hr_ne_i, hui, hrem, List.not_mem_nil, ↓reduceIte]
            exact hri.hi_eq
      | cons p ps =>
        rw [hst'_right_cons p ps hrem]
        by_cases hup : u = p
        · subst hup
          rw [Function.update_self]
          refine ⟨hu_lt, Nat.lt_succ_self k, ?_, ?_, ?_⟩
          · rw [hst'_parent_i, hrem]
            rfl
          · rw [hst'_lo, Function.update_self]
            cases hlast : last with
            | none =>
              have hri := hinv.right_inv u hu_lt
              rw [(hlast_none hlast).right_head u ps hrem] at hri
              have hhi_u := (hlast_none hlast).hi_head u ps hrem
              simp only [Option.elim]
              omega
            | some c =>
              exact ((hlast_some c hlast).of_rem_cons u ps hrem).lo_eq
          · rw [hst'_hi, hst'_hi]
            simp [hui, hrem]
        · rw [Function.update_of_ne hup]
          have hri := hinv.right_inv u hu_lt
          cases hru : st.right u with
          | none =>
            rw [hru] at hri
            have hu_not_rem : u ∉ rem := by
              rw [hrem]
              intro hum
              rcases List.mem_cons.mp hum with rfl | hups
              · exact hup rfl
              · obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hups
                have hj_stk : popped.length + j + 1 < st.stack.length := by
                  rw [hstk_eq, hrem, List.length_append, List.length_cons]
                  omega
                have hr_stk := (hinv.stack_links (popped.length + j) hj_stk).2
                have hget : st.stack[popped.length + j + 1] = u := by
                  have : popped.length + j + 1 = popped.length + (j + 1) := by omega
                  simp [hstk_eq, hrem, this, List.getElem_append_right, hju]
                rw [hget, hru] at hr_stk
                cases hr_stk
            rw [hst'_hi]
            simp only [hui, hu_not_rem, ↓reduceIte]
            exact hri
          | some r =>
            rw [hru] at hri
            have hr_ne_i : r ≠ i := Fin.ne_of_lt hri.lt_k
            have hr_not_last : last ≠ some r := fun hls => by
              have hpar := ((hlast_some r hls).of_rem_cons p ps hrem).parent_eq
              have := hri.parent_eq
              rw [hpar] at this
              exact hup (Option.some.inj this).symm
            refine ⟨hri.lt, Nat.lt_succ_of_lt hri.lt_k, ?_, ?_, ?_⟩
            · rw [hst'_parent_other r hr_ne_i hr_not_last]
              exact hri.parent_eq
            · rw [hst'_lo, Function.update_of_ne hr_ne_i]
              exact hri.lo_eq
            · rw [hst'_hi, hst'_hi]
              simp only [hr_ne_i, hui, ↓reduceIte]
              have hr_iff_u : r ∈ rem ↔ u ∈ rem := by
                constructor
                · intro hrm
                  have hhir_k : st.hi r = k := (hinv.mem_stack_iff r hri.lt_k).mp (hrem_sub r hrm)
                  have hhiu_k : st.hi u = k := hri.hi_eq.symm.trans hhir_k
                  have hu_stk : u ∈ st.stack := (hinv.mem_stack_iff u hu_lt).mpr hhiu_k
                  rw [hstk_eq, List.mem_append] at hu_stk
                  rcases hu_stk with hupop | hurem
                  · have hpw := hinv.stack_sorted
                    rw [hstk_eq, List.pairwise_append] at hpw
                    obtain ⟨_, _, hcross⟩ := hpw
                    have := hcross u hupop r hrm
                    have := hri.lt
                    omega
                  · exact hurem
                · intro hum
                  have hhiu_k : st.hi u = k := (hinv.mem_stack_iff u hu_lt).mp (hrem_sub u hum)
                  have hhir_k : st.hi r = k := hri.hi_eq.trans hhiu_k
                  have hr_stk : r ∈ st.stack := (hinv.mem_stack_iff r hri.lt_k).mpr hhir_k
                  rw [hstk_eq, List.mem_append] at hr_stk
                  rcases hr_stk with hrpop | hrrem
                  · have hne_pop : popped ≠ [] := List.ne_nil_of_mem hrpop
                    set c := popped.getLast hne_pop
                    have hlast_c : last = some c := by
                      rw [hlast_eq, List.getLast?_eq_some_getLast hne_pop]
                    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hrpop
                    by_cases hlast_idx : idx = popped.length - 1
                    · have hrc : r = c := by
                        rw [← hidx_eq]
                        change popped[idx] = popped.getLast hne_pop
                        rw [List.getLast_eq_getElem hne_pop]
                        congr 1
                      have hpar := hri.parent_eq
                      rw [hrc, ((hlast_some c hlast_c).of_rem_cons p ps hrem).parent_eq] at hpar
                      exact absurd (Option.some.inj hpar).symm hup
                    · have hidx_stk : idx + 1 < st.stack.length := by
                        rw [hstk_eq, List.length_append]
                        omega
                      have hpar_idx := (hinv.stack_links idx hidx_stk).1
                      have hget1 : st.stack[idx] = r := by
                        simp [hstk_eq, List.getElem_append_left hidx, hidx_eq]
                      have hget2 : st.stack[idx + 1] = popped[idx + 1]'(by omega) := by
                        have hlt_pop : idx + 1 < popped.length := by omega
                        simp [hstk_eq, List.getElem_append_left hlt_pop]
                      rw [hget1, hget2, hri.parent_eq] at hpar_idx
                      have hu_pop : u ∈ popped := Option.some.inj hpar_idx ▸ List.getElem_mem _
                      exact absurd hum (hdisj u hu_pop)
                  · exact hrrem
              by_cases hrm : r ∈ rem <;> by_cases hum : u ∈ rem
              · simp [hrm, hum]
              · exact absurd (hr_iff_u.mp hrm) hum
              · exact absurd (hr_iff_u.mpr hum) hrm
              · simp [hrm, hum, hri.hi_eq]
  · -- `parent_inv`: parent link, heap inequality, and child consistency.
    by_cases hui : u = i
    · subst hui
      rw [hst'_parent_i]
      cases hrem : rem with
      | nil =>
        refine ⟨by rw [hst'_stack]; exact List.cons_ne_nil _ _, ?_⟩
        simp [hst'_stack, hrem]
      | cons p ps =>
        rw [hrem] at hrem_le
        refine ⟨Nat.lt_succ_of_lt (hrem_lt p (by rw [hrem]; exact List.mem_cons_self ..)), hrem_le,
          Or.inr (by rw [hst'_right_cons p ps hrem, Function.update_self])⟩
    · have hu_lt : u.val < k := by
        have : u.val ≠ k := fun h => hui (Fin.ext h)
        omega
      by_cases huc : last = some u
      · rw [hst'_parent_last u huc]
        exact ⟨Nat.lt_succ_self k, le_of_lt (hlast_some u huc).val_lt,
          Or.inl (by rw [hst'_left, Function.update_self, huc])⟩
      · rw [hst'_parent_other u hui huc]
        have hpi := hinv.parent_inv u hu_lt
        cases hpu : st.parent u with
        | none =>
          rw [hpu] at hpi
          obtain ⟨hne_old, hu_last⟩ := hpi
          cases hrem : rem with
          | nil =>
            have hstk_p : st.stack = popped := by rw [hstk_eq, hrem, List.append_nil]
            have hne_pop : popped ≠ [] := hstk_p ▸ hne_old
            have hlast_u : last = some u := by
              rw [hlast_eq, List.getLast?_eq_some_getLast hne_pop, hu_last]
              simp [hstk_p]
            exact absurd hlast_u huc
          | cons p ps =>
            refine ⟨by rw [hst'_stack]; exact List.cons_ne_nil _ _, ?_⟩
            have hlast_eq' : st.stack.getLast hne_old = (p :: ps).getLast (List.cons_ne_nil _ _) :=
              by simp [hstk_eq, hrem, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simpa [hst'_stack, hrem] using hu_last.trans hlast_eq'
        | some p =>
          rw [hpu] at hpi
          have hp_ne_i : p ≠ i := Fin.ne_of_lt hpi.lt_k
          refine ⟨Nat.lt_succ_of_lt hpi.lt_k, hpi.val_le, ?_⟩
          rcases hpi.is_child with hL | hR
          · exact Or.inl (by rw [hst'_left, Function.update_of_ne hp_ne_i]; exact hL)
          · right
            cases hrem : rem with
            | nil =>
              rw [hst'_right_nil hrem]
              exact hR
            | cons p' ps =>
              rw [hst'_right_cons p' ps hrem]
              by_cases hpp' : p = p'
              · subst hpp'
                cases hlast : last with
                | none =>
                  rw [(hlast_none hlast).right_head p ps hrem] at hR
                  cases hR
                | some c =>
                  rw [((hlast_some c hlast).of_rem_cons p ps hrem).right_eq] at hR
                  exact absurd (by rw [hlast, Option.some.inj hR]) huc
              · rw [Function.update_of_ne hpp']
                exact hR
  · -- `unproc`: nodes `u ≥ k + 1` keep all pointers `none`.
    have hu_ge : k ≤ u.val := by omega
    have hu_ne_i : u ≠ i := fun he => by
      subst he
      simp [i] at hu
      omega
    have hun := hinv.unproc u hu_ge
    refine ⟨?_, ?_, ?_⟩
    · rw [hst'_left, Function.update_of_ne hu_ne_i]
      exact hun.left_none
    · cases hrem : rem with
      | nil =>
        rw [hst'_right_nil hrem]
        exact hun.right_none
      | cons p ps =>
        have hup : u ≠ p := fun he => by
          have := hrem_lt p (by rw [hrem]; exact List.mem_cons_self ..)
          subst he
          omega
        rw [hst'_right_cons p ps hrem, Function.update_of_ne hup]
        exact hun.right_none
    · have hu_not_last : last ≠ some u := fun hls => by
        have := hinv.stack_lt u (hpop_sub u (hlast_some u hls).mem_popped)
        omega
      rw [hst'_parent_other u hu_ne_i hu_not_last]
      exact hun.parent_none

private theorem cartesianInv_run {n : ℕ} (A : Fin n → ℕ) :
    ∀ k (hk : k ≤ n), CartesianInv A k (cartesianRun A k hk) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact cartesianInv_init A
  | succ k ih =>
    intro hk
    exact cartesianInv_step A hk (ih (Nat.le_of_succ_le hk))

/-- Before index `i` is processed by `cartesianRun`, its right child pointer is `none`. -/
theorem cartesianRun_right_eq_none {n : ℕ} (A : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    (cartesianRun A i (le_of_lt hi)).right ⟨i, hi⟩ = none :=
  ((cartesianInv_run A i (le_of_lt hi)).unproc ⟨i, hi⟩ le_rfl).right_none

/-- After processing all `n > 0` elements, the right spine of `cartesianRun` is nonempty. -/
theorem cartesianRun_stack_ne_nil {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n) :
    (cartesianRun A n le_rfl).stack ≠ [] :=
  (cartesianInv_run A n le_rfl).stack_ne hn

/-- Auxiliary recursion computing node depth from `CartesianState` via strictly increasing
interval width `hi u - lo u`. -/
private def cartesianDepthAux {n : ℕ} (st : CartesianState n) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    match st.parent u with
    | none => 0
    | some p => cartesianDepthAux st fuel p + 1

private theorem cartesianDepthAux_of_none {n : ℕ} (st : CartesianState n) (f : ℕ) (u : Fin n)
    (h : st.parent u = none) : cartesianDepthAux st f u = 0 := by
  cases f with
  | zero => rfl
  | succ f => simp [cartesianDepthAux, h]

private theorem cartesianDepthAux_of_some {n : ℕ} (st : CartesianState n) {f : ℕ} (hf : 0 < f)
    {u p : Fin n} (h : st.parent u = some p) :
    cartesianDepthAux st f u = cartesianDepthAux st (f - 1) p + 1 := by
  cases f with
  | zero => omega
  | succ f => simp [cartesianDepthAux, h]

private theorem cartesianDepthAux_eq {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    (hinv : CartesianInv A n st) :
    ∀ d (u : Fin n), n - (st.hi u - st.lo u) ≤ d →
      ∀ fuel, n - (st.hi u - st.lo u) ≤ fuel →
        cartesianDepthAux st fuel u = cartesianDepthAux st n u := by
  have hwidth_lt : ∀ {u p : Fin n}, st.parent u = some p →
      st.hi u - st.lo u < st.hi p - st.lo p := by
    intro u p hp
    have hpar := hinv.parent_inv u u.isLt
    rw [hp] at hpar
    have hpv := hinv.interval_valid p p.isLt
    have hp_lo := hpv.lo_le
    have hp_lt := hpv.lt_hi
    rcases hpar.is_child with hL | hR
    · have hli := hinv.left_inv p p.isLt
      rw [hL] at hli
      have hli_lo := hli.lo_eq
      have hli_hi := hli.hi_eq
      omega
    · have hri := hinv.right_inv p p.isLt
      rw [hR] at hri
      have hri_lo := hri.lo_eq
      have hri_hi := hri.hi_eq
      omega
  intro d
  induction d with
  | zero =>
    intro u hd fuel _
    have huv := hinv.interval_valid u u.isLt
    cases hp : st.parent u with
    | none => rw [cartesianDepthAux_of_none st fuel u hp, cartesianDepthAux_of_none st n u hp]
    | some p =>
      have hpv := hinv.interval_valid p p.isLt
      have hhi := hpv.hi_le
      have hstrict := hwidth_lt hp
      omega
  | succ d ih =>
    intro u hd fuel hle
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    cases hp : st.parent u with
    | none => rw [cartesianDepthAux_of_none st fuel u hp, cartesianDepthAux_of_none st n u hp]
    | some p =>
      have hstrict := hwidth_lt hp
      have hpv := hinv.interval_valid p p.isLt
      have hhi := hpv.hi_le
      have hf_pos : 0 < fuel := by omega
      rw [cartesianDepthAux_of_some st hf_pos hp, cartesianDepthAux_of_some st hn_pos hp]
      congr 1
      rw [ih p (by omega) (fuel - 1) (by omega), ih p (by omega) (n - 1) (by omega)]

/-- Child list of a vertex in `CartesianState`: `[left, right]` omitting `none`. -/
@[expose] def cartesianChildren {n : ℕ} (st : CartesianState n) (u : Fin n) : List (Fin n) :=
  (st.left u).toList ++ (st.right u).toList

private theorem cartesianTree_mem_children_iff {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    (hinv : CartesianInv A n st) (hne : st.stack ≠ []) (u v : Fin n) :
    v ∈ cartesianChildren st u ↔
      v ≠ st.stack.getLast hne ∧ (st.parent v).getD (st.stack.getLast hne) = u := by
  set rt := st.stack.getLast hne
  simp only [cartesianChildren, List.mem_append, Option.mem_toList]
  constructor
  · rintro (hL | hR)
    · have hli := hinv.left_inv u u.isLt
      rw [hL] at hli
      have hpar_rt : st.parent rt = none := hinv.stack_last_parent hne
      have hne_rt : v ≠ rt := fun he => by
        subst he
        have hpar := hli.parent_eq
        rw [hpar_rt] at hpar
        cases hpar
      exact ⟨hne_rt, by simp [hli.parent_eq]⟩
    · have hri := hinv.right_inv u u.isLt
      rw [hR] at hri
      have hpar_rt : st.parent rt = none := hinv.stack_last_parent hne
      have hne_rt : v ≠ rt := fun he => by
        subst he
        have hpar := hri.parent_eq
        rw [hpar_rt] at hpar
        cases hpar
      exact ⟨hne_rt, by simp [hri.parent_eq]⟩
  · rintro ⟨hne_rt, hpar⟩
    have hpi := hinv.parent_inv v v.isLt
    cases hpv : st.parent v with
    | none =>
      rw [hpv] at hpi
      obtain ⟨_, hv_rt⟩ := hpi
      exact absurd hv_rt hne_rt
    | some p =>
      rw [hpv] at hpi hpar
      simp only [Option.getD_some] at hpar
      subst hpar
      exact hpi.is_child

private theorem cartesianTree_children_nodup {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    (hinv : CartesianInv A n st) (u : Fin n) : (cartesianChildren st u).Nodup := by
  unfold cartesianChildren
  have hli := hinv.left_inv u u.isLt
  have hri := hinv.right_inv u u.isLt
  cases hL : st.left u <;> cases hR : st.right u
  · simp
  · simp
  · simp
  · rw [hL] at hli
    rw [hR] at hri
    simp [Fin.ne_of_lt (lt_trans hli.lt hri.lt)]

private theorem cartesianTree_depth_of_ne_root {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    (hn : 0 < n) (hinv : CartesianInv A n st) (hne : st.stack ≠ [])
    (v : Fin n) (hne_rt : v ≠ st.stack.getLast hne) :
    cartesianDepthAux st n v =
      cartesianDepthAux st n ((st.parent v).getD (st.stack.getLast hne)) + 1 := by
  have hpi := hinv.parent_inv v v.isLt
  cases hpv : st.parent v with
  | none =>
    rw [hpv] at hpi
    obtain ⟨_, hv_rt⟩ := hpi
    exact absurd hv_rt hne_rt
  | some p =>
    simp only [Option.getD_some]
    rw [cartesianDepthAux_of_some st hn hpv]
    congr 1
    rw [hpv] at hpi
    have hvv := hinv.interval_valid v v.isLt
    have hpvv := hinv.interval_valid p p.isLt
    have hp_lo := hpvv.lo_le
    have hp_lt := hpvv.lt_hi
    have hstrict : st.hi v - st.lo v < st.hi p - st.lo p := by
      rcases hpi.is_child with hL | hR
      · have hli := hinv.left_inv p p.isLt
        rw [hL] at hli
        have := hli.lo_eq
        have := hli.hi_eq
        omega
      · have hri := hinv.right_inv p p.isLt
        rw [hR] at hri
        have := hri.lo_eq
        have := hri.hi_eq
        omega
    have hv_lt := hvv.lt_hi
    have hv_lo := hvv.lo_le
    exact cartesianDepthAux_eq hinv (n - (st.hi p - st.lo p)) p le_rfl (n - 1) (by omega)

/-- **Cartesian tree of `A : Fin n → ℕ` (`0 < n`),** packaged as a `RootedTree n`. -/
def cartesianTree {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n) : RootedTree n :=
  let st := cartesianRun A n le_rfl
  let hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  let hne := hinv.stack_ne hn
  let rt := st.stack.getLast hne
  { root := rt
    children := cartesianChildren st
    parent := fun u => (st.parent u).getD rt
    depth := cartesianDepthAux st n
    parent_root := by
      have hp : st.parent rt = none := hinv.stack_last_parent hne
      simp [hp]
    depth_root := cartesianDepthAux_of_none st n rt (hinv.stack_last_parent hne)
    mem_children_iff := cartesianTree_mem_children_iff hinv hne
    children_nodup := cartesianTree_children_nodup hinv
    depth_of_ne_root := cartesianTree_depth_of_ne_root hn hinv hne }

section CartesianTreeProperties

variable {n : ℕ} (A : Fin n → ℕ) (hn : 0 < n)

/-- The root of `cartesianTree A hn` is the bottom element of the final right-spine stack. -/
theorem cartesianTree_root_eq :
    (cartesianTree A hn).root =
      (cartesianRun A n le_rfl).stack.getLast (cartesianRun_stack_ne_nil A hn) := by
  rfl

/-- The ordered children of `u` in `cartesianTree A hn` are its optional left and right children. -/
theorem cartesianTree_children_eq (u : Fin n) :
    (cartesianTree A hn).children u =
      ((cartesianRun A n le_rfl).left u).toList ++ ((cartesianRun A n le_rfl).right u).toList := by
  rfl

/-- Min-heap monotonicity along ancestors in `cartesianTree A hn`. -/
theorem cartesianTree_ancestor_le {a u : Fin n}
    (hanc : (cartesianTree A hn).IsAncestor a u) : A a ≤ A u := by
  suffices ∀ d (u : Fin n), (cartesianTree A hn).depth u ≤ d →
      (cartesianTree A hn).IsAncestor a u → A a ≤ A u from
    this ((cartesianTree A hn).depth u) u le_rfl hanc
  intro d
  induction d with
  | zero =>
    intro u hd ha
    have heq : a = u :=
      (cartesianTree A hn).isAncestor_eq_of_depth_eq ha (by have := ha.depth_le; omega)
    subst heq
    exact le_rfl
  | succ d ih =>
    intro u hd ha
    rcases ((cartesianTree A hn).isAncestor_iff_eq_or_parent a u).mp ha with rfl | ⟨hne, hap⟩
    · exact le_rfl
    · have hdp := (cartesianTree A hn).depth_of_ne_root u hne
      have hle1 := ih ((cartesianTree A hn).parent u) (by omega) hap
      set st := cartesianRun A n le_rfl
      have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
      have hpi := hinv.parent_inv u u.isLt
      have hpar_eq : (cartesianTree A hn).parent u = (st.parent u).getD (cartesianTree A hn).root :=
        rfl
      cases hp : st.parent u with
      | none =>
        rw [hp] at hpi
        obtain ⟨_, hur⟩ := hpi
        exact absurd hur hne
      | some p =>
        rw [hp] at hpi hpar_eq
        simp only [Option.getD_some] at hpar_eq
        rw [hpar_eq] at hle1
        exact le_trans hle1 hpi.val_le

/-- Strengthened interval nesting: if `u` is an ancestor of `v` in `cartesianTree A hn`, then
`[lo v, hi v) ⊆ [lo u, hi u)`. -/
private theorem cartesianTree_interval_sub {u v : Fin n}
    (hanc : (cartesianTree A hn).IsAncestor u v) :
    (cartesianRun A n le_rfl).lo u ≤ (cartesianRun A n le_rfl).lo v ∧
    (cartesianRun A n le_rfl).hi v ≤ (cartesianRun A n le_rfl).hi u := by
  set st := cartesianRun A n le_rfl
  have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  suffices ∀ d (v : Fin n), (cartesianTree A hn).depth v ≤ d →
      (cartesianTree A hn).IsAncestor u v → st.lo u ≤ st.lo v ∧ st.hi v ≤ st.hi u from
    this ((cartesianTree A hn).depth v) v le_rfl hanc
  intro d
  induction d with
  | zero =>
    intro v hd huv
    have heq : u = v :=
      (cartesianTree A hn).isAncestor_eq_of_depth_eq huv (by have := huv.depth_le; omega)
    subst heq
    exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    intro v hd huv
    rcases ((cartesianTree A hn).isAncestor_iff_eq_or_parent u v).mp huv with rfl | ⟨hne, hup⟩
    · exact ⟨le_rfl, le_rfl⟩
    · have hdp := (cartesianTree A hn).depth_of_ne_root v hne
      have hrec := ih ((cartesianTree A hn).parent v) (by omega) hup
      have hpi := hinv.parent_inv v v.isLt
      have hpar_eq : (cartesianTree A hn).parent v = (st.parent v).getD (cartesianTree A hn).root :=
        rfl
      cases hp : st.parent v with
      | none =>
        rw [hp] at hpi
        obtain ⟨_, hvr⟩ := hpi
        exact absurd hvr hne
      | some p =>
        rw [hp] at hpi hpar_eq
        simp only [Option.getD_some] at hpar_eq
        rw [hpar_eq] at hrec
        have hpv := hinv.interval_valid p p.isLt
        have hp_lo := hpv.lo_le
        have hp_lt := hpv.lt_hi
        rcases hpi.is_child with hL | hR
        · have hli := hinv.left_inv p p.isLt
          rw [hL] at hli
          have := hli.lo_eq
          have := hli.hi_eq
          omega
        · have hri := hinv.right_inv p p.isLt
          rw [hR] at hri
          have := hri.lo_eq
          have := hri.hi_eq
          omega

/-- Every index `x` in `u`'s BST interval `[lo u, hi u)` is a descendant of `u` in
`cartesianTree A hn`. -/
private theorem cartesianTree_ancestor_of_mem_interval {u x : Fin n}
    (hlo : (cartesianRun A n le_rfl).lo u ≤ x.val)
    (hhi : x.val < (cartesianRun A n le_rfl).hi u) :
    (cartesianTree A hn).IsAncestor u x := by
  set st := cartesianRun A n le_rfl
  have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  suffices ∀ d (u : Fin n), st.hi u - st.lo u ≤ d → st.lo u ≤ x.val → x.val < st.hi u →
      (cartesianTree A hn).IsAncestor u x from
    this (st.hi u - st.lo u) u le_rfl hlo hhi
  intro d
  induction d with
  | zero =>
    intro u hd hl hh
    omega
  | succ d ih =>
    intro u hd hl hh
    rcases lt_trichotomy x.val u.val with hlt | heq | hgt
    · have hli := hinv.left_inv u u.isLt
      cases hL : st.left u with
      | none =>
        rw [hL] at hli
        omega
      | some l =>
        rw [hL] at hli
        have huv := hinv.interval_valid u u.isLt
        have hu_lt := huv.lt_hi
        have hlc : l ∈ (cartesianTree A hn).children u := by
          change l ∈ cartesianChildren st u
          simp [cartesianChildren, hL]
        have hul := (cartesianTree A hn).isAncestor_of_mem_children hlc
        have hlo_l := hli.lo_eq
        have hhi_l := hli.hi_eq
        exact (cartesianTree A hn).isAncestor_trans hul
          (ih l (by omega) (by omega) (by omega))
    · have hux : u = x := Fin.ext heq.symm
      subst hux
      exact (cartesianTree A hn).isAncestor_refl u
    · have hri := hinv.right_inv u u.isLt
      cases hR : st.right u with
      | none =>
        rw [hR] at hri
        omega
      | some r =>
        rw [hR] at hri
        have huv := hinv.interval_valid u u.isLt
        have hu_lo := huv.lo_le
        have hrc : r ∈ (cartesianTree A hn).children u := by
          change r ∈ cartesianChildren st u
          simp [cartesianChildren, hR]
        have hur := (cartesianTree A hn).isAncestor_of_mem_children hrc
        have hlo_r := hri.lo_eq
        have hhi_r := hri.hi_eq
        exact (cartesianTree A hn).isAncestor_trans hur
          (ih r (by omega) (by omega) (by omega))

/-- **Exact general-RMQ-to-Cartesian-tree-LCA reduction:** for any `A : Fin n → ℕ` (`0 < n`) and
`l ≤ r < n`, the LCA of `l` and `r` in `cartesianTree A hn` is an exact RMQ index of `A` on
`[l, r]`. -/
theorem isRMQ_lca_cartesianTree {l r : ℕ} (hlr : l ≤ r) (hr : r < n) :
    IsRMQ (fun i => if hi : i < n then A ⟨i, hi⟩ else 0) l r
      ((cartesianTree A hn).lca ⟨l, by omega⟩ ⟨r, hr⟩).val := by
  set T := cartesianTree A hn
  set st := cartesianRun A n le_rfl
  have hinv : CartesianInv A n st := cartesianInv_run A n le_rfl
  set u : Fin n := ⟨l, by omega⟩
  set v : Fin n := ⟨r, hr⟩
  set w := T.lca u v
  have hlca : T.IsLCA u v w := T.isLCA_lca u v
  have hwu_iv : st.lo w ≤ st.lo u ∧ st.hi u ≤ st.hi w :=
    cartesianTree_interval_sub A hn hlca.isAncestor_left
  have hwv_iv : st.lo w ≤ st.lo v ∧ st.hi v ≤ st.hi w :=
    cartesianTree_interval_sub A hn hlca.isAncestor_right
  have hu_iv := hinv.interval_valid u u.isLt
  have hv_iv := hinv.interval_valid v v.isLt
  have hu_lo : st.lo u ≤ l := hu_iv.lo_le
  have hu_lt : l < st.hi u := hu_iv.lt_hi
  have hv_lo : st.lo v ≤ r := hv_iv.lo_le
  have hv_lt : r < st.hi v := hv_iv.lt_hi
  have hu_val : u.val = l := rfl
  have hv_val : v.val = r := rfl
  -- Neither child of `w` can cover both `u` and `v`, otherwise `w` would not be lowest.
  have hchild_not_both : ∀ (c : Fin n), c ∈ T.children w →
      ¬(st.lo c ≤ u.val ∧ u.val < st.hi c ∧ st.lo c ≤ v.val ∧ v.val < st.hi c) := by
    intro c hc ⟨hcu1, hcu2, hcv1, hcv2⟩
    have hc_u : T.IsAncestor c u := cartesianTree_ancestor_of_mem_interval A hn hcu1 hcu2
    have hc_v : T.IsAncestor c v := cartesianTree_ancestor_of_mem_interval A hn hcv1 hcv2
    have hc_w : T.IsAncestor c w := hlca.isAncestor_of_isAncestor c hc_u hc_v
    have hdw := T.depth_of_mem_children hc
    have hle := hc_w.depth_le
    omega
  have hw_ge_l : l ≤ w.val := by
    by_contra hlt
    have hri := hinv.right_inv w w.isLt
    cases hR : st.right w with
    | none =>
      rw [hR] at hri
      omega
    | some rc =>
      rw [hR] at hri
      have hrc_lo := hri.lo_eq
      have hrc_hi := hri.hi_eq
      exact hchild_not_both rc (by change rc ∈ cartesianChildren st w; simp [cartesianChildren, hR])
        ⟨by omega, by omega, by omega, by omega⟩
  have hw_le_r : w.val ≤ r := by
    by_contra hgt
    have hli := hinv.left_inv w w.isLt
    cases hL : st.left w with
    | none =>
      rw [hL] at hli
      omega
    | some lc =>
      rw [hL] at hli
      have hlc_lo := hli.lo_eq
      have hlc_hi := hli.hi_eq
      exact hchild_not_both lc (by change lc ∈ cartesianChildren st w; simp [cartesianChildren, hL])
        ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨hw_ge_l, hw_le_r, fun k hk1 hk2 => ?_⟩
  have hk_lt : k < n := by omega
  simp only [w.isLt, hk_lt, ↓reduceDIte]
  have hwk : T.IsAncestor w ⟨k, hk_lt⟩ :=
    cartesianTree_ancestor_of_mem_interval A hn
      (by change st.lo w ≤ k; omega) (by change k < st.hi w; omega)
  exact cartesianTree_ancestor_le A hn hwk

end CartesianTreeProperties

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
