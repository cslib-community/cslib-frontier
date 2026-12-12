/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.EulerTourLCA

/-!
# Linear-Time Monotonic-Stack Cartesian Tree and RMQ-to-LCA Reduction

This module formalizes the linear-time right-spine monotonic-stack Cartesian tree construction
on an array `A : Fin n → ℕ` (`0 < n`), proves that the resulting tree satisfies both index-BST
and min-heap invariants, and establishes the exact general-array RMQ-to-LCA reduction of Bender
and Farach-Colton (LATIN 2000).

## Main definitions

* `Cslib.DataStructure.RMQ.CartesianState`: state of the right-spine monotonic-stack Cartesian
  tree builder.
* `Cslib.DataStructure.RMQ.popWhileGt`, `cartesianStep`, `cartesianInit`, `cartesianRun`:
  functional linear-time Cartesian tree construction.
* `Cslib.DataStructure.RMQ.cartesianChildren`, `cartesianTree`: packaging of the final Cartesian
  tree as a `RootedTree n`.

## Main results

* `Cslib.DataStructure.RMQ.cartesianTree_ancestor_le`: min-heap monotonicity along ancestor paths
  in `cartesianTree A hn`.
* `Cslib.DataStructure.RMQ.isRMQ_lca_cartesianTree`: for every `l ≤ r < n`,
  `(cartesianTree A hn).lca l r` is an exact RMQ index of `A` on `[l, r]`.

## Implementation notes

* The prefix invariant `CartesianInv` tracks explicit half-open BST intervals `[lo u, hi u)` for
  every processed vertex `u < k`, with `u ∈ stack ↔ hi u = k`. Sub-invariants (`CartesianInterval`,
  `CartesianLeftInv`, `CartesianRightInv`, `CartesianParentInv`, `CartesianUnproc`) are
  `Prop`-valued structures with named fields to avoid nested conjunction projections.
* Node depth is computed by fuel-bounded parent recursion `cartesianDepthAux st n`, shown
  fuel-independent via strictly increasing interval width `hi u - lo u`.
-/

public section

namespace Cslib.DataStructure.RMQ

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

/-- Every child's BST interval is strictly contained in its parent's BST interval. -/
private theorem CartesianInv.parent_interval_sub {n k : ℕ} {A : Fin n → ℕ}
    {st : CartesianState n} (hinv : CartesianInv A k st) {u p : Fin n}
    (hu : u.val < k) (hp : st.parent u = some p) :
    st.lo p ≤ st.lo u ∧ st.hi u ≤ st.hi p ∧ st.hi u - st.lo u < st.hi p - st.lo p := by
  have hpar := hinv.parent_inv u hu
  rw [hp] at hpar
  have hpv := hinv.interval_valid p hpar.lt_k
  have hp_lo := hpv.lo_le
  have hp_lt := hpv.lt_hi
  rcases hpar.is_child with hL | hR
  · have hli := hinv.left_inv p hpar.lt_k
    rw [hL] at hli
    have hli_lo := hli.lo_eq
    have hli_hi := hli.hi_eq
    omega
  · have hri := hinv.right_inv p hpar.lt_k
    rw [hR] at hri
    have hri_lo := hri.lo_eq
    have hri_hi := hri.hi_eq
    omega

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

/-- Decomposition of the right spine at `popWhileGt A i st.stack none = (last, rem)`:
the old spine splits at a single edge between `last` (if any) and `rem.head?` (if any),
and every remaining link stays inside `rem`. -/
private structure SpineSplice {n : ℕ} (A : Fin n → ℕ) (st : CartesianState n) (k : ℕ)
    (i : Fin n) (popped : List (Fin n)) (last : Option (Fin n)) (rem : List (Fin n)) :
    Prop where
  result : popWhileGt A i st.stack none = (last, rem)
  decomp : st.stack = popped ++ rem
  last_eq : last = popped.getLast?
  pop_gt : ∀ x ∈ popped, A i < A x
  rem_sub : ∀ x ∈ rem, x ∈ st.stack
  pop_sub : ∀ x ∈ popped, x ∈ st.stack
  disjoint : ∀ x ∈ popped, x ∉ rem
  last_mem : ∀ c, last = some c → c ∈ popped
  rem_lt : ∀ x ∈ rem, x.val < k
  rem_ne : ∀ x ∈ rem, x ≠ i
  sorted : rem.Pairwise (fun a b => b.val < a.val)
  ordered : rem.Pairwise (fun a b => A b ≤ A a)
  rem_le : ∀ x ∈ rem, A x ≤ A i
  rem_links : ∀ j (hj : j + 1 < rem.length),
    st.parent rem[j] = some rem[j + 1] ∧ st.right rem[j + 1] = some rem[j]
  parent_edge : ∀ c, last = some c → st.parent c = rem.head?
  right_edge : ∀ p, rem.head? = some p → st.right p = last
  retained : ∀ u ∈ rem, rem.head? ≠ some u → ∃ r ∈ rem, st.right u = some r

private theorem spineSplice {n : ℕ} (A : Fin n → ℕ) (i : Fin n)
    {st : CartesianState n} (hinv : CartesianInv A i.val st) :
    ∃ popped last rem, SpineSplice A st i.val i popped last rem := by
  obtain ⟨popped, hstk_eq, hpop_gt, hrem_le, hlast_eq⟩ := popWhileGt_spec A i st.stack none
  rcases hpair : popWhileGt A i st.stack none with ⟨last, rem⟩
  rw [hpair] at hstk_eq hrem_le hlast_eq
  dsimp only at hstk_eq hrem_le hlast_eq
  have hlast_eq' : last = popped.getLast? := by
    cases h : popped.getLast? <;> simpa [h] using hlast_eq
  have hrem_sub : ∀ x ∈ rem, x ∈ st.stack := fun x hx => hstk_eq ▸ List.mem_append_right _ hx
  have hpop_sub : ∀ x ∈ popped, x ∈ st.stack := fun x hx => hstk_eq ▸ List.mem_append_left _ hx
  have hdisj : ∀ x ∈ popped, x ∉ rem := by
    have hnod : st.stack.Nodup := hinv.stack_sorted.imp fun h => Fin.ne_of_gt h
    rw [hstk_eq, List.nodup_append] at hnod
    exact fun x hx hxr => hnod.2.2 x hx x hxr rfl
  have hlast_mem : ∀ c, last = some c → c ∈ popped := fun c h =>
    List.mem_of_getLast? (hlast_eq' ▸ h)
  have hrem_lt : ∀ x ∈ rem, x.val < i.val := fun x hx => hinv.stack_lt x (hrem_sub x hx)
  have hrem_ne : ∀ x ∈ rem, x ≠ i := fun x hx => Fin.ne_of_lt (hrem_lt x hx)
  have hrem_sorted : rem.Pairwise (fun a b => b.val < a.val) :=
    (List.pairwise_append.mp (hstk_eq ▸ hinv.stack_sorted)).2.1
  have hrem_val : rem.Pairwise (fun a b => A b ≤ A a) :=
    (List.pairwise_append.mp (hstk_eq ▸ hinv.stack_val)).2.1
  have hhead_le : ∀ x ∈ rem, A x ≤ A i := by
    cases hrem : rem with
    | nil => simp
    | cons p ps =>
      rw [hrem] at hrem_le hrem_val
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxp
      · exact hrem_le
      · exact le_trans ((List.pairwise_cons.mp hrem_val).1 x hxp) hrem_le
  have hrem_links : ∀ j (hj : j + 1 < rem.length),
      st.parent rem[j] = some rem[j + 1] ∧ st.right rem[j + 1] = some rem[j] := fun j hj => by
    have hb : popped.length + j + 1 < st.stack.length := by
      rw [hstk_eq, List.length_append]
      omega
    simpa [hstk_eq, Nat.add_assoc, List.getElem_append_right] using
      hinv.stack_links (popped.length + j) hb
  have hbridge : ∀ (hne : popped ≠ []) (p : Fin n) (ps : List (Fin n)), rem = p :: ps →
      st.parent (popped.getLast hne) = some p ∧ st.right p = some (popped.getLast hne) := by
    intro hne p ps hr
    have hpos := List.length_pos_of_ne_nil hne
    have hidx_p : popped.length - 1 + 1 < st.stack.length := by
      rw [hstk_eq, hr, List.length_append, List.length_cons]
      omega
    simpa [hstk_eq, hr, List.getElem_append_left (Nat.sub_lt hpos Nat.zero_lt_one),
      ← List.getLast_eq_getElem hne, Nat.sub_add_cancel hpos] using
      hinv.stack_links (popped.length - 1) hidx_p
  refine ⟨popped, last, rem, hpair, hstk_eq, hlast_eq', hpop_gt, hrem_sub, hpop_sub, hdisj,
    hlast_mem, hrem_lt, hrem_ne, hrem_sorted, hrem_val, hhead_le, hrem_links, ?_, ?_, ?_⟩
  · intro c hc
    have hne : popped ≠ [] := List.ne_nil_of_mem (hlast_mem c hc)
    have hce : popped.getLast hne = c := Option.some.inj (by
      rwa [← List.getLast?_eq_some_getLast hne, ← hlast_eq'])
    cases hr : rem with
    | nil =>
      have hne_stk : st.stack ≠ [] := (hstk_eq.trans (by rw [hr, List.append_nil])).symm ▸ hne
      have hgl : st.stack.getLast hne_stk = c := by simp [hstk_eq, hr, hce]
      exact hgl ▸ hinv.stack_last_parent hne_stk
    | cons p ps => exact hce ▸ (hbridge hne p ps hr).1
  · intro p hp
    obtain ⟨ps, hr⟩ := List.head?_eq_some_iff.mp hp
    by_cases hne : popped = []
    · have hsp : st.stack = p :: ps := by simp [hstk_eq, hne, hr]
      have hne_stk : st.stack ≠ [] := hsp.symm ▸ List.cons_ne_nil _ _
      have hhd : st.stack.head hne_stk = p := by simp [hsp]
      rw [hlast_eq', hne, List.getLast?_nil, ← hhd]
      exact hinv.stack_head_right hne_stk
    · rw [hlast_eq', List.getLast?_eq_some_getLast hne]
      exact (hbridge hne p ps hr).2
  · intro u hu htop
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    cases j with
    | zero => exact absurd (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj]) htop
    | succ j => exact ⟨rem[j], List.getElem_mem _, (hrem_links j hj).2⟩

/-- Exact write footprint and boundary updates of `cartesianStep`: each node field changes
only at its designated splice boundary, while the entire surviving spine updates `hi`. -/
private structure CartesianFrame {n : ℕ} (st result : CartesianState n) (i : Fin n)
    (last : Option (Fin n)) (rem : List (Fin n)) : Prop where
  stack_eq : result.stack = i :: rem
  left_i : result.left i = last
  left : ∀ u, u ≠ i → result.left u = st.left u
  lo_i : result.lo i = last.elim i.val st.lo
  lo : ∀ u, u ≠ i → result.lo u = st.lo u
  hi_eq : ∀ u, result.hi u = if u = i then i.val + 1 else if u ∈ rem then i.val + 1 else st.hi u
  hi : ∀ u, u ≠ i → u ∉ rem → result.hi u = st.hi u
  right_head : ∀ p, rem.head? = some p → result.right p = some i
  right : ∀ u, rem.head? ≠ some u → result.right u = st.right u
  parent_i : result.parent i = rem.head?
  parent_last : ∀ c, last = some c → result.parent c = some i
  parent : ∀ u, u ≠ i → last ≠ some u → result.parent u = st.parent u

private theorem cartesianFrame {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    {i : Fin n} {last : Option (Fin n)} {rem : List (Fin n)}
    (hpair : popWhileGt A i st.stack none = (last, rem)) (hlast_ne : last ≠ some i) :
    CartesianFrame st (cartesianStep A st i) i last rem where
  stack_eq := by simp [cartesianStep, hpair]
  left_i := by simp [cartesianStep, hpair]
  left u hu := by simp [cartesianStep, hpair, hu]
  lo_i := by cases last <;> simp [cartesianStep, hpair]
  lo u hu := by simp [cartesianStep, hpair, hu]
  hi_eq u := by simp [cartesianStep, hpair]
  hi u hu hr := by simp [cartesianStep, hpair, hu, hr]
  right_head p hp := by
    obtain ⟨ps, rfl⟩ := List.head?_eq_some_iff.mp hp
    simp [cartesianStep, hpair]
  right u hp := by
    cases rem with
    | nil => simp [cartesianStep, hpair]
    | cons p ps =>
      have hne : u ≠ p := fun h => hp (congrArg some h.symm)
      simp [cartesianStep, hpair, hne]
  parent_i := by
    cases last with
    | none => cases rem <;> simp [cartesianStep, hpair]
    | some c =>
      have hne : i ≠ c := fun h => hlast_ne (congrArg some h.symm)
      cases rem <;> simp [cartesianStep, hpair, hne]
  parent_last c hc := by
    subst hc
    cases rem <;> simp [cartesianStep, hpair]
  parent u hu hc := by
    cases last with
    | none => cases rem <;> simp [cartesianStep, hpair, hu]
    | some c =>
      have hne : u ≠ c := fun h => hc (congrArg some h.symm)
      cases rem <;> simp [cartesianStep, hpair, hu, hne]

private theorem cartesianStep_stack_links {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    {i : Fin n} {popped : List (Fin n)} {last : Option (Fin n)}
    {rem : List (Fin n)} (sp : SpineSplice A st i.val i popped last rem)
    (frame : CartesianFrame st (cartesianStep A st i) i last rem)
    (j : ℕ) (hj : j + 1 < (cartesianStep A st i).stack.length) :
    (cartesianStep A st i).parent ((cartesianStep A st i).stack[j]'(by omega)) =
        some ((cartesianStep A st i).stack[j + 1]'hj) ∧
      (cartesianStep A st i).right ((cartesianStep A st i).stack[j + 1]'hj) =
        some ((cartesianStep A st i).stack[j]'(by omega)) := by
  set st' := cartesianStep A st i
  have hget : ∀ m (hm : m < st'.stack.length),
      st'.stack[m]'hm = (i :: rem)[m]'(by rwa [frame.stack_eq] at hm) := fun m hm => by
    simp [frame.stack_eq]
  rw [hget j (by omega), hget (j + 1) hj]
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    have hrem_pos : 0 < rem.length := by
      rw [frame.stack_eq, List.length_cons] at hj
      omega
    have h0 : rem.head? = some (rem[0]'hrem_pos) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
    exact ⟨frame.parent_i.trans h0, frame.right_head _ h0⟩
  | succ j =>
    simp only [List.getElem_cons_succ]
    have hj_rem : j + 1 < rem.length := by
      rw [frame.stack_eq, List.length_cons] at hj
      omega
    obtain ⟨hpar_old, hrig_old⟩ := sp.rem_links j hj_rem
    have hmem_j : rem[j]'(by omega) ∈ rem := List.getElem_mem _
    have hne_i : rem[j]'(by omega) ≠ i := sp.rem_ne _ hmem_j
    have hnot_last : last ≠ some (rem[j]'(by omega)) := fun hls =>
      sp.disjoint _ (sp.last_mem _ hls) hmem_j
    have hnot_head : rem.head? ≠ some (rem[j + 1]'hj_rem) := fun h => by
      have hlt := (List.pairwise_iff_getElem.mp sp.sorted) 0 (j + 1)
        (by omega) hj_rem (Nat.zero_lt_succ j)
      have h0 : rem[0]'(by omega) = rem[j + 1]'hj_rem := Option.some.inj (by
        rw [← List.getElem?_eq_getElem (by omega), ← List.head?_eq_getElem?, h])
      omega
    exact ⟨(frame.parent _ hne_i hnot_last).trans hpar_old,
      (frame.right _ hnot_head).trans hrig_old⟩

private theorem cartesianStep_left_inv {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    {i : Fin n} (hinv : CartesianInv A i.val st)
    {popped : List (Fin n)} {last : Option (Fin n)} {rem : List (Fin n)}
    (sp : SpineSplice A st i.val i popped last rem)
    (frame : CartesianFrame st (cartesianStep A st i) i last rem)
    {u : Fin n} (hu : u.val < i.val + 1) :
    match (cartesianStep A st i).left u with
    | none => (cartesianStep A st i).lo u = u.val
    | some l => CartesianLeftInv (cartesianStep A st i) u l := by
  by_cases hui : u = i
  · subst hui
    rw [frame.left_i]
    cases hlast : last with
    | none =>
      rw [frame.lo_i, hlast]
      rfl
    | some c =>
      have hc_mem := sp.last_mem c hlast
      have hc_lt : c.val < u.val := hinv.stack_lt c (sp.pop_sub c hc_mem)
      have hc_ne_i : c ≠ u := Fin.ne_of_lt hc_lt
      have hhi_c := (hinv.mem_stack_iff c hc_lt).mp (sp.pop_sub c hc_mem)
      refine ⟨hc_lt, frame.parent_last c hlast, ?_,
        (frame.hi c hc_ne_i (sp.disjoint c hc_mem)).trans hhi_c⟩
      rw [frame.lo c hc_ne_i, frame.lo_i, hlast]
      rfl
  · have hu_lt : u.val < i.val := by
      have : u.val ≠ i.val := fun h => hui (Fin.ext h)
      omega
    rw [frame.left u hui]
    have hli := hinv.left_inv u hu_lt
    cases hlu : st.left u with
    | none =>
      rw [hlu] at hli
      exact (frame.lo u hui).trans hli
    | some l =>
      rw [hlu] at hli
      have hl_ne_i : l ≠ i := Fin.ne_of_lt (lt_trans hli.lt hu_lt)
      have hl_not_stk : l ∉ st.stack := fun hls => by
        have hhi_l := (hinv.mem_stack_iff l (lt_trans hli.lt hu_lt)).mp hls
        have := hli.hi_eq
        omega
      have hl_not_last : last ≠ some l := fun hls =>
        hl_not_stk (sp.pop_sub l (sp.last_mem l hls))
      exact ⟨hli.lt, (frame.parent l hl_ne_i hl_not_last).trans hli.parent_eq,
        (frame.lo l hl_ne_i).trans (hli.lo_eq.trans (frame.lo u hui).symm),
        (frame.hi l hl_ne_i (fun h => hl_not_stk (sp.rem_sub l h))).trans hli.hi_eq⟩

private theorem cartesianStep_right_inv {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    {i : Fin n} (hinv : CartesianInv A i.val st)
    {popped : List (Fin n)} {last : Option (Fin n)} {rem : List (Fin n)}
    (sp : SpineSplice A st i.val i popped last rem)
    (frame : CartesianFrame st (cartesianStep A st i) i last rem)
    {u : Fin n} (hu : u.val < i.val + 1) :
    match (cartesianStep A st i).right u with
    | none => (cartesianStep A st i).hi u = u.val + 1
    | some r => CartesianRightInv (cartesianStep A st i) (i.val + 1) u r := by
  have hright_i : rem.head? ≠ some i := fun h => sp.rem_ne i (List.mem_of_mem_head? h) rfl
  by_cases hui : u = i
  · subst hui
    rw [frame.right u hright_i, (hinv.unproc u le_rfl).right_none, frame.hi_eq]
    simp
  have hu_lt : u.val < i.val := by
    have : u.val ≠ i.val := fun h => hui (Fin.ext h)
    omega
  by_cases htop : rem.head? = some u
  · rw [frame.right_head u htop]
    refine ⟨hu_lt, Nat.lt_succ_self i.val, frame.parent_i.trans htop, ?_, ?_⟩
    · rw [frame.lo_i]
      have hri := hinv.right_inv u hu_lt
      cases hlast : last with
      | none =>
        rw [sp.right_edge u htop, hlast] at hri
        have hhi_u := (hinv.mem_stack_iff u hu_lt).mp (sp.rem_sub u (List.mem_of_mem_head? htop))
        change i.val = u.val + 1
        omega
      | some c =>
        rw [sp.right_edge u htop, hlast] at hri
        exact hri.lo_eq
    · rw [frame.hi_eq, frame.hi_eq]
      simp [hui, List.mem_of_mem_head? htop]
  rw [frame.right u htop]
  have hri := hinv.right_inv u hu_lt
  cases hru : st.right u with
  | none =>
    rw [hru] at hri
    have hum : u ∉ rem := fun hm => by
      obtain ⟨r, _, hr⟩ := sp.retained u hm htop
      rw [hru] at hr
      cases hr
    exact (frame.hi u hui hum).trans hri
  | some r =>
    rw [hru] at hri
    have hri' : r ≠ i := Fin.ne_of_lt hri.lt_k
    have hnr : last ≠ some r := fun h => htop ((sp.parent_edge r h).symm.trans hri.parent_eq)
    refine ⟨hri.lt, Nat.lt_succ_of_lt hri.lt_k,
      (frame.parent r hri' hnr).trans hri.parent_eq,
      (frame.lo r hri').trans hri.lo_eq, ?_⟩
    have hr_iff_u : r ∈ rem ↔ u ∈ rem := by
      constructor
      · intro hrm
        have hrk := (hinv.mem_stack_iff r hri.lt_k).mp (sp.rem_sub r hrm)
        have hm := (hinv.mem_stack_iff u hu_lt).mpr (hri.hi_eq.symm.trans hrk)
        rw [sp.decomp, List.mem_append] at hm
        rcases hm with hpop | hrem
        · have hpw := hinv.stack_sorted
          rw [sp.decomp, List.pairwise_append] at hpw
          exact False.elim (lt_asymm hri.lt (hpw.2.2 u hpop r hrm))
        · exact hrem
      · intro hum
        obtain ⟨v, hv, hrv⟩ := sp.retained u hum htop
        rw [hru] at hrv
        exact (Option.some.inj hrv).symm ▸ hv
    rw [frame.hi_eq, frame.hi_eq]
    simp only [hri', hui, ↓reduceIte, hr_iff_u, hri.hi_eq]

private theorem cartesianStep_parent_inv {n : ℕ} {A : Fin n → ℕ} {st : CartesianState n}
    {i : Fin n} (hinv : CartesianInv A i.val st)
    {popped : List (Fin n)} {last : Option (Fin n)} {rem : List (Fin n)}
    (sp : SpineSplice A st i.val i popped last rem)
    (frame : CartesianFrame st (cartesianStep A st i) i last rem)
    {u : Fin n} (hu : u.val < i.val + 1) :
    match (cartesianStep A st i).parent u with
    | none => ∃ hne : (cartesianStep A st i).stack ≠ [],
        u = (cartesianStep A st i).stack.getLast hne
    | some p => CartesianParentInv A (cartesianStep A st i) (i.val + 1) u p := by
  by_cases hui : u = i
  · subst hui
    rw [frame.parent_i]
    cases hrem : rem with
    | nil =>
      refine ⟨frame.stack_eq.symm ▸ List.cons_ne_nil _ _, ?_⟩
      simp [frame.stack_eq, hrem]
    | cons p ps =>
      have hp_mem : p ∈ rem := hrem ▸ List.mem_cons_self ..
      exact ⟨Nat.lt_succ_of_lt (sp.rem_lt p hp_mem), sp.rem_le p hp_mem,
        Or.inr (frame.right_head p (hrem ▸ rfl))⟩
  · have hu_lt : u.val < i.val := by
      have : u.val ≠ i.val := fun h => hui (Fin.ext h)
      omega
    by_cases huc : last = some u
    · rw [frame.parent_last u huc]
      exact ⟨Nat.lt_succ_self i.val, le_of_lt (sp.pop_gt u (sp.last_mem u huc)),
        Or.inl (frame.left_i.trans huc)⟩
    · rw [frame.parent u hui huc]
      have hpi := hinv.parent_inv u hu_lt
      cases hpu : st.parent u with
      | none =>
        rw [hpu] at hpi
        obtain ⟨hne_old, hu_last⟩ := hpi
        cases hrem : rem with
        | nil =>
          have hstk_p : st.stack = popped := by rw [sp.decomp, hrem, List.append_nil]
          have hne_pop : popped ≠ [] := hstk_p ▸ hne_old
          have hlast_u : last = some u := by
            rw [sp.last_eq, List.getLast?_eq_some_getLast hne_pop, hu_last]
            simp [hstk_p]
          exact absurd hlast_u huc
        | cons p ps =>
          refine ⟨frame.stack_eq.symm ▸ List.cons_ne_nil _ _, ?_⟩
          have hlast_eq' : st.stack.getLast hne_old = (p :: ps).getLast (List.cons_ne_nil _ _) :=
            by simp [sp.decomp, hrem, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simpa [frame.stack_eq, hrem] using hu_last.trans hlast_eq'
      | some p =>
        rw [hpu] at hpi
        have hp_ne_i : p ≠ i := Fin.ne_of_lt hpi.lt_k
        refine ⟨Nat.lt_succ_of_lt hpi.lt_k, hpi.val_le, ?_⟩
        rcases hpi.is_child with hL | hR
        · exact Or.inl ((frame.left p hp_ne_i).trans hL)
        · have hne : rem.head? ≠ some p := fun h => huc ((sp.right_edge p h).symm.trans hR)
          exact Or.inr ((frame.right p hne).trans hR)

private theorem cartesianInv_step {n : ℕ} (A : Fin n → ℕ) {k : ℕ} (hk : k < n)
    {st : CartesianState n} (hinv : CartesianInv A k st) :
    CartesianInv A (k + 1) (cartesianStep A st ⟨k, hk⟩) := by
  set i : Fin n := ⟨k, hk⟩
  obtain ⟨popped, last, rem, sp⟩ := spineSplice A i hinv
  have hlast_lt : ∀ c, last = some c → c.val < k := fun c hc =>
    hinv.stack_lt c (sp.pop_sub c (sp.last_mem c hc))
  have hlast_ne_i : last ≠ some i := fun h => absurd (hlast_lt i h) (lt_irrefl k)
  have hright_i : rem.head? ≠ some i := fun h => sp.rem_ne i (List.mem_of_mem_head? h) rfl
  set st' := cartesianStep A st i
  have frame : CartesianFrame st st' i last rem := cartesianFrame sp.result hlast_ne_i
  have hlt_of_ne : ∀ {u : Fin n}, u.val < k + 1 → u ≠ i → u.val < k := fun {u} hu hne => by
    have : u.val ≠ k := fun h => hne (Fin.ext h)
    omega
  refine
    { stack_lt := fun u hu => by
        rw [frame.stack_eq] at hu
        rcases List.mem_cons.mp hu with rfl | hur
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (sp.rem_lt u hur)
      stack_ne := fun _ => by
        rw [frame.stack_eq]
        exact List.cons_ne_nil _ _
      stack_sorted := by
        rw [frame.stack_eq]
        exact List.pairwise_cons.mpr ⟨sp.rem_lt, sp.sorted⟩
      stack_val := by
        rw [frame.stack_eq]
        exact List.pairwise_cons.mpr ⟨sp.rem_le, sp.ordered⟩
      stack_links := cartesianStep_stack_links sp frame
      stack_head_right := fun hne => by
        have hhd : st'.stack.head hne = i := by simp [frame.stack_eq]
        rw [hhd, frame.right i hright_i]
        exact (hinv.unproc i le_rfl).right_none
      stack_last_parent := fun hne => ?_
      interval_valid := fun u hu => ?_
      mem_stack_iff := fun u hu => ?_
      left_inv := fun _ hu => cartesianStep_left_inv hinv sp frame hu
      right_inv := fun _ hu => cartesianStep_right_inv hinv sp frame hu
      parent_inv := fun _ hu => cartesianStep_parent_inv hinv sp frame hu
      unproc := fun u hu => ?_ }
  · cases hrem : rem with
    | nil =>
      have hgl : st'.stack.getLast hne = i := by simp [frame.stack_eq, hrem]
      rw [hgl, frame.parent_i, hrem]
      rfl
    | cons p ps =>
      have hne_rem : (p :: ps) ≠ [] := List.cons_ne_nil _ _
      set root := (p :: ps).getLast hne_rem
      have hgl : st'.stack.getLast hne = root := by simp [frame.stack_eq, hrem, root]
      have hroot_rem : root ∈ rem := hrem ▸ List.getLast_mem hne_rem
      have hnot_last : last ≠ some root := fun hls =>
        sp.disjoint root (sp.last_mem root hls) hroot_rem
      have hne_stk : st.stack ≠ [] := by
        rw [sp.decomp, hrem]
        exact List.append_ne_nil_of_right_ne_nil _ hne_rem
      have hroot_stk : st.stack.getLast hne_stk = root := by
        simp [sp.decomp, hrem, List.getLast_append_of_ne_nil _ hne_rem, root]
      rw [hgl, frame.parent root (sp.rem_ne root hroot_rem) hnot_last]
      exact hroot_stk ▸ hinv.stack_last_parent hne_stk
  · by_cases hui : u = i
    · subst hui
      refine ⟨?_, by simp [frame.hi_eq, i], by simp [frame.hi_eq, i]⟩
      rw [frame.lo_i]
      cases hlast : last with
      | none => exact le_rfl
      | some c =>
        have hlo := (hinv.interval_valid c (hlast_lt c hlast)).lo_le
        have hc_lt := hlast_lt c hlast
        change st.lo c ≤ k
        omega
    · have hiv := hinv.interval_valid u (hlt_of_ne hu hui)
      have hlo := hiv.lo_le
      have hlt := hiv.lt_hi
      have hhi := hiv.hi_le
      refine ⟨(frame.lo u hui).symm ▸ hlo, ?_, ?_⟩ <;>
        · rw [frame.hi_eq]
          simp only [hui, i, ↓reduceIte]
          split_ifs <;> omega
  · rw [frame.stack_eq, frame.hi_eq]
    by_cases hui : u = i
    · subst hui
      simp [i]
    · have hle := (hinv.interval_valid u (hlt_of_ne hu hui)).hi_le
      simp only [List.mem_cons, hui, false_or, ↓reduceIte]
      split_ifs with hur
      · simp [hur, i]
      · simp only [hur, false_iff]
        omega
  · have hun := hinv.unproc u (by omega)
    have hui : u ≠ i := Fin.ne_of_gt (Nat.lt_of_succ_le hu)
    have htop : rem.head? ≠ some u := fun h =>
      Nat.not_lt_of_ge (Nat.le_of_succ_le hu) (sp.rem_lt u (List.mem_of_mem_head? h))
    have hlast : last ≠ some u := fun h =>
      Nat.not_lt_of_ge (Nat.le_of_succ_le hu) (hlast_lt u h)
    exact ⟨(frame.left u hui).trans hun.left_none, (frame.right u htop).trans hun.right_none,
      (frame.parent u hui hlast).trans hun.parent_none⟩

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

/-! ### Packaging `cartesianTree` as a `RootedTree` -/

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
  intro d
  induction d with
  | zero =>
    intro u hd fuel _
    cases hp : st.parent u with
    | none => rw [cartesianDepthAux_of_none st fuel u hp, cartesianDepthAux_of_none st n u hp]
    | some p =>
      have hsub := hinv.parent_interval_sub u.isLt hp
      have hhi := (hinv.interval_valid p p.isLt).hi_le
      omega
  | succ d ih =>
    intro u hd fuel hle
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    cases hp : st.parent u with
    | none => rw [cartesianDepthAux_of_none st fuel u hp, cartesianDepthAux_of_none st n u hp]
    | some p =>
      have hsub := hinv.parent_interval_sub u.isLt hp
      have hhi := (hinv.interval_valid p p.isLt).hi_le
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
  have hof_par : st.parent v = some u → v ≠ rt ∧ (st.parent v).getD rt = u := fun hpar => by
    have hpar_rt : st.parent rt = none := hinv.stack_last_parent hne
    refine ⟨?_, by simp [hpar]⟩
    intro he
    rw [he, hpar_rt] at hpar
    cases hpar
  constructor
  · rintro (hL | hR)
    · have hli := hinv.left_inv u u.isLt
      rw [hL] at hli
      exact hof_par hli.parent_eq
    · have hri := hinv.right_inv u u.isLt
      rw [hR] at hri
      exact hof_par hri.parent_eq
  · rintro ⟨hne_rt, hpar⟩
    have hpi := hinv.parent_inv v v.isLt
    cases hpv : st.parent v with
    | none =>
      rw [hpv] at hpi
      exact absurd hpi.2 hne_rt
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
    exact absurd hpi.2 hne_rt
  | some p =>
    simp only [Option.getD_some]
    rw [cartesianDepthAux_of_some st hn hpv]
    congr 1
    have hsub := hinv.parent_interval_sub v.isLt hpv
    have hvv := hinv.interval_valid v v.isLt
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
    have hle := ha.depth_le
    have heq : a = u := (cartesianTree A hn).isAncestor_eq_of_depth_eq ha (by omega)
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
        exact absurd hpi.2 hne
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
    have hle := huv.depth_le
    have heq : u = v := (cartesianTree A hn).isAncestor_eq_of_depth_eq huv (by omega)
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
        exact absurd hpi.2 hne
      | some p =>
        rw [hp] at hpar_eq
        simp only [Option.getD_some] at hpar_eq
        rw [hpar_eq] at hrec
        have hsub := hinv.parent_interval_sub v.isLt hp
        exact ⟨le_trans hrec.1 hsub.1, le_trans hsub.2.1 hrec.2⟩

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
    have hdesc : ∀ c : Fin n, c ∈ (cartesianTree A hn).children u →
        st.lo c ≤ x.val → x.val < st.hi c → st.hi c - st.lo c < st.hi u - st.lo u →
        (cartesianTree A hn).IsAncestor u x := fun c hc hcl hch hlt =>
      (cartesianTree A hn).isAncestor_trans ((cartesianTree A hn).isAncestor_of_mem_children hc)
        (ih c (by omega) hcl hch)
    have huv := hinv.interval_valid u u.isLt
    have hu_lo := huv.lo_le
    have hu_lt := huv.lt_hi
    rcases lt_trichotomy x.val u.val with hlt | heq | hgt
    · have hli := hinv.left_inv u u.isLt
      cases hL : st.left u with
      | none =>
        rw [hL] at hli
        omega
      | some l =>
        rw [hL] at hli
        have hlo_l := hli.lo_eq
        have hhi_l := hli.hi_eq
        have hlc : l ∈ (cartesianTree A hn).children u := by
          dsimp only [st] at hL
          simp [cartesianTree_children_eq, hL]
        exact hdesc l hlc (by omega) (by omega) (by omega)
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
        have hlo_r := hri.lo_eq
        have hhi_r := hri.hi_eq
        have hrc : r ∈ (cartesianTree A hn).children u := by
          dsimp only [st] at hR
          simp [cartesianTree_children_eq, hR]
        exact hdesc r hrc (by omega) (by omega) (by omega)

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
  have hchild_not_both : ∀ (c : Fin n), c ∈ T.children w →
      ¬(st.lo c ≤ l ∧ l < st.hi c ∧ st.lo c ≤ r ∧ r < st.hi c) := by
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
      have hrc_mem : rc ∈ T.children w := by
        change rc ∈ cartesianChildren st w
        simp [cartesianChildren, hR]
      exact hchild_not_both rc hrc_mem ⟨by omega, by omega, by omega, by omega⟩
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
      have hlc_mem : lc ∈ T.children w := by
        change lc ∈ cartesianChildren st w
        simp [cartesianChildren, hL]
      exact hchild_not_both lc hlc_mem ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨hw_ge_l, hw_le_r, fun k hk1 hk2 => ?_⟩
  have hk_lt : k < n := by omega
  simp only [w.isLt, hk_lt, ↓reduceDIte]
  have hwk : T.IsAncestor w ⟨k, hk_lt⟩ := by
    refine cartesianTree_ancestor_of_mem_interval A hn ?_ ?_
    · change st.lo w ≤ k
      omega
    · change k < st.hi w
      omega
  exact cartesianTree_ancestor_le A hn hwk

end CartesianTreeProperties

end Cslib.DataStructure.RMQ
