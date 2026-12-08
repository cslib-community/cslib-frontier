/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.DataStructure.Memory.TripleFrame

/-!
# Allocation-free read/write confinement for memory programs

Defines `Memory.Op.RWIn` and `Memory.RWConfined R W s p` for memory programs that read only in
`R`, write only in `W`, and perform no allocations, together with structural combinators (`mono`,
`pure`, `read_bind`, `write`, `write_bind`, `bind_same`, `ite`), bounded-iteration preservation
(`iterate`), frame extraction (`frontier_eq`, `mem_eq_of_not_mem`, `modifies`), and read-only
admissibility (`rwConfined_readOnly_validHistory`).

## Main definitions

* `Cslib.DataStructure.Memory.Op.RWIn`: single-operation read/write confinement without
  allocations.
* `Cslib.DataStructure.Memory.RWConfined`: trace-level confinement for a `Memory.Prog`.

## Main results

* `Cslib.DataStructure.Memory.RWConfined.mono`,
  `Cslib.DataStructure.Memory.RWConfined.pure`,
  `Cslib.DataStructure.Memory.RWConfined.read_bind`,
  `Cslib.DataStructure.Memory.RWConfined.write`,
  `Cslib.DataStructure.Memory.RWConfined.write_bind`,
  `Cslib.DataStructure.Memory.RWConfined.bind_same`,
  `Cslib.DataStructure.Memory.RWConfined.ite`,
  `Cslib.DataStructure.Memory.RWConfined.iterate`: structural and loop introduction rules.
* `Cslib.DataStructure.Memory.RWConfined.frontier_eq`,
  `Cslib.DataStructure.Memory.RWConfined.mem_eq_of_not_mem`,
  `Cslib.DataStructure.Memory.RWConfined.modifies`: frontier invariance, memory preservation outside
  `W`, and `Memory.Modifies` extraction.
* `Cslib.DataStructure.Memory.rwConfined_readOnly_validHistory`: admissibility of allocation-free
  read-only confined programs below `s.frontier`.
-/

public section

namespace Cslib.DataStructure.Memory

open Cslib.WordRAM Cslib.WordRAM.Realization

variable {w : ℕ} {α β : Type}

/-- Whether `o` reads only in `R`, writes only in `W`, and does not allocate. -/
def Op.RWIn (R W : Set ℕ) : Op → Prop
  | .read a => a ∈ R
  | .write a _ => a ∈ W
  | .alloc _ | .allocDirty _ => False

/-- Every op executed by `p` from `s` reads only in `R`, writes only in `W`, and does not
allocate. -/
protected def RWConfined (R W : Set ℕ) (s : State) (p : Prog α) : Prop :=
  ∀ o ∈ (spec 0).clientHistory s p, o.RWIn R W

namespace RWConfined

variable {R R' W W' : Set ℕ} {s : State} {p : Prog α}

/-- Enlarging the read or write sets weakens `Memory.RWConfined`. -/
theorem mono (hR : R ⊆ R') (hW : W ⊆ W') (h : Memory.RWConfined R W s p) :
    Memory.RWConfined R' W' s p := by
  intro o ho
  have h0 := h o ho
  cases o with
  | read a => exact hR h0
  | write a v => exact hW h0
  | alloc _ | allocDirty _ => exact h0

/-- Returning a pure value executes no memory operations. -/
theorem pure (a : α) : Memory.RWConfined R W s (Pure.pure a) := by
  intro o ho
  cases ho

/-- Reading an address in `R` followed by a confined continuation is confined. -/
theorem read_bind {a : ℕ} {k : ℕ → Prog α} (ha : a ∈ R)
    (hk : Memory.RWConfined R W s (k (s.mem a))) :
    Memory.RWConfined R W s (Memory.read a >>= k) := by
  intro o ho
  change o ∈ Op.read a :: (spec 0).clientHistory s (k (s.mem a)) at ho
  rcases List.mem_cons.mp ho with rfl | ho'
  · exact ha
  · exact hk o ho'

/-- Writing to an address in `W` is read/write confined. -/
theorem write {a v : ℕ} (ha : a ∈ W) : Memory.RWConfined R W s (Memory.write a v) := by
  intro o ho
  simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift,
    List.mem_singleton] at ho
  subst ho
  exact ha

/-- Writing to an address in `W` followed by a confined continuation is confined. -/
theorem write_bind {a v : ℕ} {k : Unit → Prog α} (ha : a ∈ W)
    (hk : Memory.RWConfined R W ⟨Function.update s.mem a v, s.frontier⟩ (k ())) :
    Memory.RWConfined R W s (Memory.write a v >>= k) := by
  intro o ho
  change o ∈ Op.write a v ::
    (spec 0).clientHistory ⟨Function.update s.mem a v, s.frontier⟩ (k ()) at ho
  rcases List.mem_cons.mp ho with rfl | ho'
  · exact ha
  · exact hk o ho'

/-- Sequential composition of confined programs over shared read and write sets. -/
theorem bind_same {k : α → Prog β} (hp : Memory.RWConfined R W s p)
    (hk : Memory.RWConfined R W ((spec 0).clientState s p) (k ((spec 0).clientResult s p))) :
    Memory.RWConfined R W s (p >>= k) := by
  intro o ho
  rw [StateTransitionSpec.clientHistory_bind, List.mem_append] at ho
  rcases ho with ho | ho
  · exact hp o ho
  · exact hk o ho

/-- Branching preserves `Memory.RWConfined`. -/
theorem ite {cond : Prop} [Decidable cond] {p₁ p₂ : Prog α}
    (h₁ : cond → Memory.RWConfined R W s p₁) (h₂ : ¬cond → Memory.RWConfined R W s p₂) :
    Memory.RWConfined R W s (if cond then p₁ else p₂) := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

/-- Bounded iteration preserves `Memory.RWConfined` along an invariant. -/
theorem iterate {δ σ : Type} {body : δ × σ → Prog σ} {d : δ} {n : ℕ} {a₀ : σ}
    {R W : Set ℕ} {s : State} (inv : ℕ → σ → State → Prop) (h₀ : inv 0 a₀ s)
    (hstep : ∀ k < n, ∀ a t, inv k a t →
      Memory.RWConfined R W t (body (d, a)) ∧
      inv (k + 1) ((spec 0).clientResult t (body (d, a))) ((spec 0).clientState t (body (d, a)))) :
    Memory.RWConfined R W s (Realization.iterate body d n a₀) := by
  induction n generalizing inv a₀ s with
  | zero => exact pure a₀
  | succ n ih =>
    obtain ⟨hrw, hinv₁⟩ := hstep 0 (Nat.succ_pos n) a₀ s h₀
    refine bind_same hrw (ih (fun k => inv (k + 1)) hinv₁ fun k hk a t hi => ?_)
    exact hstep (k + 1) (Nat.succ_lt_succ hk) a t hi

private theorem run_frontier_eq_of_rwIn {R W : Set ℕ} {s : State} {os : List Op}
    (hos : ∀ o ∈ os, o.RWIn R W) : ((spec w).run s os).1.frontier = s.frontier := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    have ho : o.RWIn R W := hos o List.mem_cons_self
    have hnext : (step s o).1.frontier = s.frontier := by
      cases o with
      | read | write => rfl
      | alloc | allocDirty => exact False.elim ho
    exact (ih fun x hx => hos x (List.mem_cons_of_mem o hx)).trans hnext

/-- A confined program leaves the allocation frontier unchanged. -/
theorem frontier_eq (h : Memory.RWConfined R W s p) :
    ((spec w).clientState s p).frontier = s.frontier := by
  rw [clientState_width w p s, ← (spec 0).run_runClient]
  exact run_frontier_eq_of_rwIn h

private theorem run_mem_eq_of_rwIn {R W : Set ℕ} {s : State} {os : List Op}
    (hos : ∀ o ∈ os, o.RWIn R W) {a : ℕ} (ha : a ∉ W) :
    ((spec w).run s os).1.mem a = s.mem a := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    have ho : o.RWIn R W := hos o List.mem_cons_self
    have hnext : (step s o).1.mem a = s.mem a := by
      cases o with
      | read => rfl
      | write b v =>
        rw [step_write]
        have hne : a ≠ b := fun hab => ha (hab ▸ ho)
        exact Function.update_of_ne hne v s.mem
      | alloc | allocDirty => exact False.elim ho
    exact (ih fun x hx => hos x (List.mem_cons_of_mem o hx)).trans hnext

/-- A confined program leaves every cell outside `W` unchanged, including above `s.frontier`. -/
theorem mem_eq_of_not_mem (h : Memory.RWConfined R W s p) {a : ℕ} (ha : a ∉ W) :
    ((spec w).clientState s p).mem a = s.mem a := by
  rw [clientState_width w p s, ← (spec 0).run_runClient]
  exact run_mem_eq_of_rwIn h ha

/-- A confined program satisfies `Memory.Modifies W`. -/
theorem modifies (h : Memory.RWConfined R W s p) : Memory.Modifies W s ((spec w).clientState s p) :=
  ⟨(frontier_eq h).ge, fun _ _ ha => mem_eq_of_not_mem h ha⟩

/-- A read-only confined program leaves the entire memory state unchanged. -/
theorem clientState_eq_of_empty (h : Memory.RWConfined R ∅ s p) : (spec w).clientState s p = s :=
  State.ext (funext fun _ => mem_eq_of_not_mem h (Set.notMem_empty _)) (frontier_eq h)

end RWConfined

/-- Any allocation-free read-only program (`RWConfined R ∅`) whose read set `R` lies below
`s.frontier` has an admissible memory history at word width `w`, without requiring `WellFormed`. -/
theorem rwConfined_readOnly_validHistory {α : Type} {w : ℕ} {R : Set ℕ} {s : State}
    {p : Prog α} (hrw : Memory.RWConfined R ∅ s p) (hR : ∀ a ∈ R, a < s.frontier) :
    (spec w).ValidHistory s ((spec w).clientHistory s p) := by
  induction p generalizing s with
  | pure => trivial
  | liftBind o k ih =>
    have ho : o.RWIn R ∅ := hrw o List.mem_cons_self
    have hk : Memory.RWConfined R ∅ (step s o).1 (k (step s o).2) :=
      fun x hx => hrw x (List.mem_cons_of_mem o hx)
    cases o with
    | read a => exact ⟨hR a ho, ih (s.mem a) hk hR⟩
    | write _ _ | alloc _ | allocDirty _ => exact False.elim ho

end Cslib.DataStructure.Memory
