/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Fiber

/-!
# Cited Res(⊕) exchange: `Public`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}

open Classical in
/-- Select any subset of the selector bits, both address arrays and both data
arrays, grouped by the original column. The target is a single GF(2) bit. -/
structure Equation (I : Type) (b : ℕ) where
  /-- Blocks whose selector bit occurs in the equation. -/
  selector : I → Bool
  /-- For each block and copy, the address bits that occur in the equation. -/
  addr : I → Bool → Finset (Fin b)
  /-- For each block and copy, the data-table entries that occur in the equation. -/
  data : I → Bool → Finset (Addr b)
  /-- Right-hand side of the equation. -/
  rhs : K₂
open Classical in
/-- A set of raw assignments, used as a semantic domain. -/
abbrev Domain (I : Type) (b : ℕ) := Set (Bit I b → Bool)
open Classical in
/-- The contribution to the left-hand side of the address bits and data-table entries of
copy `c` of block `i`, under `z`. -/
def Equation.part (q : Equation I b) (z : Bit I b → Bool) (i : I) (c : Bool) :=
  dot (q.addr i c) (fun j => z (.inl (i,some (c, j)))) +
  dot (q.data i c) (fun j => z (.inr (i,c,j)))
open Classical in
/-- The raw assignments that satisfy the parity equation. -/
def Equation.set [Fintype I] (q : Equation I b) : Domain I b :=
  {z | (∑ i, ((if q.selector i then bitVal K₂ (z (.inl (i, none))) else 0)
    + q.part z i false + q.part z i true)) = q.rhs}

open Classical in
/-- The public invariant quantifies over *every* setting away from the
current path. It makes the whole bank usable as one semantic domain. -/
def Protected (F : Set (Pattern I d)) (ρ : I → Mode) (P : Term I b) (D : Domain I b) :=
  ∀ v, Holds P (place ρ v) →
    (∀ c ∈ F, c.vars ⊆ SwitchedIndex.scope P → ¬ matchesOn c (bit v)) → place ρ v ∈ D
open Classical in
theorem Protected.mono {D : Domain I b} (h : Protected F ρ P D) (sub : P ⊆ T) :
    Protected F ρ T D :=
  fun v hit good => h v (fun _ m => hit _ (sub m))
    (fun c m le => good c m (le.trans (image_subset_image sub)))

open Classical in
/-- A slice preserves each attainable parity value even when an arbitrary
set of whole blocks is held at the witness. -/
theorem slices [Fintype I] (q : Equation I (b + 1)) (ρ : I → Mode) (v : I → Block (b + 1)) :
    ∃ L : I → Slice b, ∀ (a : Pattern I d) (u : I → Block b),
      place ρ (patch a v (fun i => (L i).run (u i))) ∈ q.set ↔ place ρ v ∈ q.set := by
  choose L good using fun i => fiber_slice (b := b) (q.addr i (ρ i).1) (q.data i (ρ i).1) (v i)
  refine ⟨L,fun a u => ?_⟩
  let y := patch a v (fun i => (L i).run (u i))
  have eq (i : I) (c : Bool) : q.part (place ρ y) i c = q.part (place ρ v) i c := by
    by_cases active : c = (ρ i).1
    · subst c
      simp only [Equation.part,place,Sum.elim_inl,Sum.elim_inr,left,right,ite_true]
      change score _ _ (y i) = score _ _ (v i)
      unfold y patch
      split
      · rfl
      · exact good i _
    simp only [Equation.part,place,Sum.elim_inl,Sum.elim_inr,left,right,ite_eq_right active]
  unfold Equation.set
  simp only [Set.mem_ofPred_eq]
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eq i false,eq i true]
  rfl

variable {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {D : Domain I (b + 1)}

open Classical in
/-- Data shared by the three lower-bound arguments at a threatened publication. -/
structure Frame (F : Set (Pattern I d)) (ρ : I → Mode) (P : Term I (b + 1))
    (D : Domain I (b + 1)) (t m : ℕ) where
  /-- The safe pattern that covers the path. -/
  a : Pattern I d
  safe : a ∉ F
  small : #a.vars ≤ 2 * t
  sub : SwitchedIndex.scope P ⊆ a.vars
  /-- Witness blocks on which the path holds; on the pinned columns they give `a`. -/
  v : I → Block (b + 1)
  eq : a.bits = bit v
  hit : Holds P (place ρ v)
  /-- Grids that embed smaller blocks into each column. -/
  L : I → Grid m (b + 1)
  legal : ∀ u : I → Block m, place ρ (patch a v (fun i => (L i).run (u i))) ∈ D

namespace Frame
variable {m : ℕ} (f : Frame F ρ P D t m)
open Classical in
/-- The witness blocks on the pinned columns and the blocks `u`, embedded by the grids,
elsewhere. -/
def words (u : I → Block m) := patch f.a f.v (fun i => (f.L i).run (u i))
open Classical in
/-- The raw assignment of `f.words u`. -/
def apply (u : I → Block m) := place ρ (f.words u)
open Classical in
theorem allowed (u : I → Block m) : f.apply u ∈ D := f.legal u
open Classical in
theorem agree (u u' : I → Block m) (i : I) (eq : u i = u' i) :
    f.words u i = f.words u' i := by simp [words,patch,eq]
open Classical in
theorem pins (u : I → Block m) : Holds P (f.apply u) :=
  transfer f.hit fun i h => by simp [words,patch,f.sub h]
open Classical in
theorem output (u : I → Block m) {x : I → Bool} (hx : matchesOn f.a x)
    (hu : bit u = x) : bit (f.words u) = x := by
  funext i
  by_cases h : i ∈ f.a.vars
  · rw [hx i h,f.eq]
    simp [bit,words,patch,h]
  · have e := congrFun hu i
    simpa only [bit,words,patch,ite_eq_right h,Grid.run,Grid.read] using e
open Classical in
theorem clash {u : I → Block m} (hit : Holds T (f.apply u))
    (safe : ∀ c ∈ F, c.vars ⊆ f.a.vars ∪ SwitchedIndex.scope T → ¬ matchesOn c (bit (f.words u))) :
    Live F ρ (P ∪ T) := by
  refine ⟨f.words u, fun l h => (mem_union.mp h).elim (f.pins u l) (hit l),fun c hc sub =>
    safe c hc (sub.trans ?_)⟩
  rw [SwitchedIndex.scope,image_union]
  exact union_subset_union f.sub Subset.rfl

end Frame
end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
