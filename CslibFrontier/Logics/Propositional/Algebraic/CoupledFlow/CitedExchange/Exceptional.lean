/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Citations

/-!
# Cited Res(⊕) exchange: `Exceptional`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
open Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined ResLin
variable {I J : Type} {w b d t s m : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)} {Q : Set (Message I b)}
  {D R : Domain I b} {U : Finset I}
open Cslib.Communication.Lifting
variable [Fintype I]

open Module

omit [Fintype I] in
open Classical in
/-- After fixing the switches, freeze a fixed set of up to t exceptional
blocks. The remaining blocks retain an index grid on each falsifying slice. -/
def Writable (m t : ℕ) (q : Message I b) :=
  ∀ ρ : I → Mode, ∃ U : Finset I, #U ≤ t ∧
    ∀ v, place ρ v ∉ region q → ∃ L : I → Grid m b,
      ∀ (d : ℕ) (a : Pattern I d), U ⊆ a.vars → ∀ u : I → Block m,
        place ρ (patch a v (fun i => (L i).run (u i))) ∉ region q

open Classical in
/-- Exception sets may vary with the message and the switched restriction. -/
def Ranks (m t : ℕ) (q : Message I b) :=
  ∀ ρ : I → Mode, ∃ U : Finset I, #U ≤ t ∧ ∀ i ∉ U,
    m + Nat.clog 2 (finrank K₂ (data q i (ρ i).1).range + 1) +
      finrank K₂ (address q i (ρ i).1).range ≤ b

omit [Fintype I] in
open Classical in
theorem ranks_of_fits {q : Message I b} (h : fits m q) : Ranks m t q :=
  fun _ => ⟨∅,by simp,fun i _ => h i _⟩
omit [Fintype I] in
open Classical in
theorem grids_off [Finite I] {q : Message I b} (cap : m ≤ b)
    (ρ : I → Mode) (v : I → Block b)
    (room : ∀ i ∉ U, m + Nat.clog 2 (finrank K₂ (data q i (ρ i).1).range + 1) +
      finrank K₂ (address q i (ρ i).1).range ≤ b) :
    ∃ L : I → Grid m b, ∀ (d : ℕ) (a : Pattern I d), U ⊆ a.vars → ∀ u : I → Block m,
      place ρ (patch a v (fun i => (L i).run (u i))) ∈ region q ↔ place ρ v ∈ region q := by
  let := Fintype.ofFinite I
  have aux (i : I) : ∃ L : Grid m b, i ∉ U → ∀ u,
      address q i (ρ i).1 (vector ((BitString.equivFin b).symm (L.run u).1)) =
        address q i (ρ i).1 (vector ((BitString.equivFin b).symm (v i).1)) ∧
      data q i (ρ i).1 (vector (L.run u).2) = data q i (ρ i).1 (vector (v i).2) := by
    by_cases inside : i ∈ U
    · have h0 : fits m (∅ : Message I b) := fits_of_twice (by simpa using cap)
      obtain ⟨L,_⟩ := grids (d := 0) _ h0 ρ v
      exact ⟨L i,fun ne => (ne inside).elim⟩
    obtain ⟨G,eq⟩ := grid_of_ranks (address q i (ρ i).1) (data q i (ρ i).1)
      (room i inside) (Nat.le_pow_clog (by decide) _) (v i)
    exact ⟨G,fun _ => eq⟩
  choose L keep using aux
  refine ⟨L,fun d a ha u => ?_⟩
  let y := patch a v (fun i => (L i).run (u i))
  have eq (e : ↥q) : e.val.eval (place ρ y) = e.val.eval (place ρ v) := by
    rw [regroup q e,regroup q e]
    congr 1
    apply sum_congr rfl
    intro i _
    apply congrArg ((e.val.coeff (.inl (i, none)) * bitVal K₂ (ρ i).1) + ·)
    apply sum_congr rfl
    intro c _
    by_cases active : c = (ρ i).1
    · subst c
      simp only [place,Sum.elim_inl,Sum.elim_inr,left,right,ite_true]
      unfold y patch
      split
      · rfl
      · rename_i h
        have agree := keep i (mt (@ha i) h) (u i)
        exact congrArg₂ (· + ·) (congrFun agree.1 e) (congrFun agree.2 e)
    simp only [place,Sum.elim_inl,Sum.elim_inr,left,right,ite_eq_right active]
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,(eq ⟨e,he⟩).symm.trans h⟩
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,(eq ⟨e,he⟩).trans h⟩
omit [Fintype I] in
open Classical in
theorem writable_of_ranks [Finite I] {q : Message I b} (cap : m ≤ b) (h : Ranks m t q) :
    Writable m t q := by
  intro ρ
  obtain ⟨U,sz,room⟩ := h ρ
  refine ⟨U,sz,fun v miss => ?_⟩
  obtain ⟨L,eq⟩ := grids_off cap ρ v room
  exact ⟨L,fun d a ha u => mt (eq d a ha u).mp miss⟩

omit [Fintype I] in
open Classical in
/-- Arbitrary equations entirely on a small set of raw blocks. -/
theorem writable_local [Finite I] {q : Message I b} (cap : m ≤ b) (sm : #U ≤ t)
    (dep : ∀ x y, (∀ l, owner l ∈ U → x l = y l) → x ∈ region q → y ∈ region q) :
    Writable m t q := by
  intro ρ
  refine ⟨U,sm,fun v miss => ?_⟩
  have h0 : fits m (∅ : Message I b) := fits_of_twice (by simpa using cap)
  obtain ⟨L,_⟩ := grids (d := 0) _ h0 ρ v
  refine ⟨L,fun d a sub u hit => miss (dep _ _ ?_ hit)⟩
  intro l hl
  exact local_bit _ _ _ l (by simp [patch,sub hl])

open Classical in
/-- Even the full-cube masks used in the previous dense counterexample
are allowed once the original clause's variables are frozen. -/
theorem writable_piece (c : Clause (Bit I b)) (r : K₂)
    (cap : m + 2 ≤ b) (sm : c.length ≤ t) : Writable m t (piece c r) := by
  let U := (c.map (fun l => owner l.1)).toFinset
  have us : #U ≤ t := (List.toFinset_card_le _).trans (by simpa using sm)
  let q : Message I b := {mask (Bit I b) r}
  have fit : fits m q := fits_of_twice (by simpa [q] using cap)
  intro ρ
  refine ⟨U,us,fun v miss => ?_⟩
  have test : place ρ v ∈ region q := by
    refine ⟨mask (Bit I b) r,mem_singleton_self _,?_⟩
    by_contra bad
    exact miss ((piece_iff _ _ _).mpr (.inl bad))
  obtain ⟨L,keep⟩ := grids_off (U := U) (q := q) (by omega : m ≤ b) ρ v
    (fun i _ => fit i _)
  refine ⟨L,fun d a sub u hit => ?_⟩
  let y := patch a v (fun i => (L i).run (u i))
  apply miss
  apply (piece_iff _ _ _).mpr
  rcases (piece_iff _ _ _).mp hit with bad | yes
  · obtain ⟨e,he,eq⟩ := (keep d a sub u).mpr test
    obtain rfl := mem_singleton.mp he
    exact (bad eq).elim
  · obtain ⟨l,hl,e⟩ := (Clause.eval_eq_true_iff _ _).mp yes
    have hu : owner l.1 ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    exact .inr ((Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,
      (local_bit ρ y v l.1 (by simp [y,patch,sub hu])).symm.trans e⟩)

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
