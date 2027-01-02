/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Publish
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Cosets

/-!
# Cited Res(⊕) exchange: `Policy`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined ResLin
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}
open Cslib.Communication.Lifting
variable [Fintype I] {D : Domain I b}

open Module
variable {m : ℕ}

open Classical in
/-- The submatrix of a clause's coefficient matrix on a chosen set of columns. -/
def rows {V : Type} [Fintype V] (q : Message I b) (p : V → Bit I b) :
    (V → K₂) →ₗ[K₂] (↥q → K₂) where
  toFun x e := ∑ j, e.val.coeff (p j) * x j
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum,mul_left_comm]
open Classical in
/-- The submatrix of `q` on the address bits of copy `c` of block `i`. -/
def address (q : Message I b) (i : I) (c : Bool) :=
  rows q (fun j : Fin b => Sum.inl (i,some (c, j)))
open Classical in
/-- The submatrix of `q` on the data table of copy `c` of block `i`. -/
def data (q : Message I b) (i : I) (c : Bool) :=
  rows q (fun j : Addr b => Sum.inr (i,c,j))

open Classical in
/-- The public rule retains m bits of effective address per column.
It puts no direct cap on the number of disjuncts. -/
def fits (m : ℕ) (q : Message I b) : Prop :=
  ∀ i c, m + Nat.clog 2 (finrank K₂ (data q i c).range + 1) +
    finrank K₂ (address q i c).range ≤ b

omit [Fintype I] in
open Classical in
theorem fits_of_width {q : Message I b} (room : m + Nat.clog 2 (#q + 1) + #q ≤ b) :
    fits m q := by
  intro i c
  have ha := (address q i c).range.finrank_le
  have hd := (data q i c).range.finrank_le
  rw [Module.finrank_pi,Fintype.card_coe] at ha hd
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left
    (Nat.clog_mono_right 2 (Nat.add_le_add_right hd 1)) _) ha) room

omit [Fintype I] in
open Classical in
theorem fits_of_twice {q : Message I b} (room : m + 2 * #q ≤ b) : fits m q := by
  have h : Nat.clog 2 (#q + 1) ≤ #q := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  exact fits_of_width (by omega)
open Classical in
private theorem regroup (q : Message I b) (e : ↥q) (z : Bit I b → Bool) :
    e.val.eval z = e.val.const + ∑ i,
      (e.val.coeff (.inl (i, none)) * bitVal K₂ (z (.inl (i, none))) +
        ∑ c : Bool, (address q i c (SemanticPC.bits (fun j => z (.inl (i,some (c, j))))) e +
          data q i c (SemanticPC.bits (fun j => z (.inr (i,c,j)))) e)) := by
  rw [LinEq.eval,Finsupp.sum_fintype _ _ (by simp)]
  have eq (l : Bit I b) : (if z l then e.val.coeff l else 0) =
      e.val.coeff l * bitVal K₂ (z l) := by cases h : z l <;> simp [bitVal]
  simp only [eq]
  congr 1
  unfold Bit Address Data
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_add_distrib]
  rw [add_assoc]
  rfl

omit [Fintype I] in
open Classical in
/-- The patched assignment satisfies `q` iff the witness does, once every grid keeps the address
and data rows of `q` on the blocks that `a` leaves free. -/
theorem patch_region [Finite I] (q : Message I b) (ρ : I → Mode) (v : I → Block b)
    {L : I → Grid m b} (a : Pattern I d) (u : I → Block m)
    (keep : ∀ i, i ∉ a.vars →
      address q i (ρ i).1 (SemanticPC.bits ((BitString.equivFin b).symm ((L i).run (u i)).1)) =
        address q i (ρ i).1 (SemanticPC.bits ((BitString.equivFin b).symm (v i).1)) ∧
      data q i (ρ i).1 (SemanticPC.bits ((L i).run (u i)).2) =
        data q i (ρ i).1 (SemanticPC.bits (v i).2)) :
    place ρ (patch a v (fun i => (L i).run (u i))) ∈ region q ↔ place ρ v ∈ region q := by
  let := Fintype.ofFinite I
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
        exact congrArg₂ (· + ·) (congrFun (keep i h).1 e) (congrFun (keep i h).2 e)
    simp only [place,Sum.elim_inl,Sum.elim_inr,left,right,ite_eq_right active]
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,(eq ⟨e,he⟩).symm.trans h⟩
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,(eq ⟨e,he⟩).trans h⟩

omit [Fintype I] in
open Classical in
/-- Every equation in the disjunction keeps its original value, all at
once, for every setting of the smaller gadgets and every frozen scope. -/
theorem grids [Finite I] (q : Message I b) (h : fits m q)
    (ρ : I → Mode) (v : I → Block b) :
    ∃ L : I → Grid m b, ∀ (a : Pattern I d) (u : I → Block m),
      place ρ (patch a v (fun i => (L i).run (u i))) ∈ region q ↔ place ρ v ∈ region q := by
  let := Fintype.ofFinite I
  choose L keep using fun i =>
    grid_of_ranks (address q i (ρ i).1) (data q i (ρ i).1)
    (h i (ρ i).1) (Nat.le_pow_clog (by decide) _) (v i)
  exact ⟨L,fun a u => patch_region q ρ v a u fun i _ => keep i (u i)⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
