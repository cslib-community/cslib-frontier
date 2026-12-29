/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.SwitchedIndex
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.SemanticExchange
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation

/-!
# Cited Res(⊕) exchange: `Adapter`
-/

@[expose] public section

/-! Narrow wrappers around the switched-index proofs. No upstream source patch. -/
namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib.Logic.PL Cslib.Logic.PL.CoupledFlow
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
variable {I J : Type} [Fintype I] {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}
open Classical in
/-- Every term of the bank `Γ` is short and is not live together with the path `P`. -/
def Bank (F : Set (Pattern I d)) (ρ : I → Mode) (t : ℕ)
    (P : Term I b) (Γ : Set (Term I b)) :=
  ∀ T ∈ Γ, Short ρ t T ∧ ¬ SwitchedIndex.Live F ρ (P ∪ T)

omit [Fintype I] in
open Classical in
theorem Bank.next (h : Bank F ρ t P Γ) (l : Literal (Bit I b)) :
    Bank F ρ t (insert l P) Γ :=
  SwitchedIndex.Valid.extend h l

omit [Fintype I] in
open Classical in
theorem pin_live (h : SwitchedIndex.Live F ρ P) (size : #(SwitchedIndex.scope P) ≤ d) :
    ∃ (a : Pattern I d) (v : I → Block b), a ∉ F ∧ a.vars = SwitchedIndex.scope P ∧
      a.bits = bit v ∧ Holds P (place ρ v) :=
  SwitchedIndex.pin h size

omit [Fintype I] in
open Classical in
theorem live_sub (h : SwitchedIndex.Live F ρ P) (sub : T ⊆ P) : SwitchedIndex.Live F ρ T :=
  h.mono sub
open Classical in
theorem old_step (st : Stable H F) (hc : Cubic H) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t) (hn : t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (ticket : Ticket H Γ P C s) (cost : s < 2 ^ t) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      ∀ a : Pattern I d, a ∉ F → #a.vars ≤ 2 * t → a.vars = SwitchedIndex.scope (P ∪ C) →
      ∀ v : I → Block b, a.bits = bit v → Holds (P ∪ C) (place ρ v) →
      Short ρ t P → Bank F ρ t P Γ → False :=
  step_bound st hc hd hr hn hb (by omega : (0 + 1)*t ≤ d) (ticket.toRange 0) cost
open Classical in
theorem old_hit (pr : Ticket H Γ P C s) {z : Bit I b → Bool}
    (hp : Holds P z) (hc : Holds C z) : ∃ T, Available H Γ T ∧ Holds T z :=
  ticket_hit (pr.toRange 0) hp hc
open Classical in
theorem trace_premise {K : Type} [Field K] {c : Clause (Bit I b)}
    (hc : c ∈ traceCNF H b) : Premise H Γ P C (c.toPCRPoly K) := by
  obtain ⟨T, avail, rfl⟩ := mem_traceCNF hc
  refine .inr ⟨T,.inr (avail.resolve_left (by simp)),1,fun z _ _ => ?_⟩
  rw [Clause.eval_toPCRPoly, ← deny_eval]
  cases Clause.eval z (deny T) <;> simp
open Classical in
theorem trace_local : LocalCNF H Γ P C (traceCNF H b) := by
  intro c hc
  obtain ⟨T, avail, rfl⟩ := mem_traceCNF hc
  exact ⟨T, fun z hz _ _ =>
    ⟨.inr (avail.resolve_left (by simp)), (deny_eval T z).mp hz⟩⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
