/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Messages
public import CslibFrontier.Logics.Propositional.Resolution.ResLin

/-!
# Cited Res(⊕) exchange: `Publish`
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
open Classical in
/-- A published message: a disjunction of linear equations over `K₂` in the raw bits,
that is, a Res(⊕) clause. -/
abbrev Message (I : Type) (b : ℕ) := LinClause (Bit I b) K₂
open Classical in
/-- The raw assignments that satisfy the message. -/
def region (q : Message I b) : Domain I b := {z | q.Holds z}
open Classical in
/-- Which messages may be published. -/
abbrev Policy (I : Type) (b : ℕ) := Message I b → Prop

open Classical in
/-- Extend the previous exchange model with a rule for a single disjunction.
Its entire truth set becomes a public semantic assumption. -/
inductive Game (ok : Policy I b) (w : ℕ) (H : I → Finset J) :
    Term I b → Set (Term I b) → Domain I b → ℕ → Prop
  | stop {P Γ D : _} (done : ∅ ∈ Γ) : Game ok w H P Γ D 0
  | query {P Γ D s t : _} (i : Bit I b)
      (left : Game ok w H (insert (i, false) P) Γ D s)
      (right : Game ok w H (insert (i, true) P) Γ D t) :
      Game ok w H P Γ D (s+t + 1)
  | clause {P C Γ D k s : _}
      (proof : Persistent.Proof w H Γ (onPath (P ∪ C) D) k)
      (tail : Game ok w H P (insert C Γ) D s) : Game ok w H P Γ D (k + 2+s)
  | parity {P Γ D k s : _} (q : Equation I b)
      (proof : Persistent.Proof w H Γ (onPath P D \ q.set) k)
      (tail : Game ok w H P Γ (D ∩ q.set) s) : Game ok w H P Γ D (k + 2+s)
  | send {P Γ D k s : _} (q : Message I b) (allow : ok q)
      (proof : Persistent.Proof w H Γ (onPath P D \ region q) k)
      (tail : Game ok w H P Γ (D ∩ region q) s) : Game ok w H P Γ D (k + 2+s)

variable {ok : Policy I b}
open Classical in
private theorem Game.of_previous (p : Persistent.Exchange w H P Γ D s) : Game ok w H P Γ D s := by
  induction p with
  | stop done => exact .stop done
  | query i _ _ l r => exact .query i l r
  | clause proof _ ih => exact .clause proof ih
  | parity q proof _ ih => exact .parity q proof ih
open Classical in
theorem Game.mono {ok' : Policy I b} (h : ∀ q, ok q → ok' q) (p : Game ok w H P Γ D s) :
    Game ok' w H P Γ D s := by
  induction p with
  | stop done => exact .stop done
  | query i _ _ l r => exact .query i l r
  | clause proof _ ih => exact .clause proof ih
  | parity q proof _ ih => exact .parity q proof ih
  | send q allow proof _ ih => exact .send q (h q allow) proof ih
open Classical in
private theorem Game.sound (pr : Game ok w H P Γ D s) {z : Bit I b → Bool}
    (cover : Cover H (read z)) (hp : Holds P z) (good : ∀ T ∈ Γ, ¬ Holds T z) (hz : z ∈ D) :
    False := by
  induction pr with
  | stop done => exact good ∅ done (by simp [Holds])
  | @query P Γ D s t i _ _ il ir =>
    have step : Holds (insert (i,z i) P) z := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      exact hp l hm
    cases h : z i
    · exact il (h ▸ step) good hz
    · exact ir (h ▸ step) good hz
  | clause proof _ ih =>
    refine ih hp (Set.forall_mem_insert.mpr ⟨fun hit => ?_,good⟩) hz
    exact proof.reject cover good ⟨hz,fun l hl => (mem_union.mp hl).elim (hp l) (hit l)⟩
  | parity q proof _ ih =>
    exact ih hp good ⟨hz,by by_contra h; exact proof.reject cover good ⟨⟨hz,hp⟩,h⟩⟩
  | send q _ proof _ ih =>
    exact ih hp good ⟨hz,by by_contra h; exact proof.reject cover good ⟨⟨hz,hp⟩,h⟩⟩
open Classical in
theorem game_iff (hc : Cubic H) :
    (∃ s, Game ok w (b := b) H ∅ ∅ Set.univ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨s,pr⟩
    exact no_cover_of_sound fun _ cover =>
      pr.sound cover (by simp [Holds]) (by simp) (Set.mem_univ _)
  intro h
  obtain ⟨s,p⟩ := (tree_iff (w := w) (b := b) hc).mpr h
  exact ⟨s,Game.of_previous (of_tree p)⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
