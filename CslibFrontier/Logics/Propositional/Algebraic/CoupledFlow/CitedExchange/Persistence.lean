/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Messages

/-!
# Cited Res(⊕) exchange: `Persistence`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {D : Domain I (b + 1)}

variable [Fintype I]

open Classical in
/-- Pin the witness blocks. Away from the pins retain a whole index
subgadget on which the proposed equation has the same truth value. -/
theorem freeze {U : Term I (b + 1)} (q : Equation I (b + 1))
    (small : #(SwitchedIndex.scope U) ≤ 2 * t) (hd : 4 * t ≤ d) (sub : P ⊆ U)
    (bank : Protected F ρ P D) (v : I → Block (b + 1))
    (hit : Holds U (place ρ v)) (good : ∀ c ∈ F, c.vars ⊆ SwitchedIndex.scope U →
      ¬ matchesOn c (bit v))
    {R : Domain I (b + 1)}
    (accept : ∀ z ∈ onPath U D, (z ∈ q.set ↔ place ρ v ∈ q.set) → z ∈ R) :
    Nonempty (Frame F ρ P R t b) := by
  let a : Pattern I d := ⟨SwitchedIndex.scope U,by omega,bit v⟩
  have safe : a ∉ F := fun bad => good _ bad Subset.rfl (fun _ _ => rfl)
  obtain ⟨L,eq⟩ := slices (d := d) q ρ v
  refine ⟨⟨a,safe,small,image_subset_image sub,v,rfl,
    fun l h => hit l (sub h),L,fun u => ?_⟩⟩
  let y := patch a v (fun i => (L i).run (u i))
  have same (i) (hi : i ∈ SwitchedIndex.scope U) : y i = v i := by simp [y,patch,a,hi]
  have holds : Holds U (place ρ y) := SwitchedIndex.transfer hit (fun i h => (same i h).symm)
  apply accept _ ⟨?_,holds⟩ (eq a u)
  apply (bank.mono sub) _ holds
  intro c hc incl match'
  apply good c hc incl
  intro i hi
  simpa only [bit,same i (incl hi)] using match' i hi
open Classical in
theorem check {m : ℕ} (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ m) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : 24 * Nat.clog 2
      (Fintype.card I) ≤ m ∧ m ≤ addrLen (Fintype.card I))
    (pr : Proof w H Γ D s) (cost : Budget w (Fintype.card I) t s) :
    ∃ M : Finset (Term I (b + 1)), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      Short ρ t P → Valid F ρ t P Γ → Frame F ρ P D t m → False := by
  have room := (scale_min w t).trans hd
  have old {ρ} (hp : Short ρ t P) (bank : Valid F ρ t P Γ) : Prior H Γ F ρ P t :=
    fun _ => row_safe st hc hr (by omega) hp bank
  cases pr with
  | count p =>
    exact ⟨∅,Nat.zero_le _,fun _ _ hp bank f => cost.1.not_ge
      (counter_step st (by omega) hr hn hb (old hp bank) f p)⟩
  | @poly K _ G ls input proof one =>
    exact ⟨footprint ls,footprint_bound ls,fun _ sm hp bank f =>
      field_step st (by omega) hr (old hp bank) f input proof one sm⟩
  | alg π hw ref =>
    exact ⟨∅,Nat.zero_le _,fun _ _ hp bank f => cost.2.not_ge
      (Frame.semantic st pos wide hd hr hn (old hp bank) π hw ref f)⟩
omit [Fintype I] in
/-- The address length leaves room for the persistent counting estimate. -/
theorem addr_room {N : ℕ} (hb : b + 1 = addrLen N) : 24 * Nat.clog 2 N ≤ b ∧ b ≤ addrLen N := by
  unfold addrLen at *
  omega

omit [Fintype I] in
open Classical in
/-- A clause publication in the persistent games: its certificate refutes every frame that pins
a path live through the path and the clause. -/
theorem bounded_clause [Finite I] (hd : 4 * t ≤ d) {L : Finset (Term I (b + 1))} {k : ℕ}
    (hl : #L ≤ k)
    (first : ∀ ρ : I → Mode, (∀ T ∈ L, Short ρ t T) → Short ρ t P → Valid F ρ t P Γ →
      Frame F ρ P (onPath (P ∪ C) D) t b → False)
    (next : Bounded F t (fun ρ P => Protected F ρ P D) P (insert C Γ) s) :
    Bounded F t (fun ρ P => Protected F ρ P D) P Γ (k + 2 + s) := by
  let _ := Fintype.ofFinite I
  refine .publish hl (fun ρ sm hp valid keep h sz => ?_) next
  obtain ⟨v, hit, good⟩ := h
  let q : Equation I (b + 1) := ⟨fun _ => false, fun _ _ => ∅, fun _ _ => ∅, 0⟩
  obtain ⟨f⟩ := freeze q sz hd subset_union_left keep v hit good
    (R := onPath (P ∪ C) D) (fun _ h _ => h)
  exact first ρ sm hp valid f

open Classical in
/-- A parity publication in the persistent games: the path joins the short terms, and the
certificate refutes every frame that pins a protected path outside the parity's truth set. -/
theorem bounded_parity (hd : 4 * t ≤ d) {L : Finset (Term I (b + 1))} {k : ℕ} (hl : #L ≤ k)
    (q : Equation I (b + 1))
    (first : ∀ ρ : I → Mode, (∀ T ∈ L, Short ρ t T) → Short ρ t P → Valid F ρ t P Γ →
      Frame F ρ P (onPath P D \ q.set) t b → False)
    (next : Bounded F t (fun ρ P => Protected F ρ P (D ∩ q.set)) P Γ s) :
    Bounded F t (fun ρ P => Protected F ρ P D) P Γ (k + 2 + s) := by
  obtain ⟨R, hr', next⟩ := next
  refine ⟨insert P (L ∪ R), ?_, fun ρ sm valid keep => ?_⟩
  · have := card_insert_le P (L ∪ R)
    have := card_union_le L R
    omega
  have small (T) (h : T ∈ L ∪ R) := sm T (mem_insert_of_mem h)
  have hp := sm P (mem_insert_self _ _)
  apply next ρ (fun _ h => small _ (mem_union_right _ h)) valid
  intro v hit good
  refine ⟨keep v hit good, ?_⟩
  by_contra miss
  have sz := hp v hit
  obtain ⟨f⟩ := freeze q (show #(SwitchedIndex.scope P) ≤ 2 * t by omega) hd Subset.rfl keep v
    hit good (R := onPath P D \ q.set) (fun _ h e => ⟨h, mt e.mp miss⟩)
  exact first ρ (fun _ h => small _ (mem_union_left _ h)) hp valid f

open Classical in
private theorem tree_bound (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ b) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Exchange w H P Γ D s) (cost : Budget w (Fintype.card I) t s) :
    Bounded F t (fun ρ P => Protected F ρ P D) P Γ s := by
  have room := (scale_min w t).trans hd
  have enough := addr_room hb
  induction pr with
  | stop h => exact .stop h
  | query i _ _ il ir =>
    exact .query st (by omega) (by omega) (fun _ _ keep => keep.mono (subset_insert _ _)) i
      (il (cost.down (by omega))) (ir (cost.down (by omega)))
  | @clause P C Γ D k s proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      check (P := P) st hc pos wide hd hr hn enough proof (cost.down (by omega))
    exact bounded_clause (by omega) hl first (ih (cost.down (by omega)))
  | @parity P Γ D k s q proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      check (P := P) st hc pos wide hd hr hn enough proof (cost.down (by omega))
    exact bounded_parity (by omega) hl q first (ih (cost.down (by omega)))

open Classical in
/-- Finite tradeoff for one switched-index input with persistent parity and clause exchange. -/
theorem combined_size (h : Survives H d) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ b) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Exchange w (b := b + 1) H ∅ ∅ Set.univ s) :
    4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * s :=
  tradeoff_of_root (Inv := fun F ρ P => Protected F ρ P Set.univ) h
    (fun st cost => tree_bound st hc pos wide hd hr hn hb pr cost)
    fun _ _ _ _ _ => Set.mem_univ _

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
