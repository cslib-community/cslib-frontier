/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Policy
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Persistence

/-!
# Cited Res(⊕) exchange: `SafeBank`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {D : Domain I (b + 1)}

variable [Fintype I]

omit [Fintype I] in
open Classical in
/-- Pin the witness blocks. Away from the pins retain a whole index
subgadget on which the proposed equation has the same truth value. -/
private theorem freeze_many [Finite I] {m : ℕ} {U : Term I (b + 1)}
    (q : Message I (b + 1))
    (h : fits m q)
    (small : #(SwitchedIndex.scope U) ≤ 2 * t) (hd : 4 * t ≤ d) (sub : P ⊆ U)
    (bank : Protected F ρ P D) (v : I → Block (b + 1))
    (hit : Holds U (place ρ v)) (good : ∀ c ∈ F, c.vars ⊆ SwitchedIndex.scope U →
      ¬ matchesOn c (bit v))
    {R : Domain I (b + 1)}
    (accept : ∀ z ∈ onPath U D, (z ∈ region q ↔ place ρ v ∈ region q) → z ∈ R) :
    Nonempty (Frame F ρ P R t m) := by
  let := Fintype.ofFinite I
  let a : Pattern I d := ⟨SwitchedIndex.scope U, by omega, bit v⟩
  have safe : a ∉ F := fun bad => good _ bad Subset.rfl (fun _ _ => rfl)
  obtain ⟨L,eq⟩ := grids (d := d) q h ρ v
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
/-- The bound `24 * ⌈log₂ n⌉` on the block size `2 * w + 1` in the safe-bank results. -/
def reserve (n : ℕ) := 24 * Nat.clog 2 n
/-- The reserve sits between the room of the counting estimate and the address length. -/
theorem reserve_room (N : ℕ) : 24 * Nat.clog 2 N ≤ reserve N ∧ reserve N ≤ addrLen N := by
  unfold reserve addrLen
  omega

open Classical in
private theorem tree_bound (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ reserve (Fintype.card I)) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Game (fits (reserve (Fintype.card I))) w H P Γ D s) (cost : Budget w
      (Fintype.card I) t s) :
    Bounded F t (fun ρ P => Protected F ρ P D) P Γ s := by
  have room := (scale_min w t).trans hd
  have enough := addr_room hb
  have main := reserve_room (Fintype.card I)
  have large : Majority.bits w ≤ b := wide.trans enough.1
  induction pr with
  | stop h => exact .stop h
  | query i _ _ il ir =>
    exact .query st (by omega) (by omega) (fun _ _ keep => keep.mono (subset_insert _ _)) i
      (il (cost.down (by omega))) (ir (cost.down (by omega)))
  | @clause P C Γ D k s proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Persistent.check (P := P) st hc pos large hd hr hn enough proof (cost.down (by omega))
    exact bounded_clause (by omega) hl first (ih (cost.down (by omega)))
  | @parity P Γ D k s q proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Persistent.check (P := P) st hc pos large hd hr hn enough proof (cost.down (by omega))
    exact bounded_parity (by omega) hl q first (ih (cost.down (by omega)))
  | @send P Γ D k s q allow proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Persistent.check (P := P) st hc pos wide hd hr hn main proof (cost.down (by omega))
    obtain ⟨R,hr',next⟩ := ih (cost.down (by omega))
    refine ⟨insert P (L ∪ R),?_,fun ρ sm valid keep => ?_⟩
    · have := card_insert_le P (L ∪ R)
      have := card_union_le L R
      omega
    have small (T) (h : T ∈ L ∪ R) := sm T (mem_insert_of_mem h)
    have hp := sm P (mem_insert_self _ _)
    apply next ρ (fun _ h => small _ (mem_union_right _ h)) valid
    intro v hit good
    refine ⟨keep v hit good,?_⟩
    by_contra miss
    have sz := hp v hit
    obtain ⟨f⟩ := freeze_many q allow (show #(SwitchedIndex.scope P) ≤ 2 * t by omega)
      (by omega) Subset.rfl keep v hit good
      (R := onPath P D \ region q) (fun _ h e => ⟨h,mt e.mp miss⟩)
    exact first ρ (fun _ h => small _ (mem_union_left _ h)) hp valid f

open Classical in
/-- Finite tradeoff for one switched-index input with low-rank parity disjunctions. -/
theorem protected_size (h : Survives H d) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ reserve (Fintype.card I)) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Game (fits (reserve (Fintype.card I))) w (b := b + 1) H ∅ ∅ Set.univ s) :
    4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * s :=
  tradeoff_of_root (Inv := fun F ρ P => Protected F ρ P Set.univ) h
    (fun st cost => tree_bound st hc pos wide hd hr hn hb pr cost)
    fun _ _ _ _ _ => Set.mem_univ _

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
