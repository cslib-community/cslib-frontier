/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Policy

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
open Classical in
private theorem tree_bound (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ reserve (Fintype.card I)) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Game (fits (reserve (Fintype.card I))) w H P Γ D s) (cost : Budget w
      (Fintype.card I) t s) :
    ∃ M : Finset (Term I (b + 1)), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      Bank F ρ t P Γ → Protected F ρ P D → ¬ Live F ρ P := by
  have room := (scale_min w t).trans hd
  have enough : 24 * Nat.clog 2 (Fintype.card I) ≤ b ∧ b ≤ addrLen (Fintype.card I) := by
    unfold addrLen at *
    omega
  have main : 24 * Nat.clog 2 (Fintype.card I) ≤ reserve (Fintype.card I) ∧
      reserve (Fintype.card I) ≤ addrLen (Fintype.card I) := by
    unfold reserve addrLen; omega
  have large : Majority.bits w ≤ b := wide.trans enough.1
  induction pr with
  | stop h =>
    exact ⟨∅, by simp, fun _ _ val _ live => (val ∅ h).2 (by simpa using live)⟩
  | @query P Γ D s u i _ _ il ir =>
    obtain ⟨L, hl, left⟩ := il (cost.down (by omega))
    obtain ⟨R, hr', right⟩ := ir (cost.down (by omega))
    refine ⟨insert P (L ∪ R), (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hl hr')) _),
      fun ρ sm v keep live => ?_⟩
    obtain ⟨z, hit⟩ := branch st (by omega) (by omega) (sm _ (mem_insert_self _ _)) live i
    cases z
    · exact left ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_left _ h))) (v.next _)
        (keep.mono (subset_insert _ _)) hit
    · exact right ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_right _ h))) (v.next _)
        (keep.mono (subset_insert _ _)) hit
  | @clause P C Γ D k s proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Persistent.check (P := P) st hc pos large hd hr hn enough proof (cost.down (by omega))
    obtain ⟨R,hr',next⟩ := ih (cost.down (by omega))
    refine ⟨insert P (insert C (L ∪ R)), ?_, fun ρ sm valid keep => ?_⟩
    · have h₁ := card_insert_le P (insert C (L ∪ R))
      have h₂ := card_insert_le C (L ∪ R)
      have h₃ := card_union_le L R
      omega
    · have small (T) (h : T ∈ L ∪ R) := sm T (mem_insert_of_mem (mem_insert_of_mem h))
      have hp := sm P (mem_insert_self _ _)
      have hC := sm C (mem_insert_of_mem (mem_insert_self _ _))
      refine next ρ (fun _ h => small _ (mem_union_right _ h))
        (Set.forall_mem_insert.mpr ⟨⟨hC, fun h => ?_⟩, valid⟩) keep
      have sp : #(SwitchedIndex.scope P) ≤ t :=
        (live_sub h subset_union_left).elim (fun w hw => hp w hw.1)
      have sc : #(SwitchedIndex.scope C) ≤ t :=
        (live_sub h subset_union_right).elim (fun w hw => hC w hw.1)
      have sz : #(SwitchedIndex.scope (P ∪ C)) ≤ 2 * t := by
        rw [SwitchedIndex.scope,image_union]
        exact (card_union_le (SwitchedIndex.scope P) (SwitchedIndex.scope C)).trans (by omega)
      obtain ⟨v,hit,good⟩ := h
      let q : Equation I (b + 1) := ⟨fun _ => false,fun _ _ => ∅,fun _ _ => ∅,0⟩
      obtain ⟨f⟩ := Persistent.freeze q sz (by omega) subset_union_left keep v hit good
        (R := onPath (P ∪ C) D) (fun _ h _ => h)
      exact first ρ (fun _ h => small _ (mem_union_left _ h)) hp valid f
  | @parity P Γ D k s q proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Persistent.check (P := P) st hc pos large hd hr hn enough proof (cost.down (by omega))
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
    obtain ⟨f⟩ := Persistent.freeze q (show #(SwitchedIndex.scope P) ≤ 2 * t by omega)
      (by omega) Subset.rfl keep v hit good
      (R := onPath P D \ q.set) (fun _ h e => ⟨h,mt e.mp miss⟩)
    exact first ρ (fun _ h => small _ (mem_union_left _ h)) hp valid f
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
    4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * s := by
  obtain ⟨F,st,he⟩ := saturated h
  by_contra! small
  have cost : s < 2 ^ t := by
    by_contra! le
    have ge := Nat.mul_le_mul_right (3 ^ t) le
    rw [← mul_pow] at ge
    exact small.1.not_ge ((Nat.pow_le_pow_left (by decide) _).trans ge)
  obtain ⟨M,hM,fail⟩ := tree_bound st hc pos wide hd hr hn hb pr ⟨cost,small.2⟩
  obtain ⟨ρ,sm⟩ := switches ∅ (false, false) (by simp [SwitchedIndex.scope]) M
    ((Nat.mul_le_mul_right _ hM).trans_lt small.1)
  obtain ⟨x,hx⟩ := realizePattern st he (SwitchedIndex.scope (∅ : Term I (b + 1)))
    (by simp [SwitchedIndex.scope])
  exact fail _ sm (by simp [Bank]) (fun _ _ _ => Set.mem_univ _) ⟨plain
    (b + 1) x,by simp [Holds],hx.2.2⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
