/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Exceptional

/-!
# Cited Res(⊕) exchange: `Lower`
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
  {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {Q : Set (Message I (b + 1))}
  {D R : Domain I (b + 1)} {U : Finset I}
open Cslib.Communication.Lifting
variable [Fintype I]

open Classical in
/-- Single-premise weakenings of trace inputs need no rank restriction. -/
def Permit (H : I → Finset J) (m t : ℕ) (q : Message I b) :=
  Writable m t q ∨ ∃ c ∈ traceCNF H b, ∀ z, c.eval z = true → z ∈ region q
open Classical in
theorem mask_permitted {c : Clause (Bit I (b + 1))} (hc : c ∈ traceCNF H (b + 1)) (r : K₂) :
    Permit H m t (piece c r) :=
  .inr ⟨c,hc,fun _ hit => (piece_iff _ _ _).mpr (.inr hit)⟩
open Classical in
theorem copy_permitted {c : Clause (Bit I (b + 1))} (hc : c ∈ traceCNF H (b + 1)) :
    Permit H m t (clauseToLinClause c) :=
  .inr ⟨c,hc,fun _ hit => (holds_clauseToLinClause_iff _ _).mpr hit⟩
open Classical in
theorem check (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ m) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : 24 * Nat.clog 2
      (Fintype.card I) ≤ m ∧ m ≤ addrLen (Fintype.card I))
    (pr : Cert w H Γ Q D s) (cost : Budget w (Fintype.card I) t s) :
    ∃ M : Finset (Term I (b + 1)), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      Short ρ t P → Bank F ρ t P Γ → Kept F ρ P Q t → Frame F ρ P D t m → False := by
  have room := (scale_min w t).trans hd
  have old {ρ} (hp : Short ρ t P) (bank : Bank F ρ t P Γ) : Prior H Γ F ρ P t :=
    fun _ => row_safe st hc hr (by omega) hp bank
  cases pr with
  | count p =>
    exact ⟨∅,Nat.zero_le _,fun _ _ hp bank saved f => cost.1.not_ge
      (Cited.counter_step st (by omega) hr hn hb (localized (old hp bank) saved) f p)⟩
  | @poly K _ G ls input proof one =>
    exact ⟨footprint ls,footprint_bound ls,fun _ sm hp bank saved f =>
      Cited.field_step st (by omega) hr (localized (old hp bank) saved) f input proof one sm⟩
  | alg π hw ref =>
    exact ⟨∅,Nat.zero_le _,fun _ _ hp bank saved f => cost.2.not_ge
      (Cited.semantic st pos wide hd hr hn (localized (old hp bank) saved) π hw ref f)⟩
open Classical in
private theorem tree_bound (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ reserve (Fintype.card I)) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Tree (Permit H (reserve (Fintype.card I)) t) w H P Γ Q s) (cost : Budget w
      (Fintype.card I) t s) :
    ∃ M : Finset (Term I (b + 1)), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      Bank F ρ t P Γ → Kept F ρ P Q t → ¬ Live F ρ P := by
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
  | @query P Γ Q s u i _ _ il ir =>
    obtain ⟨L, hl, left⟩ := il (cost.down (by omega))
    obtain ⟨R, hr', right⟩ := ir (cost.down (by omega))
    refine ⟨insert P (L ∪ R), (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hl hr')) _),
      fun ρ sm v keep live => ?_⟩
    obtain ⟨z, hit⟩ := branch st (by omega) (by omega) (sm _ (mem_insert_self _ _)) live i
    cases z
    · exact left ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_left _ h))) (v.next _)
        (keep.next _) hit
    · exact right ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_right _ h))) (v.next _)
        (keep.next _) hit
  | @clause P C Γ Q k s proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Cited.check (P := P) st hc pos large hd hr hn enough proof (cost.down (by omega))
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
      obtain ⟨f⟩ := Persistent.freeze q sz (by omega) subset_union_left (D := Set.univ)
        (fun _ _ _ => Set.mem_univ _) v hit good
        (R := pins (P ∪ C)) (fun _ h _ => h.2)
      exact first ρ (fun _ h => small _ (mem_union_left _ h)) hp valid keep f
  | @send P Γ Q k s q allow proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Cited.check (P := P) st hc pos wide hd hr hn main proof (cost.down (by omega))
    obtain ⟨R,hr',next⟩ := ih (cost.down (by omega))
    refine ⟨insert P (L ∪ R),?_,fun ρ sm valid keep => ?_⟩
    · have := card_insert_le P (L ∪ R)
      have := card_union_le L R
      omega
    have small (T) (h : T ∈ L ∪ R) := sm T (mem_insert_of_mem h)
    have hp := sm P (mem_insert_self _ _)
    apply next ρ (fun _ h => small _ (mem_union_right _ h)) valid
    unfold Kept
    intro r hmem
    rcases Set.mem_insert_iff.mp hmem with eqr | old
    case inr => exact keep r old
    subst r
    rcases allow with allow|⟨c,hc0,weak⟩
    case inr =>
      obtain ⟨T,ht⟩ := trace_local (Γ := Γ) (P := ∅) (C := ∅) c hc0
      by_cases av : Available H Γ T
      · have pr : Prior H Γ F ρ P t := fun _ => row_safe st hc hr (by omega) hp valid
        obtain ⟨V,sz,bad⟩ := localized pr keep _ (.inl ⟨T,av,rfl⟩)
        refine ⟨V,sz,fun v hit miss good => bad _ hit ?_ good⟩
        exact (ht _ (Bool.eq_false_iff.mpr (fun x => miss (weak _ x)))
          (by simp [Holds]) (by simp [Holds])).2
      exact ⟨∅,by simp,fun _ _ miss _ => av (ht _ (Bool.eq_false_iff.mpr
        (fun x => miss (weak _ x))) (by simp [Holds]) (by simp [Holds])).1⟩
    obtain ⟨U,sz,grids⟩ := allow ρ
    refine ⟨U,sz,fun v hit miss good => ?_⟩
    have sp := hp v hit
    have scopeSize : #(SwitchedIndex.scope P ∪ U) ≤ 2 * t := (card_union_le _ _).trans (by omega)
    let a : Pattern I d := ⟨SwitchedIndex.scope P ∪ U,by omega,bit v⟩
    have safe : a ∉ F := fun bad => good _ bad Subset.rfl (fun _ _ => rfl)
    obtain ⟨L,eq⟩ := grids v miss
    apply first ρ (fun _ h => small _ (mem_union_left _ h)) hp valid keep
    refine ⟨a,safe,scopeSize,subset_union_left,v,rfl,hit,L,fun u =>
      ⟨SwitchedIndex.transfer hit ?_,eq d a subset_union_right u⟩⟩
    intro i hi
    simp [patch,a,hi]

open Classical in
/-- Finite tradeoff for one switched-index input with individual citations and t exceptional
blocks. -/
theorem protected_size (h : Survives H d) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ reserve (Fintype.card I)) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Tree (Permit H (reserve (Fintype.card I)) t) w (b := b + 1) H ∅ ∅ ∅ s) :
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
  exact fail _ sm (by simp [Bank]) (by simp [Kept]) ⟨plain (b + 1) x,by simp [Holds],hx.2.2⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
