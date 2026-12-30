/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Citations
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Exceptional
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.SafeBank
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.CitedSemantic
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Persistence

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
private theorem field_step {K : Type} [Field K] (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (prior : Localized H Γ Q F ρ P t) (f : Frame F ρ P D t m)
    {G ls : List (MvPolynomial (Literal (Bit I (b + 1))) K)}
    (input : ∀ p ∈ G, Polynomial H Γ Q D p) (pr : PC.IsProof G ls) (one : 1 ∈ ls)
    (short : ∀ T ∈ footprint ls, Short ρ t T) : False :=
  field_step_of (ok := (· ∈ Pool H Γ Q)) (sat := id) st hd hr prior f input pr one short

open Classical in
private theorem counter_step (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (hn : 4 * t ≤ Fintype.card I) (hb : 24 * Nat.clog 2 (Fintype.card I) ≤ m ∧ m ≤ addrLen
      (Fintype.card I))
    (prior : Localized H Γ Q F ρ P t) (f : Frame F ρ P D t m)
    (pr : Cited.Counter H Γ Q D s) : 2^t ≤ s :=
  counter_step_of (ok := (· ∈ Pool H Γ Q)) (sat := id) st hd hr hn hb prior f pr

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
private theorem check (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ m) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : 24 * Nat.clog 2
      (Fintype.card I) ≤ m ∧ m ≤ addrLen (Fintype.card I))
    (pr : Cert w H Γ Q D s) (cost : Budget w (Fintype.card I) t s) :
    ∃ M : Finset (Term I (b + 1)), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      Short ρ t P → Valid F ρ t P Γ → Kept F ρ P Q t → Frame F ρ P D t m → False := by
  have room := (scale_min w t).trans hd
  have old {ρ} (hp : Short ρ t P) (bank : Valid F ρ t P Γ) : Prior H Γ F ρ P t :=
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
    Bounded F t (fun ρ P => Kept F ρ P Q t) P Γ s := by
  have room := (scale_min w t).trans hd
  have enough := addr_room hb
  have main := reserve_room (Fintype.card I)
  have large : Majority.bits w ≤ b := wide.trans enough.1
  induction pr with
  | stop h => exact .stop h
  | query i _ _ il ir =>
    exact .query st (by omega) (by omega) (fun _ _ keep => keep.next _) i
      (il (cost.down (by omega))) (ir (cost.down (by omega)))
  | @clause P C Γ Q k s proof _ ih =>
    obtain ⟨L,hl,first⟩ :=
      Cited.check (P := P) st hc pos large hd hr hn enough proof (cost.down (by omega))
    refine .publish hl (fun ρ sm hp valid keep h sz => ?_) (ih (cost.down (by omega)))
    obtain ⟨v,hit,good⟩ := h
    let q : Equation I (b + 1) := ⟨fun _ => false,fun _ _ => ∅,fun _ _ => ∅,0⟩
    obtain ⟨f⟩ := Persistent.freeze q sz (by omega) subset_union_left (D := Set.univ)
      (fun _ _ _ => Set.mem_univ _) v hit good
      (R := pins (P ∪ C)) (fun _ h _ => h.2)
    exact first ρ sm hp valid keep f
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
    4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * s :=
  tradeoff_of_root (Inv := fun F ρ P => Kept F ρ P ∅ t) h
    (fun st cost => tree_bound st hc pos wide hd hr hn hb pr cost) fun _ _ => by simp [Kept]

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
