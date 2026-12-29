/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Family

/-!
# Cited Res(⊕) exchange: `Fixed`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority
variable {I J : Type} [Fintype I] {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}


open Classical in
/-- The unusually large address exponent matters when translating the bound
to the actual number of propositional variables. -/
theorem variable_count (I : Type) [Fintype I] (hn : 1 < Fintype.card I) :
    let N := Fintype.card I
    let L := Fintype.card (Bit I (addrLen N))
    N^1001 ≤ L ∧ L ≤ 5 * N * (2 * N)^1000 := by
  intro N L
  let k := Nat.clog 2 N
  have kp : 0 < k := Nat.clog_pos (by decide) hn
  have two : 2^k ≤ 2 * N := by
    have e := Nat.pow_pred_clog_lt_self 2 hn
    calc
      _ = 2 * 2^k.pred := by rw [← pow_succ',show k.pred + 1 = k from Nat.succ_pred_eq_of_pos kp]
      _ ≤ _ := Nat.mul_le_mul_left _ e.le
  let b := addrLen N
  have eq : 2^b = (2^k)^1000 := by
    unfold b addrLen k
    rw [Nat.mul_comm, pow_mul]
  have lo : N^1000 ≤ 2^b := by
    rw [eq]
    have l : N ≤ 2^k := Nat.le_pow_clog (by decide) N
    have pw (j : ℕ) : N^j ≤ (2^k)^j := Nat.pow_le_pow_left l j
    exact pw 1000
  have hi : 2^b ≤ (2 * N)^1000 := by
    rw [eq]
    have pw (j : ℕ) : (2^k)^j ≤ (2 * N)^j := Nat.pow_le_pow_left two j
    exact pw 1000
  change N^1001 ≤ Fintype.card (Bit I b) ∧ Fintype.card (Bit I b) ≤ _
  rw [card_bit]
  constructor
  · rw [show N^1001 = N * N^1000 by rw [← pow_succ']]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [Nat.mul_comm 5, Nat.mul_assoc]
    have bb : b < 2 ^ b := Nat.lt_two_pow_self
    exact Nat.mul_le_mul_left _ (by omega)

open Classical in
/-- For each fixed positive w the address length condition holds on arbitrarily
large instances. The CNF is the same trace CNF for every engine. -/
theorem fixed_degree (w : ℕ) (pos : 0 < w) (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      let N := Fintype.card I
      let b := addrLen N
      let L := Fintype.card (Bit I b)
      let φ := traceCNF H b
      N₀ ≤ N ∧ Cubic H ∧ ¬ φ.Satisfiable ∧
      N^1001 ≤ L ∧ L ≤ 5 * N * (2 * N)^1000 ∧
      φ.length ≤ N * (4 * 2^b)^3 ∧ (∀ c ∈ φ, c.length ≤ 3 * (b + 2)) ∧
      (∀ Γ P C, LocalCNF H Γ P C φ) ∧
      (∃ s, Tree w (b := b) H ∅ ∅ s) ∧
      ∀ s, Tree w (b := b) H ∅ ∅ s → Real.exp (exponent w N) ≤ 4 * s := by
  obtain ⟨I,J,fi,H,large,cub,_,_,unsat,len,width,_,ok,all⟩ :=
    simultaneous (max (max N₀ 2) (2^Majority.bits w))
  have large' : 2^Majority.bits w ≤ Fintype.card I := (le_max_right _ _).trans large
  have k := Nat.clog_mono_right 2 large'
  rw [Nat.clog_pow _ _ (by decide)] at k
  have n : max N₀ 2 ≤ Fintype.card I := (le_max_left _ _).trans large
  have np := (le_max_right _ _).trans n
  obtain ⟨lo,hi⟩ := variable_count I (by omega)
  exact ⟨I,J,fi,H,(le_max_left _ _).trans n,cub,unsat,lo,hi,len,width,ok,
    all w pos (by unfold addrLen; omega)⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
