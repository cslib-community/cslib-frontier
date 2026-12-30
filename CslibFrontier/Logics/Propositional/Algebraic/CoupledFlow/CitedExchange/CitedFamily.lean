/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Lower
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Fixed
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Interfaces
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Hybrid
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation

/-!
# Cited Res(⊕) exchange: `CitedFamily`
-/

public section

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
variable {ok : Policy I b}

open Classical in
/-- Replaying the old construction with exactly the policy of the lower
bound. All its messages are allowed even with no rank condition on them. -/
private theorem free_copy (unsat : ¬ (traceCNF H b).Satisfiable) :
    Game (Permit H m t) w H (∅ : Term I b) ∅ Set.univ (3 * (traceCNF H b).length + 3) := by
  have go (F : CNF (Bit I b)) (sub : F ⊆ traceCNF H b)
      (D : Domain I b) (bad : ∀ z ∈ D, CNF.eval z F = true → False) :
      Game (Permit H m t) w H (∅ : Term I b) ∅ D (3 * F.length + 3) := by
    induction F generalizing D with
    | nil =>
      have cert : Persistent.Proof w H ∅ (onPath (∅ ∪ (∅ : Term I b)) D) 1 :=
        one_line ⟨∅,fun z hz _ => (bad z hz.1 (by simp [CNF.eval])).elim⟩
      exact .clause cert (.stop (Set.mem_insert _ _))
    | cons c F ih =>
      let q := clauseToLinClause (R := K₂) c
      have eq (z) : q.Holds z ↔ c.eval z = true := holds_clauseToLinClause_iff _ _
      have hc := sub (a := c) List.mem_cons_self
      have allow : Permit H m t q := .inr ⟨c,hc,fun z => (eq z).mpr⟩
      have test : Persistent.Proof w H ∅ (onPath ∅ D \ region q) 1 := by
        apply one_line
        obtain ⟨T,hT⟩ := Persistent.trace (Γ := ∅) (D := Set.univ) hc
        exact ⟨T,fun z hz _ => hT z (Set.mem_univ _) (fun he => hz.2 ((eq z).mpr he))⟩
      rw [List.length_cons,show 3 * (F.length + 1) + 3 = 1 + 2+(3 * F.length + 3) by omega]
      refine .send q allow test (ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _ ?_)
      intro z hz h
      apply bad z hz.1
      rw [CNF.eval_eq_true_iff,List.forall_mem_cons]
      exact ⟨(eq z).mp hz.2,(CNF.eval_eq_true_iff _ _).mp h⟩
  exact go _ (List.Subset.refl _) _ fun z _ h => unsat ⟨z,h⟩
open Classical in
private theorem exp_bound (h : Survives H d) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ reserve (Fintype.card I)) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b = addrLen (Fintype.card I))
    (pr : Tree (Permit H (reserve (Fintype.card I)) t) w (b := b) H ∅ ∅ ∅ s) :
    Real.exp (rate w (Fintype.card I) t) ≤ 4 * s := by
  have bp : 0 < b := by
    have := Nat.clog_pos (b := 2) (by decide) (by omega : 1 < Fintype.card I)
    unfold addrLen at hb
    omega
  cases b with
  | zero => omega
  | succ b => exact rate_le_of_tradeoff pos hr hn (protected_size h hc pos wide hd hr hn hb pr)

open Classical in
/-- Same formula, same allowed messages and different citation rules.
The exception count t is at least N divided by a fixed multiple of log N. -/
theorem comparison (w : ℕ) (pos : 0 < w) (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J) (t : ℕ),
      let N := Fintype.card I
      let b := addrLen N
      let φ := traceCNF H b
      let policy : Policy I b := Permit H (reserve N) t
      N₀ ≤ N ∧ Cubic H ∧ ¬ φ.Satisfiable ∧
      3 ≤ t ∧ 4 * t ≤ N ∧ N ≤ t * (scale w * 10 ^ 9 * (Nat.log 2 N + 2)) ∧
      N^1001 ≤ Fintype.card (Bit I b) ∧ Fintype.card (Bit I b) ≤ 5 * N*(2 * N)^1000 ∧
      φ.length ≤ N * (4 * 2^b)^3 ∧
      (∀ c ∈ φ, ∀ r, policy (piece c r)) ∧
      Game policy w H ∅ ∅ Set.univ (3*φ.length + 3) ∧
      (∃ s, Tree policy w H ∅ ∅ ∅ s) ∧
      ∀ s, Tree policy w H ∅ ∅ ∅ s → Real.exp (exponent w N) ≤ 4 * s := by
  let t := max (max N₀ 3) (2^Majority.bits w)
  have old : N₀ ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have tp : 3 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have lim : 2^Majority.bits w ≤ t := le_max_right _ _
  have ds := scale_min w t
  obtain ⟨I,J,fi,H,card,cub,nc,cg,surv,_⟩ := coupled_flow_barrier (scale w * t) (by omega)
  have big : t ≤ Fintype.card I := by omega
  have k := Nat.clog_mono_right 2 (lim.trans big)
  rw [Nat.clog_pow _ _ (by decide)] at k
  have wide : Majority.bits w ≤ reserve (Fintype.card I) := by unfold reserve; omega
  have hi := size_bound (by omega) card
  rw [Nat.mul_comm (scale w),Nat.mul_assoc t,← Nat.mul_assoc (scale w)] at hi
  let b := addrLen (Fintype.card I)
  have unsat : ¬ (traceCNF H b).Satisfiable :=
    fun ⟨z,hz⟩ => nc ⟨_,(traceCNF_eval cub z).mp hz⟩
  obtain ⟨lo,up⟩ := variable_count I (by omega)
  refine ⟨I,J,fi,H,t,old.trans big,cub,unsat,tp,by omega,hi,lo,up,
    (traceCNF_bounds cub b).1,fun c h r => .inr ⟨c,h,fun _ e => (piece_iff _ _ _).mpr (.inr e)⟩,
    free_copy unsat,(iff_unsat cub).mpr nc,fun s tree => ?_⟩
  have sp : 0 < scale w := by unfold scale; omega
  refine (Real.exp_le_exp.mpr ?_).trans (exp_bound surv.survives cub pos wide le_rfl tp
    (by omega) rfl tree)
  unfold exponent
  refine rate_lower (by omega) (by positivity) ?_
  have hi' : Fintype.card I ≤ t * (3 * scale w * 10 ^ 9 * (Nat.log 2 (Fintype.card I) + 2)) := by
    refine hi.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)))
    omega
  exact_mod_cast hi'

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
