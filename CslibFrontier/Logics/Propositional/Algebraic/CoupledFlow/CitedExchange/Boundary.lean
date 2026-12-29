/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.SafeBank
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Collapse

/-!
# Cited Res(⊕) exchange: `Boundary`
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
  {P C T : Term I b} {Γ : Set (Term I b)}
open Cslib.Communication.Lifting
variable [Fintype I] {D : Domain I b}
open Classical in
theorem exp_bound (h : Survives H d) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ reserve (Fintype.card I)) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b + 1 = addrLen (Fintype.card I))
    (pr : Game (fits (reserve (Fintype.card I))) w (b := b + 1) H ∅ ∅ Set.univ s) :
    Real.exp (rate w (Fintype.card I) t) ≤ 4 * s := by
  rcases protected_size h hc pos wide hd hr hn hb pr with sw | alg
  · refine (exp_rate_le pos (by omega) (by omega)).trans ?_
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast sw.trans (Nat.mul_le_mul_right _ (by omega : s ≤ 4 * s))
  exact (Real.exp_le_exp.mpr (rate_le_loss w _ _)).trans alg
open Classical in
theorem common_bound (h : Survives H d) (hc : Cubic H) (np : 0 < Fintype.card I)
    (dn : d ≤ Fintype.card I)
    (upper : Fintype.card I ≤ d * (10 ^ 9 * (Nat.log 2 (Fintype.card I) + 2)))
    (pos : 0 < w) (wide : Majority.bits w ≤ reserve (Fintype.card I))
    (tree : Game (fits (reserve (Fintype.card I))) w (b :=
      addrLen (Fintype.card I)) H ∅ ∅ Set.univ s) :
    Real.exp (exponent w (Fintype.card I)) ≤ 4 * s := by
  obtain ⟨r,hr,cap,room⟩ := effective d w
  have sp : 0 < scale w := by unfold scale; omega
  have rem : Real.exp (rate w (Fintype.card I) r) ≤ 4 * s := by
    rcases room with rfl | ⟨large,fit⟩
    · have spos : 1 ≤ s := by
        cases tree with
        | stop done => simp at done
        | query => omega
        | clause => omega
        | parity => omega
        | send => omega
      refine (exp_rate_le pos np np).trans ?_
      rw [pow_one]
      have one : (1 : ℝ) ≤ s := by exact_mod_cast spos
      linarith
    have room := (scale_min w r).trans fit
    have enough : 0 < addrLen (Fintype.card I) := by
      unfold reserve at wide
      unfold addrLen
      have : 0 < Majority.bits w := Nat.succ_pos _
      omega
    obtain ⟨k,eq⟩ : ∃ k, addrLen (Fintype.card I) = k + 1 :=
      ⟨addrLen (Fintype.card I) - 1,by omega⟩
    rw [eq] at tree
    exact exp_bound h hc pos wide fit large
      (by omega) eq.symm tree
  refine (Real.exp_le_exp.mpr ?_).trans rem
  unfold exponent
  refine rate_lower np (by positivity) ?_
  have hi := upper.trans (Nat.mul_le_mul_right _ cap)
  rw [Nat.mul_assoc r,← Nat.mul_assoc (3 * scale w)] at hi
  exact_mod_cast hi

open Classical in
/-- Identical trace CNF for all positive w fitting the reserve.
No width limit on individual published parity equations or clauses. All three kinds of private
proof may alternate freely. -/
theorem simultaneous (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      let N := Fintype.card I
      let b := addrLen N
      let φ := traceCNF H b
      N₀ ≤ N ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧
      ¬ φ.Satisfiable ∧ φ.length ≤ N * (4 * 2^b)^3 ∧
      (∀ c ∈ φ, c.length ≤ 3 * (b + 2)) ∧ Fintype.card (Bit I b) = N * (1 + 2 * b + 2*2^b) ∧
      (∀ Γ P C, LocalCNF H Γ P C φ) ∧
      ∀ w : ℕ, 0 < w → Majority.bits w ≤ reserve N →
        (∃ s, Game (fits (reserve (Fintype.card I))) w (b := b) H ∅ ∅ Set.univ s) ∧
        ∀ s, Game (fits (reserve (Fintype.card I))) w (b :=
          b) H ∅ ∅ Set.univ s → Real.exp (exponent w N) ≤ 4 * s := by
  let d := max N₀ 1
  have dp : 0 < d := by unfold d; omega
  obtain ⟨I,J,fi,H,card,cub,nc,cg,surv,_⟩ := coupled_flow_barrier d dp
  have dn : d ≤ Fintype.card I := by omega
  let b := addrLen (Fintype.card I)
  obtain ⟨len,width⟩ := traceCNF_bounds cub b
  refine ⟨I,J,fi,H,(le_max_left _ _).trans dn,cub,nc,cg,?_,len,width,card_bit I b,
    fun _ _ _ => trace_local,fun w pos wide => ⟨(game_iff cub).mpr nc,
      fun _ tree => common_bound surv.survives cub (dp.trans_le dn) dn (size_bound dp card)
        pos wide tree⟩⟩
  rintro ⟨z,hz⟩
  exact nc ⟨_,(traceCNF_eval cub z).mp hz⟩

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
      (∃ s, Game (fits (reserve (Fintype.card I))) w (b := b) H ∅ ∅ Set.univ s) ∧
      ∀ s, Game (fits (reserve (Fintype.card I))) w (b :=
        b) H ∅ ∅ Set.univ s → Real.exp (exponent w N) ≤ 4 * s := by
  obtain ⟨I,J,fi,H,large,cub,_,_,unsat,len,width,_,ok,all⟩ :=
    simultaneous (max (max N₀ 2) (2^Majority.bits w))
  have large' : 2^Majority.bits w ≤ Fintype.card I := (le_max_right _ _).trans large
  have k := Nat.clog_mono_right 2 large'
  rw [Nat.clog_pow _ _ (by decide)] at k
  have n : max N₀ 2 ≤ Fintype.card I := (le_max_left _ _).trans large
  have np := (le_max_right _ _).trans n
  obtain ⟨lo,hi⟩ := variable_count I (by omega)
  exact ⟨I,J,fi,H,(le_max_left _ _).trans n,cub,unsat,lo,hi,len,width,ok,
    all w pos (by unfold reserve; omega)⟩



open Classical in
/-- Unrestricted supports and interactions among up to 960 log disjuncts. -/
theorem logarithmic {q : Message I (addrLen (Fintype.card I))}
    (hn : 2 ≤ Fintype.card I) (h : #q ≤ 960 * Nat.clog 2 (Fintype.card I)) :
    fits (reserve (Fintype.card I)) q := by
  let k := Nat.clog 2 (Fintype.card I)
  have kp : 1 ≤ k := Nat.clog_pos (by decide) hn
  have large : #q + 1 ≤ 2^(16 * k) := by
    calc
      _ ≤ 1024 * 2^k := by
        have : k ≤ 2^k := Nat.lt_two_pow_self.le
        omega
      _ = 2^(10+k) := by rw [pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have e := Nat.clog_le_of_le_pow large
  apply fits_of_width
  change 24 * k + Nat.clog 2 (#q + 1) + #q ≤ 1000 * k
  omega
open Classical in
/-- The message has at most `r` linear equations. -/
def width (r : ℕ) (q : Message I b) := #q ≤ r

open Classical in
/-- On one and the same trace CNF, a lower bound with unrestricted supports
at small width and a short proof with dense equations at larger width. -/
theorem width_comparison (w : ℕ) (pos : 0 < w) (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      let N := Fintype.card I
      let k := Nat.clog 2 N
      let b := addrLen N
      let φ := traceCNF H b
      N₀ ≤ N ∧ Cubic H ∧ ¬ φ.Satisfiable ∧
      (∃ s, Game (width (960 * k)) w (b := b) H ∅ ∅ Set.univ s) ∧
      (∀ s, Game (width (960 * k)) w (b := b) H ∅ ∅ Set.univ s →
        Real.exp (exponent w N) ≤ 4 * s) ∧
      Game (fun q => dense q ∧ #q ≤ 3000 * k + 7) w (b := b) H ∅ ∅ Set.univ (6*φ.length + 3) ∧
      Game anyClause w (b := b) H ∅ ∅ Set.univ (3*φ.length + 3) := by
  obtain ⟨I,J,fi,H,large,cub,unsat,_,_,_,size,_,_,lower⟩ :=
    fixed_degree w pos (max N₀ 2)
  have hn := (le_max_right _ _).trans large
  let b := addrLen (Fintype.card I)
  have no : ¬∃ x, Cover H x := by
    rintro ⟨x,hx⟩
    apply unsat
    refine ⟨place (fun _ => (false, false)) (plain b x),(traceCNF_eval cub _).mpr ?_⟩
    rw [lookup]
    exact hx
  refine ⟨I,J,fi,H,(le_max_left _ _).trans large,cub,unsat,(game_iff cub).mpr no,
    fun s tree => lower s (Game.mono (fun _ h => logarithmic hn h) tree),?_,copy_all unsat⟩
  rw [show 3000 * Nat.clog 2 (Fintype.card I) + 7 = 3 * (b + 2) + 1 by unfold b addrLen; omega]
  exact dense_copy size unsat

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
