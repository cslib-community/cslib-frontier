/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Engines
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Hybrid

/-!
# Cited Res(⊕) exchange: `Family`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority
variable {I J : Type} [Fintype I] {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}


variable {r : ℕ}
open Classical in
/-- The factor from the base instance size, before scaling the width. -/
theorem size_bound {N d : ℕ} (hd : 0 < d)
    (card : N = 39 * (6000000 * d * (Nat.log 2 (2 * (48 * d + 1)) + 2) + 96 * d)) :
    N ≤ d * (10 ^ 9 * (Nat.log 2 N + 2)) := by
  have logle := Nat.log_mono_right (b := 2) (show 2 * (48 * d + 1) ≤ N by omega)
  have step := Nat.mul_le_mul_left (6000000 * d) (Nat.add_le_add_right logle 2)
  simp only [Nat.mul_assoc,Nat.mul_add] at step card ⊢
  rw [Nat.mul_left_comm d (10 ^ 9)]
  omega

open Classical in
/-- Transfer a linear-in-N width up to the factor L to the common exponent. -/
theorem rate_lower {N q : ℕ} {L : ℝ} (np : 0 < N) (lp : 0 < L)
    (bound : (N : ℝ) ≤ q * L) :
    (N : ℝ) / (2 * (Majority.bits w:ℝ) * L^(w + 1)) ≤ rate w N q := by
  unfold rate Majority.mass
  rw [mul_comm (2 * (Majority.bits w:ℝ)), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (N : ℝ), ← pow_succ, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) bound _
open Classical in
theorem effective (d w : ℕ) :
    ∃ r : ℕ, 0 < r ∧ d ≤ r * (3 * scale w) ∧ (r = 1 ∨ (3 ≤ r ∧ scale w * r ≤ d)) := by
  have sp : 0 < scale w := by unfold scale; omega
  have h := Nat.lt_mul_div_succ d sp
  by_cases fit : 3 ≤ d / scale w
  · refine ⟨d / scale w, by omega, ?_, .inr ⟨fit,Nat.mul_div_le _ _⟩⟩
    refine h.le.trans ?_
    rw [show d / scale w * (3 * scale w) = scale w * (3 * (d / scale w)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨1,by omega,h.le.trans ?_,.inl rfl⟩
  rw [one_mul,mul_comm 3]
  exact Nat.mul_le_mul_left _ (by omega)
open Classical in
theorem exp_rate_le {N : ℕ} (pos : 0 < w) (np : 0 < N) (cap : t ≤ N) :
    Real.exp (rate w N t) ≤ ((4 : ℝ)/3)^t := by
  have ratio := rate_le_prune pos np cap
  have bp : 0 < Majority.bits w := Nat.succ_pos _
  have lt : 4 * t ≤ 2 * Majority.bits w * N := by
    exact (Nat.mul_le_mul_left 4 cap).trans
      (Nat.mul_le_mul_right _ (by unfold Majority.bits; omega))
  have lr : 4 * (t:ℝ) ≤ ((2 * Majority.bits w * N : ℕ):ℝ) := by exact_mod_cast lt
  have lim : rate w N t ≤ (t:ℝ)*(1/4) := by
    refine ratio.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left lr (Nat.cast_nonneg (α := ℝ) t)]
  refine (Real.exp_le_exp.mpr lim).trans ?_
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)) _
open Classical in
/-- Address length of the switched-index gadget for `N` base columns:
`1000 * ⌈log₂ N⌉`. -/
def addrLen (N : ℕ) := 1000 * Nat.clog 2 N

open Classical in
/-- Finite exponent for the family in terms of its base column count. -/
def exponent (w N : ℕ) : ℝ :=
  (N : ℝ) / (2 * (Majority.bits w:ℝ) *
    (3 * (scale w:ℝ) * 10 ^ 9 * ((Nat.log 2 N:ℝ) + 2))^(w + 1))
open Classical in
/-- A finite tradeoff at `t` gives the rate bound at `t`. -/
theorem rate_le_of_tradeoff {N : ℕ} (pos : 0 < w) (hr : 3 ≤ t) (hn : 4 * t ≤ N)
    (h : 4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w N t) ≤ 4 * s) :
    Real.exp (rate w N t) ≤ 4 * s := by
  rcases h with sw | alg
  · refine (exp_rate_le pos (by omega) (by omega)).trans ?_
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast sw.trans (Nat.mul_le_mul_right _ (by omega : s ≤ 4 * s))
  exact (Real.exp_le_exp.mpr (rate_le_loss w _ _)).trans alg

open Classical in
/-- The common exponent from finite tradeoffs at every admissible `t`, on an instance whose
column count `N` is within a logarithmic factor of its survival width `d`. -/
theorem exponent_le_of_tradeoff {N : ℕ} (np : 0 < N) (dn : d ≤ N)
    (upper : N ≤ d * (10 ^ 9 * (Nat.log 2 N + 2))) (pos : 0 < w) (spos : 1 ≤ s)
    (tradeoff : ∀ t, 3 ≤ t → scale w * t ≤ d → 4 * t ≤ N →
      4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w N t) ≤ 4 * s) :
    Real.exp (exponent w N) ≤ 4 * s := by
  obtain ⟨r,hr,cap,room⟩ := effective d w
  have sp : 0 < scale w := by unfold scale; omega
  have rem : Real.exp (rate w N r) ≤ 4 * s := by
    rcases room with rfl | ⟨large,fit⟩
    · refine (exp_rate_le pos np np).trans ?_
      rw [pow_one]
      have one : (1 : ℝ) ≤ s := by exact_mod_cast spos
      linarith
    have room := (scale_min w r).trans fit
    exact rate_le_of_tradeoff pos large (by omega) (tradeoff r large fit (by omega))
  refine (Real.exp_le_exp.mpr ?_).trans rem
  unfold exponent
  refine rate_lower np (by positivity) ?_
  have hi := upper.trans (Nat.mul_le_mul_right _ cap)
  rw [Nat.mul_assoc r,← Nat.mul_assoc (3 * scale w)] at hi
  exact_mod_cast hi

open Classical in
/-- One coupled-flow family for every bottom degree, for any exchange game `Sys` on the trace
CNF that refutes every unsatisfiable cubic instance and meets the common exponent whenever the
width condition `Wide` holds. -/
theorem simultaneous_of (Sys : ∀ {I J : Type} [Fintype I], (I → Finset J) → ℕ → ℕ → Prop)
    (Wide : ℕ → ℕ → Prop)
    (complete : ∀ {I J : Type} [Fintype I] {H : I → Finset J}, Cubic H →
      (¬ ∃ x, Cover H x) → ∀ w, ∃ s, Sys H w s)
    (bound : ∀ {I J : Type} [Fintype I] {H : I → Finset J} {d w s : ℕ}, Survives H d →
      Cubic H → 0 < Fintype.card I → d ≤ Fintype.card I →
      Fintype.card I ≤ d * (10 ^ 9 * (Nat.log 2 (Fintype.card I) + 2)) → 0 < w →
      Wide w (Fintype.card I) → Sys H w s → Real.exp (exponent w (Fintype.card I)) ≤ 4 * s)
    (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      let N := Fintype.card I
      let b := addrLen N
      let φ := traceCNF H b
      N₀ ≤ N ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧
      ¬ φ.Satisfiable ∧ φ.length ≤ N * (4 * 2^b)^3 ∧
      (∀ c ∈ φ, c.length ≤ 3 * (b + 2)) ∧ Fintype.card (Bit I b) = N * (1 + 2 * b + 2*2^b) ∧
      (∀ Γ P C, LocalCNF H Γ P C φ) ∧
      ∀ w : ℕ, 0 < w → Wide w N →
        (∃ s, Sys H w s) ∧ ∀ s, Sys H w s → Real.exp (exponent w N) ≤ 4 * s := by
  let d := max N₀ 1
  have dp : 0 < d := by unfold d; omega
  obtain ⟨I,J,fi,H,card,cub,nc,cg,surv,_⟩ := coupled_flow_barrier d dp
  have dn : d ≤ Fintype.card I := by omega
  let b := addrLen (Fintype.card I)
  obtain ⟨len,width⟩ := traceCNF_bounds cub b
  refine ⟨I,J,fi,H,(le_max_left _ _).trans dn,cub,nc,cg,?_,len,width,card_bit I b,
    fun _ _ _ => trace_local,fun w pos wide => ⟨complete cub nc w,
      fun _ tree => bound surv.survives cub (dp.trans_le dn) dn (size_bound dp card)
        pos wide tree⟩⟩
  rintro ⟨z,hz⟩
  exact nc ⟨_,(traceCNF_eval cub z).mp hz⟩

open Classical in
theorem common_bound (h : Survives H d) (hc : Cubic H) (np : 0 < Fintype.card I)
    (dn : d ≤ Fintype.card I)
    (upper : Fintype.card I ≤ d * (10 ^ 9 * (Nat.log 2 (Fintype.card I) + 2)))
    (pos : 0 < w) (wide : Majority.bits w ≤ addrLen (Fintype.card I))
    (tree : Tree w (b := addrLen (Fintype.card I)) H ∅ ∅ s) :
    Real.exp (exponent w (Fintype.card I)) ≤ 4 * s := by
  refine exponent_le_of_tradeoff np dn upper pos ?_ fun _ hr hd hn =>
    combined_size h hc pos wide hd hr hn rfl tree
  cases tree with
  | stop done => simp at done
  | query => omega
  | publish => omega

open Classical in
/-- Identical trace CNF for all w fitting in its address. No width limit on
published clauses. All three kinds of private proof may alternate freely. -/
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
      ∀ w : ℕ, 0 < w → Majority.bits w ≤ b →
        (∃ s, Tree w (b := b) H ∅ ∅ s) ∧
        ∀ s, Tree w (b := b) H ∅ ∅ s → Real.exp (exponent w N) ≤ 4 * s :=
  simultaneous_of
    (fun {I _} [Fintype I] H w s => Tree w (b := addrLen (Fintype.card I)) H ∅ ∅ s)
    (fun w N => Majority.bits w ≤ addrLen N) (fun cub nc _ => (tree_iff cub).mpr nc)
    (fun h hc np dn upper pos wide tree => common_bound h hc np dn upper pos wide tree) N₀

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
