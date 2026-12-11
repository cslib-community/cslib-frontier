/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.DecisionTree.AndSparsity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-free log-rank and lifting for AND-functions

This module formalizes Corollaries 1 and 2 of Sam McGuire's paper [McGuire2026] together with the
exact AND communication-matrix rank identity and 2-bit AND-decision tree simulation
([KnopLovettMcGuireYuan2021a]; [KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1):

1. **Exact AND communication-matrix rank identity** (`rank_communicationMatrix_and_eq`): over any
   field `F`, the communication matrix of `F(x, y) = f(x ∧ y)` has rank
   `spar_F(f) + 1[f(0) = true]`.
2. **2-bit AND-decision tree simulation** (`AndDecisionTree.toAndProtocol`,
   `ecomplexityFun_and_le_two_mul_andDecisionTree`): since `(x ∧ y)_S = x_S ∧ y_S`, every
   AND-decision tree of depth `d` yields a deterministic two-party communication protocol of depth
   at most `2d` for `F(x, y) = f(x ∧ y)`.
3. **Corollary 1 (Dimension-free log-rank for AND-functions)**
   (`ecomplexityFun_and_le_log_pow_seven_rank`, `ecomplexity_and_le_log_pow_seven_rank`,
   `exists_protocol_and_depth_le_logb_pow_seven_rank`): for every finite domain `ι` and every
   `f : (ι → Bool) → Bool`, letting `r = (communicationMatrix ℝ fun x y => f (x ∧ y)).rank`,
   `D^{cc}(f ∘ ∧) ≤ 11059200 · (⌊log₂ r⌋ + 1)⁷` (and `≤ 86400 · (log₂(r + 2))⁷`), matching the
   shape of `Communication.LogRankConjecture` with no dependence on `|ι|`.
4. **Corollary 2 (Dimension-free lifting for AND-functions)**
   (`andDecisionTree_complexity_le_ecomplexityFun_and_pow_seven`): for every finite domain `ι` and
   every `f : (ι → Bool) → Bool`,
   `DT_∧(f) ≤ 707788800 · (D^{cc}(f ∘ ∧))⁷`, with no dependence on `|ι|`.

## Main results

* `Cslib.Communication.rank_communicationMatrix_and_eq`: exact AND-matrix rank over any field.
* `Cslib.Communication.ecomplexityFun_and_le_two_mul_andDecisionTree`: `D^{cc}(f ∘ ∧) ≤ 2 DT_∧(f)`.
* `Cslib.Communication.ecomplexityFun_and_le_log_pow_seven_rank`,
  `Cslib.Communication.ecomplexity_and_le_log_pow_seven_rank`,
  `Cslib.Communication.exists_protocol_and_depth_le_logb_pow_seven_rank`: [McGuire2026],
  Corollary 1 (dimension-free log-rank for AND-functions).
* `Cslib.Communication.andDecisionTree_complexity_le_ecomplexityFun_and_pow_seven`: [McGuire2026],
  Corollary 2 (dimension-free lifting for AND-functions).
* `Cslib.Communication.fractionalMonotoneBlockSensitivity_le_log_sq_rank_and`,
  `Cslib.Communication.fractionalMonotoneBlockSensitivity_le_depth_sq_of_run_and`:
  `FMBS(f) ≤ 8 · ⌊log₂ rank(M_{f ∘ ∧})⌋² + 4` and `FMBS(f) ≤ 8 · p.depth² + 4` for every protocol
  computing `f ∘ ∧`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Guest column: Models of computation between decision
  trees and communication*][KnopLovettMcGuireYuan2021a]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
* [L. Lovász and M. Saks, *Communication complexity and combinatorial lattice
  theory*][LovaszSaks1993]
-/

public section

namespace Cslib.Communication

open BitString Finset

section RankAndSimulation

variable {ι : Type*}

/-- **Exact AND communication-matrix rank identity** ([KnopLovettMcGuireYuan2021b];
[McGuire2026], Section 1): over any field `F`, the rank of the communication matrix of
`(x, y) ↦ f (x ∧ y)` equals `spar_F(f) + 1[f(0) = true]`. -/
theorem rank_communicationMatrix_and_eq (F : Type*) [Field F] [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    (communicationMatrix F fun x y : ι → Bool => f fun i => x i && y i).rank =
      monomialSparsity (fun x => bitVal F (f x)) + if f (fun _ => false) then 1 else 0 := by
  classical
  have hmat : (communicationMatrix F fun x y : ι → Bool => f fun i => x i && y i) =
      Matrix.of (fun x y : ι → Bool => bitVal F (f fun i => x i && y i)) := by
    ext x y
    simp [communicationMatrix_apply, bitVal]
  rw [hmat, rank_andMatrix_eq (F := F) (fun x => bitVal F (f x)),
    card_monomialSupport_eq (M := F) (fun x => bitVal F (f x))]
  congr 1
  cases hf0 : f (fun _ => false) <;> simp

/-- Simulate an AND-decision tree `t` on `x ∧ y` by a deterministic two-party communication
protocol: at each query `S`, Alice sends `andOn S x`, and if `true` Bob sends `andOn S y`, using
at most `2` bits per query ([KnopLovettMcGuireYuan2021a]; [McGuire2026], Section 1). -/
@[expose] def toAndProtocol {β : Type*} :
    AndDecisionTree ι β → Protocol (ι → Bool) (ι → Bool) β
  | .leaf b => .output b
  | .node S t₀ t₁ =>
    .alice (andOn S) (toAndProtocol t₀) (.bob (andOn S) (toAndProtocol t₀) (toAndProtocol t₁))

@[simp]
theorem run_toAndProtocol {β : Type*} (t : AndDecisionTree ι β) (x y : ι → Bool) :
    (toAndProtocol t).run x y = t.eval (fun i => x i && y i) := by
  induction t with
  | leaf b => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [toAndProtocol, Protocol.run_alice, Protocol.run_bob, AndDecisionTree.eval_node,
      andOn_and, ih₀, ih₁]
    cases andOn S x <;> cases andOn S y <;> rfl

theorem depth_toAndProtocol_le {β : Type*} (t : AndDecisionTree ι β) :
    (toAndProtocol t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf _ => simp [toAndProtocol]
  | node _ _ _ ih₀ ih₁ =>
    simp only [toAndProtocol, Protocol.depth_alice, Protocol.depth_bob, AndDecisionTree.depth_node]
    omega

/-- **2-bit AND-decision tree communication upper bound** ([KnopLovettMcGuireYuan2021a];
[McGuire2026], Section 1): `D^{cc}(f ∘ ∧) ≤ 2 · DT_∧(f)`. -/
theorem ecomplexityFun_and_le_two_mul_andDecisionTree {β : Type*} [Finite ι]
    (f : (ι → Bool) → β) :
    Protocol.ecomplexityFun (fun x y : ι → Bool => f fun i => x i && y i) ≤
      ((2 * AndDecisionTree.complexity f : ℕ) : ℕ∞) := by
  obtain ⟨t, ht, hd⟩ := AndDecisionTree.exists_computes_complexity f
  have hrun : (toAndProtocol t).run = fun x y : ι → Bool => f fun i => x i && y i := by
    funext x y
    rw [run_toAndProtocol, ht]
  refine (Protocol.ecomplexityFun_le_depth hrun).trans ?_
  exact_mod_cast (depth_toAndProtocol_le t).trans (Nat.mul_le_mul_left 2 hd)

end RankAndSimulation

section Corollaries

/-- **McGuire Corollary 1 (Dimension-free log-rank for AND-functions, `ecomplexityFun` form)**
([McGuire2026], Corollary 1): for every finite domain `ι` and every Boolean function
`f : (ι → Bool) → Bool`, letting `r = (communicationMatrix ℝ fun x y => f (x ∧ y)).rank`,
`D^{cc}(f ∘ ∧) ≤ 11059200 · (⌊log₂ r⌋ + 1)⁷`, independent of `|ι|`. -/
theorem ecomplexityFun_and_le_log_pow_seven_rank {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool) :
    let r := (communicationMatrix ℝ fun x y : ι → Bool => f fun i => x i && y i).rank
    Protocol.ecomplexityFun (fun x y : ι → Bool => f fun i => x i && y i) ≤
      ((11059200 * (Nat.log 2 r + 1) ^ 7 : ℕ) : ℕ∞) := by
  classical
  have := Fintype.ofFinite ι
  intro r
  have hr_eq := rank_communicationMatrix_and_eq ℝ f
  have hs_le_r : monomialSparsity (fun x => bitVal ℝ (f x)) ≤ r := by
    change monomialSparsity (fun x => bitVal ℝ (f x)) ≤
      (communicationMatrix ℝ fun x y : ι → Bool => f fun i => x i && y i).rank
    omega
  have hlog_le : Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) ≤ Nat.log 2 r :=
    Nat.log_mono_right hs_le_r
  have hdt := AndDecisionTree.complexity_le_natLog_pow_seven_sparsity f
  have hnat : 2 * AndDecisionTree.complexity f ≤ 11059200 * (Nat.log 2 r + 1) ^ 7 := by
    have hpow : (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7 ≤
        (Nat.log 2 r + 1) ^ 7 := Nat.pow_le_pow_left (by omega) 7
    calc 2 * AndDecisionTree.complexity f
        ≤ 2 * (5529600 * (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7) :=
          Nat.mul_le_mul_left 2 hdt
      _ = 11059200 * (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7 := by ring
      _ ≤ 11059200 * (Nat.log 2 r + 1) ^ 7 := Nat.mul_le_mul_left _ hpow
  exact (ecomplexityFun_and_le_two_mul_andDecisionTree f).trans (Nat.cast_le.mpr hnat)

/-- **McGuire Corollary 1 (Dimension-free log-rank for AND-functions, `ecomplexity` form matching
`Communication.LogRankConjecture`)** ([McGuire2026], Corollary 1): for every finite domain `ι` and
every Boolean function `f : (ι → Bool) → Bool`,
`D^{cc}(f ∘ ∧) ≤ 11059200 · (⌊log₂ rank(M_{f ∘ ∧})⌋ + 1)⁷`, independent of `|ι|`. -/
theorem ecomplexity_and_le_log_pow_seven_rank {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool) :
    let F : (ι → Bool) → (ι → Bool) → Bool := fun x y => f fun i => x i && y i
    Protocol.ecomplexity (fun x y b => F x y = b) Set.univ Set.univ ≤
      ((11059200 * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 7 : ℕ) : ℕ∞) :=
  ecomplexityFun_and_le_log_pow_seven_rank f

/-- **McGuire Corollary 1 (real `log₂` protocol witness form)** ([McGuire2026], Corollary 1):
for every finite domain `ι` and every `f : (ι → Bool) → Bool`, there exists a deterministic
communication protocol computing `F(x, y) = f(x ∧ y)` of depth at most
`86400 · (log₂(rank(M_F) + 2))⁷`, independent of `|ι|`. -/
theorem exists_protocol_and_depth_le_logb_pow_seven_rank {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool) :
    let F : (ι → Bool) → (ι → Bool) → Bool := fun x y => f fun i => x i && y i
    ∃ p : Protocol (ι → Bool) (ι → Bool) Bool,
      p.run = F ∧
      (p.depth : ℝ) ≤ 86400 * (Real.logb 2 (((communicationMatrix ℝ F).rank : ℝ) + 2)) ^ 7 := by
  classical
  have := Fintype.ofFinite ι
  intro F
  obtain ⟨t, ht, hd⟩ := AndDecisionTree.exists_computes_complexity f
  refine ⟨toAndProtocol t, funext₂ fun x y => (run_toAndProtocol t x y).trans (ht _), ?_⟩
  have hdepth_le : ((toAndProtocol t).depth : ℝ) ≤ 2 * (AndDecisionTree.complexity f : ℝ) := by
    exact_mod_cast (depth_toAndProtocol_le t).trans (Nat.mul_le_mul_left 2 hd)
  have hr_eq := rank_communicationMatrix_and_eq ℝ f
  have hs_le_r : monomialSparsity (fun x => bitVal ℝ (f x)) ≤ (communicationMatrix ℝ F).rank := by
    change monomialSparsity (fun x => bitVal ℝ (f x)) ≤
      (communicationMatrix ℝ fun x y : ι → Bool => f fun i => x i && y i).rank
    omega
  have hlog_le :
      Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2) ≤
        Real.logb 2 (((communicationMatrix ℝ F).rank : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by
      have : (monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) ≤
          ((communicationMatrix ℝ F).rank : ℝ) := by exact_mod_cast hs_le_r
      linarith)
  have hlog_nn : 0 ≤ Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2) := by
    have hnn : (0 : ℝ) ≤ (monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) := Nat.cast_nonneg _
    exact Real.logb_nonneg (by norm_num) (by linarith)
  calc ((toAndProtocol t).depth : ℝ)
      ≤ 2 * (AndDecisionTree.complexity f : ℝ) := hdepth_le
    _ ≤ 2 * (43200 * (Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2)) ^ 7) :=
        mul_le_mul_of_nonneg_left (AndDecisionTree.complexity_le_log_pow_seven_sparsity f)
          (by norm_num)
    _ ≤ 86400 * (Real.logb 2 (((communicationMatrix ℝ F).rank : ℝ) + 2)) ^ 7 := by
        have hpow := pow_le_pow_left₀ hlog_nn hlog_le 7
        linarith

/-- **McGuire Corollary 2 (Dimension-free lifting for AND-functions)** ([McGuire2026], Corollary 2):
for every finite domain `ι` and every Boolean function `f : (ι → Bool) → Bool`,
`DT_∧(f) ≤ 707788800 · (D^{cc}(f ∘ ∧))⁷`, with no dependence on `|ι|`. -/
theorem andDecisionTree_complexity_le_ecomplexityFun_and_pow_seven {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool) :
    (AndDecisionTree.complexity f : ℕ∞) ≤
      707788800 * (Protocol.ecomplexityFun fun x y : ι → Bool => f fun i => x i && y i) ^ 7 := by
  classical
  have := Fintype.ofFinite ι
  set F : (ι → Bool) → (ι → Bool) → Bool := fun x y => f fun i => x i && y i
  by_cases hconst : ∀ x y : ι → Bool, f x = f y
  · have h0 : AndDecisionTree.complexity f = 0 :=
      AndDecisionTree.complexity_eq_zero_of_const ⟨f (fun _ => false), fun x => hconst x _⟩
    simp [h0]
  · push Not at hconst
    obtain ⟨t₀, ht₀, _⟩ := AndDecisionTree.exists_computes_complexity f
    have hex : ∃ p : Protocol (ι → Bool) (ι → Bool) Bool,
        p.Solves (fun x y b => F x y = b) Set.univ Set.univ :=
      ⟨toAndProtocol t₀, Protocol.solves_univ_iff.mpr (funext₂ fun x y =>
        (run_toAndProtocol t₀ x y).trans (ht₀ _))⟩
    obtain ⟨p, hp_solves, hp_eq⟩ := Protocol.exists_solves_depth_eq_ecomplexity hex
    have hp_run : p.run = F := Protocol.solves_univ_iff.mp hp_solves
    change (AndDecisionTree.complexity f : ℕ∞) ≤
      707788800 * (Protocol.ecomplexity (fun x y b => F x y = b) Set.univ Set.univ) ^ 7
    rw [← hp_eq]
    have hd1 : 1 ≤ p.depth := by
      by_contra h0
      have hd0 : p.depth = 0 := by omega
      cases p with
      | output b =>
        obtain ⟨x, y, hxy⟩ := hconst
        have hx : b = f x := by
          have := congrFun (congrFun hp_run x) x
          simpa [F] using this
        have hy : b = f y := by
          have := congrFun (congrFun hp_run y) y
          simpa [F] using this
        exact hxy (hx.symm.trans hy)
      | alice _ _ _ => simp at hd0
      | bob _ _ _ => simp at hd0
    have hr_le : (communicationMatrix ℝ F).rank ≤ 2 ^ p.depth :=
      Protocol.rank_communicationMatrix_le_two_pow hp_run
    have hr_eq := rank_communicationMatrix_and_eq ℝ f
    have hs_le_pow : monomialSparsity (fun x => bitVal ℝ (f x)) ≤ 2 ^ p.depth := by
      have : monomialSparsity (fun x => bitVal ℝ (f x)) ≤ (communicationMatrix ℝ F).rank := by
        change monomialSparsity (fun x => bitVal ℝ (f x)) ≤
          (communicationMatrix ℝ fun x y : ι → Bool => f fun i => x i && y i).rank
        omega
      exact this.trans hr_le
    have hlog_le : Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) ≤ p.depth := by
      rcases Nat.eq_zero_or_pos (monomialSparsity fun x => bitVal ℝ (f x)) with h0 | hpos
      · simp [h0]
      · exact (Nat.log_mono_right hs_le_pow).trans_eq (Nat.log_pow (by norm_num) p.depth)
    have hdt := AndDecisionTree.complexity_le_natLog_pow_seven_sparsity f
    have hnat : AndDecisionTree.complexity f ≤ 707788800 * p.depth ^ 7 := by
      have hpow : (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7 ≤
          (2 * p.depth) ^ 7 := Nat.pow_le_pow_left (by omega) 7
      calc AndDecisionTree.complexity f
          ≤ 5529600 * (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7 := hdt
        _ ≤ 5529600 * (2 * p.depth) ^ 7 := Nat.mul_le_mul_left _ hpow
        _ = 707788800 * p.depth ^ 7 := by ring
    exact_mod_cast hnat

/-- Fractional monotone block sensitivity is bounded by the square of the log-rank of the
AND-communication matrix ([McGuire2026], Theorem 3 and Section 1):
`FMBS(f) ≤ 8 · ⌊log₂ rank(M_{f ∘ ∧})⌋² + 4`. -/
theorem fractionalMonotoneBlockSensitivity_le_log_sq_rank_and {n : ℕ} (f : BooleanFunction n) :
    let r := (communicationMatrix ℝ fun x y : BitString n => f fun i => x i && y i).rank
    QueryComplexity.fractionalMonotoneBlockSensitivity f ≤ 8 * (Nat.log 2 r : ℝ) ^ 2 + 4 := by
  intro r
  have hs_le : QueryComplexity.sparsity f ≤ r :=
    (Nat.le_add_right _ _).trans_eq (rank_communicationMatrix_and_eq ℝ f).symm
  have hlog_r : (Nat.log 2 (QueryComplexity.sparsity f) : ℝ) ≤ (Nat.log 2 r : ℝ) := by
    exact_mod_cast Nat.log_mono_right hs_le
  have hsq : (Nat.log 2 (QueryComplexity.sparsity f) : ℝ) ^ 2 ≤ (Nat.log 2 r : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (QueryComplexity.sparsity f))]
  have hfmbs := QueryComplexity.fractionalMonotoneBlockSensitivity_le_log_sq_sparsity f
  linarith

/-- Any deterministic communication protocol `p` computing `F(x, y) = f(x ∧ y)` satisfies
`FMBS(f) ≤ 8 · p.depth² + 4`, yielding an `Ω(√FMBS(f))` lower bound on `D^{cc}(f ∘ ∧)`. -/
theorem fractionalMonotoneBlockSensitivity_le_depth_sq_of_run_and {n : ℕ} (f : BooleanFunction n)
    {p : Protocol (BitString n) (BitString n) Bool}
    (hp : p.run = fun x y => f fun i => x i && y i) :
    QueryComplexity.fractionalMonotoneBlockSensitivity f ≤ 8 * (p.depth : ℝ) ^ 2 + 4 := by
  set r := (communicationMatrix ℝ fun x y : BitString n => f fun i => x i && y i).rank
  have hr_le : r ≤ 2 ^ p.depth := Protocol.rank_communicationMatrix_le_two_pow hp
  have hlog_r : (Nat.log 2 r : ℝ) ≤ (p.depth : ℝ) := by
    exact_mod_cast (Nat.log_mono_right hr_le).trans_eq (Nat.log_pow (by norm_num) _)
  have hsq : (Nat.log 2 r : ℝ) ^ 2 ≤ (p.depth : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)]
  have hfmbs := fractionalMonotoneBlockSensitivity_le_log_sq_rank_and f
  dsimp only at hfmbs
  linarith

end Corollaries

end Cslib.Communication
