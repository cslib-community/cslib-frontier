/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeExec
public import CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
public import CslibFrontierTests.SubconstantParams
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity and Query-Weight Tests for `TreeExec`

Plain-import tests exercising
`CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeExec` on
`canonicalSchedule sublinearRegime` (`canonP`):
1. End-to-end 10-step `execHistory` (`5` updates) certifying `< 1` failure, an explicit supported
   `(st', trace)` matching `StateTransitionSpec.run` on `Dynamic.spec`, and the
   `6 * testN * Nat.logStar testN + 270` synthetic `nFloor`-weighted expected seed-draw query bound.
2. Out-of-range value rejection (`pure none`), `execInit` `seedDrawLevelWeight` query bound, and
   unconditional (`ValidHistory`-free) weighted query bound on `[.insert k₁ canonP.valBound]`.
-/

public section

open scoped ENNReal

namespace CslibFrontierTests.SubconstantTreeExec

open Cslib Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy Cslib.OracleComp
open CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
open CslibFrontierTests.SubconstantParams

/-- Concrete universe lower bound `4 ≤ canonP.univ`. -/
theorem four_le_sublinear_univ : 4 ≤ canonP.univ := by
  rw [canonicalSchedule_univ sublinearRegime]
  have := sublinearRegime.two_mul_n_le_univ
  have := sublinearRegime.two_le_n
  omega

private theorem two_lt_canonP_cap : 2 < canonP.cap := by
  rw [canonicalSchedule_cap sublinearRegime]
  have h16 : 16 ≤ testN := (by decide : 16 ≤ 2 ^ 4).trans
    ((Nat.pow_le_pow_right Nat.two_pos (ValidRegime.four_le_thresholdLogN 1 1)).trans
      sublinearRegime.n_ge_threshold)
  omega

private theorem endToEnd_validHistory
    (k₁ k₂ : Fin canonP.univ) (hk12 : k₁ ≠ k₂) (k₃ : Fin canonP.univ) :
    (Dynamic.spec canonP.univ canonP.valBound canonP.cap).ValidHistory
      (Dictionary.empty canonP.univ)
      [.query k₁, .insert k₁ 1, .insert k₂ 2, .query k₁, .insert k₁ 3,
        .delete k₂, .delete k₃, .query k₁, .query k₂, .query k₃] := by
  have hv_le : ∀ v < 2 ^ 64, v < canonP.valBound := by
    rw [canonicalSchedule_valBound sublinearRegime]
    exact fun _ hv => hv
  have hdom0 : (Dictionary.dom (Dictionary.empty canonP.univ)).card < canonP.cap := by
    simpa [Dictionary.dom, Dictionary.empty] using Nat.zero_lt_of_lt two_lt_canonP_cap
  have hdom1 : (Dictionary.dom (Function.update (Dictionary.empty canonP.univ) k₁ (some 1))).card <
      canonP.cap := by
    have hsub : Dictionary.dom (Function.update (Dictionary.empty canonP.univ) k₁ (some 1)) ⊆
        {k₁} := fun u hu => by
      simp only [Dictionary.dom, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hu ⊢
      by_contra hne
      simp [Function.update_of_ne hne, Dictionary.empty] at hu
    exact (Finset.card_le_card hsub).trans_lt
      (by simpa using Nat.lt_trans Nat.one_lt_two two_lt_canonP_cap)
  have hk1_s2 :
      (Function.update (Function.update (Dictionary.empty canonP.univ) k₁ (some 1))
        k₂ (some 2) k₁).isSome := by
    rw [Function.update_of_ne hk12, Function.update_self]
    rfl
  exact ⟨trivial, ⟨Or.inl hdom0, hv_le 1 (by decide)⟩, ⟨Or.inl hdom1, hv_le 2 (by decide)⟩,
    trivial, ⟨Or.inr hk1_s2, hv_le 3 (by decide)⟩, trivial, trivial, trivial, trivial, trivial,
    trivial⟩

/-- End-to-end `execHistory` test on `canonP` across `10` external `Dynamic.Op` steps (`5` updates),
certifying `< 1` failure, explicit `some (st', trace)` matching `StateTransitionSpec.run` on
`Dynamic.spec`, and the `6 * testN * Nat.logStar testN + 270` `seedDrawLevelWeight` query bound. -/
theorem endToEnd_execHistory_trace_and_query_weight_bound
    (scheme : DynamicMatching.Scheme (2 ^ canonP.idBits canonP.depth) (canonP.nLow canonP.depth)) :
    let hU : 4 ≤ canonP.univ := four_le_sublinear_univ
    let k₁ : Fin canonP.univ := ⟨0, by omega⟩
    let k₂ : Fin canonP.univ := ⟨1, by omega⟩
    let k₃ : Fin canonP.univ := ⟨2, by omega⟩
    let ops : List (Dynamic.Op canonP.univ) :=
      [.query k₁, .insert k₁ 1, .insert k₂ 2, .query k₁, .insert k₁ 3,
        .delete k₂, .delete k₃, .query k₁, .query k₂, .query k₃]
    let fuel :=
      (1 + 2 * ops.countP Dynamic.Op.isUpdate) * canonP.sumNumNodes (canonP.depth + 1) + 1
    evalWith canonP.seedDrawLaw (canonP.execHistory fuel scheme ops) none < 1 ∧
    (∃ (st' : canonP.TreeState) (trace : List (Sigma (@Dynamic.Op.Result canonP.univ))),
      some (st', trace) ∈ (canonP.execHistory fuel scheme ops).support ∧
      st'.query scheme k₁ = some 3 ∧
      st'.query scheme k₂ = none ∧
      st'.query scheme k₃ = none ∧
      trace =
        [⟨.query k₁, none⟩, ⟨.insert k₁ 1, ()⟩, ⟨.insert k₂ 2, ()⟩,
          ⟨.query k₁, some 1⟩, ⟨.insert k₁ 3, ()⟩, ⟨.delete k₂, ()⟩,
          ⟨.delete k₃, ()⟩, ⟨.query k₁, some 3⟩, ⟨.query k₂, none⟩,
          ⟨.query k₃, none⟩]) ∧
    expectedCost canonP.seedDrawLaw canonP.seedDrawLevelWeight
        (canonP.execHistory fuel scheme ops) ≤
      6 * (testN : ℝ≥0∞) * (Nat.logStar testN : ℝ≥0∞) + 270 := by
  intro hU k₁ k₂ k₃ ops fuel
  have hk12 : k₁ ≠ k₂ := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  have hk13 : k₁ ≠ k₃ := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)
  have hk23 : k₂ ≠ k₃ := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)
  have hvh := endToEnd_validHistory k₁ k₂ hk12 k₃
  let N := (1 + 2 * ops.countP Dynamic.Op.isUpdate) * canonP.sumNumNodes (canonP.depth + 1)
  have hfuel_lt : (N : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (N + 1) < 1 := by
    have hlt : N < 2 ^ (N + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self N))
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_lt_iff
      (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      one_mul]
    exact_mod_cast hlt
  have hnone_lt : evalWith canonP.seedDrawLaw (canonP.execHistory fuel scheme ops) none < 1 :=
    (canonP.evalWith_execHistory_none_le sublinearConcentrationReady fuel scheme hvh).trans_lt
      hfuel_lt
  obtain ⟨st', trace, hmem, hwf_out, htrace_out⟩ :=
    canonP.exists_some_mem_support_execHistory sublinearConcentrationReady fuel scheme hvh hfuel_lt
  have hcost :
      expectedCost canonP.seedDrawLaw canonP.seedDrawLevelWeight
          (canonP.execHistory fuel scheme ops) ≤
        6 * (testN : ℝ≥0∞) * (Nat.logStar testN : ℝ≥0∞) + 270 := by
    have hb := canonicalSchedule_expectedCost_execHistory_le sublinearRegime fuel scheme ops
    rw [show ops.countP Dynamic.Op.isUpdate = 5 from rfl] at hb
    refine hb.trans_eq ?_
    norm_num
  have hspec :
      ((Dynamic.spec canonP.univ canonP.valBound canonP.cap).run
          (Dictionary.empty canonP.univ) ops).1 k₁ = some 3 ∧
      ((Dynamic.spec canonP.univ canonP.valBound canonP.cap).run
          (Dictionary.empty canonP.univ) ops).1 k₂ = none ∧
      ((Dynamic.spec canonP.univ canonP.valBound canonP.cap).run
          (Dictionary.empty canonP.univ) ops).1 k₃ = none ∧
      ((Dynamic.spec canonP.univ canonP.valBound canonP.cap).run
          (Dictionary.empty canonP.univ) ops).2 =
        [⟨.query k₁, none⟩, ⟨.insert k₁ 1, ()⟩, ⟨.insert k₂ 2, ()⟩,
          ⟨.query k₁, some 1⟩, ⟨.insert k₁ 3, ()⟩, ⟨.delete k₂, ()⟩,
          ⟨.delete k₃, ()⟩, ⟨.query k₁, some 3⟩, ⟨.query k₂, none⟩,
          ⟨.query k₃, none⟩] := by
    simp [ops, Dictionary.empty, StateTransitionSpec.run, StateTransitionSpec.ofFn,
      Dynamic.spec, Dynamic.step, Function.update_of_ne hk12, Function.update_of_ne hk13,
      Function.update_of_ne hk23]
  refine ⟨hnone_lt, ⟨st', trace, hmem, ?_, ?_, ?_, htrace_out.trans hspec.2.2.2⟩, hcost⟩
  · exact (TreeSchedule.TreeState.query_eq_apply hwf_out k₁).trans hspec.1
  · exact (TreeSchedule.TreeState.query_eq_apply hwf_out k₂).trans hspec.2.1
  · exact (TreeSchedule.TreeState.query_eq_apply hwf_out k₃).trans hspec.2.2.1

/-- Boundary checks on `canonP`: out-of-range value rejection (`pure none`), `execInit`
`seedDrawLevelWeight` query bound, and unconditional (`ValidHistory`-free) weighted query bound
on an invalid-value history. -/
theorem execOp_out_of_range_and_unconditional_query_bound
    (scheme : DynamicMatching.Scheme (2 ^ canonP.idBits canonP.depth) (canonP.nLow canonP.depth))
    (st : canonP.TreeState) :
    let hU : 4 ≤ canonP.univ := four_le_sublinear_univ
    let k₁ : Fin canonP.univ := ⟨0, by omega⟩
    let fuel := canonP.sumNumNodes (canonP.depth + 1) + 1
    st.execOp fuel scheme (.insert k₁ canonP.valBound) = pure none ∧
    expectedCost canonP.seedDrawLaw canonP.seedDrawLevelWeight (canonP.execInit fuel scheme) ≤
      2 * ((canonP.depth + 1 : ℕ) : ℝ≥0∞) * (testN : ℝ≥0∞) ∧
    expectedCost canonP.seedDrawLaw canonP.seedDrawLevelWeight
        (canonP.execHistory fuel scheme [.insert k₁ canonP.valBound]) ≤
      6 * (testN : ℝ≥0∞) * (Nat.logStar testN : ℝ≥0∞) + 54 := by
  intro hU k₁ fuel
  have hinit := canonP.expectedCost_execInit_le sublinearConcentrationReady fuel scheme
  rw [canonicalSchedule_cap sublinearRegime] at hinit
  have hbound := canonicalSchedule_expectedCost_execHistory_le sublinearRegime fuel scheme
    [.insert k₁ canonP.valBound]
  refine ⟨?_, hinit, by simpa [Dynamic.Op.isUpdate] using hbound⟩
  dsimp only [TreeSchedule.TreeState.execOp]
  exact dite_eq_right (Nat.lt_irrefl _)

end CslibFrontierTests.SubconstantTreeExec
