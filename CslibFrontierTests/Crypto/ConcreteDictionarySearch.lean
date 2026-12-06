/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.DictionarySearch.Concrete

/-!
# Concrete Game Clients and Finite Witnesses for Dictionary Search

End-to-end finite instantiations and regression checks for
`CslibFrontier.Crypto.Computational.DictionarySearch.Concrete`: `|D|` query-budget tightness,
3-entry batch lower bound (`6` separate queries vs `2` batch queries), weak-secret explicit
inverter lower bound (`≥ 1 / 2`) with restricted-`Within` refutation (`1 / 4`), and
`roDictInversionGame_succWithin` upper bound specializing to `2 * 8⁻¹ + 2 / 16 = 3 / 8` at
`q = 1`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteDictionarySearch

open Cslib Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

/-- Query-budget sharpness (`2` vs `1`) and 3-entry batch-search query separation (`≤ 2` vs `≤ 6`
and `¬ IsQueryBounded _ 5`) on a 2-entry Boolean dictionary. -/
theorem dict_twoEntry_query_budget_and_batch :
    WithinDictQueries 0 2
      (dictionaryOracleInverter (Y := fun _ => Bool) (fun _ b => b)
        (fun _ => [false, true])) ∧
    ¬ WithinDictQueries 0 1
      (dictionaryOracleInverter (Y := fun _ => Bool) (fun _ b => b)
        (fun _ => [false, true])) ∧
    OracleComp.IsQueryBounded
      (dictionaryBatchSearch (fun b : Bool => b) [false, true]
        [false, true, false]) 2 ∧
    OracleComp.IsQueryBounded
      (([(), (), ()] : List Unit).mapM fun _ =>
        dictionaryPreimageSearch (fun b : Bool => b) true
          [false, true]) 6 ∧
    ¬ OracleComp.IsQueryBounded
      (([(), (), ()] : List Unit).mapM fun _ =>
        dictionaryPreimageSearch (fun b : Bool => b) true
          [false, true]) 5 :=
  ⟨withinDictQueries_dictionaryOracleInverter _ _ 0 2 le_rfl,
    not_withinDictQueries_dictionaryOracleInverter_of_lt _ _ (by decide),
    isQueryBounded_dictionaryBatchSearch (fun b : Bool => b) [false, true] [false, true, false],
    isQueryBounded_mapM_dictionaryPreimageSearch [false, true] (fun _ b => b)
      (fun _ => true) [(), (), ()],
    not_isQueryBounded_mapM_dictionaryPreimageSearch [false, true] (fun _ b => b)
      (fun _ => true) [(), (), ()] (by decide)⟩

/-- Weak-secret dictionary inversion check with 1-entry table `[false]` over uniform `Bool`:
`dictionaryOracleInverter` achieves success probability at least `1 / 2`, and refutes
`1 / 4` under the restricted `Within` predicate containing only that inverter. -/
theorem dict_bool_inverter_half_mass_ge :
    (1 / 2 : ℝ≥0) ≤
      Game.succProbability
        (dictionaryOracleInversionGame
          (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b)
          (fun _ b => b)
          (dictionaryOracleInverter (fun _ b => b) (fun _ => [false])) 0) ∧
    ¬ Game.SuccWithin
      (dictionaryOracleInversionGame
        (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b)
        (fun _ b => b))
      (fun _ (_ : Unit) A =>
        A = dictionaryOracleInverter (fun _ b => b) (fun _ => [false]))
      (fun _ _ => 1 / 4) := by
  have hmass :
      ((PMF.uniformOfFintype Bool).toOuterMeasure
        {pw | pw ∈ ([false] : List Bool)}).toNNReal = 1 / 2 := by
    have hval :
        (PMF.uniformOfFintype Bool).toOuterMeasure
          {pw | pw ∈ ([false] : List Bool)} =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.univ_bool]
      simp [PMF.uniformOfFintype_apply]
    rw [hval, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  have hge := succProbability_dictionaryOracleInversionGame_ge
    (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b)
    (fun _ b => b) (fun _ => [false]) 0
  rw [hmass] at hge
  refine ⟨hge, not_dictionaryOracleInversionGame_succWithin_lt
    (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b)
    (fun _ b => b) (fun _ => [false]) _ (fun _ _ => 1 / 4) 0 () rfl ?_⟩
  rw [hmass]
  norm_num

/-- Random-oracle inversion upper bound on `Fin 8 → Fin 16` over `WithinDictQueries`, specializing
at `q = 1` to success probability at most `2 * 8⁻¹ + 2 / 16 = 3 / 8`. -/
theorem ro_dict_fin8_fin16_bound :
    Game.SuccWithin
      (roDictInversionGame (P := fun _ => Fin 8)
        (X := fun _ => Fin 8) (Y := fun _ => Fin 16)
        (fun _ => PMF.uniformOfFintype (Fin 8))
        (fun _ x => x))
      WithinDictQueries
      (fun _ q => ((q + 1 : ℕ) : ℝ≥0) * (8⁻¹ : ℝ≥0) +
        ((q + 1 : ℕ) : ℝ≥0) / 16) ∧
    (∀ A, WithinDictQueries 0 1 A →
      Game.succProbability
        (roDictInversionGame (P := fun _ => Fin 8)
          (X := fun _ => Fin 8) (Y := fun _ => Fin 16)
          (fun _ => PMF.uniformOfFintype (Fin 8))
          (fun _ x => x) A 0) ≤ 3 / 8) := by
  have hsucc :
      Game.SuccWithin
        (roDictInversionGame (P := fun _ => Fin 8)
          (X := fun _ => Fin 8) (Y := fun _ => Fin 16)
          (fun _ => PMF.uniformOfFintype (Fin 8))
          (fun _ x => x))
        WithinDictQueries
        (fun _ q => ((q + 1 : ℕ) : ℝ≥0) * (8⁻¹ : ℝ≥0) +
          ((q + 1 : ℕ) : ℝ≥0) / 16) := by
    refine roDictInversionGame_succWithin (P := fun _ => Fin 8)
      (X := fun _ => Fin 8) (Y := fun _ => Fin 16)
      (fun _ => PMF.uniformOfFintype (Fin 8)) (fun _ x => x)
      (fun _ => 8⁻¹) fun _ x => ?_
    have hmass :
        (PMF.uniformOfFintype (Fin 8)).toOuterMeasure
          {pw | pw = x} = (8 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply,
        tsum_eq_single x (fun y hy => by simp [hy])]
      simp [PMF.uniformOfFintype_apply]
    rw [hmass]
    norm_num
  refine ⟨hsucc, fun A hA => ?_⟩
  exact (hsucc 0 1 A hA).trans_eq (by norm_num)

end CslibFrontierTests.Crypto.ConcreteDictionarySearch
