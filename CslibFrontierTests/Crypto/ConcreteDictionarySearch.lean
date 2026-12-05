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
`CslibFrontier.Crypto.Computational.DictionarySearch.Concrete`: `|D|` query-budget tightness and
`dictionaryBatchQueries_separation`, weak-secret dictionary inversion lower bound (`< 2⁻¹`), and
`roDictInversionGame_succWithin` upper bound (`2 * 8⁻¹ + 2 / 16 = 3 / 8`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteDictionarySearch

open Cslib Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

/-- Query-budget sharpness and batch separation on a 2-entry Boolean dictionary. -/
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
      (([()] : List Unit).mapM fun _ =>
        dictionaryPreimageSearch (fun b : Bool => b) true
          [false, true]) 2 := by
  refine ⟨withinDictQueries_dictionaryOracleInverter _ _ 0 2 le_rfl,
    not_withinDictQueries_dictionaryOracleInverter_of_lt _ _ (by decide),
    (dictionaryBatchQueries_separation (fun b : Bool => b)
      [false, true] (fun _ b => b)
      (fun _ => true) [false, true, false] [()]).1,
    (dictionaryBatchQueries_separation (fun b : Bool => b)
      [false, true] (fun _ b => b)
      (fun _ => true) [false, true, false] [()]).2.1⟩

/-- Weak-secret dictionary attack with a 1-entry table `[false]` over
uniform `Bool` refutes any `WithinDictQueries` inversion bound
`< 1 / 2`. -/
theorem dict_bool_half_mass_breaks_quarter :
    ¬ Game.SuccWithin
      (dictionaryOracleInversionGame
        (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b)
        (fun _ b => b))
      WithinDictQueries (fun _ _ => 1 / 4) := by
  have hlt : (1 / 4 : ℝ≥0) <
      ((PMF.uniformOfFintype Bool).toOuterMeasure
        {pw | pw ∈ ([false] : List Bool)}).toNNReal := by
    have hmass :
        (PMF.uniformOfFintype Bool).toOuterMeasure
          {pw | pw ∈ ([false] : List Bool)} =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.univ_bool]
      simp [PMF.uniformOfFintype_apply]
    rw [hmass, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  exact not_dictionaryOracleInversionGame_withinDictQueries_lt
    (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b)
    (fun _ b => b) (fun _ => [false])
    (fun _ _ => 1 / 4) 0 1 le_rfl hlt

/-- Random-oracle inversion upper bound on `Fin 8 → Fin 16` with
`q = 1`: success probability is at most
`2 * 8⁻¹ + 2 / 16 = 1 / 4 + 1 / 8`. -/
theorem ro_dict_fin8_fin16_oneQuery_bound :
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

end CslibFrontierTests.Crypto.ConcreteDictionarySearch
