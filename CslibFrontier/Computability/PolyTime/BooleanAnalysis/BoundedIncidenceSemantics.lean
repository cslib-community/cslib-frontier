/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceSemantics.Defs
public import CslibFrontier.Computability.Complexity.FineGrained.ReplacementScheduleDesign
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Stage-1 design refinement and Stage-2 local cube bridges (Proposition 5.3)

Stage-1 parameter unclamping and `ReplacementDesign` refinement on feasible prepared inputs
(`prepareBranchEvalInput (n', eqs')` under `checkBranchFeasible N₀_branch (n', eqs') = true`), and
Stage-2 local assignment/cube bridges for Proposition 5.3 of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
(§§3.4–3.5, §4.6, §§5.3–5.5, Proposition 5.3, and Appendix B.2–B.3, pp. 24–26, 33–34, 37–39,
48–50).

The pure executable definitions, stage context structures, guards, and unconditional cube bound
live in `BoundedIncidenceSemantics.Defs` and are publicly re-exported here; exact root-count
recovery on feasible prepared inputs follows in `BoundedIncidenceExactness`.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.groupIdxEquiv`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.localBitsEquiv`: bijections between
  per-group local bitstrings indexed by `vGroups_t` and global assignments `Fin n' → Bool`.

## Main results

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.validBranchEvalParams_prepare_of_feasible`:
  passing `checkBranchFeasible` implies `validBranchEvalParams` on `prepareBranchEvalInput`.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.listScopeFamily_map_equationVars`:
  list scopes of mapped equations coincide with `Finset` equation scopes.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.exists_refines_prepare_of_feasible`:
  Stage-1 `ReplacementDesignData.Refines` witness and unclamped parameter identities on feasible
  prepared inputs.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.val_groupIdxEquiv`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.localBitsEquiv_apply`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.getD_applyGroupBits_buildBaseAssignment`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.checkRestrictedGroup_ofFn_iff`: Stage-2
  local coordinate overrides and restricted-cube characterizations.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§3.4–3.5, §4.6, §§5.3–5.5,
  Proposition 5.3, and Appendix B.2–B.3.
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Cslib.LinearAlgebra

public section

/-! ### 1. Stage-1 Parameter Unclamping and `ReplacementDesignData` Refinement -/

section Stage1

open Cslib.BalancedSchedules

private theorem auxDim_le_of_twenty_le {n' : ℕ} (hn : 20 ≤ n') :
    ReplacementParams.auxDim n' ≤ n' := by
  have := ReplacementParams.auxDim_le_two_pow n'
  nat_log

private theorem scheduleParams_bounds_of_feasible {β n' b w M' : ℕ}
    (hF : ReplacementParams.Feasible β n' b w M') :
    let r := ReplacementParams.numGroups n'
    let Q := ReplacementParams.numNodes n'
    let R := ReplacementParams.rowBound β n'
    let A₀ := ReplacementParams.intervalStart β n'
    Q ≤ n' ∧ R ≤ n' ∧ r ≤ n' ∧ A₀ ≤ n' + 1 ∧ A₀ + R ≤ Q + 1 ∧ r ^ (2 * Q) ≤ n' := by
  intro r Q R A₀
  have hr2 : 2 ≤ r := hF.two_le_numGroups
  have hR1 : 1 ≤ R := hF.one_le_rowBound
  have hRQ : R < Q := hF.rowBound_lt_numNodes
  have hvb : 2 * Q * r ^ 2 ≤ n' := hF.var_balance
  have hQ1 : 1 ≤ Q := by omega
  have hr_sq : 4 ≤ r ^ 2 := Nat.pow_le_pow_left hr2 2
  have hQn : Q ≤ n' := (by omega : Q ≤ 2 * Q * 4).trans ((Nat.mul_le_mul_left _ hr_sq).trans hvb)
  have hRn : R ≤ n' := by omega
  have hrn : r ≤ n' :=
    (by omega : r ≤ 2 * 1 * (2 * r)).trans
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ1)
        (by rw [sq]; exact Nat.mul_le_mul_right r hr2)).trans hvb)
  have hI : A₀ + (R - 1) ≤ Q := hF.intervalStart_add_le_numNodes (by omega)
  exact ⟨hQn, hRn, hrn, by omega, by omega, auxDim_le_of_twenty_le hF.twenty_le⟩

/-- Passing `checkBranchFeasible` implies `validBranchEvalParams` on `prepareBranchEvalInput`. -/
theorem validBranchEvalParams_prepare_of_feasible {N₀_branch n' : ℕ}
    {eqs' : List (List (List ℕ))} (hfeas : checkBranchFeasible N₀_branch (n', eqs') = true) :
    validBranchEvalParams (prepareBranchEvalInput (n', eqs')) = true := by
  obtain ⟨_, _, _, hF⟩ := feasible_of_checkBranchFeasible hfeas
  dsimp only [prepareBranchEvalInput] at hF
  have hchk := hfeas
  unfold checkBranchFeasible at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hQn, _, hrn, _, hIR, haux⟩ := scheduleParams_bounds_of_feasible hF
  unfold validBranchEvalParams prepareBranchEvalInput ParameterCheck.computeScheduleParams
  dsimp only
  rw [Nat.min_eq_right hQn, Nat.min_eq_right hrn]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hF.one_le_n, hF.two_le_numGroups⟩, hF.one_le_rowBound⟩,
    hF.rowBound_lt_numNodes⟩, hQn⟩, hrn⟩, hIR⟩, haux⟩, hchk.1.1.2⟩, hchk.1.2⟩, le_rfl⟩

/-- The list scope of the `f`-th mapped equation equals the `Finset` equation scope of `eqs'[f]`. -/
theorem listScopeFamily_map_equationVars (n' : ℕ) (eqs' : List (List (List ℕ)))
    (f : Fin eqs'.length) :
    listScopeFamily n' (eqs'.map equationVars)
        ⟨f.val, by simp only [List.length_map]; exact f.isLt⟩ =
      equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[f]) := by
  ext v
  simp only [listScopeFamily, mem_filter, mem_univ, true_and, Fin.getElem_fin, List.getElem_map,
    mem_equationVars, equationScope, HeavyBranchFold.toFinsetEquation, mem_biUnion,
    List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨m, hm, hv⟩ => ⟨univ.filter fun i : Fin n' => (i : ℕ) ∈ m, ⟨m, hm, rfl⟩,
      mem_filter.mpr ⟨mem_univ _, hv⟩⟩,
    fun ⟨_, ⟨m, hm, rfl⟩, hv⟩ => ⟨m, hm, (mem_filter.mp hv).2⟩⟩

private theorem sum_card_listScopeFamily_augScopes (n' : ℕ) (eqs' : List (List (List ℕ))) :
    let augScopes := withNeutralScopesList (eqs'.map equationVars) n'
    (∑ f : Fin augScopes.length, #(listScopeFamily n' augScopes f)) =
      branchAugmentedIncidence n' eqs' := by
  intro augScopes
  let scopes := eqs'.map equationVars
  change totalIncidence univ (listScopeFamily n' (withNeutralScopesList scopes n')) = _
  rw [totalIncidence_listScopeFamily_withNeutralScopesList, branchAugmentedIncidence]
  congr 1
  rw [totalIncidence, ← Equiv.sum_comp (finCongr (List.length_map equationVars).symm),
    ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun f _ =>
    (congrArg Finset.card (listScopeFamily_map_equationVars n' eqs' f)).trans
      (card_equationScope_toFinsetEquation n' eqs'[f])

private theorem varIncidence_listScopeFamily_augScopes_le (n' : ℕ) (eqs' : List (List (List ℕ)))
    (v : Fin n') :
    let augScopes := withNeutralScopesList (eqs'.map equationVars) n'
    #{f : Fin augScopes.length | v ∈ listScopeFamily n' augScopes f} ≤
      branchMaxFactorIncidence n' eqs' := by
  intro augScopes
  let scopes := eqs'.map equationVars
  change varIncidence univ (listScopeFamily n' (withNeutralScopesList scopes n')) v ≤ _
  rw [varIncidence_listScopeFamily_withNeutralScopesList, branchMaxFactorIncidence]
  refine Nat.succ_le_succ ?_
  have hdeg : varIncidence univ (listScopeFamily n' scopes) v = varDegree v.val eqs' := by
    change (univ.filter fun f => v ∈ listScopeFamily n' scopes f).card =
      eqs'.countP ((fun vs => decide (v.val ∈ vs)) ∘ equationVars)
    rw [← List.countP_map, List.countP_eq_card_filter_getElem]
    simp only [scopes, decide_eq_true_eq, mem_listScopeFamily]
  rw [hdeg]
  exact List.le_max_of_mem (l := 0 :: (List.range n').map (varDegree · eqs'))
    (List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.mem_range.mpr v.isLt)))

private theorem card_listScopeFamily_augScopes_le (n' : ℕ) (eqs' : List (List (List ℕ))) :
    let augScopes := withNeutralScopesList (eqs'.map equationVars) n'
    ∀ f : Fin augScopes.length, #(listScopeFamily n' augScopes f) ≤
      branchMaxFactorWidth n' eqs' := by
  intro augScopes f
  let scopes := eqs'.map equationVars
  let eqv := withNeutralScopesIndexEquiv scopes n'
  have hf_eq : f = eqv (eqv.symm f) := (eqv.apply_symm_apply f).symm
  rw [hf_eq, listScopeFamily_withNeutralScopesList]
  rcases eqv.symm f with g | v
  · dsimp only [withNeutralScope]
    have hg : g.val < eqs'.length := by simpa only [scopes, List.length_map] using g.isLt
    have hsc := listScopeFamily_map_equationVars n' eqs' ⟨g.val, hg⟩
    change listScopeFamily n' scopes g = _ at hsc
    rw [hsc, card_equationScope_toFinsetEquation, branchMaxFactorWidth]
    exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hg)))
  · dsimp only [withNeutralScope]
    rw [card_singleton]
    exact one_le_branchMaxFactorWidth n' eqs'

private theorem getD_normalizeScheduleWord_eq_wordToSchedule {Q r : ℕ} (hr : 1 ≤ r)
    {w : List ℕ} (hw : ∀ x ∈ w, x < max r 1) (t : Fin Q) :
    (normalizeScheduleWord Q r w).getD t.val 0 =
      (BalancedSchedules.wordToSchedule hr Q w t).val := by
  have hx : w.getD t.val 0 < r := by
    by_cases ht : t.val < w.length
    · simpa only [Nat.max_eq_left hr] using hw _ (List.getD_mem 0 ht)
    · rw [List.getD_eq_default _ 0 (not_lt.mp ht)]
      exact hr
  simp only [normalizeScheduleWord, List.getD_map_range _ 0 t.isLt, Nat.max_eq_left hr,
    Nat.mod_eq_of_lt hx, BalancedSchedules.wordToSchedule, hx, ↓reduceDIte]

private theorem balancedSchedule_construct_of_scopes {n' Q r b w : ℕ}
    (augScopes : List (List ℕ)) (hn : 1 ≤ n') (hr : 1 ≤ r) (hQ : 1 ≤ Q) (hbw : 0 < b + w)
    (hb : ∀ v : Fin n', #{f : Fin augScopes.length | v ∈ listScopeFamily n' augScopes f} ≤ b)
    (hw : ∀ f : Fin augScopes.length, #(listScopeFamily n' augScopes f) ≤ w)
    (hinc : 2 * (b + w) * (r ^ (2 * Q)) ^ 2 ≤
      ∑ f : Fin augScopes.length, #(listScopeFamily n' augScopes f))
    (hgrp : 2 * Q * r ^ 2 ≤ n') :
    let edges := scopeIncidencesList n' augScopes
    let scheds := BalancedSchedules.constructBalancedSchedules
      n' augScopes.length Q r (b + w) edges
    BalancedSchedule hr n' Q augScopes scheds.1 scheds.2 := by
  intro edges scheds
  let scope := listScopeFamily n' augScopes
  let edge : Fin edges.length → Fin augScopes.length × Fin n' := fun i =>
    let e := finToScopeIncidence n' augScopes i
    (scopeFactorOf scope e, scopeVarOf scope e)
  have hedges_eq : BalancedSchedules.edgesOfFin edge = edges := by
    refine List.ext_getElem (by simp only [BalancedSchedules.edgesOfFin, List.length_ofFn])
      fun i hi _ => ?_
    simp only [BalancedSchedules.edgesOfFin, List.getElem_ofFn, edge, scopeFactorOf, scopeVarOf,
      finToScopeIncidence, edges]
  have hinj_edge : Function.Injective edge := fun i₁ i₂ heq =>
    (bijective_finToScopeIncidence n' augScopes).1 <|
      Sigma.subtype_ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have hb_edge : ∀ e : Fin edges.length,
      #{e' : Fin edges.length | (edge e').2 = (edge e).2} ≤ b := fun e =>
    (Finset.card_le_card_of_injOn (fun e' => (edge e').1)
      (fun e' he' => by
        rw [mem_coe, mem_filter] at he'
        exact mem_filter.mpr ⟨mem_univ _, by
          rw [← he'.2]
          exact (finToScopeIncidence n' augScopes e').2.property⟩)
      (fun e₁ he₁ e₂ he₂ hf_eq => by
        rw [mem_coe, mem_filter] at he₁ he₂
        exact hinj_edge (Prod.ext hf_eq (he₁.2.trans he₂.2.symm)))).trans (hb (edge e).2)
  have hw_edge : ∀ e : Fin edges.length,
      #{e' : Fin edges.length | (edge e').1 = (edge e).1} ≤ w := fun e =>
    (Finset.card_le_card_of_injOn (fun e' => (edge e').2)
      (fun e' he' => by
        rw [mem_coe, mem_filter] at he'
        rw [← he'.2]
        exact (finToScopeIncidence n' augScopes e').2.property)
      (fun e₁ he₁ e₂ he₂ hv_eq => by
        rw [mem_coe, mem_filter] at he₁ he₂
        exact hinj_edge (Prod.ext (he₁.2.trans he₂.2.symm) hv_eq))).trans (hw (edge e).1)
  have hpow : (r ^ Q) ^ 2 = r ^ (2 * Q) := by rw [← pow_mul, mul_comm Q 2]
  have hinc' : 2 * (b + w) * ((r ^ Q) ^ 2) ^ 2 ≤ edges.length := by
    rwa [length_scopeIncidencesList, hpow]
  obtain ⟨hempty, hocc_inc, hocc_grp⟩ :=
    BalancedSchedules.constructBalancedSchedules_balanced hr hQ hn edge hb_edge hw_edge hbw
      hinc' hgrp
  have hwf := BalancedSchedules.wf_constructBalancedSchedules n' augScopes.length Q r (b + w) edges
  let a := BalancedSchedules.constructedVarSchedule hr n' augScopes.length Q (b + w) edges
  let d := BalancedSchedules.constructedFactorSchedule hr n' augScopes.length Q (b + w) edges
  have ha_eq : varAssignOfList hr n' Q scheds.1 = a := by
    funext v t
    apply Fin.ext
    have hv_lt : v.val < scheds.1.length := by
      rw [BalancedSchedules.length_fst_constructBalancedSchedules]
      exact v.isLt
    rw [val_varAssignOfList, normalizeVarSchedules, List.getD_map_range _ [] v.isLt]
    dsimp only [scheds]
    rw [getD_normalizeScheduleWord_eq_wordToSchedule hr (hwf.1 _ (List.getD_mem [] hv_lt)).2 t]
    simp only [a, BalancedSchedules.constructedVarSchedule]
  have hd_eq : factorAssignOfList hr n' Q augScopes scheds.2 = d := by
    funext f t
    apply Fin.ext
    by_cases hemp : scope f = ∅
    · have hno_e : ¬ ∃ e : Fin edges.length, (edge e).1 = f := by
        rintro ⟨e, rfl⟩
        have hmem : (edge e).2 ∈ scope (edge e).1 := (finToScopeIncidence n' augScopes e).2.property
        rw [hemp] at hmem
        exact notMem_empty _ hmem
      have hd0 : d f = fun _ => ⟨0, hr⟩ := by
        dsimp only [d]
        rw [← hedges_eq]
        exact hempty f hno_e
      rw [factorAssignOfList_of_empty hr n' Q augScopes _ hemp t, hd0]
    · have hf_lt : f.val < scheds.2.length := by
        rw [BalancedSchedules.length_snd_constructBalancedSchedules]
        exact f.isLt
      have hfalse : (canonicalScopeVars n' (augScopes.getD f.val [])).isEmpty = false :=
        Bool.eq_false_iff.mpr fun h => hemp ((canonicalScopeVars_isEmpty_iff n' augScopes f).mp h)
      rw [val_factorAssignOfList, normalizeScopeSchedules, List.getD_map_range _ [] f.isLt]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      dsimp only [scheds]
      rw [getD_normalizeScheduleWord_eq_wordToSchedule hr (hwf.2 _ (List.getD_mem [] hf_lt)).2 t]
      simp only [d, BalancedSchedules.constructedFactorSchedule]
  refine ⟨fun u => ?_, fun t g => ?_⟩
  · rw [ha_eq, hd_eq]
    have hcard_inc : Fintype.card (ScopeIncidence scope) = edges.length := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (scopeIncidenceEquivFin n' augScopes)
    have hocc_eq : occupancy (incidenceLabel (scopeVarOf scope) (scopeFactorOf scope) a d) u =
        occupancy (fun i : Fin edges.length => (a (edge i).2, d (edge i).1)) u :=
      Fintype.card_congr ((scopeIncidenceEquivFin n' augScopes).subtypeEquiv fun e => by
        simp only [edge, incidenceLabel, finToScopeIncidence_scopeIncidenceEquivFin])
    have hu := hocc_inc u
    rw [hedges_eq] at hu
    rwa [hcard_inc, hocc_eq, ← hpow]
  · rw [ha_eq]
    have hg := hocc_grp t g
    rwa [hedges_eq] at hg

/-- Under `checkBranchFeasible N₀_branch (n', eqs') = true`, the clamped schedule parameters in
`evalBoundedIncidenceBranch (prepareBranchEvalInput (n', eqs'))` equal the unclamped schedule
parameters, `buildReplacementDesignData` refines a concrete `ReplacementDesign` on
`withNeutralScopesList (eqs'.map equationVars) n'`, its measurement matrix has
`D.h * #(measurementIndices Q r A₀ R)` rows with `r * data.measurementMatrix.length ≤ n'`, and
`validDesignShape` returns `true`. -/
theorem exists_refines_prepare_of_feasible {N₀_branch n' : ℕ} {eqs' : List (List (List ℕ))}
    (hfeas : checkBranchFeasible N₀_branch (n', eqs') = true) :
    let inp := prepareBranchEvalInput (n', eqs')
    let augScopes := withNeutralScopesList (eqs'.map equationVars) n'
    let edges := scopeIncidencesList n' augScopes
    let scheds := BalancedSchedules.constructBalancedSchedules
      n' augScopes.length (min n' inp.numNodes) (min n' inp.numGroups)
      (inp.factorIncidence + inp.factorWidth) edges
    let data := buildReplacementDesignData
      n' (min n' ((min n' inp.numGroups) ^ (2 * min n' inp.numNodes))) (min n' inp.numNodes)
      (min n' inp.numGroups) (min (n' + 1) inp.intervalStart) (min n' inp.rowBound) augScopes
      scheds.1 scheds.2
    inp.numNodes ≤ n' ∧ inp.rowBound ≤ n' ∧ inp.numGroups ≤ n' ∧ inp.intervalStart ≤ n' + 1 ∧
      inp.numGroups ^ (2 * inp.numNodes) ≤ n' ∧
      validDesignShape n' (min n' inp.numGroups) eqs'.length data = true ∧
      ∃ D : ReplacementDesign (listScopeFamily n' augScopes) inp.numNodes inp.numGroups
          inp.intervalStart inp.rowBound (ReplacementParams.tauRat n'),
        data.Refines augScopes D ∧
        data.measurementMatrix.length =
          D.h * #(measurementIndices inp.numNodes inp.numGroups inp.intervalStart inp.rowBound) ∧
        inp.numGroups * data.measurementMatrix.length ≤ n' := by
  obtain ⟨_, _, _, hF⟩ := feasible_of_checkBranchFeasible hfeas
  dsimp only [prepareBranchEvalInput] at hF
  dsimp only [prepareBranchEvalInput, ParameterCheck.computeScheduleParams]
  set b := branchMaxFactorIncidence n' eqs'
  set w := branchMaxFactorWidth n' eqs'
  set M' := branchAugmentedIncidence n' eqs'
  set β := ParameterCheck.chooseBeta (Nat.clog 2 n') b w
  set r := ReplacementParams.numGroups n'
  set Q := ReplacementParams.numNodes n'
  set R := ReplacementParams.rowBound β n'
  set A₀ := ReplacementParams.intervalStart β n'
  have h1n : 1 ≤ n' := hF.one_le_n
  have hr1 : 1 ≤ r := by have := hF.two_le_numGroups; omega
  have hR1 : 1 ≤ R := hF.one_le_rowBound
  have hQ1 : 1 ≤ Q := by have := hF.rowBound_lt_numNodes; omega
  have hvb : 2 * Q * r ^ 2 ≤ n' := hF.var_balance
  obtain ⟨hQn, hRn, hrn, hA₀n, _, haux⟩ :
      Q ≤ n' ∧ R ≤ n' ∧ r ≤ n' ∧ A₀ ≤ n' + 1 ∧ A₀ + R ≤ Q + 1 ∧ r ^ (2 * Q) ≤ n' :=
    scheduleParams_bounds_of_feasible hF
  let augScopes := withNeutralScopesList (eqs'.map equationVars) n'
  have hsum_aug : (∑ f : Fin augScopes.length, #(listScopeFamily n' augScopes f)) = M' :=
    sum_card_listScopeFamily_augScopes n' eqs'
  have hb_aug :
      ∀ v : Fin n', #{f : Fin augScopes.length | v ∈ listScopeFamily n' augScopes f} ≤ b :=
    varIncidence_listScopeFamily_augScopes_le n' eqs'
  have hw_aug : ∀ f : Fin augScopes.length, #(listScopeFamily n' augScopes f) ≤ w :=
    card_listScopeFamily_augScopes_le n' eqs'
  have hb1 : 1 ≤ b := one_le_branchMaxFactorIncidence n' eqs'
  have hbw : 0 < b + w := by omega
  have hinc_aug : 2 * (b + w) * (r ^ (2 * Q)) ^ 2 ≤
      ∑ f : Fin augScopes.length, #(listScopeFamily n' augScopes f) := by
    rw [hsum_aug]
    exact hF.aux_balance
  have hM_le : (∑ f : Fin augScopes.length, #(listScopeFamily n' augScopes f)) ≤ b * n' := by
    rw [hsum_aug]
    exact branchAugmentedIncidence_le_mul n' eqs'
  have hI : ∀ a < R - 1, A₀ + a ≤ Q := fun a ha => hF.intervalStart_add_le_numNodes (by omega)
  have hτ : (0 : ℚ) ≤ ReplacementParams.tauRat n' := hF.tauRat_pos.le
  have htail : binomTailProb Q r A₀ R ≤ ReplacementParams.tauRat n' / ((r : ℚ) * (b : ℚ)) :=
    hF.binomTailProb_lt.le
  have hbal := balancedSchedule_construct_of_scopes augScopes h1n hr1 hQ1 hbw hb_aug hw_aug
    hinc_aug hvb
  let scheds := BalancedSchedules.constructBalancedSchedules
    n' augScopes.length Q r (b + w) (scopeIncidencesList n' augScopes)
  let D := constructedReplacementDesign augScopes scheds.1 scheds.2 hr1 hQ1 hb1 hτ hI hM_le
    htail hbal
  let data0 := buildReplacementDesignData n' (r ^ (2 * Q)) Q r A₀ R augScopes scheds.1 scheds.2
  have href : data0.Refines augScopes D :=
    buildReplacementDesignData_spec augScopes scheds.1 scheds.2 le_rfl hr1 hR1 hQ1 hb1 hτ hI
      htail hM_le hbal
  have hmeas_len : data0.measurementMatrix.length = D.h * #(measurementIndices Q r A₀ R) := by
    have hcopy : data0.copyCount = D.h := href.1
    dsimp only [data0, buildReplacementDesignData] at hcopy ⊢
    rw [CopyPlacement.length_pullbackMeasurementMatrix, hcopy,
      auxMeasurementRowsBounded_eq_auxMeasurementRows le_rfl,
      (isTableShape_auxMeasurementRows Q r A₀ R).1]
  have hrmeas_le : r * data0.measurementMatrix.length ≤ n' := by
    have hrat := D.total_measurement_rows_le
    have htau_n := mul_le_mul_of_nonneg_right hF.tauRat_le_half (Nat.cast_nonneg n')
    have hrat_le : ((r * (D.h * #(measurementIndices Q r A₀ R)) : ℕ) : ℚ) ≤ (n' : ℚ) := by
      linarith only [hrat, htau_n]
    rw [hmeas_len]
    exact_mod_cast hrat_le
  have hshape : validDesignShape n' r eqs'.length data0 = true := by
    unfold validDesignShape
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hrmeas_le.trans ((by omega : n' ≤ 4 * (n' + 1) * 1).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _))), ?_⟩
    intro gs hgs Vg hVg
    dsimp only [data0, buildReplacementDesignData] at hgs
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hgs
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hVg
    have hlen_vs : (normalizeVarSchedules n' Q r scheds.1).length = n' := by
      simp only [normalizeVarSchedules, List.length_map, List.length_range]
    have hlen_vg :
        (CopyPlacement.varGroupList (normalizeVarSchedules n' Q r scheds.1) t g).length ≤ n' := by
      unfold CopyPlacement.varGroupList
      exact List.length_filter_le _ _ |>.trans_eq (List.length_range.trans hlen_vs)
    omega
  simp only [Nat.min_eq_right hQn, Nat.min_eq_right hRn, Nat.min_eq_right hrn,
    Nat.min_eq_right hA₀n, Nat.min_eq_right haux]
  exact ⟨hQn, hRn, hrn, hA₀n, haux, hshape, D, href, hmeas_len, hrmeas_le⟩

end Stage1

/-! ### 2. Stage-2 Local Group Overrides, Measurement Fibers, and Jet Fold Equivalence -/

section Stage2Local

private theorem foldl_applyGroupBits_of_ne {n' v : ℕ} (Vg : List ℕ) (ug : List Bool)
    {l : List ℕ} (hl : ∀ j ∈ l, Vg.getD j n' ≠ v) (init : Bool) :
    l.foldl (fun cur j => if Vg.getD j n' == v then ug.getD j false else cur) init = init := by
  rw [List.foldl_ext _ (fun cur _ => cur) _ (fun _ j hj => by
    simp only [beq_false_of_ne (hl j hj), Bool.false_eq_true, ↓reduceIte]), List.foldl_fixed]

private theorem getD_applyGroupBits_mem {n' : ℕ} {Vg : List ℕ} (hnodup : Vg.Nodup)
    (hlt : ∀ w ∈ Vg, w < n') (ug base : List Bool) (j₀ : Fin Vg.length) :
    (applyGroupBits n' Vg ug base).getD Vg[j₀] false = ug.getD j₀.val false := by
  have hv_lt : Vg[j₀] < n' := hlt Vg[j₀] (List.getElem_mem j₀.isLt)
  have hsplit : List.range Vg.length =
      List.range j₀.val ++ [j₀.val] ++
        (List.range (Vg.length - (j₀.val + 1))).map (j₀.val + 1 + ·) := by
    conv_lhs => rw [show Vg.length = j₀.val + 1 + (Vg.length - (j₀.val + 1)) by omega]
    rw [List.range_add, List.range_succ]
  rw [applyGroupBits, List.getD_map_range _ false hv_lt, hsplit, List.foldl_append,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem Vg n' j₀.isLt]
  simp only [Fin.getElem_fin, beq_self_eq_true, ↓reduceIte]
  refine foldl_applyGroupBits_of_ne Vg ug (fun k hk => ?_) _
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
  rw [List.mem_range] at hd
  rw [List.getD_eq_getElem Vg n' (by omega)]
  exact fun heq => absurd ((hnodup.getElem_inj_iff).mp heq) (by omega)

private theorem getD_applyGroupBits_not_mem {n' v : ℕ} {Vg : List ℕ} (hv_lt : v < n')
    (hnot : v ∉ Vg) (ug base : List Bool) :
    (applyGroupBits n' Vg ug base).getD v false = base.getD v false := by
  rw [applyGroupBits, List.getD_map_range _ false hv_lt]
  refine foldl_applyGroupBits_of_ne Vg ug (fun j hj => ?_) _
  exact fun heq => hnot (heq ▸ List.getD_mem n' (List.mem_range.mp hj))

/-- Bijection between list positions in a variable-group list `Vg` and the fiber
`{v : Fin n' // varAssign v = g}` it enumerates. -/
noncomputable def groupIdxEquiv {n' r : ℕ} {Vg : List ℕ}
    {varAssign : Fin n' → Fin r} {g : Fin r}
    (hVg : Vg.Nodup ∧ (∀ w ∈ Vg, w < n') ∧ ∀ v : Fin n', v.val ∈ Vg ↔ varAssign v = g) :
    Fin Vg.length ≃ {v : Fin n' // varAssign v = g} :=
  let ⟨hnodup, hlt, hmem⟩ := hVg
  Equiv.ofBijective
    (fun j => ⟨⟨Vg[j], hlt _ (List.getElem_mem j.isLt)⟩, (hmem _).mp (List.getElem_mem j.isLt)⟩)
    ⟨fun j₁ j₂ heq => Fin.ext ((hnodup.getElem_inj_iff (hi := j₁.isLt) (hj := j₂.isLt)).mp
        (congrArg (fun x => x.val.val) heq)),
     fun ⟨v, hv⟩ => by
       obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((hmem v).mpr hv)
       exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext hj_eq)⟩⟩

/-- The underlying variable index of `groupIdxEquiv hVg j` is `⟨Vg[j], _⟩ : Fin n'`. -/
theorem val_groupIdxEquiv {n' r : ℕ} {Vg : List ℕ}
    {varAssign : Fin n' → Fin r} {g : Fin r}
    (hVg : Vg.Nodup ∧ (∀ w ∈ Vg, w < n') ∧ ∀ v : Fin n', v.val ∈ Vg ↔ varAssign v = g)
    (j : Fin Vg.length) :
    (groupIdxEquiv hVg j).val = ⟨Vg[j], hVg.right.left _ (List.getElem_mem j.isLt)⟩ := by
  rw [groupIdxEquiv]
  rfl

/-- Equivalence between per-group local bitstrings indexed by `vGroups_t` and global assignments
`Fin n' → Bool`. -/
noncomputable def localBitsEquiv {n' r : ℕ} {vGroups_t : List (List ℕ)}
    {varAssign : Fin n' → Fin r}
    (hVG : ∀ g : Fin r, (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ varAssign v = g) :
    (∀ g : Fin r, BitString (vGroups_t.getD g.val []).length) ≃ (Fin n' → Bool) :=
  (Equiv.piCongrRight fun g => Equiv.arrowCongr (groupIdxEquiv (hVG g)) (Equiv.refl Bool)).trans
    (Cslib.ReplacementCounting.piGroupEquiv varAssign)

/-- Coordinate evaluation of `localBitsEquiv hVG u` at a variable `v : Fin n'`. -/
theorem localBitsEquiv_apply {n' r : ℕ} {vGroups_t : List (List ℕ)}
    {varAssign : Fin n' → Fin r}
    (hVG : ∀ g : Fin r, (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ varAssign v = g)
    (u : ∀ g : Fin r, BitString (vGroups_t.getD g.val []).length) (v : Fin n') :
    localBitsEquiv hVG u v =
      u (varAssign v) ((groupIdxEquiv (hVG (varAssign v))).symm ⟨v, rfl⟩) :=
  Cslib.ReplacementCounting.piGroupEquiv_apply_of_eq varAssign _ rfl

private theorem getD_buildBaseAssignment {n' r : ℕ} {vGroups_t : List (List ℕ)}
    {varAssign : Fin n' → Fin r}
    (hVG : ∀ g : Fin r, (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ varAssign v = g)
    (rep : ∀ g : Fin r, BitString (vGroups_t.getD g.val []).length) {reps : List (List Bool)}
    (hreps : ∀ g : Fin r, reps.getD g.val [] = List.ofFn (rep g)) (v : Fin n') :
    (buildBaseAssignment n' r vGroups_t reps).getD v.val false = localBitsEquiv hVG rep v := by
  let g₀ := varAssign v
  let j₀ := (groupIdxEquiv (hVG g₀)).symm ⟨v, rfl⟩
  have hj₀_val : (vGroups_t.getD g₀.val [])[j₀] = v.val :=
    congrArg (fun x => (x.val : ℕ)) ((groupIdxEquiv (hVG g₀)).apply_symm_apply ⟨v, rfl⟩)
  rw [localBitsEquiv_apply hVG rep v, buildBaseAssignment]
  suffices ∀ k ≤ r,
      ((List.range k).foldl
        (fun acc g => applyGroupBits n' (vGroups_t.getD g []) (reps.getD g []) acc)
        (List.replicate n' false)).getD v.val false =
      if g₀.val < k then rep g₀ j₀ else false by
    simpa only [g₀.isLt, ↓reduceIte] using this r le_rfl
  intro k hk
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte]
    rw [List.getD_eq_getElem _ false (by simp only [List.length_replicate]; exact v.isLt),
      List.getElem_replicate]
  | succ k ih =>
    have hk_lt : k < r := by omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hkg : k = g₀.val
    · subst hkg
      rw [← hj₀_val, getD_applyGroupBits_mem (hVG g₀).1 (hVG g₀).2.1, hreps g₀]
      simp only [Nat.lt_succ_self, ↓reduceIte]
      rw [List.getD_eq_getElem _ false (by simp only [List.length_ofFn]; exact j₀.isLt),
        List.getElem_ofFn]
    · have hne : varAssign v ≠ ⟨k, hk_lt⟩ := fun heq => hkg (congrArg Fin.val heq).symm
      have hnot : v.val ∉ vGroups_t.getD k [] := fun hm => hne (((hVG ⟨k, hk_lt⟩).2.2 v).mp hm)
      rw [getD_applyGroupBits_not_mem v.isLt hnot, ih (by omega)]
      have hiff : (g₀.val < k + 1) ↔ (g₀.val < k) := by omega
      simp only [hiff]

/-- Overriding group `g` of `buildBaseAssignment` with local bits `ug` matches
`localBitsEquiv hVG (Function.update rep g ug)` at every coordinate `v : Fin n'`. -/
theorem getD_applyGroupBits_buildBaseAssignment {n' r : ℕ} {vGroups_t : List (List ℕ)}
    {varAssign : Fin n' → Fin r}
    (hVG : ∀ g : Fin r, (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ varAssign v = g)
    (rep : ∀ g : Fin r, BitString (vGroups_t.getD g.val []).length) {reps : List (List Bool)}
    (hreps : ∀ g : Fin r, reps.getD g.val [] = List.ofFn (rep g))
    (g : Fin r) (ug : BitString (vGroups_t.getD g.val []).length) (v : Fin n') :
    (applyGroupBits n' (vGroups_t.getD g.val []) (List.ofFn ug)
      (buildBaseAssignment n' r vGroups_t reps)).getD v.val false =
      localBitsEquiv hVG (Function.update rep g ug) v := by
  rw [localBitsEquiv_apply hVG]
  by_cases hvg : varAssign v = g
  · subst hvg
    let j₀ := (groupIdxEquiv (hVG (varAssign v))).symm ⟨v, rfl⟩
    have hj₀_val : (vGroups_t.getD (varAssign v).val [])[j₀] = v.val :=
      congrArg (fun x => (x.val : ℕ))
        ((groupIdxEquiv (hVG (varAssign v))).apply_symm_apply ⟨v, rfl⟩)
    rw [← hj₀_val, getD_applyGroupBits_mem (hVG _).1 (hVG _).2.1, Function.update_self,
      List.getD_eq_getElem _ false (by simp only [List.length_ofFn]; exact j₀.isLt),
      List.getElem_ofFn]
  · have hnot : v.val ∉ vGroups_t.getD g.val [] := fun hm => hvg (((hVG g).2.2 v).mp hm)
    rw [getD_applyGroupBits_not_mem v.isLt hnot, getD_buildBaseAssignment hVG rep hreps v,
      localBitsEquiv_apply hVG, Function.update_of_ne hvg]

/-- `checkRestrictedGroup` accepts `List.ofFn ug` iff every position `j` whose variable lies in
`supportOfList n' indE` has `ug j = true`. -/
theorem checkRestrictedGroup_ofFn_iff {n' : ℕ} (indE : List Bool) {Vg : List ℕ}
    (hlt : ∀ w ∈ Vg, w < n') (ug : BitString Vg.length) :
    checkRestrictedGroup n' indE Vg (List.ofFn ug) = true ↔
      ∀ j : Fin Vg.length,
        (⟨Vg[j], hlt _ (List.getElem_mem j.isLt)⟩ : Fin n') ∈ supportOfList n' indE →
          ug j = true := by
  simp only [checkRestrictedGroup, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', mem_supportOfList]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · rcases h j.val j.isLt with hfalse | htrue
    · rw [List.getD_eq_getElem Vg n' j.isLt, ← Fin.getElem_fin, hj] at hfalse
      cases hfalse
    · rwa [List.getD_eq_getElem (List.ofFn ug) false
          (by simp only [List.length_ofFn]; exact j.isLt),
        List.getElem_ofFn] at htrue
  · rw [List.getD_eq_getElem Vg n' hj,
      List.getD_eq_getElem (List.ofFn ug) false (by simp only [List.length_ofFn]; exact hj),
      List.getElem_ofFn]
    by_cases he : indE.getD Vg[j] false = true
    · exact Or.inr (h ⟨j, hj⟩ he)
    · exact Or.inl (Bool.eq_false_iff.mpr he)

end Stage2Local

end

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
