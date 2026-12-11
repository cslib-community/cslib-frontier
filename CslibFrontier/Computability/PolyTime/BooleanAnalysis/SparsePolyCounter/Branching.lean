/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter.Core
public import CslibFrontier.Computability.Complexity.FineGrained.ReplacementScheduleDesign
public import CslibFrontier.Foundations.BooleanAnalysis.SparseReplacementDesign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Branching invariants, replacement-design bridge, and poly-time checkers for `SparsePolyCounter`

Connects the executable checkers and counters of `SparsePolyCounter.Core` to the Section 4
`ReplacementDesign` bridge, establishes `ComputableInPolyTime` certificates for all checkers and
schedule builders, and proves heavy-branching invariants of §5.5 (*Proof of Theorem 2.2*,
pp. 38–39) of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH].

This module stays independent of `GreedyParityContext`, which is isolated in the top-level
`SparsePolyCounter` umbrella.

## Main definitions

* `branchNeutralScope`: unencoded neutral-augmented scope family on `Fin eqs'.length ⊕ Fin n'`.

## Main results

* `sum_card_branchNeutralScope`, `varIncidence_branchNeutralScope_le`,
  `card_branchNeutralScope_le`, `exists_replacementDesign_of_checkBranchFeasible`,
  `emod_ediv_design_eq_rootCount_of_checkBranchFeasible`: neutral-scope bounds, `ReplacementDesign`
  bridge, and cleared parity-quotient exactness.
* `computableInPolyTime_checkVarsLt`, `computableInPolyTime_checkCanonicalSystem`,
  `computableInPolyTime_scopeWidthOn`, `computableInPolyTime_sysMaxDegree`,
  `computableInPolyTime_branchMaxFactorIncidence`, `computableInPolyTime_branchMaxFactorWidth`,
  `computableInPolyTime_branchAugmentedIncidence`, `computableInPolyTime_prepareBranchEvalInput`,
  `computableInPolyTime_checkBranchFeasible`, `computableInPolyTime_checkTopFeasible`,
  `computableInPolyTime_toBranchInput`, `computableInPolyTime_mkPaperSparseInput`:
  `ComputableInPolyTime` certificates for checkers, schedule builders, and guards.
* `length_heavyVarList_le_div_of_incidence`, `checkTopFeasible_mkPaperSparseInput_of_le`,
  `reduced_branch_invariants`, `clog_pow_le_clog_pow_two_mul`: heavy-branching invariants.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39).
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Cslib.LinearAlgebra
open Turing.MultiTapeTM

public section

/-! ### 1. Branch Scope Invariants and `ReplacementDesign` Bridge -/

/-- Neutral-augmented scope family on `Fin eqs'.length ⊕ Fin n'` associated to `(n', eqs')`. -/
def branchNeutralScope (n' : ℕ) (eqs' : List (List (List ℕ))) :
    Fin eqs'.length ⊕ Fin n' → Finset (Fin n') :=
  withNeutralScope fun i => equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i])

private theorem varIncidence_toFinsetEquation_eq_varDegree (n' : ℕ) (eqs' : List (List (List ℕ)))
    (v : Fin n') :
    varIncidence (univ : Finset (Fin eqs'.length))
      (fun i : Fin eqs'.length => equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i])) v =
      varDegree (v : ℕ) eqs' := by
  simp only [varIncidence, varDegree, List.countP_eq_card_filter_getElem,
    decide_eq_true_eq, HeavyBranchFold.mem_equationScope_toFinsetEquation, List.any_eq_true,
    mem_equationVars]

/-- The total incidence of `branchNeutralScope n' eqs'` equals `branchAugmentedIncidence`. -/
theorem sum_card_branchNeutralScope (n' : ℕ) (eqs' : List (List (List ℕ))) :
    (∑ f : Fin eqs'.length ⊕ Fin n', #(branchNeutralScope n' eqs' f)) =
      branchAugmentedIncidence n' eqs' := by
  change totalIncidence (univ : Finset (Fin eqs'.length ⊕ Fin n')) (branchNeutralScope n' eqs') = _
  rw [← withNeutralFactors_univ, branchNeutralScope, totalIncidence_withNeutralFactors,
    Fintype.card_fin, branchAugmentedIncidence]
  congr 1
  rw [totalIncidence, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun i _ => card_equationScope_toFinsetEquation n' eqs'[i]

/-- Each variable lies in at most `branchMaxFactorIncidence n' eqs'` scopes of
`branchNeutralScope n' eqs'`. -/
theorem varIncidence_branchNeutralScope_le (n' : ℕ) (eqs' : List (List (List ℕ))) (v : Fin n') :
    #{f : Fin eqs'.length ⊕ Fin n' | v ∈ branchNeutralScope n' eqs' f} ≤
      branchMaxFactorIncidence n' eqs' := by
  change varIncidence (univ : Finset (Fin eqs'.length ⊕ Fin n'))
      (branchNeutralScope n' eqs') v ≤ _
  rw [← withNeutralFactors_univ, branchNeutralScope, varIncidence_withNeutralFactors,
    varIncidence_toFinsetEquation_eq_varDegree, branchMaxFactorIncidence]
  exact Nat.succ_le_succ (List.le_max_of_mem (l := 0 :: (List.range n').map (varDegree · eqs'))
    (List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.mem_range.mpr v.isLt))))

/-- Every factor in `branchNeutralScope n' eqs'` has scope width at most
`branchMaxFactorWidth n' eqs'`. -/
theorem card_branchNeutralScope_le (n' : ℕ) (eqs' : List (List (List ℕ)))
    (f : Fin eqs'.length ⊕ Fin n') :
    #(branchNeutralScope n' eqs' f) ≤ branchMaxFactorWidth n' eqs' :=
  card_withNeutralScope_le (one_le_branchMaxFactorWidth n' eqs')
    (fun i : Fin eqs'.length => (card_equationScope_toFinsetEquation n' eqs'[i]).trans_le
      (List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem i.isLt)))))
    f

/-- Passing `checkBranchFeasible` yields a Section 4 `ReplacementDesign` on `branchNeutralScope`. -/
theorem exists_replacementDesign_of_checkBranchFeasible {N₀_branch n' : ℕ}
    {eqs' : List (List (List ℕ))} (h : checkBranchFeasible N₀_branch (n', eqs') = true) :
    let inp := prepareBranchEvalInput (n', eqs')
    Nonempty (ReplacementDesign (branchNeutralScope n' eqs') inp.numNodes inp.numGroups
      inp.intervalStart inp.rowBound (ReplacementParams.tauRat n')) := by
  have hF := (feasible_of_checkBranchFeasible h).2.2.2
  dsimp only [prepareBranchEvalInput] at hF
  rw [← sum_card_branchNeutralScope] at hF
  exact ReplacementParams.Feasible.exists_replacementDesign (branchNeutralScope n' eqs') hF
    (one_le_branchMaxFactorIncidence n' eqs')
    (varIncidence_branchNeutralScope_le n' eqs') (card_branchNeutralScope_le n' eqs')

/-- **Proposition 5.3 / §5.4–5.5 semantic bridge**: when `checkBranchFeasible` holds, `n' < ℓ`,
and `D` is any `ReplacementDesign` at `prepareBranchEvalInput (n', eqs')`, the cleared integer
truncated parity quotient modulo `2 ^ ℓ` equals `rootCount n' eqs'`. -/
theorem emod_ediv_design_eq_rootCount_of_checkBranchFeasible {N₀_branch n' ℓ : ℕ}
    {eqs' : List (List (List ℕ))} (h : checkBranchFeasible N₀_branch (n', eqs') = true)
    (hℓ : n' < ℓ) (D :
      let inp := prepareBranchEvalInput (n', eqs')
      ReplacementDesign (branchNeutralScope n' eqs')
        inp.numNodes inp.numGroups inp.intervalStart inp.rowBound (ReplacementParams.tauRat n')) :
    let inp := prepareBranchEvalInput (n', eqs')
    let P := fun i : Fin eqs'.length => HeavyBranchFold.toFinsetEquation n' eqs'[i]
    ((univariateClearedParityTruncatedSum univ P (commonDenom inp.numNodes inp.rowBound : ℤ)
        inp.maxDegree ℓ (designReplacementScaledIntMap D Sum.inl)).eval 0 /
      clearedProductDenom (commonDenom inp.numNodes inp.rowBound : ℤ) inp.maxDegree ℓ
        eqs'.length) % ((2 : ℤ) ^ ℓ) = (HeavyBranchFold.rootCount n' eqs' : ℤ) := by
  obtain ⟨_, hcan, hvars, _⟩ := feasible_of_checkBranchFeasible h
  have hk : ∀ i ∈ (univ : Finset (Fin eqs'.length)),
      ∀ M ∈ HeavyBranchFold.toFinsetEquation n' eqs'[i], #M ≤ sysMaxDegree eqs' := by
    intro i _ M hM
    exact HeavyBranchFold.card_le_of_mem_toFinsetEquation
      (fun _ hm => length_mem_le_sysMaxDegree (List.getElem_mem i.isLt) hm) hM
  have hrec := emod_ediv_eval_zero_clearedParityTruncatedSum_design_eq_commonZeroCount D Sum.inl
    univ (fun i : Fin eqs'.length => HeavyBranchFold.toFinsetEquation n' eqs'[i]) hℓ hk
  simp only [card_univ, Fintype.card_fin] at hrec
  rwa [HeavyBranchFold.rootCount_eq_commonZeroCount hcan hvars]

/-! ### 2. Polynomial-Time Certificates for Checkers and Schedule Builders -/

section PolyTimeHelpers

open ComputableInPolyTime

/-- `checkVarsLt` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkVarsLt :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => checkVarsLt p.1 p.2)
      (encProd encUnary encSparseSystem) encBool := by
  realize_ppt [checkVarsLt]

attribute [local fun_prop] binary_max'
  ParameterCheck.computableInPolyTime_computeScheduleParams_apply
  ParameterCheck.computableInPolyTime_checkScheduleFeasible_apply

@[local fun_prop]
private theorem computableInPolyTime_checkCanonicalMonomial :
    ComputableInPolyTime checkCanonicalMonomial (encList encNat) encBool := by
  polytime [checkCanonicalMonomial]

@[local fun_prop]
private theorem computableInPolyTime_checkCanonicalEquation :
    ComputableInPolyTime checkCanonicalEquation (encList (encList encNat)) encBool := by
  realize_ppt [checkCanonicalEquation]

/-- `checkCanonicalSystem` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkCanonicalSystem :
    ComputableInPolyTime checkCanonicalSystem encSparseSystem encBool := by
  realize_ppt [checkCanonicalSystem]

/-- `scopeWidthOn` is computable in polynomial time (returning a unary count). -/
@[fun_prop]
theorem computableInPolyTime_scopeWidthOn :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => scopeWidthOn p.1 p.2)
      (encProd encUnary encSparseEquation) encUnary := by
  realize_ppt [scopeWidthOn]

/-- `sysMaxDegree` is computable in polynomial time (returning a unary degree bound). -/
@[fun_prop]
theorem computableInPolyTime_sysMaxDegree :
    ComputableInPolyTime sysMaxDegree encSparseSystem encUnary :=
  (unary_foldl_max 0).comp' ((map (length_list encNat)).comp' (flatten (encList encNat)))

/-- `branchMaxFactorIncidence` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_branchMaxFactorIncidence :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => branchMaxFactorIncidence p.1 p.2)
      (encProd encUnary encSparseSystem) encNat := by
  have := unary_foldl_max 0
  realize_ppt [branchMaxFactorIncidence]

/-- `branchMaxFactorWidth` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_branchMaxFactorWidth :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => branchMaxFactorWidth p.1 p.2)
      (encProd encUnary encSparseSystem) encNat := by
  have := unary_foldl_max 1
  realize_ppt [branchMaxFactorWidth]

/-- `branchAugmentedIncidence` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_branchAugmentedIncidence :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => branchAugmentedIncidence p.1 p.2)
      (encProd encUnary encSparseSystem) encNat := by
  realize_ppt [branchAugmentedIncidence]

/-- `prepareBranchEvalInput` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_prepareBranchEvalInput :
    ComputableInPolyTime prepareBranchEvalInput
      (encProd encUnary encSparseSystem) encBranchEvalInput := by
  polytime [prepareBranchEvalInput]

/-- `checkBranchFeasible N₀_branch` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkBranchFeasible (N₀_branch : ℕ) :
    ComputableInPolyTime (checkBranchFeasible N₀_branch)
      (encProd encUnary encSparseSystem) encBool := by
  polytime [checkBranchFeasible]

/-- `checkTopFeasible N₀_top` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkTopFeasible (N₀_top : ℕ) :
    ComputableInPolyTime (checkTopFeasible N₀_top) encSparseSystemInput encBool := by
  realize_ppt [checkTopFeasible]

/-- `toBranchInput` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toBranchInput :
    ComputableInPolyTime toBranchInput encSparseSystemInput HeavyBranchFold.encBranchInput := by
  open scoped HeavyBranchFold in fun_prop [toBranchInput]

/-- `mkPaperSparseInput` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mkPaperSparseInput :
    ComputableInPolyTime (fun (((n, k_deg), eqs) : (ℕ × ℕ) × List (List (List ℕ))) =>
        mkPaperSparseInput n k_deg eqs)
      (encProd (encProd encUnary encUnary) encSparseSystem) encSparseSystemInput := by
  polytime [mkPaperSparseInput]

end PolyTimeHelpers

/-! ### 3. Heavy-Branching Invariants (§5.5, pp. 38–39) -/

/-- Markov heavy-variable bound (§5.5, p. 38): `M_eqs * s_div ≤ b₀ * n → |S| ≤ n / s_div`. -/
theorem length_heavyVarList_le_div_of_incidence {n b₀ s_div : ℕ} {eqs : List (List (List ℕ))}
    (hb₀ : 1 ≤ b₀) (hs : 1 ≤ s_div) (hvars : ∀ eq ∈ eqs, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hM : (eqs.map (scopeWidthOn n)).sum * s_div ≤ b₀ * n) :
    (HeavyBranchFold.heavyVarList n b₀ eqs).length ≤ n / s_div := by
  have heq_sum : (eqs.map fun eq => (equationVars eq).length) = eqs.map (scopeWidthOn n) :=
    List.map_congr_left fun eq heq => (scopeWidthOn_eq_length_equationVars (hvars eq heq)).symm
  have hdiv := HeavyBranchFold.length_heavyVarList_le_div n eqs hb₀
  rw [heq_sum] at hdiv
  refine hdiv.trans ((Nat.le_div_iff_mul_le hs).mpr (Nat.le_of_mul_le_mul_right ?_ hb₀))
  have hqb : (eqs.map (scopeWidthOn n)).sum / b₀ * b₀ ≤ (eqs.map (scopeWidthOn n)).sum :=
    Nat.div_mul_le_self _ _
  calc ((eqs.map (scopeWidthOn n)).sum / b₀ * s_div) * b₀
      = ((eqs.map (scopeWidthOn n)).sum / b₀ * b₀) * s_div := by ring
    _ ≤ (eqs.map (scopeWidthOn n)).sum * s_div := Nat.mul_le_mul_right s_div hqb
    _ ≤ n * b₀ := hM.trans_eq (Nat.mul_comm b₀ n)

/-- `checkTopFeasible N₀_top (mkPaperSparseInput n k_deg eqs)` holds for canonical `< n` systems. -/
theorem checkTopFeasible_mkPaperSparseInput_of_le {N₀_top n k_deg : ℕ}
    {eqs : List (List (List ℕ))} (hn : max N₀_top 2 ≤ n)
    (hcan : ∀ eq ∈ eqs, IsCanonicalEquation eq) (hvars : ∀ eq ∈ eqs, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hdeg : ∀ eq ∈ eqs, ∀ m ∈ eq, m.length ≤ k_deg) :
    checkTopFeasible N₀_top (mkPaperSparseInput n k_deg eqs) = true := by
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlam_nz : ¬Nat.clog 2 n = 0 := by
    have := Nat.clog_pos Nat.one_lt_two (by omega : 1 < n)
    omega
  set M := branchAugmentedIncidence n eqs
  set s := max 1 (ParameterCheck.heavyIncidenceCutoff 1 n)
  set b₀ := max 1 (ParameterCheck.heavyIncidenceCutoff M n)
  have hs_eq : s = (Nat.clog 2 n - 1).sqrt + 1 := by
    have hc : ParameterCheck.heavyIncidenceCutoff 1 n = (Nat.clog 2 n - 1).sqrt + 1 := by
      unfold ParameterCheck.heavyIncidenceCutoff
      simp only [hlam_nz, ↓reduceIte]
      rw [show 1 + n - 1 = n by omega, Nat.div_self (by omega : 0 < n), one_mul]
    dsimp only [s]
    rw [hc]
    omega
  have hM_le : M ≤ ((M + n - 1) / n) * n := by
    have := Nat.div_add_mod (M + n - 1) n
    have := Nat.mod_lt (M + n - 1) (by omega : 0 < n)
    rw [Nat.mul_comm]
    omega
  have hb₀_ge : ((M + n - 1) / n) * s ≤ b₀ := by
    refine le_trans ?_ (le_max_right 1 (ParameterCheck.heavyIncidenceCutoff M n))
    unfold ParameterCheck.heavyIncidenceCutoff
    simp only [hlam_nz, ↓reduceIte, ← hs_eq, le_rfl]
  have hinc : (eqs.map (scopeWidthOn n)).sum * s ≤ b₀ * n :=
    calc (eqs.map (scopeWidthOn n)).sum * s ≤ M * s := Nat.mul_le_mul_right s (Nat.le_add_right _ _)
      _ ≤ (((M + n - 1) / n) * n) * s := Nat.mul_le_mul_right s hM_le
      _ = (((M + n - 1) / n) * s) * n := by ring
      _ ≤ b₀ * n := Nat.mul_le_mul_right n hb₀_ge
  exact checkTopFeasible_eq_true_iff.mpr
    ⟨le_trans (le_max_left _ _) hn, le_max_left _ _, hvars, hcan, hdeg,
      length_heavyVarList_le_div_of_incidence (le_max_left _ _) (le_max_left _ _) hvars hinc⟩

/-- Invariants of `.reduced n' sys'` branches (`n ≤ 2 * n'`, canonical `< n'`, `b ≤ b₀ + 1`). -/
theorem reduced_branch_invariants {N₀_top : ℕ} {inp : SparseSystemInput} {vals : List Bool}
    {n' : ℕ} {sys' : List (List (List ℕ))} (htop : checkTopFeasible N₀_top inp = true)
    (hs2 : 2 ≤ inp.params.branchDiv)
    (hred :
      HeavyBranchFold.prepareBranch inp.numVars
        (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations)
        vals inp.equations = .reduced n' sys') :
    n' = inp.numVars -
        (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations).length ∧
      inp.numVars ≤ 2 * n' ∧ (∀ eq' ∈ sys', IsCanonicalEquation eq') ∧
      (∀ eq' ∈ sys', ∀ m' ∈ eq', ∀ v' ∈ m', v' < n') ∧
      (∀ eq' ∈ sys', ∀ m' ∈ eq', m'.length ≤ inp.params.degreeCap) ∧
      branchMaxFactorIncidence n' sys' ≤ inp.params.heavyThreshold + 1 ∧
      branchMaxFactorWidth n' sys' ≤ branchMaxFactorWidth inp.numVars inp.equations := by
  obtain ⟨_, _, hvars, hcan, hdeg, hS_le⟩ := checkTopFeasible_eq_true_iff.mp htop
  have hS_nd :=
    HeavyBranchFold.nodup_heavyVarList inp.numVars inp.params.heavyThreshold inp.equations
  have hSn : ∀ s ∈ HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations,
      s < inp.numVars :=
    fun _ hs => HeavyBranchFold.lt_of_mem_heavyVarList hs
  obtain ⟨hn'_eq, _, _, _, hcan', hvars'⟩ :=
    HeavyBranchFold.prepareBranch_reduced_canonical hS_nd hSn hcan hvars hred
  have hS_half := hS_le.trans (Nat.div_le_div_left hs2 (by omega))
  have hvd' := HeavyBranchFold.prepareBranch_reduced_varDegree_le hS_nd hSn
    (fun u hun huS => HeavyBranchFold.varDegree_le_of_not_mem_heavyVarList hun huS) hred
  have hb' : branchMaxFactorIncidence n' sys' ≤ inp.params.heavyThreshold + 1 := by
    refine Nat.succ_le_succ ((List.max_le_iff (l := _ :: _) (by simp)).mpr ?_)
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hvd' v (List.mem_range.mp hv)
  have hw' : branchMaxFactorWidth n' sys' ≤ branchMaxFactorWidth inp.numVars inp.equations := by
    refine (List.max_le_iff (l := _ :: _) (by simp)).mpr ?_
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨one_le_branchMaxFactorWidth inp.numVars inp.equations, fun x hx => ?_⟩
    obtain ⟨eq', heq', rfl⟩ := List.mem_map.mp hx
    obtain ⟨eq₀, heq₀, _, hsc⟩ := (HeavyBranchFold.prepareBranch_reduced_length_le hred).2 eq' heq'
    rw [scopeWidthOn_eq_length_equationVars (hvars' eq' heq')]
    exact (hsc.trans_eq (scopeWidthOn_eq_length_equationVars (hvars eq₀ heq₀)).symm).trans
      (List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem heq₀)))
  exact ⟨hn'_eq, by omega, hcan', hvars',
    HeavyBranchFold.prepareBranch_reduced_degree_le hdeg hred, hb', hw'⟩

/-- Polylogarithmic transfer (§5.5): `(clog 2 n) ^ α ≤ (clog 2 n') ^ (2 * α)` for `n ≤ 2 * n'`. -/
theorem clog_pow_le_clog_pow_two_mul {n n' : ℕ} (hn' : 4 ≤ n') (hn : n ≤ 2 * n') (α : ℕ) :
    Nat.clog 2 n ^ α ≤ Nat.clog 2 n' ^ (2 * α) := by
  set L' := Nat.clog 2 n'
  have hL'2 : 2 ≤ L' := (show 2 = Nat.clog 2 (2 ^ 2) from
    (Nat.clog_pow 2 2 Nat.one_lt_two).symm).trans_le (Nat.clog_mono_right 2 (by omega))
  have hn_pow : n ≤ 2 ^ (L' + 1) :=
    (hn.trans (Nat.mul_le_mul_left 2 (Nat.le_pow_clog Nat.one_lt_two n'))).trans_eq (by ring)
  have hclog_le : Nat.clog 2 n ≤ L' ^ 2 := by
    have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hn_pow
    have := Nat.mul_le_mul_right L' hL'2
    rw [sq]
    omega
  exact (Nat.pow_le_pow_left hclog_le α).trans_eq (Nat.pow_mul L' 2 α).symm

end

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
