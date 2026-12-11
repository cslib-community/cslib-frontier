/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.ExhaustiveCountFallback
public import CslibFrontier.Computability.GenericRAM.Native.HeavyBranchFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.FineGrained.ParameterCheck
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Core definitions and checkers for the heavy-branched sparse `𝔽₂` polynomial-system counter

Core executable checkers, neutral-augmented scope metrics, input record structures with native
`enc_structure` wire layouts, branch preparation, feasibility guards, and the top-level
`countSparsePolySystem` counter of §5.5 (*Proof of Theorem 2.2*, pp. 38–39) of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH].

This module is intentionally decoupled from `SparseReplacementDesign` and `GreedyParityContext` so
lightweight callers (including the Lemma D.2 tensor-network track) can reuse
`countSystemExhaustive_eq_rootCount` and the canonicality/scope API without pulling in the full
replacement-design or parity-context build chains.

## Main definitions

* `checkVarsLt`, `checkCanonicalMonomial`, `checkCanonicalEquation`, `checkCanonicalSystem`,
  `scopeWidthOn`, `sysMaxDegree`, `branchMaxFactorIncidence`, `branchMaxFactorWidth`,
  `branchAugmentedIncidence`: canonicality checkers and neutral-augmented scope metrics.
* `BranchEvalDims`, `BranchEvalIncidence`, `BranchEvalDesign`, `BranchEvalInput`,
  `encBranchEvalInput`, `prepareBranchEvalInput`, `checkBranchFeasible`, `guardedBranchSolver`:
  Proposition 5.3 branch bundle, exact guard, and fallback-guarded branch solver.
* `SparseBranchParams`, `SparseSystemInput`, `encSparseSystemInput`, `mkPaperSparseInput`,
  `checkTopFeasible`, `toBranchInput`, `countSparsePolySystem`: top-level §5.5 heavy-branched
  counter input bundle and executable counter.

## Main results

* `checkVarsLt_eq_true_iff`, `checkCanonicalMonomial_eq_true_iff`,
  `checkCanonicalEquation_eq_true_iff`, `checkCanonicalSystem_eq_true_iff`: boolean checker specs.
* `countSystemExhaustive_eq_rootCount`: unconditional agreement between `countSystemExhaustive`
  and `HeavyBranchFold.rootCount`.
* `card_equationScope_toFinsetEquation`, `varIncidence_toFinsetEquation_eq_varDegree`,
  `scopeWidthOn_eq_length_equationVars`,
  `length_mem_le_sysMaxDegree`, `sysMaxDegree_le_iff`, `one_le_branchMaxFactorIncidence`,
  `one_le_branchMaxFactorWidth`, `le_branchAugmentedIncidence`, `branchAugmentedIncidence_le_mul`,
  `feasible_of_checkBranchFeasible`, `exists_threshold_checkBranchFeasible_eq_true`:
  scope, degree, and branch-feasibility soundness lemmas.
* `guardedBranchSolver_eq_rootCount`, `guardedBranchSolver_le_two_pow`,
  `checkTopFeasible_eq_true_iff`, `countSparsePolySystem_eq_rootCount`,
  `countSparsePolySystem_eq_commonZeroCount`: unconditional semantic exactness of the guarded
  branch solver and heavy-branched counter.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39).
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM
open Turing.MultiTapeTM

public section

/-! ### 1. Computable Checkers, Branch Preparation, and Heavy-Branched Counter -/

/-- Check that every variable occurring in `sys` satisfies `v < n`. -/
@[expose] def checkVarsLt (n : ℕ) (sys : List (List (List ℕ))) : Bool :=
  sys.all fun eq => eq.all fun m => m.all fun v => decide (v < n)

/-- Check that a monomial `m : List ℕ` is strictly increasing (`IsCanonicalMonomial m`). -/
@[expose] def checkCanonicalMonomial (m : List ℕ) : Bool :=
  (List.range m.length).all fun i => (List.range i).all fun j => decide (m.getD j 0 < m.getD i 0)

/-- Check that `eq` has duplicate-free strictly increasing monomials (`IsCanonicalEquation eq`). -/
@[expose] def checkCanonicalEquation (eq : List (List ℕ)) : Bool :=
  ((List.range eq.length).all fun i => (List.range i).all fun j =>
    !decide (eq.getD j [] = eq.getD i [])) && eq.all checkCanonicalMonomial

/-- Check that every equation in `sys` satisfies `IsCanonicalEquation`. -/
@[expose] def checkCanonicalSystem (sys : List (List (List ℕ))) : Bool :=
  sys.all checkCanonicalEquation

/-- Number of variables `< n` occurring in at least one monomial of `eq`. -/
@[expose] def scopeWidthOn (n : ℕ) (eq : List (List ℕ)) : ℕ :=
  (List.range n).countP fun v => eq.any fun m => decide (v ∈ m)

/-- Maximum monomial degree (`List.length`) across all equations in `sys` (`0` if empty). -/
@[expose] def sysMaxDegree (sys : List (List (List ℕ))) : ℕ :=
  (sys.flatten.map List.length).foldl max 0

/-- Maximum neutral-augmented factor incidence `b = max_{v < n'} (varDegree v eqs') + 1` (§5.5). -/
@[expose] def branchMaxFactorIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) : ℕ :=
  ((List.range n').map fun v => varDegree v eqs').foldl max 0 + 1

/-- Maximum neutral-augmented factor scope width `w = max (max_{eq ∈ eqs'} |I'_{eq}|) 1` (§5.5). -/
@[expose] def branchMaxFactorWidth (n' : ℕ) (eqs' : List (List (List ℕ))) : ℕ :=
  (eqs'.map (scopeWidthOn n')).foldl max 1

/-- Total neutral-augmented factor–variable incidence `M' = ∑_{eq ∈ eqs'} |I'_{eq}| + n'` (§5.5). -/
@[expose] def branchAugmentedIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) : ℕ :=
  (eqs'.map (scopeWidthOn n')).sum + n'

/-- Unary variable count `n'` and degree bound `k'` of a Proposition 5.3 branch input. -/
structure BranchEvalDims where
  /-- The number `n'` of variables, encoded in unary. -/
  numVars : ℕ
  /-- The degree bound `k'`, encoded in unary. -/
  maxDegree : ℕ

/-- Native encoding of `BranchEvalDims` as the unary pair `(n', k')`. -/
enc_structure encBranchEvalDims : BranchEvalDims where
  numVars : encUnary, maxDegree : encUnary

/-- Binary neutral-augmented incidence metrics `(b, w, M', β)` of a Proposition 5.3 branch
input. -/
structure BranchEvalIncidence where
  /-- The neutral-augmented factor incidence `b`, encoded in binary. -/
  factorIncidence : ℕ
  /-- The neutral-augmented factor scope width `w`, encoded in binary. -/
  factorWidth : ℕ
  /-- The total neutral-augmented incidence `M'`, encoded in binary. -/
  augmentedIncidence : ℕ
  /-- The polylogarithmic incidence exponent `β`, encoded in binary. -/
  incidenceExponent : ℕ

/-- Native encoding of `BranchEvalIncidence` as the binary quadruple `(b, (w, (M', β)))`. -/
enc_structure encBranchEvalIncidence : BranchEvalIncidence where
  factorIncidence : encNat, factorWidth : encNat, augmentedIncidence : encNat,
  incidenceExponent : encNat

/-- Binary replacement-design schedule parameters `(r, Q, R, A₀)` of a Proposition 5.3 branch
input. -/
structure BranchEvalDesign where
  /-- The number `r` of variable groups, encoded in binary. -/
  numGroups : ℕ
  /-- The number `Q` of interpolation nodes, encoded in binary. -/
  numNodes : ℕ
  /-- The row bound `R`, encoded in binary. -/
  rowBound : ℕ
  /-- The interval start `A₀`, encoded in binary. -/
  intervalStart : ℕ

/-- Native encoding of `BranchEvalDesign` as the binary quadruple `(r, (Q, (R, A₀)))`. -/
enc_structure encBranchEvalDesign : BranchEvalDesign where
  numGroups : encNat, numNodes : encNat, rowBound : encNat, intervalStart : encNat

/-- Input bundle `((n', k'), (b, w, M', β), (r, Q, R, A₀), eqs')` for Proposition 5.3 (§5.4–5.5). -/
structure BranchEvalInput extends BranchEvalDims, BranchEvalIncidence, BranchEvalDesign where
  /-- The polynomial system, as lists of equations, monomials and variable indices. -/
  equations : List (List (List ℕ))

/-- Native encoding of `BranchEvalInput` (`(n', k')` unary, parameter quadruples binary, then
`encSparseSystem`), preserving the grouped wire layout. -/
enc_structure encBranchEvalInput : BranchEvalInput where
  toBranchEvalDims : encBranchEvalDims,
  toBranchEvalIncidence : encBranchEvalIncidence,
  toBranchEvalDesign : encBranchEvalDesign,
  equations : encSparseSystem

/-- Assemble the Proposition 5.3 branch input from a reduced system `(n', eqs')` (§5.5). -/
@[expose] def prepareBranchEvalInput (p : ℕ × List (List (List ℕ))) : BranchEvalInput :=
  let n' := p.1
  let eqs' := p.2
  let k' := sysMaxDegree eqs'
  let b := branchMaxFactorIncidence n' eqs'
  let w := branchMaxFactorWidth n' eqs'
  let M' := branchAugmentedIncidence n' eqs'
  let β := ParameterCheck.chooseBeta (Nat.clog 2 n') b w
  let (_, _, r, Q, R, A₀) := ParameterCheck.computeScheduleParams β n'
  { numVars := n', maxDegree := k', factorIncidence := b, factorWidth := w,
    augmentedIncidence := M', incidenceExponent := β, numGroups := r, numNodes := Q,
    rowBound := R, intervalStart := A₀, equations := eqs' }

/-- Per-branch exact feasibility guard (§5.5): `N₀_branch ≤ n'`, canonical `< n'`, schedule ok. -/
@[expose] def checkBranchFeasible (N₀_branch : ℕ) (p : ℕ × List (List (List ℕ))) : Bool :=
  let n' := p.1
  let eqs' := p.2
  let b := branchMaxFactorIncidence n' eqs'
  let w := branchMaxFactorWidth n' eqs'
  let M' := branchAugmentedIncidence n' eqs'
  let β := ParameterCheck.chooseBeta (Nat.clog 2 n') b w
  decide (N₀_branch ≤ n') && checkVarsLt n' eqs' && checkCanonicalSystem eqs' &&
    ParameterCheck.checkScheduleFeasible n' M' b w β

/-- Guarded per-branch solver (§5.5): runs `branchEval` when feasible, else exhaustive fallback. -/
@[expose] def guardedBranchSolver (N₀_branch : ℕ) (branchEval : BranchEvalInput → ℕ)
    (n' : ℕ) (eqs' : List (List (List ℕ))) : ℕ :=
  if checkBranchFeasible N₀_branch (n', eqs') then branchEval (prepareBranchEvalInput (n', eqs'))
  else ExhaustiveCountFallback.countSystemExhaustive (n', eqs')

/-- Branching parameters `(k_deg, s_div, b₀)` for the heavy-branched sparse `𝔽₂` counter. -/
structure SparseBranchParams where
  /-- Degree cap `k_deg`, encoded in unary. -/
  degreeCap : ℕ
  /-- Branching divisor `s_div`, encoded in binary. -/
  branchDiv : ℕ
  /-- Heavy-variable degree threshold `b₀`, encoded in binary. -/
  heavyThreshold : ℕ

/-- Native encoding of `SparseBranchParams` (`k_deg` unary, `s_div` and `b₀` binary). -/
enc_structure encSparseBranchParams : SparseBranchParams where
  degreeCap : encUnary, branchDiv : encNat, heavyThreshold : encNat

/-- Top-level input `(n, (k_deg, s_div, b₀), eqs)` to the heavy-branched sparse `𝔽₂` counter. -/
structure SparseSystemInput where
  /-- Number of variables `n`, encoded in unary. -/
  numVars : ℕ
  /-- Branching parameters `(k_deg, s_div, b₀)`. -/
  params : SparseBranchParams
  /-- Equation list `eqs`, encoded via `encSparseSystem`. -/
  equations : List (List (List ℕ))

/-- Native encoding of `SparseSystemInput` (`n` and `k_deg` unary, `s_div` and `b₀` binary),
preserving the grouped wire layout. -/
enc_structure encSparseSystemInput : SparseSystemInput where
  numVars : encUnary, params : encSparseBranchParams, equations : encSparseSystem

/-- Construct the canonical §5.5 `SparseSystemInput` `(n, (k_deg, s_div, b₀), eqs)` (p. 38). -/
@[expose] def mkPaperSparseInput (n k_deg : ℕ) (eqs : List (List (List ℕ))) : SparseSystemInput :=
  { numVars := n
    params :=
      { degreeCap := k_deg
        branchDiv := max 1 (ParameterCheck.heavyIncidenceCutoff 1 n)
        heavyThreshold :=
          max 1 (ParameterCheck.heavyIncidenceCutoff (branchAugmentedIncidence n eqs) n) }
    equations := eqs }

/-- Top-level §5.5 feasibility guard: `N₀_top ≤ n`, `1 ≤ s_div`, canonical `< n`, `|S| ≤ n/s`. -/
@[expose] def checkTopFeasible (N₀_top : ℕ) (inp : SparseSystemInput) : Bool :=
  decide (N₀_top ≤ inp.numVars) && decide (1 ≤ inp.params.branchDiv) &&
    checkVarsLt inp.numVars inp.equations && checkCanonicalSystem inp.equations &&
    decide (sysMaxDegree inp.equations ≤ inp.params.degreeCap) &&
    decide ((HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold
      inp.equations).length ≤ inp.numVars / inp.params.branchDiv)

/-- Assemble `HeavyBranchFold.BranchInput` `⟨n, heavyVarList n b₀ eqs, eqs⟩` from `inp`. -/
@[expose] def toBranchInput (inp : SparseSystemInput) : HeavyBranchFold.BranchInput :=
  ⟨inp.numVars, HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations,
    inp.equations⟩

/-- **Uniform heavy-branched sparse `𝔽₂` polynomial-system zero counter (§5.5, Theorem 2.2)**. -/
@[expose] def countSparsePolySystem (N₀_top N₀_branch : ℕ) (branchEval : BranchEvalInput → ℕ)
    (inp : SparseSystemInput) : ℕ :=
  if checkTopFeasible N₀_top inp then
    HeavyBranchFold.countByBranching (guardedBranchSolver N₀_branch branchEval) (toBranchInput inp)
  else ExhaustiveCountFallback.countSystemExhaustive (inp.numVars, inp.equations)

/-! ### 2. Checker Specifications, Exhaustive Agreement, and Scope Metrics -/

/-- `checkVarsLt n sys = true` iff every variable appearing in `sys` is strictly below `n`. -/
theorem checkVarsLt_eq_true_iff {n : ℕ} {sys : List (List (List ℕ))} :
    checkVarsLt n sys = true ↔ ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n := by
  simp only [checkVarsLt, List.all_eq_true, decide_eq_true_eq]

/-- `checkCanonicalMonomial m = true` iff `m` is strictly increasing. -/
theorem checkCanonicalMonomial_eq_true_iff {m : List ℕ} :
    checkCanonicalMonomial m = true ↔ IsCanonicalMonomial m := by
  unfold checkCanonicalMonomial IsCanonicalMonomial
  rw [List.pairwise_iff_getElem]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h j i hj hi hji => ?_, fun h i hi j hji => ?_⟩
  · simpa only [List.getD_eq_getElem m 0 hj, List.getD_eq_getElem m 0 hi] using h i hi j hji
  · rw [List.getD_eq_getElem m 0 (lt_trans hji hi), List.getD_eq_getElem m 0 hi]
    exact h j i (lt_trans hji hi) hi hji

/-- `checkCanonicalEquation eq = true` iff `eq` is duplicate-free with canonical monomials. -/
theorem checkCanonicalEquation_eq_true_iff {eq : List (List ℕ)} :
    checkCanonicalEquation eq = true ↔ IsCanonicalEquation eq := by
  unfold checkCanonicalEquation IsCanonicalEquation
  rw [List.Nodup, List.pairwise_iff_getElem]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, checkCanonicalMonomial_eq_true_iff]
  refine and_congr_left fun _ => ⟨fun h j i hj hi hji => ?_, fun h i hi j hji => ?_⟩
  · simpa only [List.getD_eq_getElem eq [] hj, List.getD_eq_getElem eq [] hi] using h i hi j hji
  · rw [List.getD_eq_getElem eq [] (lt_trans hji hi), List.getD_eq_getElem eq [] hi]
    exact h j i (lt_trans hji hi) hi hji

/-- `checkCanonicalSystem sys = true` iff every equation in `sys` satisfies
`IsCanonicalEquation`. -/
theorem checkCanonicalSystem_eq_true_iff {sys : List (List (List ℕ))} :
    checkCanonicalSystem sys = true ↔ ∀ eq ∈ sys, IsCanonicalEquation eq := by
  simp only [checkCanonicalSystem, List.all_eq_true, checkCanonicalEquation_eq_true_iff]

/-- Unconditional agreement between `countSystemExhaustive` and `HeavyBranchFold.rootCount`. -/
theorem countSystemExhaustive_eq_rootCount (n : ℕ) (sys : List (List (List ℕ))) :
    ExhaustiveCountFallback.countSystemExhaustive (n, sys) = HeavyBranchFold.rootCount n sys := by
  rw [ExhaustiveCountFallback.countSystemExhaustive_eq_card_filter, HeavyBranchFold.rootCount]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  have hfun : (fun v => (List.ofFn σ).getD v false) = HeavyBranchFold.extendAssignment σ := by
    funext v
    by_cases hv : v < n
    · rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hv),
        List.getElem_ofFn, HeavyBranchFold.extendAssignment, dite_eq_left hv]
    · rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega),
        HeavyBranchFold.extendAssignment, dite_eq_right hv]
  rw [hfun]

/-- The cardinality of the `Fin n` scope of `toFinsetEquation n eq` equals `scopeWidthOn n eq`. -/
theorem card_equationScope_toFinsetEquation (n : ℕ) (eq : List (List ℕ)) :
    #(equationScope (HeavyBranchFold.toFinsetEquation n eq)) = scopeWidthOn n eq := by
  rw [scopeWidthOn, List.countP_range_eq_card_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, HeavyBranchFold.mem_equationScope_toFinsetEquation]

/-- When all variables in `eq` are `< n`, `scopeWidthOn n eq` equals `(equationVars eq).length`. -/
theorem scopeWidthOn_eq_length_equationVars {n : ℕ} {eq : List (List ℕ)}
    (hvars : ∀ m ∈ eq, ∀ v ∈ m, v < n) : scopeWidthOn n eq = (equationVars eq).length := by
  have hnd : (equationVars eq).Nodup := nodup_sortDedup _
  rw [← card_equationScope_toFinsetEquation, ← List.toFinset_card_of_nodup hnd,
    ← HeavyBranchFold.image_equationScope_toFinsetEquation hvars, card_image_of_injective _
      Fin.val_injective]

/-- Every monomial occurring in `sys` has length at most `sysMaxDegree sys`. -/
theorem length_mem_le_sysMaxDegree {sys : List (List (List ℕ))} {eq : List (List ℕ)}
    (heq : eq ∈ sys) {m : List ℕ} (hm : m ∈ eq) : m.length ≤ sysMaxDegree sys :=
  List.le_max_of_mem
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨eq, heq, hm⟩)))

/-- `sysMaxDegree sys ≤ k` iff every monomial occurring in `sys` has length at most `k`. -/
theorem sysMaxDegree_le_iff {sys : List (List (List ℕ))} {k : ℕ} :
    sysMaxDegree sys ≤ k ↔ ∀ eq ∈ sys, ∀ m ∈ eq, m.length ≤ k := by
  change (0 :: sys.flatten.map List.length).max (by simp) ≤ k ↔ _
  simp only [List.max_le_iff, List.mem_cons, forall_eq_or_imp, Nat.zero_le, true_and,
    List.mem_map, List.mem_flatten]
  exact ⟨fun h eq heq m hm => h m.length ⟨m, ⟨eq, heq, hm⟩, rfl⟩,
    fun h _ ⟨m, ⟨eq, heq, hm⟩, hm_eq⟩ => hm_eq ▸ h eq heq m hm⟩

/-- The neutral-augmented maximum factor incidence is always at least `1`. -/
theorem one_le_branchMaxFactorIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) :
    1 ≤ branchMaxFactorIncidence n' eqs' := Nat.succ_pos _

/-- The neutral-augmented maximum factor scope width is always at least `1`. -/
theorem one_le_branchMaxFactorWidth (n' : ℕ) (eqs' : List (List (List ℕ))) :
    1 ≤ branchMaxFactorWidth n' eqs' := List.le_max_of_mem List.mem_cons_self

/-- The neutral-augmented total incidence is always at least `n'`. -/
theorem le_branchAugmentedIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) :
    n' ≤ branchAugmentedIncidence n' eqs' := Nat.le_add_left _ _

/-- Variable incidence in the `Finset` equation scopes of `eqs'` equals `varDegree v eqs'`. -/
theorem varIncidence_toFinsetEquation_eq_varDegree (n' : ℕ) (eqs' : List (List (List ℕ)))
    (v : Fin n') :
    varIncidence (univ : Finset (Fin eqs'.length))
      (fun i : Fin eqs'.length => equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i])) v =
      varDegree (v : ℕ) eqs' := by
  simp only [varIncidence, varDegree, List.countP_eq_card_filter_getElem,
    decide_eq_true_eq, HeavyBranchFold.mem_equationScope_toFinsetEquation, List.any_eq_true,
    mem_equationVars]

/-- Total neutral-augmented incidence is bounded by `branchMaxFactorIncidence n' eqs' * n'`. -/
theorem branchAugmentedIncidence_le_mul (n' : ℕ) (eqs' : List (List (List ℕ))) :
    branchAugmentedIncidence n' eqs' ≤ branchMaxFactorIncidence n' eqs' * n' := by
  rw [branchAugmentedIncidence, branchMaxFactorIncidence, Nat.add_one_mul]
  refine Nat.add_le_add_right ?_ n'
  let sc (i : Fin eqs'.length) := equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i])
  have hsum : (eqs'.map (scopeWidthOn n')).sum = ∑ v : Fin n', varIncidence univ sc v := by
    rw [sum_varIncidence_eq_totalIncidence univ univ sc fun _ _ => Finset.subset_univ _,
      totalIncidence, ← Fin.sum_univ_fun_getElem (f := fun eq => scopeWidthOn n' eq)]
    exact Finset.sum_congr rfl fun i _ => (card_equationScope_toFinsetEquation n' eqs'[i]).symm
  rw [hsum]
  exact (Finset.sum_le_card_nsmul univ _ _ fun v _ =>
    (varIncidence_toFinsetEquation_eq_varDegree n' eqs' v).trans_le <|
      List.le_max_of_mem (l := 0 :: (List.range n').map (varDegree · eqs'))
        (List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.mem_range.mpr v.isLt)))).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm])

/-- Soundness of `checkBranchFeasible`: passing certifies `N₀_branch ≤ n'`, canonical `< n'`
equations, and `ReplacementParams.Feasible` at `prepareBranchEvalInput`. -/
theorem feasible_of_checkBranchFeasible {N₀_branch n' : ℕ} {eqs' : List (List (List ℕ))}
    (h : checkBranchFeasible N₀_branch (n', eqs') = true) :
    let inp := prepareBranchEvalInput (n', eqs')
    N₀_branch ≤ n' ∧ (∀ eq ∈ eqs', IsCanonicalEquation eq) ∧
      (∀ eq ∈ eqs', ∀ m ∈ eq, ∀ v ∈ m, v < n') ∧
      ReplacementParams.Feasible inp.incidenceExponent n' inp.factorIncidence
        inp.factorWidth inp.augmentedIncidence := by
  unfold checkBranchFeasible at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkVarsLt_eq_true_iff,
    checkCanonicalSystem_eq_true_iff] at h
  exact ⟨h.1.1.1, h.1.2, h.1.1.2,
    ParameterCheck.feasible_of_checkScheduleFeasible_chooseBeta_eq_true h.2⟩

/-- **Uniform eventual passage of `checkBranchFeasible` (Lemma 4.8 & §5.5)**: for every `1 ≤ β₀`,
above a constant threshold `N₁ ≥ max N₀_branch 20`, every canonical `< n'` system with
`b, w ≤ (clog 2 n') ^ β₀` passes `checkBranchFeasible` with `1 ≤ β ≤ β₀`. -/
theorem exists_threshold_checkBranchFeasible_eq_true (N₀_branch : ℕ) {β₀ : ℕ} (hβ₀ : 1 ≤ β₀) :
    ∃ N₁ : ℕ, max N₀_branch 20 ≤ N₁ ∧ ∀ {n' : ℕ} {eqs' : List (List (List ℕ))}, N₁ ≤ n' →
      (∀ eq ∈ eqs', IsCanonicalEquation eq) → (∀ eq ∈ eqs', ∀ m ∈ eq, ∀ v ∈ m, v < n') →
      branchMaxFactorIncidence n' eqs' ≤ Nat.clog 2 n' ^ β₀ →
      branchMaxFactorWidth n' eqs' ≤ Nat.clog 2 n' ^ β₀ →
      let β := ParameterCheck.chooseBeta (Nat.clog 2 n')
        (branchMaxFactorIncidence n' eqs') (branchMaxFactorWidth n' eqs')
      1 ≤ β ∧ β ≤ β₀ ∧ checkBranchFeasible N₀_branch (n', eqs') = true := by
  choose n_fn _ hf_fn using fun β =>
    ParameterCheck.exists_checkScheduleFeasible_eq_true (le_max_left 1 β)
  let n_all := (Finset.range (β₀ + 1)).sup n_fn
  refine ⟨max (max N₀_branch 20) n_all, le_max_left _ _, fun {n' eqs'} hn' hcan hvars hb hw => ?_⟩
  have hn_guard : N₀_branch ≤ n' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn'
  have hn_20 : 20 ≤ n' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn'
  have hlam2 : 2 ≤ Nat.clog 2 n' :=
    (show 2 = Nat.clog 2 (2 ^ 2) from (Nat.clog_pow 2 2 Nat.one_lt_two).symm).trans_le
      (Nat.clog_mono_right 2 (by omega))
  obtain ⟨hβ1, hb_β, hw_β, hmin⟩ := ParameterCheck.chooseBeta_spec
    (b := branchMaxFactorIncidence n' eqs') (w := branchMaxFactorWidth n' eqs') hlam2
  set β := ParameterCheck.chooseBeta (Nat.clog 2 n')
    (branchMaxFactorIncidence n' eqs') (branchMaxFactorWidth n' eqs')
  have hβ_le : β ≤ β₀ := by
    by_contra hgt
    exact hmin β₀ hβ₀ (Nat.lt_of_not_ge hgt) ⟨hb, hw⟩
  have hn_fn : n_fn β ≤ n' :=
    (Finset.le_sup (f := n_fn) (Finset.mem_range.mpr (by omega))).trans
      ((le_max_right _ _).trans hn')
  have hf_β := hf_fn β
  rw [max_eq_right hβ1] at hf_β
  have hsched := hf_β hn_fn (one_le_branchMaxFactorIncidence n' eqs') hb_β
    (one_le_branchMaxFactorWidth n' eqs') hw_β
    (le_branchAugmentedIncidence n' eqs') (branchAugmentedIncidence_le_mul n' eqs')
  refine ⟨hβ1, hβ_le, ?_⟩
  unfold checkBranchFeasible
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkVarsLt_eq_true_iff,
    checkCanonicalSystem_eq_true_iff]
  exact ⟨⟨⟨hn_guard, hvars⟩, hcan⟩, hsched⟩

/-! ### 3. Unconditional Semantic Exactness (§5.5, pp. 38–39) -/

section SemanticExactness

variable {N₀_top N₀_branch : ℕ} {branchEval : BranchEvalInput → ℕ}

/-- When `branchEval` is exact on feasible branches, `guardedBranchSolver = rootCount` always. -/
theorem guardedBranchSolver_eq_rootCount
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (n' : ℕ) (eqs' : List (List (List ℕ))) :
    guardedBranchSolver N₀_branch branchEval n' eqs' = HeavyBranchFold.rootCount n' eqs' := by
  unfold guardedBranchSolver
  cases h : checkBranchFeasible N₀_branch (n', eqs')
  · simp only [Bool.false_eq_true, ↓reduceIte, countSystemExhaustive_eq_rootCount]
  · simp only [↓reduceIte]
    exact hbranch n' eqs' h

/-- When `branchEval ≤ 2 ^ n'` on feasible inputs, `guardedBranchSolver ≤ 2 ^ n'` everywhere. -/
theorem guardedBranchSolver_le_two_pow
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (n' : ℕ) (eqs' : List (List (List ℕ))) :
    guardedBranchSolver N₀_branch branchEval n' eqs' ≤ 2 ^ n' := by
  unfold guardedBranchSolver
  cases h : checkBranchFeasible N₀_branch (n', eqs')
  · simp only [Bool.false_eq_true, ↓reduceIte, countSystemExhaustive_eq_rootCount]
    exact HeavyBranchFold.rootCount_le_two_pow n' eqs'
  · simp only [↓reduceIte]
    exact hbound n' eqs' h

/-- Characterization of `checkTopFeasible N₀_top inp = true`. -/
theorem checkTopFeasible_eq_true_iff {inp : SparseSystemInput} :
    checkTopFeasible N₀_top inp = true ↔
      N₀_top ≤ inp.numVars ∧ 1 ≤ inp.params.branchDiv ∧
        (∀ eq ∈ inp.equations, ∀ m ∈ eq, ∀ v ∈ m, v < inp.numVars) ∧
        (∀ eq ∈ inp.equations, IsCanonicalEquation eq) ∧
        (∀ eq ∈ inp.equations, ∀ m ∈ eq, m.length ≤ inp.params.degreeCap) ∧
        (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations).length ≤
          inp.numVars / inp.params.branchDiv := by
  unfold checkTopFeasible
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkVarsLt_eq_true_iff,
    checkCanonicalSystem_eq_true_iff, sysMaxDegree_le_iff]
  tauto

/-- **Pointwise unconditional exactness (§5.5)**: `countSparsePolySystem = rootCount` always. -/
theorem countSparsePolySystem_eq_rootCount
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (inp : SparseSystemInput) :
    countSparsePolySystem N₀_top N₀_branch branchEval inp =
      HeavyBranchFold.rootCount inp.numVars inp.equations := by
  unfold countSparsePolySystem
  cases hx : checkTopFeasible N₀_top inp
  · simp only [Bool.false_eq_true, ↓reduceIte, countSystemExhaustive_eq_rootCount]
  · simp only [↓reduceIte]
    obtain ⟨_, _, hvars, _, _, _⟩ := checkTopFeasible_eq_true_iff.mp hx
    exact HeavyBranchFold.countByBranching_eq_rootCount (HeavyBranchFold.nodup_heavyVarList _ _ _)
      (fun _ hs => HeavyBranchFold.lt_of_mem_heavyVarList hs) hvars
      (fun _ _ n' sys' _ => guardedBranchSolver_eq_rootCount hbranch n' sys')

/-- **Semantic bridge to `Cslib.BitString.commonZeroCount` (§5.5, Theorem 2.2)** on `Fin n`. -/
theorem countSparsePolySystem_eq_commonZeroCount
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (inp : SparseSystemInput)
    (hcan : ∀ eq ∈ inp.equations, IsCanonicalEquation eq)
    (hvars : ∀ eq ∈ inp.equations, ∀ m ∈ eq, ∀ v ∈ m, v < inp.numVars) :
    countSparsePolySystem N₀_top N₀_branch branchEval inp =
      commonZeroCount (univ : Finset (Fin inp.equations.length))
        (fun i : Fin inp.equations.length =>
          HeavyBranchFold.toFinsetEquation inp.numVars inp.equations[i]) := by
  rw [countSparsePolySystem_eq_rootCount hbranch inp,
    HeavyBranchFold.rootCount_eq_commonZeroCount hcan hvars]

end SemanticExactness

end

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
