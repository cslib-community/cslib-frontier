/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.SparseBranchSchedule
public import CslibFrontier.Computability.GenericRAM.Native.ExhaustiveCountFallback
public import CslibFrontier.Computability.GenericRAM.Native.HeavyBranchFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.CNF.GreedyParityContext
public import CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile
public import CslibFrontier.Computability.PolyTime.FineGrained.ParameterCheck
public import CslibFrontier.Foundations.BooleanAnalysis.SparseReplacementDesign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-branched sparse `𝔽₂` polynomial-system zero counter (§5.5, Theorem 2.2)

Uniform native heavy-branched sparse `𝔽₂` common-zero counter of §5.5 (*Proof of Theorem 2.2*,
pp. 38–39) and §6.3 parity-system wrapper (p. 43) of [OpenAI, *The Exponential Time Hypothesis is
False*][OpenAI2026ETH], parameterized over a Proposition 5.3 branch evaluator (`branchEval`).

* **Encoded algorithms vs. specifications**: the checkers, metrics, schedule builders, and counters
  (`prepareBranchEvalInput`, `mkPaperSparseInput`, `toBranchInput`, `compileContextParityInput`,
  `guardedBranchSolver`, `countSparsePolySystem`, `countContextParity`) run on `encBranchEvalInput`,
  `encSparseSystemInput`, and `GreedyContext.encContextRows encC` with `ComputableInPolyTime` and
  `NativeCertificate` bounds (`guardedBranchCertificate`, `guardedBranchingCertificate`,
  `sparsePolyCounterCertificate`, `contextParityCertificate`), whereas `branchNeutralScope` and
  `HeavyBranchFold.maxReducedCost` are unencoded mathematical specification definitions.
* **Out-of-range and fallback conventions**: `scopeWidthOn n eq` ignores variables `≥ n`; both
  `checkTopFeasible = false` and `checkBranchFeasible = false` fall back to
  `ExhaustiveCountFallback.countSystemExhaustive`, evaluating indices `≥ n` (resp. `≥ n'`) as
  `false` and matching `HeavyBranchFold.rootCount` unconditionally on all inputs.

`BranchEvalInput` and `SparseSystemInput` are documented nested structures whose `enc_structure`
encodings preserve the original grouped tuple wire layouts (unary variable and degree bounds,
binary remaining parameters) and generate polynomial-time projection and constructor certificates.

## Main definitions

* `checkVarsLt`, `checkCanonicalMonomial`, `checkCanonicalEquation`, `checkCanonicalSystem`,
  `scopeWidthOn`, `sysMaxDegree`, `branchMaxFactorIncidence`, `branchMaxFactorWidth`,
  `branchAugmentedIncidence`: canonicality checkers and neutral-augmented scope metrics.
* `BranchEvalDims`, `BranchEvalIncidence`, `BranchEvalDesign`, `BranchEvalInput`,
  `encBranchEvalInput`, `prepareBranchEvalInput`, `checkBranchFeasible`, `guardedBranchSolver`,
  `guardedBranchCertificate`: Proposition 5.3 branch bundle, exact guard, fallback-guarded branch
  solver, and `NativeCertificate`.
* `SparseBranchParams`, `SparseSystemInput`, `encSparseSystemInput`, `mkPaperSparseInput`,
  `checkTopFeasible`, `toBranchInput`, `guardedBranchingCertificate`, `countSparsePolySystem`,
  `sparsePolyCounterCertificate`: top-level §5.5 heavy-branched counter and native certificates.
* `compileContextParityInput`, `countContextParity`, `contextParityCertificate`: §6.3
  context-carrying CNF parity-system counter and `NativeCertificate` for `GreedyContext`.
* `branchNeutralScope`: unencoded neutral-scope spec.

## Main results

* `sum_card_branchNeutralScope`, `varIncidence_branchNeutralScope_le`, `card_branchNeutralScope_le`,
  `branchAugmentedIncidence_le_mul`, `feasible_of_checkBranchFeasible`,
  `exists_replacementDesign_of_checkBranchFeasible`,
  `emod_ediv_design_eq_rootCount_of_checkBranchFeasible`,
  `exists_threshold_checkBranchFeasible_eq_true`: neutral-scope bounds, `ReplacementDesign` bridge,
  cleared parity-quotient exactness, and eventual feasibility.
* `computableInPolyTime_prepareBranchEvalInput`, `computableInPolyTime_checkBranchFeasible`,
  `computableInPolyTime_checkTopFeasible`, `computableInPolyTime_toBranchInput`,
  `computableInPolyTime_mkPaperSparseInput`, `computableInPolyTime_compileContextParityInput`:
  `ComputableInPolyTime` certificates for schedule builders and guards.
* `countSystemExhaustive_eq_rootCount`, `guardedBranchSolver_eq_rootCount`,
  `countSparsePolySystem_eq_rootCount`, `countSparsePolySystem_eq_commonZeroCount`,
  `checkTopFeasible_mkPaperSparseInput_of_le`, `reduced_branch_invariants`,
  `clog_pow_le_clog_pow_two_mul`, `countContextParity_eq_numPassing`: unconditional exactness,
  `commonZeroCount` / `numPassing` bridges, and heavy-branching invariants.
* `branchNeutralScope_inl`, `branchNeutralScope_inr`: exposed neutral-scope unfolding equations.
* `polyBounded_guardedBranchCertificate_space`, `guardedBranchCertificate_time`,
  `guardedBranchCertificate_space`, `guardedBranchCertificate_time_le_of_feasible`,
  `guardedBranchCertificate_time_le_of_not_feasible`, `exists_guardedBranchCertificate_time_le`,
  `guardedBranchingCertificate_time`, `guardedBranchingCertificate_space`,
  `guardedBranchingCertificate_time_le`, `polyBounded_guardedBranchingCertificate_space`,
  `sparsePolyCounterCertificate_time`, `sparsePolyCounterCertificate_space`,
  `polyBounded_sparsePolyCounterCertificate_space`,
  `sparsePolyCounterCertificate_time_le_of_feasible`,
  `sparsePolyCounterCertificate_time_le_of_not_feasible`,
  `exists_real_exp_bound_countSparsePolySystem`,
  `contextParityCertificate_time`, `contextParityCertificate_space`,
  `contextParityCertificate_time_le`, `polyBounded_contextParityCertificate_space`:
  native certificate equations, polynomial workspace, and fallback-absorbed time bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39) & §6.3.
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Cslib.LinearAlgebra
open Turing.MultiTapeTM

@[expose] public section

/-! ### 1. Computable Checkers, Branch Preparation, and Heavy-Branched Counters -/

/-- Check that every variable occurring in `sys` satisfies `v < n`. -/
def checkVarsLt (n : ℕ) (sys : List (List (List ℕ))) : Bool :=
  sys.all fun eq => eq.all fun m => m.all fun v => decide (v < n)

/-- Check that a monomial `m : List ℕ` is strictly increasing (`IsCanonicalMonomial m`). -/
def checkCanonicalMonomial (m : List ℕ) : Bool :=
  (List.range m.length).all fun i => (List.range i).all fun j => decide (m.getD j 0 < m.getD i 0)

/-- Check that `eq` has duplicate-free strictly increasing monomials (`IsCanonicalEquation eq`). -/
def checkCanonicalEquation (eq : List (List ℕ)) : Bool :=
  ((List.range eq.length).all fun i => (List.range i).all fun j =>
    !decide (eq.getD j [] = eq.getD i [])) && eq.all checkCanonicalMonomial

/-- Check that every equation in `sys` satisfies `IsCanonicalEquation`. -/
def checkCanonicalSystem (sys : List (List (List ℕ))) : Bool := sys.all checkCanonicalEquation

/-- Number of variables `< n` occurring in at least one monomial of `eq`. -/
def scopeWidthOn (n : ℕ) (eq : List (List ℕ)) : ℕ :=
  (List.range n).countP fun v => eq.any fun m => decide (v ∈ m)

/-- Maximum monomial degree (`List.length`) across all equations in `sys` (`0` if empty). -/
def sysMaxDegree (sys : List (List (List ℕ))) : ℕ := (sys.flatten.map List.length).foldl max 0

/-- Maximum neutral-augmented factor incidence `b = max_{v < n'} (varDegree v eqs') + 1` (§5.5). -/
def branchMaxFactorIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) : ℕ :=
  ((List.range n').map fun v => varDegree v eqs').foldl max 0 + 1

/-- Maximum neutral-augmented factor scope width `w = max (max_{eq ∈ eqs'} |I'_{eq}|) 1` (§5.5). -/
def branchMaxFactorWidth (n' : ℕ) (eqs' : List (List (List ℕ))) : ℕ :=
  (eqs'.map (scopeWidthOn n')).foldl max 1

/-- Total neutral-augmented factor–variable incidence `M' = ∑_{eq ∈ eqs'} |I'_{eq}| + n'` (§5.5). -/
def branchAugmentedIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) : ℕ :=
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
def prepareBranchEvalInput (p : ℕ × List (List (List ℕ))) : BranchEvalInput :=
  let n' := p.1; let eqs' := p.2; let k' := sysMaxDegree eqs'
  let b := branchMaxFactorIncidence n' eqs'; let w := branchMaxFactorWidth n' eqs'
  let M' := branchAugmentedIncidence n' eqs'; let β := ParameterCheck.chooseBeta (Nat.clog 2 n') b w
  let (_, _, r, Q, R, A₀) := ParameterCheck.computeScheduleParams β n'
  { numVars := n', maxDegree := k', factorIncidence := b, factorWidth := w,
    augmentedIncidence := M', incidenceExponent := β, numGroups := r, numNodes := Q,
    rowBound := R, intervalStart := A₀, equations := eqs' }

/-- Per-branch exact feasibility guard (§5.5): `N₀_branch ≤ n'`, canonical `< n'`, schedule ok. -/
def checkBranchFeasible (N₀_branch : ℕ) (p : ℕ × List (List (List ℕ))) : Bool :=
  let n' := p.1; let eqs' := p.2
  let b := branchMaxFactorIncidence n' eqs'; let w := branchMaxFactorWidth n' eqs'
  let M' := branchAugmentedIncidence n' eqs'; let β := ParameterCheck.chooseBeta (Nat.clog 2 n') b w
  decide (N₀_branch ≤ n') && checkVarsLt n' eqs' && checkCanonicalSystem eqs' &&
    ParameterCheck.checkScheduleFeasible n' M' b w β

/-- Guarded per-branch solver (§5.5): runs `branchEval` when feasible, else exhaustive fallback. -/
def guardedBranchSolver (N₀_branch : ℕ) (branchEval : BranchEvalInput → ℕ)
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
def mkPaperSparseInput (n k_deg : ℕ) (eqs : List (List (List ℕ))) : SparseSystemInput :=
  { numVars := n
    params :=
      { degreeCap := k_deg
        branchDiv := max 1 (ParameterCheck.heavyIncidenceCutoff 1 n)
        heavyThreshold :=
          max 1 (ParameterCheck.heavyIncidenceCutoff (branchAugmentedIncidence n eqs) n) }
    equations := eqs }

/-- Top-level §5.5 feasibility guard: `N₀_top ≤ n`, `1 ≤ s_div`, canonical `< n`, `|S| ≤ n/s`. -/
def checkTopFeasible (N₀_top : ℕ) (inp : SparseSystemInput) : Bool :=
  decide (N₀_top ≤ inp.numVars) && decide (1 ≤ inp.params.branchDiv) &&
    checkVarsLt inp.numVars inp.equations && checkCanonicalSystem inp.equations &&
    decide (sysMaxDegree inp.equations ≤ inp.params.degreeCap) &&
    decide ((HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold
      inp.equations).length ≤ inp.numVars / inp.params.branchDiv)

/-- Assemble `HeavyBranchFold.BranchInput` `⟨n, heavyVarList n b₀ eqs, eqs⟩` from `inp`. -/
def toBranchInput (inp : SparseSystemInput) : HeavyBranchFold.BranchInput :=
  ⟨inp.numVars, HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations,
    inp.equations⟩

/-- **Uniform heavy-branched sparse `𝔽₂` polynomial-system zero counter (§5.5, Theorem 2.2)**. -/
def countSparsePolySystem (N₀_top N₀_branch : ℕ) (branchEval : BranchEvalInput → ℕ)
    (inp : SparseSystemInput) : ℕ :=
  if checkTopFeasible N₀_top inp then
    HeavyBranchFold.countByBranching (guardedBranchSolver N₀_branch branchEval) (toBranchInput inp)
  else ExhaustiveCountFallback.countSystemExhaustive (inp.numVars, inp.equations)

/-- Compile `(ctx, rows)` into `SparseSystemInput` via `compileParitySystemBounded k_deg` (§6.3). -/
def compileContextParityInput {C : Type} (k_deg : ℕ) (nOf sDivOf b₀Of : C → ℕ)
    (φOf : C → Logic.PL.CNF ℕ) (p : C × List (List Bool)) : SparseSystemInput :=
  { numVars := nOf p.1
    params := { degreeCap := k_deg, branchDiv := sDivOf p.1, heavyThreshold := b₀Of p.1 }
    equations := compileParitySystemBounded k_deg (φOf p.1) p.2 }

/-- Context-carrying parity-system counter `(ctx, rows) ↦ ℕ` matching `GreedyContext` (§6.3). -/
def countContextParity {C : Type} (N₀_top N₀_branch k_deg : ℕ) (nOf sDivOf b₀Of : C → ℕ)
    (φOf : C → Logic.PL.CNF ℕ) (branchEval : BranchEvalInput → ℕ) (p : C × List (List Bool)) : ℕ :=
  countSparsePolySystem N₀_top N₀_branch branchEval
    (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p)

end

public section

/-! ### 2. Branch Scope Invariants and `ReplacementDesign` Bridge -/

/-- Neutral-augmented scope family on `Fin eqs'.length ⊕ Fin n'` associated to `(n', eqs')`. -/
@[expose] def branchNeutralScope (n' : ℕ) (eqs' : List (List (List ℕ))) :
    Fin eqs'.length ⊕ Fin n' → Finset (Fin n') :=
  withNeutralScope fun i => equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i])

@[simp] theorem branchNeutralScope_inl (n' : ℕ) (eqs' : List (List (List ℕ)))
    (i : Fin eqs'.length) :
    branchNeutralScope n' eqs' (Sum.inl i) =
      equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i]) := rfl

@[simp] theorem branchNeutralScope_inr (n' : ℕ) (eqs' : List (List (List ℕ))) (v : Fin n') :
    branchNeutralScope n' eqs' (Sum.inr v) = {v} := rfl

theorem checkVarsLt_eq_true_iff {n : ℕ} {sys : List (List (List ℕ))} :
    checkVarsLt n sys = true ↔ ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n := by
  simp only [checkVarsLt, List.all_eq_true, decide_eq_true_eq]

theorem checkCanonicalMonomial_eq_true_iff {m : List ℕ} :
    checkCanonicalMonomial m = true ↔ IsCanonicalMonomial m := by
  unfold checkCanonicalMonomial IsCanonicalMonomial; rw [List.pairwise_iff_getElem]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h j i hj hi hji => ?_, fun h i hi j hji => ?_⟩
  · simpa only [List.getD_eq_getElem m 0 hj, List.getD_eq_getElem m 0 hi] using h i hi j hji
  · rw [List.getD_eq_getElem m 0 (lt_trans hji hi), List.getD_eq_getElem m 0 hi]
    exact h j i (lt_trans hji hi) hi hji

theorem checkCanonicalEquation_eq_true_iff {eq : List (List ℕ)} :
    checkCanonicalEquation eq = true ↔ IsCanonicalEquation eq := by
  unfold checkCanonicalEquation IsCanonicalEquation; rw [List.Nodup, List.pairwise_iff_getElem]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, checkCanonicalMonomial_eq_true_iff]
  refine and_congr_left fun _ => ⟨fun h j i hj hi hji => ?_, fun h i hi j hji => ?_⟩
  · simpa only [List.getD_eq_getElem eq [] hj, List.getD_eq_getElem eq [] hi] using h i hi j hji
  · rw [List.getD_eq_getElem eq [] (lt_trans hji hi), List.getD_eq_getElem eq [] hi]
    exact h j i (lt_trans hji hi) hi hji

theorem checkCanonicalSystem_eq_true_iff {sys : List (List (List ℕ))} :
    checkCanonicalSystem sys = true ↔ ∀ eq ∈ sys, IsCanonicalEquation eq := by
  simp only [checkCanonicalSystem, List.all_eq_true, checkCanonicalEquation_eq_true_iff]

/-- Unconditional agreement between `countSystemExhaustive` and `HeavyBranchFold.rootCount`. -/
theorem countSystemExhaustive_eq_rootCount (n : ℕ) (sys : List (List (List ℕ))) :
    ExhaustiveCountFallback.countSystemExhaustive (n, sys) = HeavyBranchFold.rootCount n sys := by
  rw [ExhaustiveCountFallback.countSystemExhaustive_eq_card_filter, HeavyBranchFold.rootCount]
  congr 1; ext σ; simp only [mem_filter, mem_univ, true_and]
  have hfun : (fun v => (List.ofFn σ).getD v false) = HeavyBranchFold.extendAssignment σ := by
    funext v; by_cases hv : v < n
    · rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hv),
        List.getElem_ofFn, HeavyBranchFold.extendAssignment, dite_eq_left hv]
    · rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega),
        HeavyBranchFold.extendAssignment, dite_eq_right hv]
  rw [hfun]

theorem card_equationScope_toFinsetEquation (n : ℕ) (eq : List (List ℕ)) :
    #(equationScope (HeavyBranchFold.toFinsetEquation n eq)) = scopeWidthOn n eq := by
  rw [scopeWidthOn, List.countP_range_eq_card_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, HeavyBranchFold.mem_equationScope_toFinsetEquation]

theorem scopeWidthOn_eq_length_equationVars {n : ℕ} {eq : List (List ℕ)}
    (hvars : ∀ m ∈ eq, ∀ v ∈ m, v < n) : scopeWidthOn n eq = (equationVars eq).length := by
  have hnd : (equationVars eq).Nodup := nodup_sortDedup _
  rw [← card_equationScope_toFinsetEquation, ← List.toFinset_card_of_nodup hnd,
    ← HeavyBranchFold.image_equationScope_toFinsetEquation hvars, card_image_of_injective _
      Fin.val_injective]

theorem length_mem_le_sysMaxDegree {sys : List (List (List ℕ))} {eq : List (List ℕ)}
    (heq : eq ∈ sys) {m : List ℕ} (hm : m ∈ eq) : m.length ≤ sysMaxDegree sys :=
  List.le_max_of_mem
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨eq, heq, hm⟩)))

theorem sysMaxDegree_le_iff {sys : List (List (List ℕ))} {k : ℕ} :
    sysMaxDegree sys ≤ k ↔ ∀ eq ∈ sys, ∀ m ∈ eq, m.length ≤ k := by
  change (0 :: sys.flatten.map List.length).max (by simp) ≤ k ↔ _
  simp only [List.max_le_iff, List.mem_cons, forall_eq_or_imp, Nat.zero_le, true_and,
    List.mem_map, List.mem_flatten]
  exact ⟨fun h eq heq m hm => h m.length ⟨m, ⟨eq, heq, hm⟩, rfl⟩,
    fun h _ ⟨m, ⟨eq, heq, hm⟩, hm_eq⟩ => hm_eq ▸ h eq heq m hm⟩

theorem one_le_branchMaxFactorIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) :
    1 ≤ branchMaxFactorIncidence n' eqs' := Nat.succ_pos _

theorem one_le_branchMaxFactorWidth (n' : ℕ) (eqs' : List (List (List ℕ))) :
    1 ≤ branchMaxFactorWidth n' eqs' := List.le_max_of_mem List.mem_cons_self

theorem le_branchAugmentedIncidence (n' : ℕ) (eqs' : List (List (List ℕ))) :
    n' ≤ branchAugmentedIncidence n' eqs' := Nat.le_add_left _ _

private theorem varIncidence_toFinsetEquation_eq_varDegree (n' : ℕ) (eqs' : List (List (List ℕ)))
    (v : Fin n') :
    varIncidence (univ : Finset (Fin eqs'.length))
      (fun i : Fin eqs'.length => equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i])) v =
      varDegree (v : ℕ) eqs' := by
  simp only [varIncidence, varDegree, List.countP_eq_card_filter_getElem,
    decide_eq_true_eq, HeavyBranchFold.mem_equationScope_toFinsetEquation, List.any_eq_true,
    mem_equationVars]

theorem sum_card_branchNeutralScope (n' : ℕ) (eqs' : List (List (List ℕ))) :
    (∑ f : Fin eqs'.length ⊕ Fin n', #(branchNeutralScope n' eqs' f)) =
      branchAugmentedIncidence n' eqs' := by
  change totalIncidence (univ : Finset (Fin eqs'.length ⊕ Fin n')) (branchNeutralScope n' eqs') = _
  rw [← withNeutralFactors_univ, branchNeutralScope, totalIncidence_withNeutralFactors,
    Fintype.card_fin, branchAugmentedIncidence]; congr 1
  rw [totalIncidence, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun i _ => card_equationScope_toFinsetEquation n' eqs'[i]

theorem varIncidence_branchNeutralScope_le (n' : ℕ) (eqs' : List (List (List ℕ))) (v : Fin n') :
    #{f : Fin eqs'.length ⊕ Fin n' | v ∈ branchNeutralScope n' eqs' f} ≤
      branchMaxFactorIncidence n' eqs' := by
  change varIncidence (univ : Finset (Fin eqs'.length ⊕ Fin n'))
      (branchNeutralScope n' eqs') v ≤ _
  rw [← withNeutralFactors_univ, branchNeutralScope, varIncidence_withNeutralFactors,
    varIncidence_toFinsetEquation_eq_varDegree, branchMaxFactorIncidence]
  exact Nat.succ_le_succ (List.le_max_of_mem (l := 0 :: (List.range n').map (varDegree · eqs'))
    (List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.mem_range.mpr v.isLt))))

theorem card_branchNeutralScope_le (n' : ℕ) (eqs' : List (List (List ℕ)))
    (f : Fin eqs'.length ⊕ Fin n') :
    #(branchNeutralScope n' eqs' f) ≤ branchMaxFactorWidth n' eqs' :=
  card_withNeutralScope_le (one_le_branchMaxFactorWidth n' eqs')
    (fun i : Fin eqs'.length => (card_equationScope_toFinsetEquation n' eqs'[i]).trans_le
      (List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem i.isLt)))))
    f

theorem branchAugmentedIncidence_le_mul (n' : ℕ) (eqs' : List (List (List ℕ))) :
    branchAugmentedIncidence n' eqs' ≤ branchMaxFactorIncidence n' eqs' * n' := by
  have hle := totalIncidence_withNeutralFactors_le (I := (univ : Finset (Fin eqs'.length)))
    (scope := fun i => equationScope (HeavyBranchFold.toFinsetEquation n' eqs'[i]))
    (b₀ := ((List.range n').map fun v => varDegree v eqs').foldl max 0)
    (fun v => (varIncidence_toFinsetEquation_eq_varDegree n' eqs' v).trans_le
      (List.le_max_of_mem (l := 0 :: (List.range n').map (varDegree · eqs'))
        (List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.mem_range.mpr v.isLt)))))
  rw [withNeutralFactors_univ, ← branchNeutralScope, Fintype.card_fin,
    ← branchMaxFactorIncidence, totalIncidence] at hle
  rwa [← sum_card_branchNeutralScope]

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
  refine ⟨hβ1, hβ_le, ?_⟩; unfold checkBranchFeasible
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkVarsLt_eq_true_iff,
    checkCanonicalSystem_eq_true_iff]
  exact ⟨⟨⟨hn_guard, hvars⟩, hcan⟩, hsched⟩

/-! ### 3. Polynomial-Time Certificates for Checkers and Schedule Builders -/

section PolyTimeHelpers

open ComputableInPolyTime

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

@[fun_prop]
theorem computableInPolyTime_checkCanonicalSystem :
    ComputableInPolyTime checkCanonicalSystem encSparseSystem encBool := by
  realize_ppt [checkCanonicalSystem]

@[fun_prop]
theorem computableInPolyTime_scopeWidthOn :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => scopeWidthOn p.1 p.2)
      (encProd encUnary encSparseEquation) encUnary := by
  realize_ppt [scopeWidthOn]

@[fun_prop]
theorem computableInPolyTime_sysMaxDegree :
    ComputableInPolyTime sysMaxDegree encSparseSystem encUnary :=
  (unary_foldl_max 0).comp' ((map (length_list encNat)).comp' (flatten (encList encNat)))

@[fun_prop]
theorem computableInPolyTime_branchMaxFactorIncidence :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => branchMaxFactorIncidence p.1 p.2)
      (encProd encUnary encSparseSystem) encNat := by
  have := unary_foldl_max 0
  realize_ppt [branchMaxFactorIncidence]

@[fun_prop]
theorem computableInPolyTime_branchMaxFactorWidth :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => branchMaxFactorWidth p.1 p.2)
      (encProd encUnary encSparseSystem) encNat := by
  have := unary_foldl_max 1
  realize_ppt [branchMaxFactorWidth]

@[fun_prop]
theorem computableInPolyTime_branchAugmentedIncidence :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => branchAugmentedIncidence p.1 p.2)
      (encProd encUnary encSparseSystem) encNat := by
  realize_ppt [branchAugmentedIncidence]

@[fun_prop]
theorem computableInPolyTime_prepareBranchEvalInput :
    ComputableInPolyTime prepareBranchEvalInput
      (encProd encUnary encSparseSystem) encBranchEvalInput := by
  polytime [prepareBranchEvalInput]

@[fun_prop]
theorem computableInPolyTime_checkBranchFeasible (N₀_branch : ℕ) :
    ComputableInPolyTime (checkBranchFeasible N₀_branch)
      (encProd encUnary encSparseSystem) encBool := by
  polytime [checkBranchFeasible]

@[fun_prop]
theorem computableInPolyTime_checkTopFeasible (N₀_top : ℕ) :
    ComputableInPolyTime (checkTopFeasible N₀_top) encSparseSystemInput encBool := by
  realize_ppt [checkTopFeasible]

@[fun_prop]
theorem computableInPolyTime_toBranchInput :
    ComputableInPolyTime toBranchInput encSparseSystemInput HeavyBranchFold.encBranchInput := by
  open scoped HeavyBranchFold in fun_prop [toBranchInput]

@[fun_prop]
theorem computableInPolyTime_mkPaperSparseInput :
    ComputableInPolyTime (fun (((n, k_deg), eqs) : (ℕ × ℕ) × List (List (List ℕ))) =>
        mkPaperSparseInput n k_deg eqs)
      (encProd (encProd encUnary encUnary) encSparseSystem) encSparseSystemInput := by
  polytime [mkPaperSparseInput]

end PolyTimeHelpers

/-! ### 4. Semantic Exactness & Heavy-Branching Invariants (§5.5, pp. 38–39) -/

section SemanticExactness

variable {N₀_top N₀_branch : ℕ} {branchEval : BranchEvalInput → ℕ}

/-- When `branchEval` is exact on feasible branches, `guardedBranchSolver = rootCount` always. -/
theorem guardedBranchSolver_eq_rootCount
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (n' : ℕ) (eqs' : List (List (List ℕ))) :
    guardedBranchSolver N₀_branch branchEval n' eqs' = HeavyBranchFold.rootCount n' eqs' := by
  unfold guardedBranchSolver; cases h : checkBranchFeasible N₀_branch (n', eqs')
  · simp only [Bool.false_eq_true, ↓reduceIte, countSystemExhaustive_eq_rootCount]
  · simp only [↓reduceIte]; exact hbranch n' eqs' h

/-- When `branchEval ≤ 2 ^ n'` on feasible inputs, `guardedBranchSolver ≤ 2 ^ n'` everywhere. -/
theorem guardedBranchSolver_le_two_pow
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (n' : ℕ) (eqs' : List (List (List ℕ))) :
    guardedBranchSolver N₀_branch branchEval n' eqs' ≤ 2 ^ n' := by
  unfold guardedBranchSolver; cases h : checkBranchFeasible N₀_branch (n', eqs')
  · simp only [Bool.false_eq_true, ↓reduceIte, countSystemExhaustive_eq_rootCount]
    exact HeavyBranchFold.rootCount_le_two_pow n' eqs'
  · simp only [↓reduceIte]; exact hbound n' eqs' h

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
    checkCanonicalSystem_eq_true_iff, sysMaxDegree_le_iff]; tauto

/-- **Pointwise unconditional exactness (§5.5)**: `countSparsePolySystem = rootCount` always. -/
theorem countSparsePolySystem_eq_rootCount
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (inp : SparseSystemInput) :
    countSparsePolySystem N₀_top N₀_branch branchEval inp =
      HeavyBranchFold.rootCount inp.numVars inp.equations := by
  unfold countSparsePolySystem; cases hx : checkTopFeasible N₀_top inp
  · simp only [Bool.false_eq_true, ↓reduceIte, countSystemExhaustive_eq_rootCount]
  · simp only [↓reduceIte]; obtain ⟨_, _, hvars, _, _, _⟩ := checkTopFeasible_eq_true_iff.mp hx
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

/-- Markov heavy-variable bound (§5.5, p. 38): `M_eqs * s_div ≤ b₀ * n → |S| ≤ n / s_div`. -/
theorem length_heavyVarList_le_div_of_incidence {n b₀ s_div : ℕ} {eqs : List (List (List ℕ))}
    (hb₀ : 1 ≤ b₀) (hs : 1 ≤ s_div) (hvars : ∀ eq ∈ eqs, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hM : (eqs.map (scopeWidthOn n)).sum * s_div ≤ b₀ * n) :
    (HeavyBranchFold.heavyVarList n b₀ eqs).length ≤ n / s_div := by
  have heq_sum : (eqs.map fun eq => (equationVars eq).length) = eqs.map (scopeWidthOn n) :=
    List.map_congr_left fun eq heq => (scopeWidthOn_eq_length_equationVars (hvars eq heq)).symm
  have hdiv := HeavyBranchFold.length_heavyVarList_le_div n eqs hb₀; rw [heq_sum] at hdiv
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
    have := Nat.clog_pos Nat.one_lt_two (by omega : 1 < n); omega
  set M := branchAugmentedIncidence n eqs
  set s := max 1 (ParameterCheck.heavyIncidenceCutoff 1 n)
  set b₀ := max 1 (ParameterCheck.heavyIncidenceCutoff M n)
  have hs_eq : s = (Nat.clog 2 n - 1).sqrt + 1 := by
    have hc : ParameterCheck.heavyIncidenceCutoff 1 n = (Nat.clog 2 n - 1).sqrt + 1 := by
      unfold ParameterCheck.heavyIncidenceCutoff; simp only [hlam_nz, ↓reduceIte]
      rw [show 1 + n - 1 = n by omega, Nat.div_self (by omega : 0 < n), one_mul]
    dsimp only [s]; rw [hc]; omega
  have hM_le : M ≤ ((M + n - 1) / n) * n := by
    have := Nat.div_add_mod (M + n - 1) n; have := Nat.mod_lt (M + n - 1) (by omega : 0 < n)
    rw [Nat.mul_comm]; omega
  have hb₀_ge : ((M + n - 1) / n) * s ≤ b₀ := by
    refine le_trans ?_ (le_max_right 1 (ParameterCheck.heavyIncidenceCutoff M n))
    unfold ParameterCheck.heavyIncidenceCutoff; simp only [hlam_nz, ↓reduceIte, ← hs_eq, le_rfl]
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
    simp only [List.mem_cons, forall_eq_or_imp]; refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact hvd' v (List.mem_range.mp hv)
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
    have := Nat.mul_le_mul_right L' hL'2; rw [sq]; omega
  exact (Nat.pow_le_pow_left hclog_le α).trans_eq (Nat.pow_mul L' 2 α).symm

/-! ### 5. Native Resource Certificates & Split Time / Polynomial-Space Bounds -/

section ResourceCertificates

variable {branchEval : BranchEvalInput → ℕ}

/-- Selected-branch `NativeCertificate` for `guardedBranchSolver N₀_branch branchEval`. -/
noncomputable def guardedBranchCertificate (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) :
    NativeCertificate (fun p : ℕ × List (List (List ℕ)) =>
      guardedBranchSolver N₀_branch branchEval p.1 p.2)
      (encProd encUnary encSparseSystem) encNat :=
  ExhaustiveCountFallback.guardedBranchOfPolyTime
    (computableInPolyTime_checkBranchFeasible N₀_branch)
    (cBranch.comp (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput))
    ExhaustiveCountFallback.countSystemExhaustiveCertificate

/-- Exact time equation for `guardedBranchCertificate` in external `module` mode. -/
@[simp] theorem guardedBranchCertificate_time (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (p : ℕ × List (List (List ℕ))) :
    (guardedBranchCertificate N₀_branch cBranch).time p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_checkBranchFeasible N₀_branch)).time p +
        if checkBranchFeasible N₀_branch p then
          (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput).time p +
            cBranch.time (prepareBranchEvalInput p)
        else ExhaustiveCountFallback.countSystemExhaustiveCertificate.time p := by
  simp only [guardedBranchCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time]

/-- Exact workspace equation for `guardedBranchCertificate` in external `module` mode. -/
@[simp] theorem guardedBranchCertificate_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (p : ℕ × List (List (List ℕ))) :
    (guardedBranchCertificate N₀_branch cBranch).space p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_checkBranchFeasible N₀_branch)).space p +
        if checkBranchFeasible N₀_branch p then
          (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput).space p +
            cBranch.space (prepareBranchEvalInput p)
        else ExhaustiveCountFallback.countSystemExhaustiveCertificate.space p := by
  simp only [guardedBranchCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_space, NativeCertificate.comp_space]

private theorem exists_fallback_time_bound {α : Type} {size nOf ov t P Q : α → ℕ}
    (hov : PolyBounded size ov) (hP : PolyBounded size P) (hQ : PolyBounded size Q)
    (hT : ∀ x, t x ≤ (2 ^ nOf x + 1) * P x + Q x) :
    ∃ C d : ℕ, ∀ x, ov x + t x ≤ C * ((2 ^ nOf x + 1) * (size x + 1) ^ d) := by
  obtain ⟨C, d, hCd⟩ := (hP.add (hov.add hQ)).exists_le
  refine ⟨C, d, fun x => ?_⟩
  have h1 : t x ≤ (2 ^ nOf x + 1) * P x + Q x := hT x
  have h2 : P x + (ov x + Q x) ≤ C * (size x + 1) ^ d := hCd x
  have hpos : 1 ≤ 2 ^ nOf x + 1 := Nat.le_add_left 1 _
  calc ov x + t x
      ≤ (2 ^ nOf x + 1) * P x + (ov x + Q x) := by omega
    _ ≤ (2 ^ nOf x + 1) * P x + (2 ^ nOf x + 1) * (ov x + Q x) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hpos) _
    _ = (2 ^ nOf x + 1) * (P x + (ov x + Q x)) := by ring
    _ ≤ (2 ^ nOf x + 1) * (C * (size x + 1) ^ d) := Nat.mul_le_mul_left _ h2
    _ = C * ((2 ^ nOf x + 1) * (size x + 1) ^ d) := by rw [Nat.mul_left_comm]

/-- Polynomial-overhead upper bound on `guardedBranchCertificate.time` on feasible branches. -/
theorem guardedBranchCertificate_time_le_of_feasible (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) :
    ∃ C d : ℕ, ∀ p : ℕ × List (List (List ℕ)),
      checkBranchFeasible N₀_branch p = true →
      (guardedBranchCertificate N₀_branch cBranch).time p ≤
        cBranch.time (prepareBranchEvalInput p) +
          C * ((encProd encUnary encSparseSystem p).length + 1) ^ d := by
  have h1 :=
    (NativeCertificate.ofPolyTime_isPolynomial
      (computableInPolyTime_checkBranchFeasible N₀_branch)).1
  have h2 :=
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_prepareBranchEvalInput).1
  obtain ⟨C, d, hCd⟩ := (h1.add h2).exists_le
  refine ⟨C, d, fun p hp => ?_⟩
  simp only [guardedBranchCertificate_time, hp, ↓reduceIte]
  have h := hCd p
  omega

/-- Exhaustive fallback bound on `guardedBranchCertificate.time` when `checkBranchFeasible`
fails. -/
theorem guardedBranchCertificate_time_le_of_not_feasible (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) :
    ∃ C d : ℕ, ∀ p : ℕ × List (List (List ℕ)),
      checkBranchFeasible N₀_branch p = false →
      (guardedBranchCertificate N₀_branch cBranch).time p ≤
        C * ((2 ^ p.1 + 1) * ((encProd encUnary encSparseSystem p).length + 1) ^ d) := by
  obtain ⟨P_ex, Q_ex, hP, hQ, hT⟩ := ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hok :=
    (NativeCertificate.ofPolyTime_isPolynomial
      (computableInPolyTime_checkBranchFeasible N₀_branch)).1
  obtain ⟨C, d, hCd⟩ := exists_fallback_time_bound hok hP hQ hT
  refine ⟨C, d, fun p hp => ?_⟩
  simp only [guardedBranchCertificate_time, hp, Bool.false_eq_true, ↓reduceIte]
  exact hCd p

/-- Polynomial workspace preservation for `guardedBranchCertificate`. -/
theorem polyBounded_guardedBranchCertificate_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun p : ℕ × List (List (List ℕ)) => (encProd encUnary encSparseSystem p).length)
      (guardedBranchCertificate N₀_branch cBranch).space :=
  ExhaustiveCountFallback.polyBounded_branch_space
    (NativeCertificate.ofPolyTime (computableInPolyTime_checkBranchFeasible N₀_branch)) _ _
    (NativeCertificate.ofPolyTime_isPolynomial _).2
    ((NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_prepareBranchEvalInput).2.add
      (hs.comp computableInPolyTime_prepareBranchEvalInput.polyBounded_length))
    ExhaustiveCountFallback.polyBounded_countSystemExhaustive_space

/-- Constant-threshold branch-fallback time bound when `checkBranchFeasible = false → p.1 < N₁`. -/
theorem exists_guardedBranchCertificate_time_le (N₀_branch N₁ : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) :
    ∃ C_br d_br : ℕ, ∀ p : ℕ × List (List (List ℕ)),
      (checkBranchFeasible N₀_branch p = false → p.1 < N₁) →
      (guardedBranchCertificate N₀_branch cBranch).time p ≤
        (if checkBranchFeasible N₀_branch p then cBranch.time (prepareBranchEvalInput p) else 0) +
          C_br * ((encProd encUnary encSparseSystem p).length + 1) ^ d_br := by
  have hok :=
    NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_checkBranchFeasible N₀_branch)
  have hp := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_prepareBranchEvalInput
  obtain ⟨P_ex, Q_ex, hP, hQ, ht_ex⟩ := ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hpoly : PolyBounded
      (fun p : ℕ × List (List (List ℕ)) => (encProd encUnary encSparseSystem p).length)
      (fun p => (NativeCertificate.ofPolyTime
          (computableInPolyTime_checkBranchFeasible N₀_branch)).time p +
        (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput).time p +
        ((2 ^ N₁ + 1) * P_ex p + Q_ex p)) := by growth_poly
  obtain ⟨C_br, d_br, hCd⟩ := hpoly.exists_le
  refine ⟨C_br, d_br, fun ⟨n', eqs'⟩ hthresh => ?_⟩
  simp only [guardedBranchCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time]
  have hbound := hCd (n', eqs')
  cases h : checkBranchFeasible N₀_branch (n', eqs')
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hpow : 2 ^ n' ≤ 2 ^ N₁ := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (hthresh h))
    have hex := (ht_ex (n', eqs')).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hpow 1)) _)
    omega
  · simp only [↓reduceIte]; omega

/-- Native certificate for `HeavyBranchFold.countByBranching (guardedBranchSolver ...)`. -/
noncomputable def guardedBranchingCertificate (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (HeavyBranchFold.countByBranching (guardedBranchSolver N₀_branch branchEval))
      HeavyBranchFold.encBranchInput encNat :=
  let csolver := guardedBranchCertificate N₀_branch cBranch
  { time := fun inp =>
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        (2 ^ inp.vars.length + 1) *
          (HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
            HeavyBranchFold.maxReducedCost csolver.time inp)
    space := fun inp => HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
      HeavyBranchFold.maxReducedCost csolver.space inp
    computes := HeavyBranchFold.countByBranching_computableInO csolver
      (HeavyBranchFold.maxReducedCost csolver.time) (HeavyBranchFold.maxReducedCost csolver.space)
      (fun _ _ _ n' sys' _ => guardedBranchSolver_le_two_pow hbound n' sys')
      (fun _ _ hidx _ _ hred => HeavyBranchFold.le_maxReducedCost csolver.time hidx hred)
      (fun _ _ hidx _ _ hred => HeavyBranchFold.le_maxReducedCost csolver.space hidx hred) }

/-- Exact time equation for `guardedBranchingCertificate` in external `module` mode. -/
@[simp] theorem guardedBranchingCertificate_time (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : HeavyBranchFold.BranchInput) :
    (guardedBranchingCertificate N₀_branch cBranch hbound).time inp =
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        (2 ^ inp.vars.length + 1) *
          (HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
            HeavyBranchFold.maxReducedCost
              (guardedBranchCertificate N₀_branch cBranch).time inp) := by
  simp only [guardedBranchingCertificate]

/-- Exact workspace equation for `guardedBranchingCertificate` in external `module` mode. -/
@[simp] theorem guardedBranchingCertificate_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : HeavyBranchFold.BranchInput) :
    (guardedBranchingCertificate N₀_branch cBranch hbound).space inp =
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        HeavyBranchFold.maxReducedCost
          (guardedBranchCertificate N₀_branch cBranch).space inp := by
  simp only [guardedBranchingCertificate]

/-- Reduced-branch upper bound on `guardedBranchingCertificate.time`. -/
theorem guardedBranchingCertificate_time_le (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : HeavyBranchFold.BranchInput) {R_branch : ℕ}
    (hR : ∀ idx < 2 ^ inp.vars.length, ∀ n' sys',
      HeavyBranchFold.prepareBranch inp.numVars inp.vars
          (lowBits inp.vars.length idx) inp.system = .reduced n' sys' →
        (guardedBranchCertificate N₀_branch cBranch).time (n', sys') ≤ R_branch) :
    (guardedBranchingCertificate N₀_branch cBranch hbound).time inp ≤
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        (2 ^ inp.vars.length + 1) *
          (HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
            R_branch) := by
  rw [guardedBranchingCertificate_time]
  have hmax : HeavyBranchFold.maxReducedCost
      (guardedBranchCertificate N₀_branch cBranch).time inp ≤ R_branch := by
    cases inp with
    | mk n S eqs => exact HeavyBranchFold.maxReducedCost_le hR
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmax _)) _

private theorem polyBounded_maxReducedCost_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun b : HeavyBranchFold.BranchInput => (HeavyBranchFold.encBranchInput b).length)
      (HeavyBranchFold.maxReducedCost (guardedBranchCertificate N₀_branch cBranch).space) := by
  obtain ⟨cs, ds, hcs⟩ :=
    (polyBounded_guardedBranchCertificate_space N₀_branch cBranch hs).exists_le
  refine (NativeCertificate.polyBounded_pow_of_polyBounded PolyBounded.self cs ds).mono fun b => ?_
  refine HeavyBranchFold.maxReducedCost_le fun _ _ n' sys' hred => (hcs (n', sys')).trans ?_
  exact Nat.mul_le_mul_left cs
    (Nat.pow_le_pow_left (Nat.add_le_add_right (HeavyBranchFold.length_enc_reduced_le hred) 1) ds)

/-- Independent polynomial workspace preservation for `guardedBranchingCertificate`. -/
theorem polyBounded_guardedBranchingCertificate_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun inp => (HeavyBranchFold.encBranchInput inp).length)
      (guardedBranchingCertificate N₀_branch cBranch hbound).space := by
  have heq : (guardedBranchingCertificate N₀_branch cBranch hbound).space = fun inp =>
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        HeavyBranchFold.maxReducedCost (guardedBranchCertificate N₀_branch cBranch).space inp :=
    funext (guardedBranchingCertificate_space N₀_branch cBranch hbound)
  rw [heq]
  exact HeavyBranchFold.polyBounded_branchWorkspace
    (polyBounded_maxReducedCost_space N₀_branch cBranch hs)

/-- Projection `(numVars, equations)` is polynomial-time on `SparseSystemInput`. -/
theorem computableInPolyTime_exhaustProj :
    ComputableInPolyTime (fun inp : SparseSystemInput => (inp.numVars, inp.equations))
      encSparseSystemInput (encProd encUnary encSparseSystem) := by
  fun_prop

/-- **Full native certificate for `countSparsePolySystem N₀_top N₀_branch branchEval`** (§5.5). -/
noncomputable def sparsePolyCounterCertificate (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (countSparsePolySystem N₀_top N₀_branch branchEval)
      encSparseSystemInput encNat :=
  ExhaustiveCountFallback.guardedBranchOfPolyTime (computableInPolyTime_checkTopFeasible N₀_top)
    ((guardedBranchingCertificate N₀_branch cBranch hbound).comp
      (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput))
    (ExhaustiveCountFallback.countSystemExhaustiveCertificate.comp
      (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj))

/-- Exact time equation for `sparsePolyCounterCertificate` in external `module` mode. -/
@[simp] theorem sparsePolyCounterCertificate_time (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : SparseSystemInput) :
    (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp =
      (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top)).time inp +
        if checkTopFeasible N₀_top inp then
          (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput).time inp +
            (guardedBranchingCertificate N₀_branch cBranch hbound).time (toBranchInput inp)
        else
          (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).time inp +
            ExhaustiveCountFallback.countSystemExhaustiveCertificate.time
              (inp.numVars, inp.equations) := by
  simp only [sparsePolyCounterCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time]

/-- Exact workspace equation for `sparsePolyCounterCertificate` in external `module` mode. -/
@[simp] theorem sparsePolyCounterCertificate_space (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : SparseSystemInput) :
    (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).space inp =
      (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top)).space inp +
        if checkTopFeasible N₀_top inp then
          (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput).space inp +
            (guardedBranchingCertificate N₀_branch cBranch hbound).space (toBranchInput inp)
        else
          (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).space inp +
            ExhaustiveCountFallback.countSystemExhaustiveCertificate.space
              (inp.numVars, inp.equations) := by
  simp only [sparsePolyCounterCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_space, NativeCertificate.comp_space]

/-- **Independent polynomial workspace (§5.5, p. 39)** for `sparsePolyCounterCertificate`. -/
theorem polyBounded_sparsePolyCounterCertificate_space (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun inp => (encSparseSystemInput inp).length)
      (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).space := by
  have hs_br := HeavyBranchFold.polyBounded_branchWorkspace
    (polyBounded_maxReducedCost_space N₀_branch cBranch hs)
  have hto := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_toBranchInput
  have hpr := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_exhaustProj
  exact ExhaustiveCountFallback.polyBounded_branch_space
    (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top))
    ((guardedBranchingCertificate N₀_branch cBranch hbound).comp
      (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput))
    _ (NativeCertificate.ofPolyTime_isPolynomial _).2
    (hto.2.add (hs_br.comp computableInPolyTime_toBranchInput.polyBounded_length))
    (hpr.2.add (ExhaustiveCountFallback.polyBounded_countSystemExhaustive_space.comp
      computableInPolyTime_exhaustProj.polyBounded_length))

/-- **Feasible-regime multi-branch time bound (§5.5)**: `≤ (2 ^ |S| + 1) * (poly + R)`. -/
theorem sparsePolyCounterCertificate_time_le_of_feasible (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C_ov d_ov : ℕ, ∀ (inp : SparseSystemInput) (R_branch : ℕ),
      let S := HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations
      checkTopFeasible N₀_top inp = true →
      (∀ idx < 2 ^ S.length,
        ∀ n' sys', HeavyBranchFold.prepareBranch inp.numVars S (lowBits S.length idx)
          inp.equations = .reduced n' sys' →
          (guardedBranchCertificate N₀_branch cBranch).time (n', sys') ≤ R_branch) →
      (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp ≤
        (2 ^ S.length + 1) *
          (C_ov * ((encSparseSystemInput inp).length + 1) ^ d_ov + R_branch) := by
  have hok :=
    NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_checkTopFeasible N₀_top)
  have hto := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_toBranchInput
  have hstep : PolyBounded (fun inp => (encSparseSystemInput inp).length)
      (fun inp => HeavyBranchFold.stepOverhead
        (HeavyBranchFold.encBranchInput (toBranchInput inp)).length) := by growth_poly
  obtain ⟨C_ov, d_ov, hCov⟩ := ((hok.1.add hto.1).add (hstep.add hstep)).exists_le
  refine ⟨C_ov, d_ov, fun inp R_branch htop hR => ?_⟩
  have hmax : HeavyBranchFold.maxReducedCost (guardedBranchCertificate N₀_branch cBranch).time
      (toBranchInput inp) ≤ R_branch := HeavyBranchFold.maxReducedCost_le hR
  simp only [sparsePolyCounterCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time, guardedBranchingCertificate,
    htop, ↓reduceIte]
  set S_len :=
    (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations).length
  set T_ok := (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top)).time inp
  set T_to := (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput).time inp
  set T_st :=
    HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput (toBranchInput inp)).length
  set P := C_ov * ((encSparseSystemInput inp).length + 1) ^ d_ov
  have hbase : T_ok + T_to + (T_st + T_st) ≤ P := hCov inp
  have hmul := Nat.mul_le_mul_left (2 ^ S_len + 1) (Nat.add_le_add_left hmax T_st)
  calc T_ok + (T_to + (T_st + (2 ^ S_len + 1) * (T_st + HeavyBranchFold.maxReducedCost
          (guardedBranchCertificate N₀_branch cBranch).time (toBranchInput inp))))
      ≤ (T_ok + T_to + T_st) + (2 ^ S_len + 1) * (T_st + R_branch) := by omega
    _ ≤ (2 ^ S_len + 1) * (T_ok + T_to + T_st) + (2 ^ S_len + 1) * (T_st + R_branch) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
    _ = (2 ^ S_len + 1) * (T_ok + T_to + (T_st + T_st) + R_branch) := by ring
    _ ≤ (2 ^ S_len + 1) * (P + R_branch) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hbase _)

/-- **Fallback-regime time bound (§5.5)**: when `checkTopFeasible` fails,
`sparsePolyCounterCertificate` runs in `C * ((2 ^ inp.numVars + 1) * (|inp| + 1) ^ d)` steps. -/
theorem sparsePolyCounterCertificate_time_le_of_not_feasible (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C d : ℕ, ∀ inp : SparseSystemInput,
      checkTopFeasible N₀_top inp = false →
      (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp ≤
        C * ((2 ^ inp.numVars + 1) * ((encSparseSystemInput inp).length + 1) ^ d) := by
  obtain ⟨P_ex, Q_ex, hP0, hQ0, hT⟩ :=
    ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hok :=
    (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_checkTopFeasible N₀_top)).1
  have hpr := (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_exhaustProj).1
  obtain ⟨C, d, hCd⟩ := exists_fallback_time_bound (hok.add hpr)
    (hP0.comp computableInPolyTime_exhaustProj.polyBounded_length)
    (hQ0.comp computableInPolyTime_exhaustProj.polyBounded_length)
    (fun inp => hT (inp.numVars, inp.equations))
  refine ⟨C, d, fun inp hfalse => ?_⟩
  simp only [sparsePolyCounterCertificate_time, hfalse, Bool.false_eq_true, ↓reduceIte]
  have h := hCd inp
  dsimp only at h
  omega

/-- **Subexponential real-exponent constant absorption across families (§5.5, p. 39)**: absorbs
bounded-`n` fallback regimes into `O((|encI x| + 1) ^ e * ⌈(2 : ℝ) ^ E x⌉₊)` time and poly space. -/
theorem exists_real_exp_bound_countSparsePolySystem {ι : Type} {encI : ι ↪ List Bool}
    {mk : ι → SparseSystemInput} (N₀_top N₀_branch N_lim : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs : PolyBounded (fun y => (encBranchEvalInput y).length) cBranch.space)
    (hmk : ComputableInPolyTime mk encI encSparseSystemInput)
    {E : ι → ℝ} {C_f d_f : ℕ} (hE : ∀ x, 0 ≤ E x)
    (hthresh : ∀ x, checkTopFeasible N₀_top (mk x) = false → (mk x).numVars < N_lim)
    (ht_fast : ∀ x, checkTopFeasible N₀_top (mk x) = true →
      (((guardedBranchingCertificate N₀_branch cBranch hbound).comp
        (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput)).time (mk x) : ℝ) ≤
        (C_f : ℝ) * ((encI x).length + 1 : ℝ) ^ d_f * (2 : ℝ) ^ E x) :
    ∃ e : ℕ, ∃ S : ι → ℕ, PolyBounded (fun x => (encI x).length) S ∧
      ComputableInO (fun x => countSparsePolySystem N₀_top N₀_branch branchEval (mk x))
        encI encNat (fun x => ((encI x).length + 1) ^ e * ⌈(2 : ℝ) ^ E x⌉₊) S := by
  let cMk := NativeCertificate.ofPolyTime hmk
  have hcMk := NativeCertificate.ofPolyTime_isPolynomial hmk
  let cFast0 := (guardedBranchingCertificate N₀_branch cBranch hbound).comp
    (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput)
  let cFast := cFast0.comp cMk
  let cEx := (ExhaustiveCountFallback.countSystemExhaustiveCertificate.comp
    (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj)).comp cMk
  have hok := (computableInPolyTime_checkTopFeasible N₀_top).comp hmk
  have hto := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_toBranchInput
  have hs_fast : PolyBounded (fun x => (encI x).length) cFast.space :=
    hcMk.2.add ((hto.2.add ((HeavyBranchFold.polyBounded_branchWorkspace
      (polyBounded_maxReducedCost_space N₀_branch cBranch hs)).comp
      computableInPolyTime_toBranchInput.polyBounded_length)).comp hmk.polyBounded_length)
  have hpr := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_exhaustProj
  have hs_ex : PolyBounded (fun x => (encI x).length) cEx.space :=
    hcMk.2.add ((hpr.2.add (ExhaustiveCountFallback.polyBounded_countSystemExhaustive_space.comp
      computableInPolyTime_exhaustProj.polyBounded_length)).comp hmk.polyBounded_length)
  obtain ⟨P_ex, Q_ex, hP0, hQ0, ht_ex0⟩ :=
    ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hproj_len := computableInPolyTime_exhaustProj.polyBounded_length.comp hmk.polyBounded_length
  have hQ : PolyBounded (fun x => (encI x).length)
      (fun x => cMk.time x + (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).time
        (mk x) + Q_ex ((mk x).numVars, (mk x).equations)) := by growth_poly
  obtain ⟨cm, dm, hcm⟩ := hcMk.1.exists_le
  have ht_fast' (x : ι) (hx : checkTopFeasible N₀_top (mk x) = true) :
      (cFast.time x : ℝ) ≤
        ((C_f + cm : ℕ) : ℝ) * ((encI x).length + 1 : ℝ) ^ (d_f + dm) * (2 : ℝ) ^ E x := by
    have hm1 : (cMk.time x : ℝ) ≤ (cm : ℝ) * ((encI x).length + 1 : ℝ) ^ (d_f + dm) := by
      exact_mod_cast (hcm x).trans (Nat.mul_le_mul_left cm
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left dm d_f)))
    have hp2 : ((encI x).length + 1 : ℝ) ^ d_f ≤ ((encI x).length + 1 : ℝ) ^ (d_f + dm) := by
      exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d_f dm)
    have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ E x := Real.one_le_rpow (by norm_num) (hE x)
    have hm_exp : (cMk.time x : ℝ) ≤
        (cm : ℝ) * ((encI x).length + 1 : ℝ) ^ (d_f + dm) * (2 : ℝ) ^ E x :=
      (hm1.trans_eq (mul_one _).symm).trans (mul_le_mul_of_nonneg_left htwo (by positivity))
    have hf_exp := (ht_fast x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg C_f)) (by positivity))
    have htime : cFast.time x = cMk.time x + cFast0.time (mk x) := rfl
    rw [htime]; push_cast; linarith
  obtain ⟨_, e, S, hS, _, hcomp⟩ :=
    ExhaustiveCountFallback.exists_real_exp_bound_of_guarded_fallback hok cFast cEx
      (f := fun x => countSparsePolySystem N₀_top N₀_branch branchEval (mk x))
      (fun x hx => by
        simp only [Function.comp_apply] at hx
        simp only [countSparsePolySystem, hx, ↓reduceIte]; rfl)
      (fun x hx => by
        simp only [Function.comp_apply] at hx
        simp only [countSparsePolySystem, hx, Bool.false_eq_true, ↓reduceIte]; rfl)
      hs_fast hs_ex hthresh (hP0.comp hproj_len) hQ hE ht_fast'
      (fun x _ => by
        have ht := ht_ex0 ((mk x).numVars, (mk x).equations); dsimp only at ht
        change cMk.time x + ((NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).time
          (mk x) + ExhaustiveCountFallback.countSystemExhaustiveCertificate.time
            ((mk x).numVars, (mk x).equations)) ≤ _; omega)
  exact ⟨e, S, hS, hcomp⟩

end ResourceCertificates

/-! ### 6. Context-Carrying §6.3 Parity-System Wrapper (`countContextParity`) -/

section ContextWrapper

open Cslib.Logic.PL.CNF.GreedyContext (encContextRows)

variable {C : Type} {encC : C ↪ List Bool} {nOf sDivOf b₀Of : C → ℕ} {φOf : C → Logic.PL.CNF ℕ}
variable {branchEval : BranchEvalInput → ℕ}

/-- `compileContextParityInput` is computable in polynomial time from poly-time projections. -/
theorem computableInPolyTime_compileContextParityInput (k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF) :
    ComputableInPolyTime (compileContextParityInput k_deg nOf sDivOf b₀Of φOf)
      (encContextRows encC) encSparseSystemInput := by
  fun_prop [compileContextParityInput]

/-- **Uniform `NativeCertificate` for `countContextParity`** matching `GreedyContext` (§6.3). -/
noncomputable def contextParityCertificate (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (countContextParity N₀_top N₀_branch k_deg nOf sDivOf b₀Of φOf branchEval)
      (encContextRows encC) encNat :=
  (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).comp
    (NativeCertificate.ofPolyTime
      (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ))

/-- Exact time equation for `contextParityCertificate` in external `module` mode (§6.3). -/
@[simp] theorem contextParityCertificate_time (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (p : C × List (List Bool)) :
    (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).time p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ)).time p +
        (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time
          (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p) := by
  simp only [contextParityCertificate, NativeCertificate.comp_time]

/-- Exact workspace equation for `contextParityCertificate` in external `module` mode (§6.3). -/
@[simp] theorem contextParityCertificate_space (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (p : C × List (List Bool)) :
    (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).space p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ)).space p +
        (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).space
          (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p) := by
  simp only [contextParityCertificate, NativeCertificate.comp_space]

/-- Polynomial-compilation overhead bound on `contextParityCertificate.time` (§6.3). -/
theorem contextParityCertificate_time_le (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C_ov d_ov : ℕ, ∀ p : C × List (List Bool),
      (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).time p ≤
        (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time
            (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p) +
          C_ov * ((encContextRows encC p).length + 1) ^ d_ov := by
  obtain ⟨C_ov, d_ov, hCd⟩ :=
    (NativeCertificate.ofPolyTime_isPolynomial
      (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ)).1.exists_le
  exact ⟨C_ov, d_ov, fun p => by
    rw [contextParityCertificate_time]
    have h := hCd p
    omega⟩

/-- Polynomial workspace preservation for `contextParityCertificate` (§6.3). -/
theorem polyBounded_contextParityCertificate_space (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun p => (encContextRows encC p).length)
      (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).space := by
  have hcomp := computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ
  exact (NativeCertificate.ofPolyTime_isPolynomial hcomp).2.add
    ((polyBounded_sparsePolyCounterCertificate_space N₀_top N₀_branch cBranch hbound hs_br).comp
      hcomp.polyBounded_length)

/-- **Exact agreement with `numPassing` (§6.3, Lemma 6.2)** on `Fin (nOf ctx)`. -/
theorem countContextParity_eq_numPassing {N₀_top N₀_branch k_deg : ℕ}
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (ctx : C) (φFin : Logic.PL.CNF (Fin (nOf ctx))) (rows : List (List Bool))
    (hφ_eq : φOf ctx = φFin.map (List.map fun l => ((l.1 : ℕ), l.2)))
    (hk : ∀ c ∈ φFin, c.length ≤ k_deg) :
    countContextParity N₀_top N₀_branch k_deg nOf sDivOf b₀Of φOf branchEval (ctx, rows) =
      numPassing φFin.violations (rows.map (ofList φFin.length)) := by
  have hk_nat : ∀ c ∈ φOf ctx, c.length ≤ k_deg := by
    rw [hφ_eq]; intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc; simpa only [List.length_map] using hk c₀ hc₀
  have hlen : (φOf ctx).length = φFin.length := by rw [hφ_eq, List.length_map]
  rw [countContextParity, countSparsePolySystem_eq_rootCount hbranch]
  dsimp only [compileContextParityInput]
  rw [compileParitySystemBounded_eq_compileParitySystem hk_nat, HeavyBranchFold.rootCount,
    numPassing]
  congr 1; ext σ; simp only [mem_filter, mem_univ, true_and]
  rw [evalSystem_compileParitySystem_iff_passesTests]
  change PassesTests (φOf ctx).violations (rows.map (ofList (φOf ctx).length))
      (HeavyBranchFold.extendAssignment σ) ↔
    PassesTests φFin.violations (rows.map (ofList φFin.length)) σ
  simp only [PassesTests, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hdot (r : List Bool) :
      ofList (φOf ctx).length r ⬝ᵥ (φOf ctx).violations (HeavyBranchFold.extendAssignment σ) =
        ofList φFin.length r ⬝ᵥ φFin.violations σ := by
    unfold dotProduct; rw [← (finCongr hlen.symm).sum_comp]; refine sum_congr rfl fun e _ => ?_
    simp only [finCongr_apply, ofList, Fin.val_cast, Logic.PL.CNF.violations]; congr 2
    have hget : (φOf ctx).get (e.cast hlen.symm) =
        (φFin.get e).map (fun l => ((l.1 : ℕ), l.2)) := by
      simp only [List.get_eq_getElem, Fin.val_cast, hφ_eq, List.getElem_map]
    rw [hget]; simp only [Logic.PL.Clause.eval, List.any_map]
    exact List.any_congr rfl fun l => by
      simp only [Function.comp_apply, Logic.PL.Literal.eval, HeavyBranchFold.extendAssignment_coe]
  exact forall_congr' fun r => imp_congr_right fun _ => by rw [hdot r]

end ContextWrapper

end
end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
