/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter.Core
public import CslibFrontier.Computability.PolyTime.GreedyLabelSchedule
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.ReplacementDesignBuilder
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.BooleanMeasurements
public import CslibFrontier.Computability.PolyTime.CommonCountingAccum
public import CslibFrontier.Computability.PolyTime.SparseMonomialJet
public import CslibFrontier.Computability.GenericRAM.Native.MeasurementFold
public import CslibFrontier.Computability.GenericRAM.Native.SubsetPairFold

/-!
# Executable definitions for the bounded-incidence branch evaluator (Proposition 5.3)

Pure executable bounded-incidence branch evaluator
`evalBoundedIncidenceBranch : BranchEvalInput → ℕ`, entry and design-shape guards
(`validBranchEvalParams`, `validDesignShape`), local group-override
helpers, closed step-context structures (`StageDims`, `MeasFoldBounds`, `JetDims`, `GroupEvalDims`,
`NodeScale`, `GroupMeasData`, `NodeGroupTables`, `SubsetMasks`, `GroupEvalMasks`, `GroupEvalCtx`,
`MeasStepCtx`, `SubsetStepCtx`), step bodies (`evalGroupFactorJet`, `measurementStepBody`,
`subsetPairStepBody`), and the unconditional cube upper bound
`evalBoundedIncidenceBranch_le_two_pow` for Proposition 5.3 of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
(§§3.4–3.5, §4.6, §§5.3–5.5, Proposition 5.3, and Appendix B.2–B.3, pp. 24–26, 33–34, 37–39,
48–50).

Stage-1 parameter unclamping, `ReplacementDesignData` refinement, and Stage-2 local assignment
bridges live in the umbrella `BoundedIncidenceSemantics`.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.validBranchEvalParams`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.validDesignShape`: Boolean entry and unary
  design-shape guards on `BranchEvalInput` and `ReplacementDesignData`.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.applyGroupBits`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.buildBaseAssignment`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.checkRestrictedGroup`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.buildEqRowTables`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.groupEquationsAt`: local group bit
  overrides, restricted-cube test, and precomputed per-equation replacement-row tables.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.StageDims`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.MeasFoldBounds`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.JetDims`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.GroupEvalDims`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.NodeScale`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.GroupMeasData`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.NodeGroupTables`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.SubsetMasks`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.GroupEvalMasks`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.GroupEvalCtx`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.MeasStepCtx`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.SubsetStepCtx`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.evalGroupFactorJet`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.measurementStepBody`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.subsetPairStepBody`: closed step contexts
  and step bodies for `CommonCountingAccum.streamGroupJetSum`, `MeasurementFold.run`, and
  `SubsetPairFold.run`.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.evalBoundedIncidenceBranch`: executable
  Proposition 5.3 branch evaluator `BranchEvalInput → ℕ`.

## Main results

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.evalBoundedIncidenceBranch_le_two_pow`:
  unconditional upper bound `evalBoundedIncidenceBranch inp ≤ 2 ^ n'`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§3.4–3.5, §4.6, §§5.3–5.5,
  Proposition 5.3, and Appendix B.2–B.3.
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Cslib.LinearAlgebra

public section

/-! ### 1. Entry Guard, Clamped Parameters, and Stage-1/Stage-2 Helpers -/

/-- Entry guard on `inp : BranchEvalInput` verifying structural nondegeneracy, unary parameter
bounds against `n'`, auxiliary dimension bound `r_u ^ (2 * Q_u) ≤ n'`, variable range `< n'`,
canonicality, and degree bound `≤ k'`. -/
@[expose] def validBranchEvalParams (inp : BranchEvalInput) : Bool :=
  let n' := inp.numVars
  let Q_u := min n' inp.numNodes
  let r_u := min n' inp.numGroups
  decide (1 ≤ n') && decide (2 ≤ inp.numGroups) && decide (1 ≤ inp.rowBound) &&
    decide (inp.rowBound < inp.numNodes) && decide (inp.numNodes ≤ n') &&
    decide (inp.numGroups ≤ n') && decide (inp.intervalStart + inp.rowBound ≤ inp.numNodes + 1) &&
    decide (r_u ^ (2 * Q_u) ≤ n') &&
    checkVarsLt n' inp.equations && checkCanonicalSystem inp.equations &&
    decide (sysMaxDegree inp.equations ≤ inp.maxDegree)

/-- Design-shape guard checking unary measurement-dimension and local-group size bounds on
`ReplacementDesignData` (both hold automatically under `ReplacementParams.Feasible`). -/
@[expose] def validDesignShape (n' r_u m_eq : ℕ) (data : ReplacementDesignData) : Bool :=
  decide (r_u * data.measurementMatrix.length ≤ 4 * (n' + 1) * (m_eq * n' + n' + 1)) &&
    data.varGroups.all fun gs => gs.all fun Vg => decide (Vg.length ≤ 2 * n')

/-- Override coordinates `v ∈ Vg` of `base` (of length `n'`) using local bits `ug`. -/
@[expose] def applyGroupBits (n' : ℕ) (Vg : List ℕ) (ug : List Bool) (base : List Bool) :
    List Bool :=
  (List.range n').map fun v =>
    (List.range Vg.length).foldl
      (fun cur j => if Vg.getD j n' == v then ug.getD j false else cur)
      (base.getD v false)

/-- Assemble the baseline length-`n'` assignment `x^*` from per-group representatives `reps`. -/
@[expose] def buildBaseAssignment (n' r_u : ℕ) (vGroups_t : List (List ℕ))
    (reps : List (List Bool)) : List Bool :=
  (List.range r_u).foldl
    (fun acc g => applyGroupBits n' (vGroups_t.getD g []) (reps.getD g []) acc)
    (List.replicate n' false)

/-- Check `restrictedLocalCube` membership on `Vg`: every `Vg[j]` marked in `indE` has
`ug[j] = true`. -/
@[expose] def checkRestrictedGroup (n' : ℕ) (indE : List Bool) (Vg : List ℕ) (ug : List Bool) :
    Bool :=
  (List.range Vg.length).all fun j => !(indE.getD (Vg.getD j n') false) || ug.getD j false

/-- Precompute for each equation `f < eqs'.length` and variable `v < n'` the cleared replacement
row table `data.lookupReplacementRow f v`. -/
@[expose] def buildEqRowTables (n' : ℕ) (eqs' : List (List (List ℕ)))
    (data : ReplacementDesignData) : List (List (List (List ℤ))) :=
  (List.range eqs'.length).map fun f =>
    (List.range n').map fun v => data.lookupReplacementRow f v

/-- Unary dimension parameters `(n', r_u, m_rows)` shared across measurement and subset-pair
fold contexts at a fixed interpolation node. -/
structure StageDims where
  /-- Number of variables `n'`, encoded in unary. -/
  numVars : ℕ
  /-- Clamped number of variable groups `r_u`, encoded in unary. -/
  numGroups : ℕ
  /-- Number of measurement rows `m_rows` per group, encoded in unary. -/
  measRows : ℕ

/-- Measurement-fold box bounds `(c_meas, D_cap)` passed to `MeasurementFold.run`. -/
structure MeasFoldBounds where
  /-- Clamped total measurement dimension `c_meas`, encoded in unary. -/
  measCount : ℕ
  /-- Clamped per-entry measurement radius `D_cap`, encoded in binary. -/
  entryCap : ℕ

/-- Unary Taylor-jet parameters `(J, ℓ, k')` shared across measurement and subset-pair fold
contexts. -/
structure JetDims where
  /-- Taylor jet order `J = q + 1`, encoded in unary. -/
  jetOrder : ℕ
  /-- Precision parameter `ℓ = n' + 1`, encoded in unary. -/
  precision : ℕ
  /-- Monomial degree bound `k'`, encoded in unary. -/
  maxDegree : ℕ

/-- Unary variable and Taylor-jet dimensions `(n', J, ℓ, k')` for `GroupEvalCtx`. -/
structure GroupEvalDims where
  /-- Number of variables `n'`, encoded in unary. -/
  numVars : ℕ
  /-- Taylor jet order `J = q + 1`, encoded in unary. -/
  jetOrder : ℕ
  /-- Precision parameter `ℓ = n' + 1`, encoded in unary. -/
  precision : ℕ
  /-- Monomial degree bound `k'`, encoded in unary. -/
  maxDegree : ℕ

/-- Interpolation node and cleared-denominator pair `(node, denom)` in signed binary. -/
structure NodeScale where
  /-- Interpolation node `t + 1 : ℤ`, encoded in signed binary. -/
  node : ℤ
  /-- Cleared replacement-design denominator `dDen : ℤ`, encoded in signed binary. -/
  denom : ℤ

/-- Local variable-group measurement slice `(Vg, Ctg, yg)` for `GroupEvalCtx`. -/
structure GroupMeasData where
  /-- Variable indices `Vg` assigned to group `g` at node `t`. -/
  varGroup : List ℕ
  /-- Restricted measurement matrix `Ctg` for group `g` at node `t`. -/
  measMatrix : List (List ℤ)
  /-- Target measurement slice `yg` for group `g`. -/
  targetMeas : List ℤ

/-- Per-node variable-group partition and restricted measurement matrices `(vGroups_t, grpMeas_t)`
shared by `MeasStepCtx` and `SubsetStepCtx`. -/
structure NodeGroupTables where
  /-- Per-group variable index lists `vGroups_t` at node `t`. -/
  varGroups : List (List ℕ)
  /-- Per-group restricted measurement matrices `grpMeas_t` at node `t`. -/
  groupMeasMatrices : List (List (List ℤ))

/-- Subset indicator bit masks `(indE, indU)` carried through `MeasurementFold.run`. -/
structure SubsetMasks where
  /-- Indicator bit mask `indE` for the restricted subset `E`. -/
  indE : List Bool
  /-- Indicator bit mask `indU` for the evaluation subset `U`. -/
  indU : List Bool

/-- Subset indicator bit masks and baseline assignment `(indE, indU, baseAssignment)` for
`GroupEvalCtx`. -/
structure GroupEvalMasks where
  /-- Indicator bit mask `indE` for the restricted subset `E`. -/
  indE : List Bool
  /-- Indicator bit mask `indU` for the evaluation subset `U`. -/
  indU : List Bool
  /-- Baseline length-`n'` assignment `x^*` assembled from Pass-1 group representatives. -/
  baseAssignment : List Bool

/-- Context bundle for `evalGroupFactorJet` inside `CommonCountingAccum.streamGroupJetSum`:
`((n', J, ℓ, k'), (node, denom), (Vg, Ctg, yg), (indE, indU, xStar), groupEqs)` where each pair in
`groupEqs` is `(eq, rowsCoeffs_f)` for an equation in group `g` at `t`. -/
structure GroupEvalCtx extends GroupEvalDims, NodeScale, GroupMeasData, GroupEvalMasks where
  /-- Precollected `(eq, rowsCoeffs_f)` pairs for equations assigned to group `g` at node `t`. -/
  groupEqs : List (List (List ℕ) × List (List (List ℤ)))

/-- Closed local-cube summand for `CommonCountingAccum.streamGroupJetSum`: returns `0` unless `ug`
belongs to the `indE`-restricted local cube and matches measurement slice `yg`, in which case it
evaluates the product of cleared parity-factor jets over equations assigned to group `g` at `t`. -/
@[expose] def evalGroupFactorJet (p : GroupEvalCtx × (ℕ × List Bool)) : JetRows :=
  let (ctx, (_, ug)) := p
  if checkRestrictedGroup ctx.numVars ctx.indE ctx.varGroup ug &&
      decide (BooleanMeasurements.evalBoolMatrix ctx.measMatrix ug = ctx.targetMeas) then
    let x := applyGroupBits ctx.numVars ctx.varGroup ug ctx.baseAssignment
    let factors := ctx.groupEqs.map fun eqPair =>
      let varJets := evalAffineInputZJetTable ctx.jetOrder ctx.node eqPair.2 ctx.indU x
      evalEquationParityFactorJet ctx.jetOrder ctx.precision ctx.maxDegree ctx.denom varJets
        eqPair.1
    CommonCountingAccum.prodJet ctx.jetOrder ctx.precision factors
  else
    zeroJet ctx.jetOrder ctx.precision

/-- Precollect `(eq, rowsCoeffs_f)` for equations `f < eqs'.length` assigned to group `g` at `t`. -/
@[expose] def groupEquationsAt (eqs' : List (List (List ℕ))) (factorGroups : List (List ℕ))
    (eqRowTables : List (List (List (List ℤ)))) (t g : ℕ) :
    List (List (List ℕ) × List (List (List ℤ))) :=
  ((List.range eqs'.length).filter fun f =>
      decide ((factorGroups.getD f []).getD t 0 = g)).map fun f =>
    (eqs'.getD f [], eqRowTables.getD f [])

/-- Context bundle carried unchanged through `MeasurementFold.run` at fixed `(t, E, U)`:
`((n', r_u, m_rows), (J, ℓ, k'), (node, denom), (vGroups_t, grpMeas_t), (indE, indU),
groupEqLists)`. -/
structure MeasStepCtx extends StageDims, JetDims, NodeScale, NodeGroupTables, SubsetMasks where
  /-- Per-group lists of precollected `(eq, rowsCoeffs_f)` pairs at node `t`. -/
  groupEqLists : List (List (List (List ℕ) × List (List (List ℤ))))

/-- Closed step body for `MeasurementFold.run`: slices `word` into per-group targets `yg`, runs
Pass 1 (`BooleanMeasurements.search`) across all `g < r_u`, and when all fibers are nonempty runs
Pass 2 (`CommonCountingAccum.streamGroupJetSum`) across all `g < r_u` and adds their `prodJet`. -/
@[expose] def measurementStepBody (inp : MeasurementFold.CallbackInput (MeasStepCtx × JetRows)) :
    MeasStepCtx × JetRows :=
  let (ctx, acc) := inp.acc
  let word := inp.values
  let repOpts : List (Option (List Bool)) := (List.range ctx.numGroups).map fun g =>
    let Vg := ctx.varGroups.getD g []
    let dg := min (2 * ctx.numVars) Vg.length
    let Ctg := ctx.groupMeasMatrices.getD g []
    let yg := (word.drop (g * ctx.measRows)).take ctx.measRows
    BooleanMeasurements.search Prod.fst Prod.snd ((Ctg, yg), dg)
  if repOpts.all Option.isSome then
    let reps := repOpts.map fun o => o.getD []
    let xStar := buildBaseAssignment ctx.numVars ctx.numGroups ctx.varGroups reps
    let groupJets := (List.range ctx.numGroups).map fun g =>
      let Vg := ctx.varGroups.getD g []
      let dg := min (2 * ctx.numVars) Vg.length
      let Ctg := ctx.groupMeasMatrices.getD g []
      let yg := (word.drop (g * ctx.measRows)).take ctx.measRows
      let grpCtx : GroupEvalCtx :=
        { numVars := ctx.numVars, jetOrder := ctx.jetOrder, precision := ctx.precision,
          maxDegree := ctx.maxDegree, toNodeScale := ctx.toNodeScale,
          varGroup := Vg, measMatrix := Ctg, targetMeas := yg,
          indE := ctx.indE, indU := ctx.indU, baseAssignment := xStar,
          groupEqs := ctx.groupEqLists.getD g [] }
      CommonCountingAccum.streamGroupJetSum evalGroupFactorJet ctx.jetOrder ctx.precision dg grpCtx
    (ctx, addJet ctx.jetOrder ctx.precision acc
      (CommonCountingAccum.prodJet ctx.jetOrder ctx.precision groupJets))
  else
    (ctx, acc)

/-- Context bundle carried unchanged through `SubsetPairFold.run` at fixed node `t`:
`((n', r_u, m_rows), (c_meas, D_cap), (J, ℓ, k'), (node, denom), (vGroups_t, grpMeas_t),
groupEqLists)`. -/
structure SubsetStepCtx extends StageDims, MeasFoldBounds, JetDims, NodeScale, NodeGroupTables
    where
  /-- Per-group lists of precollected `(eq, rowsCoeffs_f)` pairs at node `t`. -/
  groupEqLists : List (List (List (List ℕ) × List (List (List ℤ))))

/-- Closed step body for `SubsetPairFold.run`: accumulates the signed measurement-fiber jet sum at
`(indE, indU, oddSign)` via `MeasurementFold.run`. -/
@[expose] def subsetPairStepBody (inp : SubsetPairFold.DecodedPair × (SubsetStepCtx × JetRows)) :
    SubsetStepCtx × JetRows :=
  let (⟨indE, indU, oddSign⟩, (ctx, acc)) := inp
  let measCtx : MeasStepCtx :=
    { toStageDims := ctx.toStageDims, toJetDims := ctx.toJetDims,
      toNodeScale := ctx.toNodeScale, toNodeGroupTables := ctx.toNodeGroupTables,
      indE := indE, indU := indU, groupEqLists := ctx.groupEqLists }
  let measJet :=
    (MeasurementFold.run measurementStepBody ⟨ctx.measCount, ctx.entryCap⟩
      (measCtx, zeroJet ctx.jetOrder ctx.precision)).2.acc.2
  let signedJet := if oddSign then smulJet ctx.jetOrder ctx.precision (-1) measJet else measJet
  (ctx, addJet ctx.jetOrder ctx.precision acc signedJet)

/-- **Proposition 5.3 executable bounded-incidence branch evaluator**
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§5.3–5.5, Proposition 5.3,
pp. 37–39): on feasible prepared inputs (`prepareBranchEvalInput (n', eqs')` when
`checkBranchFeasible N₀_branch (n', eqs') = true`), evaluates the exact number of common `𝔽₂`
roots of `eqs'` on `{0, 1}^{n'}` via greedy balanced scheduling, Lemma 4.7 replacement-design
construction, two-pass measurement-fiber Taylor jet accumulation, and Hermite–Cramer modular
recovery. Raw `BranchEvalInput` records rejected by `validBranchEvalParams` or by the unary
resource-dimension guard `validDesignShape` (which bounds measurement and group dimensions rather
than certifying arbitrary designs) return `0`. Neither guard checks that the input is a feasible
prepared input, and `augmentedIncidence` (`M'`) and `incidenceExponent` (`β`) are not read. For
an accepted input that is not a feasible prepared input, only the bound
`evalBoundedIncidenceBranch_le_two_pow` is proved. -/
@[expose] def evalBoundedIncidenceBranch (inp : BranchEvalInput) : ℕ :=
  if !validBranchEvalParams inp then 0
  else
    let n' := inp.numVars
    let k' := inp.maxDegree
    let eqs' := inp.equations
    let Q_u := min n' inp.numNodes
    let R_u := min n' inp.rowBound
    let r_u := min n' inp.numGroups
    let A₀_u := min (n' + 1) inp.intervalStart
    let D_cap := min n' (r_u ^ (2 * Q_u))
    let ℓ := n' + 1
    let q := (k' * (R_u - 1)) * (eqs'.length + 2 * n') / max 1 Q_u
    let J := q + 1
    let scopes := eqs'.map equationVars
    let augScopes := withNeutralScopesList scopes n'
    let edges := scopeIncidencesList n' augScopes
    let scheds := BalancedSchedules.constructBalancedSchedules
      n' augScopes.length Q_u r_u (inp.factorIncidence + inp.factorWidth) edges
    let data := buildReplacementDesignData
      n' D_cap Q_u r_u A₀_u R_u augScopes scheds.1 scheds.2
    if !validDesignShape n' r_u eqs'.length data then 0
    else
      let m_rows := data.measurementMatrix.length
      let c_meas := min (4 * (n' + 1) * (eqs'.length * n' + n' + 1)) (r_u * m_rows)
      let eqRowTables := buildEqRowTables n' eqs' data
      let nodes : List ℤ := (List.range Q_u).map fun (t : ℕ) => ((t : ℤ) + 1)
      let nodeJets : List JetRows := (List.range Q_u).map fun (t : ℕ) =>
        let node : ℤ := (t : ℤ) + 1
        let vGroups_t := data.varGroups.getD t []
        let grpMeas_t := data.groupMeasurementMatrices.getD t []
        let grpEqLists := (List.range r_u).map fun g =>
          groupEquationsAt eqs' data.factorGroups eqRowTables t g
        let subCtx : SubsetStepCtx :=
          { numVars := n', numGroups := r_u, measRows := m_rows,
            measCount := c_meas, entryCap := D_cap,
            jetOrder := J, precision := ℓ, maxDegree := k',
            node := node, denom := data.denom,
            varGroups := vGroups_t, groupMeasMatrices := grpMeas_t,
            groupEqLists := grpEqLists }
        (SubsetPairFold.run subsetPairStepBody n' q (subCtx, zeroJet J ℓ)).2
      let Ω : ℤ := ((data.denom ^ k') ^ (2 * ℓ - 1)) ^ eqs'.length
      let recCount := CommonCountingAccum.recoverOuterJetSumModPowTwo nodes J ℓ Ω nodeJets
      min (2 ^ n') recCount.toNat

/-! ### 2. Unconditional Cube Upper Bound -/

/-- `evalBoundedIncidenceBranch inp` never exceeds the ambient Boolean cube size
`2 ^ inp.numVars`. -/
theorem evalBoundedIncidenceBranch_le_two_pow (inp : BranchEvalInput) :
    evalBoundedIncidenceBranch inp ≤ 2 ^ inp.numVars := by
  unfold evalBoundedIncidenceBranch
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

end

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
