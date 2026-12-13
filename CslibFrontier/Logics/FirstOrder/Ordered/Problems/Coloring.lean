/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.CNF
public import CslibFrontier.Logics.FirstOrder.Problems.Coloring
import CslibFrontier.Logics.FirstOrder.Ordered.Projection.Tagged
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FirstOrder

/-!
# Canonical ordered 3-colorability and the `SAT ≤_qfp 3COL` projection

Over Mathlib's language of graphs `FirstOrder.Language.graph`, `Ordered.ThreeColorable` and
`Ordered.SimpleThreeColorable` are the canonical ordered queries corresponding to
`FO.graph.ThreeColorable` (3-colorable directed graphs, loops forbidden by proper coloring) and
`FO.graph.SimpleThreeColorable` (3-colorable simple loopless undirected graphs) on universes `Fin n`
with `2 ≤ n`, sharing `Ordered.graphVocabulary` with `Ordered.Reach`.

On canonically ordered structures, `Ordered.SAT` reduces directly to **both**
`Ordered.SimpleThreeColorable` and `Ordered.ThreeColorable` by one dimension-6 **quantifier-free
projection** (`satToColoringInterpretation`, without `BIT`):
* Using `4` binary `{0, max}` tag coordinates and `2` payload coordinates `(c, x)` (`4 + 2 = 6`),
  `13` vertex roles encode a palette triangle `(pT, pF, pB)`, variable literal switches
  `(vPos x, vNeg x)`, active-literal gates `(actPos c x, actNeg c x)`, and two successor-linked
  chains of 3-vertex OR-gates `(posG0, posG1, posOut)` and `(negG0, negG1, negOut)` scanning
  positive and negative literals `0 .. max` of each clause `c`.
* Input literals appear **only** on the edges `pT(0, 0) ~ actPos(c, x)` (guarded by `¬ pos(c, x)`)
  and `pT(0, 0) ~ actNeg(c, x)` (guarded by `¬ neg(c, x)`), so every output edge inspects at most
  one input bit; all other edges are quantifier-free numeric formulas in `qfNumericLanguage`.
* `symmPairBinaryTag` symmetrizes a strictly upper-triangular edge table, so the output graph models
  `Theory.simpleGraph` unconditionally on every input structure `M`.

For existential second-order definability and native `NP` membership at `encStructure`, see
`CslibFrontier.Computability.Complexity.Fagin.Ordered.Problems`.

## Main definitions

* `Cslib.Logic.FO.Ordered.ThreeColorable`, `Cslib.Logic.FO.Ordered.SimpleThreeColorable`: canonical
  ordered 3-colorability queries over `FirstOrder.Language.graph`.
* `Cslib.Logic.FO.Ordered.satToColoringFormula`,
  `Cslib.Logic.FO.Ordered.satToColoringInterpretation`: dimension-6 `BIT`-free quantifier-free
  projection from `Ordered.SAT` to simple 3-colorable graphs.

## Main results

* `Cslib.Logic.FO.Ordered.isQFProjection_satToColoringInterpretation`:
  `satToColoringInterpretation` is a quantifier-free projection (`IsQFProjection`).
* `Cslib.Logic.FO.Ordered.simpleGraph_satToColoring`: every image of `satToColoringInterpretation`
  is a simple loopless undirected graph (`⊨ Theory.simpleGraph`).
* `Cslib.Logic.FO.Ordered.mem_SimpleThreeColorable_satToColoringInterpretation`,
  `Cslib.Logic.FO.Ordered.mem_ThreeColorable_satToColoringInterpretation`: exact reduction
  equivalence on all ordered `FO.cnf` structures.
* `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_SimpleThreeColorable`,
  `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_ThreeColorable`: `Ordered.SAT` quantifier-free
  projection reduces to `Ordered.SimpleThreeColorable` and `Ordered.ThreeColorable`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]
* [N. Immerman and S. Landau, *The Complexity of Iterated Multiplication*][ImmermanLandau1995],
  Definition 3.6.
-/

public section

namespace Cslib.Logic.FO.Ordered

open FirstOrder Language Structure CategoryTheory

/-- **Canonical ordered 3-colorability** (general graph structures, loops allowed in the input
signature): an ordered `Language.graph` structure belongs to `ThreeColorable` when its vertices
admit a proper 3-coloring. -/
@[expose] def ThreeColorable : Query Language.graph :=
  {M | FO.graph.Colorable 3 M}

/-- **Canonical ordered simple 3-colorability**: an ordered `Language.graph` structure belongs to
`SimpleThreeColorable` when it is symmetric and irreflexive (`⊨ Theory.simpleGraph`) and admits a
proper 3-coloring. -/
@[expose] def SimpleThreeColorable : Query Language.graph :=
  {M | M ⊨ Theory.simpleGraph ∧ FO.graph.Colorable 3 M}

theorem mem_ThreeColorable {M : Structure Language.graph} :
    M ∈ ThreeColorable ↔ FO.graph.Colorable 3 M :=
  Iff.rfl

theorem mem_SimpleThreeColorable {M : Structure Language.graph} :
    M ∈ SimpleThreeColorable ↔ M ⊨ Theory.simpleGraph ∧ FO.graph.Colorable 3 M :=
  Iff.rfl

/-! ### Successor OR-gate `SAT ≤_qfp SimpleThreeColorable` gadget (`k = 6`) -/

section SatToColoring

private inductive ColorTag : Type
  | pT
  | pF
  | pB
  | vPos
  | vNeg
  | actPos
  | actNeg
  | posG0
  | posG1
  | posOut
  | negG0
  | negG1
  | negOut
  deriving DecidableEq

private def colorTagRank : ColorTag → ℕ
  | .pT => 0
  | .pF => 1
  | .pB => 2
  | .vPos => 3
  | .vNeg => 4
  | .actPos => 5
  | .actNeg => 6
  | .posG0 => 7
  | .posG1 => 8
  | .posOut => 9
  | .negG0 => 10
  | .negG1 => 11
  | .negOut => 12

private def colorCode : ColorTag → Fin 4 → Bool
  | .pT => ![false, false, false, false]
  | .pF => ![false, false, false, true]
  | .pB => ![false, false, true, false]
  | .vPos => ![false, false, true, true]
  | .vNeg => ![false, true, false, false]
  | .actPos => ![false, true, false, true]
  | .actNeg => ![false, true, true, false]
  | .posG0 => ![false, true, true, true]
  | .posG1 => ![true, false, false, false]
  | .posOut => ![true, false, false, true]
  | .negG0 => ![true, false, true, false]
  | .negG1 => ![true, false, true, true]
  | .negOut => ![true, true, false, false]

private theorem colorCode_injective : Function.Injective colorCode := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  cases a <;> cases b <;> simp_all [colorCode]

private def allColorTags : List ColorTag :=
  [.pT, .pF, .pB, .vPos, .vNeg, .actPos, .actNeg,
   .posG0, .posG1, .posOut, .negG0, .negG1, .negOut]

private theorem mem_allColorTags (t : ColorTag) : t ∈ allColorTags := by
  cases t <;> simp [allColorTags]

private abbrev cPay0 : Fin (4 + 2) := Fin.natAdd 4 0
private abbrev cPay1 : Fin (4 + 2) := Fin.natAdd 4 1

private def guardOrigin0 : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  QFNumeric.isZero (0, cPay0) ⊓ QFNumeric.isZero (0, cPay1)

private def guardOriginBoth : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  guardOrigin0 ⊓ (QFNumeric.isZero (1, cPay0) ⊓ QFNumeric.isZero (1, cPay1))

private def guardOriginToVar : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  guardOrigin0 ⊓ QFNumeric.isZero (1, cPay0)

private def guardOriginToZero1 : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  guardOrigin0 ⊓ QFNumeric.isZero (1, cPay1)

private def guardOriginToMax1 : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  guardOrigin0 ⊓ QFNumeric.isMax (1, cPay1)

private def guardSameVar0 : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  QFNumeric.isZero (0, cPay0) ⊓
    (QFNumeric.isZero (1, cPay0) ⊓ QFNumeric.varEq (0, cPay1) (1, cPay1))

private def guardVarToAct : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  QFNumeric.isZero (0, cPay0) ⊓ QFNumeric.varEq (0, cPay1) (1, cPay1)

private def guardSameCell : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  QFNumeric.varEq (0, cPay0) (1, cPay0) ⊓ QFNumeric.varEq (0, cPay1) (1, cPay1)

private def guardBridgeLink : qfNumericLanguage.Formula (Fin 2 × Fin (4 + 2)) :=
  QFNumeric.varEq (0, cPay0) (1, cPay0) ⊓
    (QFNumeric.isMax (0, cPay1) ⊓ QFNumeric.isZero (1, cPay1))

/-- Combined intra-gate triangle edge `(c, x) ~ (c, x)` and successor step link
`g0(c, x + 1) ~ out(c, x)`. -/
private def gateG0OutFormula :
    ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (4 + 2)) :=
  .guardAnd (QFNumeric.varEq (0, cPay0) (1, cPay0))
    (.branch (QFNumeric.varEq (0, cPay1) (1, cPay1))
      (.const true)
      (.guardAnd (QFNumeric.varSucc (1, cPay1) (0, cPay1)) (.const true)))

/-- Strictly upper-triangular edge specification (`colorTagRank t₁ < colorTagRank t₂`). -/
private def upperColorEdge : ColorTag → ColorTag →
    Option (ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (4 + 2)))
  | .pT, .pF => some (.guardAnd guardOriginBoth (.const true))
  | .pT, .pB => some (.guardAnd guardOriginBoth (.const true))
  | .pT, .actPos =>
    some (.guardAnd guardOrigin0 (.negLit FO.cnf.pos ![(1, cPay0), (1, cPay1)]))
  | .pT, .actNeg =>
    some (.guardAnd guardOrigin0 (.negLit FO.cnf.neg ![(1, cPay0), (1, cPay1)]))
  | .pF, .pB => some (.guardAnd guardOriginBoth (.const true))
  | .pF, .vPos => some (.guardAnd guardOriginToVar (.const true))
  | .pF, .vNeg => some (.guardAnd guardOriginToVar (.const true))
  | .pF, .posG0 => some (.guardAnd guardOriginToZero1 (.const true))
  | .pF, .negOut => some (.guardAnd guardOriginToMax1 (.const true))
  | .pB, .actPos => some (.guardAnd guardOrigin0 (.const true))
  | .pB, .actNeg => some (.guardAnd guardOrigin0 (.const true))
  | .pB, .posOut => some (.guardAnd guardOrigin0 (.const true))
  | .pB, .negOut => some (.guardAnd guardOrigin0 (.const true))
  | .vPos, .vNeg => some (.guardAnd guardSameVar0 (.const true))
  | .vPos, .actPos => some (.guardAnd guardVarToAct (.const true))
  | .vNeg, .actNeg => some (.guardAnd guardVarToAct (.const true))
  | .actPos, .posG1 => some (.guardAnd guardSameCell (.const true))
  | .actNeg, .negG1 => some (.guardAnd guardSameCell (.const true))
  | .posG0, .posG1 => some (.guardAnd guardSameCell (.const true))
  | .posG0, .posOut => some gateG0OutFormula
  | .posG1, .posOut => some (.guardAnd guardSameCell (.const true))
  | .posOut, .negG0 => some (.guardAnd guardBridgeLink (.const true))
  | .negG0, .negG1 => some (.guardAnd guardSameCell (.const true))
  | .negG0, .negOut => some gateG0OutFormula
  | .negG1, .negOut => some (.guardAnd guardSameCell (.const true))
  | _, _ => none

private theorem rank_lt_of_upperColorEdge {t₁ t₂ : ColorTag}
    {p : ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (4 + 2))}
    (h : upperColorEdge t₁ t₂ = some p) : colorTagRank t₁ < colorTagRank t₂ := by
  cases t₁ <;> cases t₂ <;> simp [upperColorEdge, colorTagRank] at h ⊢

private theorem asym_upperColorEdge (t₁ t₂ : ColorTag)
    (p : ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (4 + 2)))
    (h : upperColorEdge t₁ t₂ = some p) : upperColorEdge t₂ t₁ = none := by
  have h12 := rank_lt_of_upperColorEdge h
  cases h21 : upperColorEdge t₂ t₁ with
  | none => rfl
  | some q => exact False.elim (Nat.lt_asymm h12 (rank_lt_of_upperColorEdge h21))

private theorem isQF_upperColorEdge (t₁ t₂ : ColorTag)
    (p : ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (4 + 2)))
    (h : upperColorEdge t₁ t₂ = some p) : p.IsQF := by
  cases t₁ <;> cases t₂ <;> simp only [upperColorEdge, Option.some.injEq] at h
  all_goals cases h
  all_goals fo_qf [guardOrigin0, guardOriginBoth, guardOriginToVar, guardOriginToZero1,
    guardOriginToMax1, guardSameVar0, guardVarToAct, guardSameCell, guardBridgeLink,
    gateG0OutFormula]

/-- Quantifier-free projection formulas for the dimension-6 `SAT → SimpleThreeColorable`
reduction. -/
noncomputable def satToColoringFormula :
    ∀ {r : ℕ}, Language.graph.Relations r →
      ProjectionFormula qfNumericLanguage FO.cnf (Fin r × Fin 6)
  | _, .adj => symmPairBinaryTag (m := 2) colorCode allColorTags upperColorEdge

/-- Dimension-6 full-tuple interpretation reducing `Ordered.SAT` to `Ordered.SimpleThreeColorable`
and `Ordered.ThreeColorable` without `BIT`. -/
noncomputable def satToColoringInterpretation :
    FullTupleInterpretation FO.cnf Language.graph 6 :=
  FullTupleInterpretation.ofQFProjection satToColoringFormula

theorem isQFProjection_satToColoringInterpretation :
    satToColoringInterpretation.IsQFProjection := by
  refine FullTupleInterpretation.isQFProjection_ofQFProjection satToColoringFormula fun R => ?_
  cases R
  exact isQF_symmPairBinaryTag (m := 2) colorCode allColorTags isQF_upperColorEdge

/-! ### Simple-graph property and 3-coloring equivalence -/

private def mkVertex {n : ℕ} [Fact (2 ≤ n)] (t : ColorTag) (c x : Fin n) :
    Fin (4 + 2) → Fin n :=
  mkTagged (colorCode t) ![c, x]

private theorem simpleGraph_tupleStructure (M : Structure FO.cnf) :
    letI := satToColoringInterpretation.tupleStructure M
    (Fin (4 + 2) → Fin M.size) ⊨ Theory.simpleGraph := by
  let _ := satToColoringInterpretation.tupleStructure M
  rw [Theory.simpleGraph_model_iff]
  refine ⟨⟨fun u hu => ?_⟩, ⟨fun u v huv => ?_⟩⟩
  · rw [satToColoringInterpretation,
      FullTupleInterpretation.relMap_tupleStructure_ofQFProjection, satToColoringFormula] at hu
    exact irrefl_symmPairBinaryTag (m := 2) colorCode_injective allColorTags asym_upperColorEdge
      u hu
  · rw [satToColoringInterpretation,
      FullTupleInterpretation.relMap_tupleStructure_ofQFProjection, satToColoringFormula] at huv ⊢
    exact symm_symmPairBinaryTag (m := 2) colorCode_injective allColorTags asym_upperColorEdge huv

private theorem directed_edge_to_adj (M : Structure FO.cnf) {t₁ t₂ : ColorTag}
    {p : ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (4 + 2))}
    (h12 : upperColorEdge t₁ t₂ = some p) (c₁ x₁ c₂ x₂ : Fin M.size)
    (hp : p.toFormula.Realize
      (fun q : Fin 2 × Fin (4 + 2) => (![mkVertex t₁ c₁ x₁, mkVertex t₂ c₂ x₂] q.1) q.2)) :
    (satToColoringInterpretation.tupleStructure M).RelMap Language.adj
      ![mkVertex t₁ c₁ x₁, mkVertex t₂ c₂ x₂] := by
  rw [satToColoringInterpretation,
    FullTupleInterpretation.relMap_tupleStructure_ofQFProjection, satToColoringFormula,
    realize_symmPairBinaryTag (m := 2) colorCode_injective allColorTags asym_upperColorEdge]
  exact .inl ⟨t₁, mem_allColorTags t₁, t₂, mem_allColorTags t₂,
    (matchBinaryTag_mkTagged _ _ _).mpr rfl, (matchBinaryTag_mkTagged _ _ _).mpr rfl,
    p, h12, hp⟩

/-! ### OR-gate arithmetic on `Fin 3` -/

private def boolColor (p : Prop) [Decidable p] : Fin 3 :=
  if p then 0 else 1

private theorem boolColor_ne_two (p : Prop) [Decidable p] : boolColor p ≠ 2 := by
  unfold boolColor
  split_ifs <;> decide

private def orGate0 (u v : Fin 3) : Fin 3 :=
  if u = 0 then 1 else if v = 0 then 2 else 0

private def orGate1 (u v : Fin 3) : Fin 3 :=
  if u = 0 then 2 else if v = 0 then 1 else 2

private def orGateOut (u v : Fin 3) : Fin 3 :=
  if u = 0 then 0 else if v = 0 then 0 else 1

private theorem orGate_in0_ne : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → u ≠ orGate0 u v := by decide
private theorem orGate_in1_ne : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → v ≠ orGate1 u v := by decide
private theorem orGate_g0_ne_g1 : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → orGate0 u v ≠ orGate1 u v := by
  decide
private theorem orGate_g0_ne_out : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → orGate0 u v ≠ orGateOut u v := by
  decide
private theorem orGate_g1_ne_out : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → orGate1 u v ≠ orGateOut u v := by
  decide

private theorem color_or_of_ne {t f b z : Fin 3}
    (htf : t ≠ f) (htb : t ≠ b) (hfb : f ≠ b) (hz : z ≠ b) : z = t ∨ z = f := by
  by_cases hzt : z = t
  · exact .inl hzt
  · exact .inr (FO.graph.eq_third_color htf hfb.symm htb hzt hz)

private theorem orGate_forces {t f in0 in1 g0 g1 gOut : Fin 3} (htf : t ≠ f)
    (hin0 : in0 = t ∨ in0 = f) (hin1 : in1 = t ∨ in1 = f)
    (he0 : in0 ≠ g0) (he1 : in1 ≠ g1)
    (hg01 : g0 ≠ g1) (hg0o : g0 ≠ gOut) (hg1o : g1 ≠ gOut)
    (hout : gOut = t) : in0 = t ∨ in1 = t := by
  by_contra hneither
  push Not at hneither
  have hf0 : in0 = f := hin0.resolve_left hneither.1
  have hf1 : in1 = f := hin1.resolve_left hneither.2
  rw [hf0] at he0
  rw [hf1] at he1
  have hgo_f : gOut = f :=
    FO.graph.eq_third_color he0.symm he1.symm hg01 hg0o.symm hg1o.symm
  exact htf (hout.symm.trans hgo_f)

/-- On inputs colored `0` (true) or `1` (false), `orGateOut` outputs the color of the
disjunction. -/
private theorem orGateOut_boolColor (p q : Prop) [Decidable p] [Decidable q] :
    orGateOut (boolColor p) (boolColor q) = boolColor (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [boolColor, orGateOut, hp, hq]

private theorem boolColor_congr {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) :
    @boolColor p dp = @boolColor q dq := by
  cases dp <;> cases dq <;> simp_all [boolColor]

/-! ### Completeness: `Satisfiable M → Colorable 3` -/

open Classical in
private noncomputable def chainAct {n : ℕ} (L : Fin n → Prop) (x : Fin n) : Fin 3 :=
  boolColor (L x)

open Classical in
private noncomputable def chainIn {n : ℕ} (P : Prop) (L : Fin n → Prop) (x : Fin n) : Fin 3 :=
  boolColor (P ∨ ∃ y < x, L y)

open Classical in
private noncomputable def chainOut {n : ℕ} (P : Prop) (L : Fin n → Prop) (x : Fin n) : Fin 3 :=
  boolColor (P ∨ ∃ y ≤ x, L y)

open Classical in
private theorem chainAct_ne_two {n : ℕ} (L : Fin n → Prop) (x : Fin n) : chainAct L x ≠ 2 :=
  boolColor_ne_two _

open Classical in
private theorem chainIn_ne_two {n : ℕ} (P : Prop) (L : Fin n → Prop) (x : Fin n) :
    chainIn P L x ≠ 2 :=
  boolColor_ne_two _

open Classical in
private theorem chainOut_ne_two {n : ℕ} (P : Prop) (L : Fin n → Prop) (x : Fin n) :
    chainOut P L x ≠ 2 :=
  boolColor_ne_two _

open Classical in
private theorem chainIn_zero {n : ℕ} [NeZero n] (P : Prop) (L : Fin n → Prop) :
    chainIn P L 0 = boolColor P := by
  have hnlt (y : Fin n) : ¬ y < (0 : Fin n) := Fin.not_lt_zero y
  simp [chainIn, hnlt]

open Classical in
private theorem chainIn_succ_eq_chainOut {n : ℕ} (P : Prop) (L : Fin n → Prop) {x x' : Fin n}
    (hx : x'.val + 1 = x.val) : chainIn P L x = chainOut P L x' :=
  boolColor_congr (or_congr_right (exists_congr fun _ => and_congr_left fun _ => by fin_index))

open Classical in
private theorem orGate_chain_proper {n : ℕ} (P : Prop) (L : Fin n → Prop) (x : Fin n) :
    chainAct L x ≠ orGate1 (chainIn P L x) (chainAct L x) ∧
      orGate0 (chainIn P L x) (chainAct L x) ≠ orGate1 (chainIn P L x) (chainAct L x) ∧
      orGate0 (chainIn P L x) (chainAct L x) ≠ chainOut P L x ∧
      orGate1 (chainIn P L x) (chainAct L x) ≠ chainOut P L x ∧
      ∀ x' : Fin n, x'.val + 1 = x.val →
        orGate0 (chainIn P L x) (chainAct L x) ≠ chainOut P L x' := by
  have hout : orGateOut (chainIn P L x) (chainAct L x) = chainOut P L x := by
    rw [chainIn, chainAct, orGateOut_boolColor]
    exact boolColor_congr (by
      simp only [le_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, or_assoc])
  have hin := chainIn_ne_two P L x
  have ha := chainAct_ne_two L x
  refine ⟨orGate_in1_ne _ _ hin ha, orGate_g0_ne_g1 _ _ hin ha,
    hout ▸ orGate_g0_ne_out _ _ hin ha, hout ▸ orGate_g1_ne_out _ _ hin ha, fun x' hx' => ?_⟩
  rw [← chainIn_succ_eq_chainOut P L hx']
  exact (orGate_in0_ne _ _ hin ha).symm

private theorem gateG0OutFormula_proper (M : Structure FO.cnf) (P : Fin M.size → Prop)
    (L : Fin M.size → Fin M.size → Prop) {u v : Fin (4 + 2) → Fin M.size}
    (hp : gateG0OutFormula.toFormula.Realize
      (fun q : Fin 2 × Fin (4 + 2) => (![u, v] q.1) q.2)) :
    orGate0 (chainIn (P (u cPay0)) (L (u cPay0)) (u cPay1)) (chainAct (L (u cPay0)) (u cPay1)) ≠
      chainOut (P (v cPay0)) (L (v cPay0)) (v cPay1) := by
  fo_simp [gateG0OutFormula] at hp
  rcases hp with ⟨hc, hsame | ⟨_, hsucc⟩⟩
  · rw [hc, hsame]
    exact (orGate_chain_proper _ _ _).2.2.1
  · rw [hc]
    exact (orGate_chain_proper _ _ _).2.2.2.2 _ hsucc

private def satLit (M : Structure FO.cnf) (A : Fin M.size → Prop) (pol : Bool) (c y : Fin M.size) :
    Prop :=
  RelMap (M := M) (FO.cnf.lit pol) ![c, y] ∧ (A y ↔ pol = true)

open Classical in
private noncomputable def satColorTag (M : Structure FO.cnf) (A : Fin M.size → Prop)
    (t : ColorTag) (c x : Fin M.size) : Fin 3 :=
  match t with
  | .pT => 0
  | .pF => if c = 0 ∧ x = 0 then 1 else 0
  | .pB => if c = 0 ∧ x = 0 then 2 else 0
  | .vPos => if c = 0 then (if A x then 2 else 0) else 0
  | .vNeg => if c = 0 then (if A x then 0 else 2) else 0
  | .actPos => chainAct (satLit M A true c) x
  | .actNeg => chainAct (satLit M A false c) x
  | .posG0 => orGate0 (chainIn False (satLit M A true c) x) (chainAct (satLit M A true c) x)
  | .posG1 => orGate1 (chainIn False (satLit M A true c) x) (chainAct (satLit M A true c) x)
  | .posOut => chainOut False (satLit M A true c) x
  | .negG0 =>
    orGate0 (chainIn (∃ y, satLit M A true c y) (satLit M A false c) x)
      (chainAct (satLit M A false c) x)
  | .negG1 =>
    orGate1 (chainIn (∃ y, satLit M A true c y) (satLit M A false c) x)
      (chainAct (satLit M A false c) x)
  | .negOut => chainOut (∃ y, satLit M A true c y) (satLit M A false c) x

open Classical in
private noncomputable def satColoring (M : Structure FO.cnf) (A : Fin M.size → Prop)
    (u : Fin (4 + 2) → Fin M.size) : Fin 3 :=
  if h : ∃ t : ColorTag, MatchBinaryTag (colorCode t) u then
    satColorTag M A (Classical.choose h) (u cPay0) (u cPay1)
  else 0

private theorem satColoring_of_matchBinaryTag (M : Structure FO.cnf) (A : Fin M.size → Prop)
    {t : ColorTag} {u : Fin (4 + 2) → Fin M.size} (hm : MatchBinaryTag (colorCode t) u) :
    satColoring M A u = satColorTag M A t (u cPay0) (u cPay1) := by
  have hex : ∃ t' : ColorTag, MatchBinaryTag (colorCode t') u := ⟨t, hm⟩
  simp only [satColoring, hex, ↓reduceDIte]
  rw [colorCode_injective (matchBinaryTag_unique (Classical.choose_spec hex) hm)]

private theorem satColorTag_sameCell_ne {M : Structure FO.cnf} {A : Fin M.size → Prop}
    {t₁ t₂ : ColorTag} {u v : Fin (4 + 2) → Fin M.size}
    (h : ∀ c x, satColorTag M A t₁ c x ≠ satColorTag M A t₂ c x)
    (hp : (ProjectionFormula.guardAnd guardSameCell (.const true) :
      ProjectionFormula qfNumericLanguage FO.cnf _).toFormula.Realize
        (fun q : Fin 2 × Fin (4 + 2) => (![u, v] q.1) q.2)) :
    satColorTag M A t₁ (u cPay0) (u cPay1) ≠ satColorTag M A t₂ (v cPay0) (v cPay1) := by
  fo_simp [guardSameCell] at hp
  rw [hp.1, hp.2]
  exact h _ _

private theorem satColorTag_originBoth_ne {M : Structure FO.cnf} {A : Fin M.size → Prop}
    {t₁ t₂ : ColorTag} {u v : Fin (4 + 2) → Fin M.size}
    (hne : satColorTag M A t₁ 0 0 ≠ satColorTag M A t₂ 0 0)
    (hp : (ProjectionFormula.guardAnd guardOriginBoth (.const true) :
      ProjectionFormula qfNumericLanguage FO.cnf _).toFormula.Realize
        (fun q : Fin 2 × Fin (4 + 2) => (![u, v] q.1) q.2)) :
    satColorTag M A t₁ (u cPay0) (u cPay1) ≠ satColorTag M A t₂ (v cPay0) (v cPay1) := by
  fo_simp [guardOriginBoth, guardOrigin0] at hp
  rcases hp with ⟨⟨hu0, hu1⟩, hv0, hv1⟩
  simpa only [hu0, hu1, hv0, hv1] using hne

private theorem satColorTag_pB_ne {M : Structure FO.cnf} {A : Fin M.size → Prop}
    {u v : Fin (4 + 2) → Fin M.size} {z : Fin 3}
    (hp : (ProjectionFormula.guardAnd guardOrigin0 (.const true) :
      ProjectionFormula qfNumericLanguage FO.cnf _).toFormula.Realize
        (fun q : Fin 2 × Fin (4 + 2) => (![u, v] q.1) q.2)) (hz : z ≠ 2) :
    satColorTag M A .pB (u cPay0) (u cPay1) ≠ z := by
  fo_simp [guardOrigin0] at hp
  simpa [satColorTag, hp.1, hp.2] using hz.symm

private theorem satColorTag_var_act_ne {M : Structure FO.cnf} {A : Fin M.size → Prop} (pol : Bool)
    {u v : Fin (4 + 2) → Fin M.size}
    (hp : (ProjectionFormula.guardAnd guardVarToAct (.const true) :
      ProjectionFormula qfNumericLanguage FO.cnf _).toFormula.Realize
        (fun q : Fin 2 × Fin (4 + 2) => (![u, v] q.1) q.2)) :
    satColorTag M A (if pol then .vPos else .vNeg) (u cPay0) (u cPay1) ≠
      satColorTag M A (if pol then .actPos else .actNeg) (v cPay0) (v cPay1) := by
  fo_simp [guardVarToAct] at hp
  rw [hp.1, hp.2]
  cases pol <;> by_cases hAv : A (v cPay1)
  · simp [satColorTag, chainAct, boolColor, satLit, hAv]
  · simp only [Bool.false_eq_true, ↓reduceIte, satColorTag, hAv]
    exact (chainAct_ne_two _ _).symm
  · simp only [↓reduceIte, satColorTag, hAv]
    exact (chainAct_ne_two _ _).symm
  · simp [satColorTag, chainAct, boolColor, satLit, hAv]

private theorem satColorTag_pF_var_ne {M : Structure FO.cnf} {A : Fin M.size → Prop} (pol : Bool)
    {u v : Fin (4 + 2) → Fin M.size}
    (hp : (ProjectionFormula.guardAnd guardOriginToVar (.const true) :
      ProjectionFormula qfNumericLanguage FO.cnf _).toFormula.Realize
        (fun q : Fin 2 × Fin (4 + 2) => (![u, v] q.1) q.2)) :
    satColorTag M A .pF (u cPay0) (u cPay1) ≠
      satColorTag M A (if pol then .vPos else .vNeg) (v cPay0) (v cPay1) := by
  fo_simp [guardOriginToVar, guardOrigin0] at hp
  cases pol <;>
    simp only [↓reduceIte, Bool.false_eq_true, satColorTag, hp.1.1, hp.1.2, hp.2, and_self] <;>
    split_ifs <;> decide

private theorem satColorTag_upper_proper {M : Structure FO.cnf} {A : Fin M.size → Prop}
    (hA : FO.cnf.Satisfies A) {u v : Fin (4 + 2) → Fin M.size}
    (h : UpperTagEdge colorCode allColorTags upperColorEdge u v) :
    satColoring M A u ≠ satColoring M A v := by
  rcases h with ⟨t₁, _, t₂, _, hm₁, hm₂, p, h12, hp⟩
  rw [satColoring_of_matchBinaryTag M A hm₁, satColoring_of_matchBinaryTag M A hm₂]
  cases t₁ <;> cases t₂ <;> simp only [upperColorEdge, Option.some.injEq] at h12
  all_goals cases h12
  · exact satColorTag_originBoth_ne (by simp [satColorTag]) hp
  · exact satColorTag_originBoth_ne (by simp [satColorTag]) hp
  · fo_simp [guardOrigin0] at hp
    simp [satColorTag, chainAct, boolColor, satLit, hp.2]
  · fo_simp [guardOrigin0] at hp
    simp [satColorTag, chainAct, boolColor, satLit, hp.2]
  · exact satColorTag_originBoth_ne (by simp [satColorTag]) hp
  · exact satColorTag_pF_var_ne true hp
  · exact satColorTag_pF_var_ne false hp
  · fo_simp [guardOriginToZero1, guardOrigin0] at hp
    rcases hp with ⟨⟨hu0, hu1⟩, hv1⟩
    have hv := orGate_in0_ne _ _ (chainIn_ne_two False (satLit M A true (v cPay0)) 0)
      (chainAct_ne_two (satLit M A true (v cPay0)) 0)
    rw [chainIn_zero, boolColor, ite_eq_right id] at hv
    simpa [satColorTag, hu0, hu1, hv1, chainIn_zero, boolColor] using hv
  · fo_simp [guardOriginToMax1, guardOrigin0] at hp
    rcases hp with ⟨⟨hu0, hu1⟩, hv1⟩
    have hgoal : chainOut (∃ y, satLit M A true (v cPay0) y)
        (satLit M A false (v cPay0)) (v cPay1) = 0 := by
      obtain ⟨y, hy⟩ := hA (v cPay0)
      unfold chainOut boolColor
      exact ite_eq_left (hy.imp (fun h => ⟨y, h.1, iff_of_true h.2 rfl⟩) fun h =>
        ⟨y, hv1 ▸ QFNumeric.le_maxFin y, h.1, iff_of_false h.2 Bool.false_ne_true⟩)
    simp [satColorTag, hu0, hu1, hgoal]
  · exact satColorTag_pB_ne hp (chainAct_ne_two _ _)
  · exact satColorTag_pB_ne hp (chainAct_ne_two _ _)
  · exact satColorTag_pB_ne hp (chainOut_ne_two _ _ _)
  · exact satColorTag_pB_ne hp (chainOut_ne_two _ _ _)
  · fo_simp [guardSameVar0] at hp
    rw [hp.1, hp.2.1, hp.2.2]
    simp only [satColorTag, ↓reduceIte]
    split_ifs <;> decide
  · exact satColorTag_var_act_ne true hp
  · exact satColorTag_var_act_ne false hp
  · exact satColorTag_sameCell_ne (fun c x => (orGate_chain_proper _ _ _).1) hp
  · exact satColorTag_sameCell_ne (fun c x => (orGate_chain_proper _ _ _).1) hp
  · exact satColorTag_sameCell_ne (fun c x => (orGate_chain_proper _ _ _).2.1) hp
  · exact gateG0OutFormula_proper M (fun _ => False) (satLit M A true) hp
  · exact satColorTag_sameCell_ne (fun c x => (orGate_chain_proper _ _ _).2.2.2.1) hp
  · fo_simp [guardBridgeLink] at hp
    rcases hp with ⟨hc, hu1, hv1⟩
    have hin0 : chainIn (∃ y, satLit M A true (v cPay0) y) (satLit M A false (v cPay0)) (v cPay1) =
        chainOut False (satLit M A true (v cPay0)) (u cPay1) := by
      rw [hv1, chainIn_zero, chainOut]
      exact boolColor_congr (by simp [hu1, QFNumeric.le_maxFin])
    have hv := orGate_in0_ne _ _
      (chainIn_ne_two (∃ y, satLit M A true (v cPay0) y) (satLit M A false (v cPay0)) (v cPay1))
      (chainAct_ne_two (satLit M A false (v cPay0)) (v cPay1))
    rw [hin0] at hv
    simpa [satColorTag, hc, hin0] using hv
  · exact satColorTag_sameCell_ne (fun c x => (orGate_chain_proper _ _ _).2.1) hp
  · exact gateG0OutFormula_proper M (fun c => ∃ y, satLit M A true c y) (satLit M A false) hp
  · exact satColorTag_sameCell_ne (fun c x => (orGate_chain_proper _ _ _).2.2.2.1) hp

private theorem colorable_of_satisfiable (M : Structure FO.cnf) (hM : FO.cnf.Satisfiable M) :
    letI := satToColoringInterpretation.tupleStructure M
    FO.graph.Colorable 3 (Fin (4 + 2) → Fin M.size) := by
  let _ := satToColoringInterpretation.tupleStructure M
  obtain ⟨A, hA⟩ := hM
  refine ⟨satColoring M A, fun u v hadj => ?_⟩
  rw [satToColoringInterpretation,
    FullTupleInterpretation.relMap_tupleStructure_ofQFProjection, satToColoringFormula,
    realize_symmPairBinaryTag (m := 2) colorCode_injective allColorTags asym_upperColorEdge] at hadj
  rcases hadj with huv | hvu
  · exact satColorTag_upper_proper hA huv
  · exact (satColorTag_upper_proper hA hvu).symm

/-! ### Soundness: `Colorable 3 → Satisfiable M` -/

private theorem proper_upper_edge {M : Structure FO.cnf} {col : (Fin (4 + 2) → Fin M.size) → Fin 3}
    (hproper : ∀ u v, (satToColoringInterpretation.tupleStructure M).RelMap Language.adj ![u, v] →
      col u ≠ col v)
    {t₁ t₂ : ColorTag} {p : ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (4 + 2))}
    (h12 : upperColorEdge t₁ t₂ = some p) (c₁ x₁ c₂ x₂ : Fin M.size)
    (hp : p.toFormula.Realize
      (fun q : Fin 2 × Fin (4 + 2) => (![mkVertex t₁ c₁ x₁, mkVertex t₂ c₂ x₂] q.1) q.2)) :
    col (mkVertex t₁ c₁ x₁) ≠ col (mkVertex t₂ c₂ x₂) :=
  hproper _ _ (directed_edge_to_adj M h12 c₁ x₁ c₂ x₂ hp)

private theorem palette_colors_ne {M : Structure FO.cnf} {col : (Fin (4 + 2) → Fin M.size) → Fin 3}
    (hproper : ∀ u v, (satToColoringInterpretation.tupleStructure M).RelMap Language.adj ![u, v] →
      col u ≠ col v) :
    col (mkVertex .pT 0 0) ≠ col (mkVertex .pF 0 0) ∧
      col (mkVertex .pT 0 0) ≠ col (mkVertex .pB 0 0) ∧
      col (mkVertex .pF 0 0) ≠ col (mkVertex .pB 0 0) :=
  ⟨proper_upper_edge hproper (t₁ := .pT) (t₂ := .pF) rfl 0 0 0 0
      (by simp [guardOriginBoth, guardOrigin0, mkVertex]),
    proper_upper_edge hproper (t₁ := .pT) (t₂ := .pB) rfl 0 0 0 0
      (by simp [guardOriginBoth, guardOrigin0, mkVertex]),
    proper_upper_edge hproper (t₁ := .pF) (t₂ := .pB) rfl 0 0 0 0
      (by simp [guardOriginBoth, guardOrigin0, mkVertex])⟩

private theorem color_eq_true_or_false_of_pB {M : Structure FO.cnf}
    {col : (Fin (4 + 2) → Fin M.size) → Fin 3}
    (hproper : ∀ u v, (satToColoringInterpretation.tupleStructure M).RelMap Language.adj ![u, v] →
      col u ≠ col v)
    {t : ColorTag} (ht : upperColorEdge .pB t = some (.guardAnd guardOrigin0 (.const true)))
    (c x : Fin M.size) :
    col (mkVertex t c x) = col (mkVertex .pT 0 0) ∨
      col (mkVertex t c x) = col (mkVertex .pF 0 0) := by
  obtain ⟨htf, htb, hfb⟩ := palette_colors_ne hproper
  exact color_or_of_ne htf htb hfb
    (proper_upper_edge hproper ht 0 0 c x (by simp [guardOrigin0, mkVertex])).symm

private theorem relMap_of_act_color_eq_true {M : Structure FO.cnf}
    {col : (Fin (4 + 2) → Fin M.size) → Fin 3}
    (hproper : ∀ u v, (satToColoringInterpretation.tupleStructure M).RelMap Language.adj ![u, v] →
      col u ≠ col v)
    {t : ColorTag} {r : FO.cnf.Relations 2} {c x : Fin M.size}
    (he : upperColorEdge .pT t =
      some (.guardAnd guardOrigin0 (.negLit r ![(1, cPay0), (1, cPay1)])))
    (ht : col (mkVertex t c x) = col (mkVertex .pT 0 0)) : RelMap (M := M) r ![c, x] := by
  by_contra hnr
  refine proper_upper_edge hproper he 0 0 c x ?_ ht.symm
  fo_simp [guardOrigin0, mkVertex, hnr]

private theorem actPos_sound_of_color {M : Structure FO.cnf}
    {col : (Fin (4 + 2) → Fin M.size) → Fin 3}
    (hproper : ∀ u v, (satToColoringInterpretation.tupleStructure M).RelMap Language.adj ![u, v] →
      col u ≠ col v)
    (c x : Fin M.size) (ht : col (mkVertex .actPos c x) = col (mkVertex .pT 0 0)) :
    RelMap (M := M) FO.cnf.pos ![c, x] ∧ col (mkVertex .vPos 0 x) = col (mkVertex .pB 0 0) := by
  obtain ⟨htf, htb, hfb⟩ := palette_colors_ne hproper
  refine ⟨relMap_of_act_color_eq_true hproper rfl ht, Classical.byContradiction fun hnA => ?_⟩
  have hnf : col (mkVertex .vPos 0 x) ≠ col (mkVertex .pF 0 0) :=
    (proper_upper_edge hproper (t₁ := .pF) (t₂ := .vPos) rfl 0 0 0 x
      (by simp [guardOriginToVar, guardOrigin0, mkVertex])).symm
  have hvPos_t := FO.graph.eq_third_color htf.symm htb.symm hfb hnf hnA
  exact proper_upper_edge hproper (t₁ := .vPos) (t₂ := .actPos) rfl 0 x c x
    (by simp [guardVarToAct, mkVertex]) (hvPos_t.trans ht.symm)

private theorem actNeg_sound_of_color {M : Structure FO.cnf}
    {col : (Fin (4 + 2) → Fin M.size) → Fin 3}
    (hproper : ∀ u v, (satToColoringInterpretation.tupleStructure M).RelMap Language.adj ![u, v] →
      col u ≠ col v)
    (c x : Fin M.size) (ht : col (mkVertex .actNeg c x) = col (mkVertex .pT 0 0)) :
    RelMap (M := M) FO.cnf.neg ![c, x] ∧ col (mkVertex .vPos 0 x) ≠ col (mkVertex .pB 0 0) := by
  obtain ⟨htf, htb, hfb⟩ := palette_colors_ne hproper
  refine ⟨relMap_of_act_color_eq_true hproper rfl ht, fun hAx => ?_⟩
  have hnf : col (mkVertex .vNeg 0 x) ≠ col (mkVertex .pF 0 0) :=
    (proper_upper_edge hproper (t₁ := .pF) (t₂ := .vNeg) rfl 0 0 0 x
      (by simp [guardOriginToVar, guardOrigin0, mkVertex])).symm
  have hnv := proper_upper_edge hproper (t₁ := .vPos) (t₂ := .vNeg) rfl 0 x 0 x
    (by simp [guardSameVar0, mkVertex])
  have hvNeg_t :=
    FO.graph.eq_third_color htf.symm htb.symm hfb hnf (fun h => hnv (hAx.trans h.symm))
  exact proper_upper_edge hproper (t₁ := .vNeg) (t₂ := .actNeg) rfl 0 x c x
    (by simp [guardVarToAct, mkVertex]) (hvNeg_t.trans ht.symm)

/-- If the output of an OR-gate chain of clause `c` is true at position `k`, then its carried-in
color `inCol` is true or one of its active-literal gates is true. -/
private theorem orGate_chain_sound {M : Structure FO.cnf} {col : (Fin (4 + 2) → Fin M.size) → Fin 3}
    (hproper : ∀ u v, (satToColoringInterpretation.tupleStructure M).RelMap Language.adj ![u, v] →
      col u ≠ col v)
    {act g0 g1 out : ColorTag}
    (hact : upperColorEdge .pB act = some (.guardAnd guardOrigin0 (.const true)))
    (hout : upperColorEdge .pB out = some (.guardAnd guardOrigin0 (.const true)))
    (h1 : upperColorEdge act g1 = some (.guardAnd guardSameCell (.const true)))
    (h01 : upperColorEdge g0 g1 = some (.guardAnd guardSameCell (.const true)))
    (h0o : upperColorEdge g0 out = some gateG0OutFormula)
    (h1o : upperColorEdge g1 out = some (.guardAnd guardSameCell (.const true)))
    (c : Fin M.size) {inCol : Fin 3}
    (hin : inCol = col (mkVertex .pT 0 0) ∨ inCol = col (mkVertex .pF 0 0))
    (he0 : inCol ≠ col (mkVertex g0 c 0)) :
    ∀ k : ℕ, (hk : k < M.size) → col (mkVertex out c ⟨k, hk⟩) = col (mkVertex .pT 0 0) →
      inCol = col (mkVertex .pT 0 0) ∨ ∃ x, col (mkVertex act c x) = col (mkVertex .pT 0 0) := by
  obtain ⟨htf, -, -⟩ := palette_colors_ne hproper
  have hgate (x : Fin M.size) {i : Fin 3}
      (hi : i = col (mkVertex .pT 0 0) ∨ i = col (mkVertex .pF 0 0))
      (hi0 : i ≠ col (mkVertex g0 c x))
      (hx : col (mkVertex out c x) = col (mkVertex .pT 0 0)) :
      i = col (mkVertex .pT 0 0) ∨ col (mkVertex act c x) = col (mkVertex .pT 0 0) :=
    orGate_forces htf hi (color_eq_true_or_false_of_pB hproper hact c x) hi0
      (proper_upper_edge hproper h1 c x c x (by simp [guardSameCell, mkVertex]))
      (proper_upper_edge hproper h01 c x c x (by simp [guardSameCell, mkVertex]))
      (proper_upper_edge hproper h0o c x c x
        (by simp [gateG0OutFormula, ProjectionFormula.realize_toFormula_branch, mkVertex]))
      (proper_upper_edge hproper h1o c x c x (by simp [guardSameCell, mkVertex])) hx
  intro k
  induction k with
  | zero =>
    intro hk hout0
    exact (hgate 0 hin he0 hout0).imp_right (⟨0, ·⟩)
  | succ k ih =>
    intro hk hout'
    let x : Fin M.size := ⟨k, by omega⟩
    have hlink : col (mkVertex out c x) ≠ col (mkVertex g0 c ⟨k + 1, hk⟩) :=
      (proper_upper_edge hproper h0o c ⟨k + 1, hk⟩ c x (by
        fo_simp [gateG0OutFormula, mkVertex]
        exact .inr ⟨by fin_index [x], rfl⟩)).symm
    rcases hgate ⟨k + 1, hk⟩ (color_eq_true_or_false_of_pB hproper hout c x) hlink hout' with
      hprev | hact'
    · exact ih (by omega) hprev
    · exact .inr ⟨_, hact'⟩

private theorem satisfiable_of_colorable (M : Structure FO.cnf)
    (hcol : letI := satToColoringInterpretation.tupleStructure M;
      FO.graph.Colorable 3 (Fin (4 + 2) → Fin M.size)) :
    FO.cnf.Satisfiable M := by
  let _ := satToColoringInterpretation.tupleStructure M
  obtain ⟨col, hproper⟩ := hcol
  obtain ⟨htf, -, -⟩ := palette_colors_ne hproper
  refine ⟨fun x => col (mkVertex .vPos 0 x) = col (mkVertex .pB 0 0), fun c => ?_⟩
  let mx := QFNumeric.maxFin M.size
  have hmx : M.size - 1 < M.size := NumericFunction.index_lt M.size_ge_two .max
  have hnegOut : col (mkVertex .negOut c mx) = col (mkVertex .pT 0 0) :=
    (color_eq_true_or_false_of_pB hproper rfl c mx).resolve_right
      (proper_upper_edge hproper (t₁ := .pF) (t₂ := .negOut) rfl 0 0 c mx
        (by simp [guardOriginToMax1, guardOrigin0, mkVertex, mx])).symm
  rcases orGate_chain_sound hproper (act := .actNeg) (g0 := .negG0) (g1 := .negG1) (out := .negOut)
      rfl rfl rfl rfl rfl rfl c (color_eq_true_or_false_of_pB hproper rfl c mx)
      (proper_upper_edge hproper (t₁ := .posOut) (t₂ := .negG0) rfl c mx c 0
        (by simp [guardBridgeLink, mkVertex, mx])) (M.size - 1) hmx hnegOut with
    hposOut | ⟨x, hx⟩
  · rcases orGate_chain_sound hproper (act := .actPos) (g0 := .posG0) (g1 := .posG1)
        (out := .posOut) rfl rfl rfl rfl rfl rfl c (.inr rfl)
        (proper_upper_edge hproper (t₁ := .pF) (t₂ := .posG0) rfl 0 0 c 0
          (by simp [guardOriginToZero1, guardOrigin0, mkVertex])) (M.size - 1) hmx hposOut with
      hft | ⟨x, hx⟩
    · exact absurd hft.symm htf
    · exact ⟨x, .inl (actPos_sound_of_color hproper c x hx)⟩
  · exact ⟨x, .inr (actNeg_sound_of_color hproper c x hx)⟩

end SatToColoring

/-- **Every image of `satToColoringInterpretation` is a simple loopless undirected graph** on all
ordered input structures `M`. -/
theorem simpleGraph_satToColoring
    {hI : satToColoringInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf) :
    satToColoringInterpretation.toDomainInterpretation.map hI M ⊨ Theory.simpleGraph := by
  let _ := satToColoringInterpretation.tupleStructure M
  have h := simpleGraph_tupleStructure M
  exact StrongHomClass.theory_model (T := Theory.simpleGraph)
    (satToColoringInterpretation.tupleEquiv (by decide) (hI := hI) M)

/-- **Exact `ThreeColorable` preservation of `satToColoringInterpretation`**: on every ordered
`FO.cnf` structure `M`, the dimension-6 image belongs to `Ordered.ThreeColorable` if and only if
`M ∈ Ordered.SAT`. -/
theorem mem_ThreeColorable_satToColoringInterpretation
    {hI : satToColoringInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf) :
    satToColoringInterpretation.toDomainInterpretation.map hI M ∈ ThreeColorable ↔
      M ∈ SAT := by
  rw [satToColoringInterpretation.mem_query_iff_tupleStructure FO.graph.isoClosed_ThreeColorable
    (fun _ => Iff.rfl) (by decide) M, mem_SAT]
  let _ := satToColoringInterpretation.tupleStructure M
  exact ⟨satisfiable_of_colorable M, colorable_of_satisfiable M⟩

/-- **Exact `SimpleThreeColorable` preservation of `satToColoringInterpretation`**: on every ordered
`FO.cnf` structure `M`, the dimension-6 image belongs to `Ordered.SimpleThreeColorable` if and only
if `M ∈ Ordered.SAT`. -/
theorem mem_SimpleThreeColorable_satToColoringInterpretation
    {hI : satToColoringInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf) :
    satToColoringInterpretation.toDomainInterpretation.map hI M ∈ SimpleThreeColorable ↔
      M ∈ SAT := by
  rw [mem_SimpleThreeColorable, ← mem_ThreeColorable,
    mem_ThreeColorable_satToColoringInterpretation, and_iff_right (simpleGraph_satToColoring M)]

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.SimpleThreeColorable`**
(without `BIT`). -/
theorem sat_qfProjectionReduces_SimpleThreeColorable :
    QFProjectionReduces SAT SimpleThreeColorable :=
  QFProjectionReduces.of_qfProjection isQFProjection_satToColoringInterpretation (by decide)
    fun M => (mem_SimpleThreeColorable_satToColoringInterpretation M).symm

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.ThreeColorable`**
(without `BIT`). -/
theorem sat_qfProjectionReduces_ThreeColorable :
    QFProjectionReduces SAT ThreeColorable :=
  QFProjectionReduces.of_qfProjection isQFProjection_satToColoringInterpretation (by decide)
    fun M => (mem_ThreeColorable_satToColoringInterpretation M).symm

end Cslib.Logic.FO.Ordered
