/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP.Relation
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.CookLevin.Levin
import CslibFrontier.Computability.Complexity.Problems.MaxTwoSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.PCP.Encoded.GapTheorem
import CslibFrontier.Computability.PCP.Encoded.Witness
import CslibFrontier.Computability.PCP.PoweringBound
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time witness decoding for encoded gap-amplified PCP graphs

This module complements `CslibFrontier.Computability.PCP.Encoded.Witness` (forward witness
compilation through Dinur's gap-amplification pipeline) with **polynomial-time backward witness
decoding** from any nearly-satisfying labelling or assignment, giving Levin-style Gap-3SAT and
Gap-MAX-2SAT PCP reductions for arbitrary NP relations:

* **Selected-composition decoding (`decodeComposeSelected`):** reads each vertex's long-code table
  out of `g.composeSelectedEnumerated` and applies `ConstraintGraph.decodeLabel`, preserving
  unsatisfied fraction up to factor `840` (`unsatFrac_decodeComposeSelected_le`).
* **Powered-graph plurality decoding (`decodePowerPreprocess`):** evaluates each killed-walk report
  via `RotationMap.powRotWithInput` and takes the exact plurality label matching
  `RegularConstraintGraph.decode` (`getD_decodePowerPreprocess_eq_decode`).
* **Preprocessing cloud-plurality decoding (`decodePreprocess`):** selects a most frequent label in
  each vertex's half-edge cloud, retaining at least `Amplification.retention d μ` of the
  unsatisfied fraction (`retention_mul_unsatFrac_decodePreprocess_le`).
* **Iterated round decoding (`decodeArithmeticAmplify`, `decodeGapGraphToSAT`):** unrolls all
  `⌈log₂ |E₀|⌉` concrete arithmetic amplification rounds in reverse; any labelling of `gapGraph φ`
  with unsatisfied fraction strictly below `gap = 2 ^ (-61)` decodes in polynomial time to an exact
  `SAT.npRelation` witness for `φ` (`isWitness_decodeGapGraphToSAT`).
* **Levin Gap-3SAT and Gap-MAX-2SAT PCP reductions (`exists_levinGapThreeSAT`,
  `exists_levinGapMaxTwoSAT`):** for any NP relation `R`, yields polynomial-time `(red, enc, dec)`
  producing compact `3`-CNF (resp. `2`-CNF) formulas with variable indices `< (red a).vars.length`,
  forward witness compilation `enc`, and backward polynomial-time decoding `dec` from any assignment
  falsifying strictly fewer than `1 / (3 * 2 ^ 77)` of the `3`-CNF clauses (resp. satisfying
  strictly more than `(7 / 10 - 1 / (30 * 2 ^ 77))` of the `2`-CNF clauses).

## Main results

* `Cslib.PCP.Encoded.exists_levinGapThreeSAT`: polynomial-time witness-encoding and
  witness-decoding Gap-3SAT PCP reduction for any `NPRelation`.
* `Cslib.PCP.Encoded.exists_levinGapMaxTwoSAT`: polynomial-time witness-encoding and
  witness-decoding Gap-MAX-2SAT PCP reduction for any `NPRelation`.

## References

* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §6.2 (printed pp. 57–58).
-/

namespace Cslib.PCP.Encoded

open Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.HadamardTester
open Turing.MultiTapeTM ComputableInPolyTime
open ConstraintGraph.Amplification.Arithmetic

/-! ### Stage 1: Decoding `composeSelectedEnumerated` -/

section DecodeCompose

attribute [local instance] HadamardTester.instFinEnumBool HadamardTester.Rand.finEnum
  Graph.SelectedComposeSlot.finEnum

variable {α : Type} [FinEnum α] [Nonempty α]

/-- Decode each vertex `v < g.vertices` from a composed label list by reading its long-code table
slots and applying `ConstraintGraph.decodeLabel`. -/
private noncomputable def decodeComposeSelected (g : Graph (α → α → Bool))
    (labels : List SelectedAlphabet) : List α :=
  let width := Fintype.card (Graph.SelectedComposeSlot α)
  (List.range g.vertices).map fun v =>
    ConstraintGraph.decodeLabel fun r : α → Bool =>
      (labels.getD (v * width + (FinEnum.equiv (.inl r : Graph.SelectedComposeSlot α)).val)
        defaultSelectedAlphabet).1

private theorem isPolyTime_decodeComposeSelected {Input : Type} {input : Input ↪ List Bool}
    {constraintEncoding : (α → α → Bool) ↪ List Bool} {alphabet : α ↪ List Bool}
    {graph : Input → Graph (α → α → Bool)} {labels : Input → List SelectedAlphabet}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding constraintEncoding))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet)) :
    ComputableInPolyTime (fun x => decodeComposeSelected (graph x) (labels x))
      input (encList alphabet) := by
  have hdec : ComputableInPolyTime (ConstraintGraph.decodeLabel (α := α))
      (encPi encBool) alphabet := .of_finite _
  unfold decodeComposeSelected
  refine mapWithInput (by polytime) (hdec.comp (pi fun r => ?_))
  have hslot : ComputableInPolyTime
      (fun p : Input × ℕ => p.2 * Fintype.card (Graph.SelectedComposeSlot α) +
        (FinEnum.equiv (.inl r : Graph.SelectedComposeSlot α)).val)
      (encProd input encUnary) encUnary := by polytime
  polytime

private theorem unsatFrac_decodeComposeSelected_le (default : α)
    {g : Graph (α → α → Bool)} (hg : g.WellFormed) (labels : List SelectedAlphabet) :
    (g.toGraph id).unsatFrac (fun v => (decodeComposeSelected g labels).getD v default) ≤
      840 * (g.composeSelectedEnumerated.toGraph id).unsatFrac
        (fun v => labels.getD v defaultSelectedAlphabet) := by
  classical
  let impl := SelectedHadamardTester.implementation (α := α)
  let σ₀ : ℕ → SelectedAlphabet := fun v => labels.getD v defaultSelectedAlphabet
  let A := σ₀ ∘ AssignmentTester.Implementation.composeVertex
    (I := α → Bool) (P := LinPos α ⊕ QuadPos α) (R := Fin 5 × Rand α)
    (E := Fin g.edges.length) (FinEnum.equiv (α := Graph.SelectedComposeSlot α)) Fin.val
  have hcomp_frac :
      (g.composeSelectedEnumerated.toGraph id).unsatFrac σ₀ =
        (selectedAssignmentTester.compose (g.toGraph id)).unsatFrac A := by
    unfold Graph.composeSelectedEnumerated AssignmentTester.Implementation.composeEnumerated
      AssignmentTester.Implementation.composeTabulated
    rw [Graph.toGraph_mapConstraints, ConstraintGraph.unsatFrac_comap_equiv]
    change ((impl.compose FinEnum.equiv (FinEnum.toList _) (FinEnum.toList _) g).toGraph
      impl.composeEval).unsatFrac σ₀ = _
    rw [impl.toGraph_compose SelectedHadamardTester.realizes_implementation FinEnum.equiv
      (FinEnum.toList _) (FinEnum.toList _) g FinEnum.nodup_toList FinEnum.nodup_toList
      FinEnum.mem_toList FinEnum.mem_toList,
      ConstraintGraph.unsatFrac_comap_equiv, ConstraintGraph.unsatFrac_map]
  have hagree : ∀ e : Fin g.edges.length,
      (g.toGraph id).Satisfies (fun v => (decodeComposeSelected g labels).getD v default) e ↔
        (g.toGraph id).Satisfies
          (AssignmentTester.decodeLabelling ConstraintGraph.decodeLabel
            (LocalTest.proofOf A)) e := by
    intro e
    have he := hg _ (List.getElem_mem e.isLt)
    have hpt (v : ℕ) (hv : v < g.vertices) :
        (decodeComposeSelected g labels).getD v default =
          AssignmentTester.decodeLabelling ConstraintGraph.decodeLabel
            (LocalTest.proofOf A) v := by
      simp only [decodeComposeSelected, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hv, Option.map_some, Option.getD_some,
        AssignmentTester.decodeLabelling, LocalTest.proofOf, A, Function.comp_apply,
        AssignmentTester.Implementation.composeVertex, FinEnum.card_eq_fintypeCard, σ₀]
      rfl
    simp only [ConstraintGraph.Satisfies, Graph.toGraph, id_eq, List.get_eq_getElem]
    rw [hpt _ he.1, hpt _ he.2]
  have hfrac_eq :
      (g.toGraph id).unsatFrac (fun v => (decodeComposeSelected g labels).getD v default) =
        (g.toGraph id).unsatFrac
          (AssignmentTester.decodeLabelling ConstraintGraph.decodeLabel (LocalTest.proofOf A)) := by
    simp only [ConstraintGraph.unsatFrac]
    congr 2
    exact congrArg Finset.card
      (Finset.ext fun e => by simp only [ConstraintGraph.mem_unsatEdges, hagree e])
  rw [hfrac_eq, hcomp_frac]
  have hmul := AssignmentTester.mul_unsatFrac_decodeLabelling_le
    (sound_selectedAssignmentTester (α := α)) (g.toGraph id) A
  norm_num [Fintype.card_fin] at hmul
  linarith

end DecodeCompose

/-! ### Stage 2: Plurality decoding of `powerPreprocess` -/

section DecodePower

variable {C α D : Type} [Fintype α] [Nonempty α] [Fintype D] [DecidableEq D]

/-- Plurality element over a finite sample domain `ι` into a finite nonempty alphabet `α`. -/
private noncomputable def finPlurality {ι : Type*} [Fintype ι] (f : ι → α) : α :=
  letI := Classical.decEq α
  (Finset.univ.exists_max_image (fun a : α => (Finset.univ.filter fun x : ι => f x = a).card)
    Finset.univ_nonempty).choose

/-- Decode a powered-graph label list back to half-edge labels via exact killed-walk plurality. -/
private noncomputable def decodePowerPreprocess (fallback : C) (default : α)
    (rotate : ℕ × (ℕ × D) → ℕ × D) (T q : ℕ) [NeZero q]
    (g : Graph C) (labels : List (Graph.PowerAlphabet D α T)) : List α :=
  let rot := fun p : Graph C × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel D) =>
    p.1.preprocessRotation fallback rotate p.2
  (List.range (2 * g.edges.length)).map fun u =>
    finPlurality fun x : Graph.PowerLabel D T q =>
      let ℓ := Cslib.killTime x.signals
      let res := RotationMap.powRotWithInput rot ℓ
        (g, Graph.halfEdgeOfNumber u, Fin.take ℓ (Cslib.killTime_le x.signals) x.labels)
      labels.getD (Graph.halfEdgeNumber res.1) (fun _ => default)
        (.mk (Cslib.killTime_le x.signals) res.2)

omit [DecidableEq D] in
private theorem getD_decodePowerPreprocess_eq_decode
    (g : Graph C) (eval : C → α → α → Bool) (fallback : C) (default : α)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (T q : ℕ) [NeZero q] (labels : List (Graph.PowerAlphabet D α T))
    (v : Fin g.edges.length × Bool) :
    (decodePowerPreprocess fallback default rotate T q g labels).getD
        (Graph.halfEdgeNumber (v.1.val, v.2)) default =
      (g.regularPreprocess eval fallback family).decode T q
        (fun w => labels.getD (Graph.halfEdgeNumber (w.1.val, w.2)) (fun _ => default)) v := by
  classical
  have hlt : Graph.halfEdgeNumber (v.1.val, v.2) < 2 * g.edges.length :=
    Graph.halfEdgeNumber_lt v.1.isLt
  unfold decodePowerPreprocess
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some, Graph.halfEdgeOfNumber_halfEdgeNumber]
  have hfun : (fun x : Graph.PowerLabel D T q =>
      let rot := fun p : Graph C × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel D) =>
        p.1.preprocessRotation fallback rotate p.2
      let ℓ := Cslib.killTime x.signals
      let res := RotationMap.powRotWithInput rot ℓ
        (g, (v.1.val, v.2), Fin.take ℓ (Cslib.killTime_le x.signals) x.labels)
      labels.getD (Graph.halfEdgeNumber res.1) (fun _ => default)
        (.mk (Cslib.killTime_le x.signals) res.2)) =
    (fun x : Graph.PowerLabel D T q =>
      (g.regularPreprocess eval fallback family).report T
        (fun w => labels.getD (Graph.halfEdgeNumber (w.1.val, w.2)) (fun _ => default))
        (Cslib.killTime_le x.signals)
        (v, Fin.take _ (Cslib.killTime_le x.signals) x.labels)) := by
    funext x
    dsimp only [RegularConstraintGraph.report]
    have hpow := RotationMap.powRotWithInput_eq
      (fun p : Graph C × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel D) =>
        p.1.preprocessRotation fallback rotate p.2)
      g (g.regularPreprocess eval fallback family).graph (fun w => (w.1.val, w.2))
      (g.preprocessRotation_eq eval fallback family rotate hrotate)
      (Cslib.killTime x.signals) v
      (Fin.take _ (Cslib.killTime_le x.signals) x.labels)
    simp only [hpow]
  rw [hfun]
  rfl

omit [DecidableEq D] in
private theorem isPolyTime_decodePowerPreprocess
    {Input : Type} {input : Input ↪ List Bool}
    {enc : C ↪ List Bool} {alphabet : α ↪ List Bool} {labelEncoding : D ↪ List Bool}
    {T : ℕ}
    {graph : Input → Graph C} {labels : Input → List (Graph.PowerAlphabet D α T)}
    {rotate : ℕ × (ℕ × D) → ℕ × D}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding enc))
    (hlabels : ComputableInPolyTime labels input
      (encList (encPi (Index := WalkLabels (ConstraintGraph.PreprocessLabel D) T) alphabet)))
    (hrotate : ComputableInPolyTime rotate
      (encProd encUnary (encProd encUnary labelEncoding)) (encProd encUnary labelEncoding))
    (fallback : C) (default : α) (q : ℕ) [NeZero q] :
    ComputableInPolyTime
      (fun x => decodePowerPreprocess fallback default rotate T q (graph x) (labels x))
      input (encList alphabet) := by
  let encDart : ConstraintGraph.PreprocessLabel D ↪ List Bool :=
    encFinite (ConstraintGraph.PreprocessLabel D)
  have hrot : ComputableInPolyTime
      (fun p : Graph C × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel D) =>
        p.1.preprocessRotation fallback rotate p.2)
      (encProd (Graph.encoding enc) (encProd (encProd encUnary encBool) encDart))
      (encProd (encProd encUnary encBool) encDart) := by polytime
  have hplur : ComputableInPolyTime
      (finPlurality (α := α) (ι := Graph.PowerLabel D T q))
      (encPi (Index := Graph.PowerLabel D T q) alphabet) alphabet := .of_finite _
  unfold decodePowerPreprocess
  refine mapWithInput (by polytime) (hplur.comp (pi fun w => ?_))
  have hwalk := rotationMap_powRotWithInput hrot (Cslib.killTime w.signals)
  have hres : ComputableInPolyTime
      (fun p : Input × ℕ => RotationMap.powRotWithInput
        (fun q : Graph C × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel D) =>
          q.1.preprocessRotation fallback rotate q.2)
        (Cslib.killTime w.signals)
        (graph p.1, Graph.halfEdgeOfNumber p.2,
          Fin.take (Cslib.killTime w.signals) (Cslib.killTime_le w.signals) w.labels))
      (encProd input encUnary)
      (encProd (encProd encUnary encBool) (encPi (Index := Fin (Cslib.killTime w.signals))
        encDart)) := by polytime
  have hidx : ComputableInPolyTime
      (fun p : Input × ℕ => Graph.halfEdgeNumber
        (RotationMap.powRotWithInput
          (fun q : Graph C × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel D) =>
            q.1.preprocessRotation fallback rotate q.2)
          (Cslib.killTime w.signals)
          (graph p.1, Graph.halfEdgeOfNumber p.2,
            Fin.take (Cslib.killTime w.signals) (Cslib.killTime_le w.signals)
              w.labels)).1)
      (encProd input encUnary) encUnary :=
    Graph.isPolyTime_halfEdgeNumber.comp hres.fst'
  have hopinion : ComputableInPolyTime
      (fun p : Input × ℕ => (labels p.1).getD
        (Graph.halfEdgeNumber
          (RotationMap.powRotWithInput
            (fun q : Graph C × ((ℕ × Bool) × ConstraintGraph.PreprocessLabel D) =>
              q.1.preprocessRotation fallback rotate q.2)
            (Cslib.killTime w.signals)
            (graph p.1, Graph.halfEdgeOfNumber p.2,
              Fin.take (Cslib.killTime w.signals) (Cslib.killTime_le w.signals)
                w.labels)).1)
        (fun _ => default))
      (encProd input encUnary) (encPi (Index := WalkLabels (ConstraintGraph.PreprocessLabel D) T)
        alphabet) := by polytime
  have hmk : ComputableInPolyTime
      (fun r : Fin (Cslib.killTime w.signals) → ConstraintGraph.PreprocessLabel D =>
        (WalkLabels.mk (Cslib.killTime_le w.signals) r :
          WalkLabels (ConstraintGraph.PreprocessLabel D) T))
      (encPi (Index := Fin (Cslib.killTime w.signals)) encDart)
      (encFinite (WalkLabels (ConstraintGraph.PreprocessLabel D) T)) := .of_finite _
  exact hopinion.pi_apply' (hmk.comp hres.snd')

end DecodePower

/-! ### Stage 3: Cloud-plurality decoding of preprocessing / degree reduction -/

section DecodePreprocess

variable {C α : Type} [FinEnum α] [Nonempty α]

/-- Count half-edges in `g` incident to vertex `v` carrying label `a` in `halfLabels`. -/
private def cloudLabelCount (fallback : C) (default : α) (g : Graph C)
    (halfLabels : List α) (v : ℕ) (a : α) : ℕ :=
  (List.range (2 * g.edges.length)).countP fun u =>
    let e := g.edgeAt fallback (u / 2)
    let endpt := if u % 2 == 1 then e.dst else e.src
    (endpt == v) && (halfLabels.getD u default == a)

/-- Pick the first element of `cands` maximizing `score`, defaulting to `best`. -/
private def argmaxList (score : α → ℕ) : List α → α → ℕ → α
  | [], best, _ => best
  | a :: rest, best, bestVal =>
    let s := score a
    if bestVal < s then argmaxList score rest a s else argmaxList score rest best bestVal

omit [FinEnum α] [Nonempty α] in
private theorem score_le_argmaxList (score : α → ℕ) (cands : List α) (best : α) (bestVal : ℕ)
    (hbest : bestVal ≤ score best) :
    bestVal ≤ score (argmaxList score cands best bestVal) ∧
      ∀ a ∈ cands, score a ≤ score (argmaxList score cands best bestVal) := by
  induction cands generalizing best bestVal with
  | nil => exact ⟨hbest, fun _ h => nomatch h⟩
  | cons a rest ih =>
    dsimp only [argmaxList]
    split_ifs with hlt
    · obtain ⟨h1, h2⟩ := ih a (score a) le_rfl
      exact ⟨hlt.le.trans h1, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact h1
        · exact h2 b hb'⟩
    · obtain ⟨h1, h2⟩ := ih best bestVal hbest
      exact ⟨h1, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (Nat.not_lt.mp hlt).trans h1
        · exact h2 b hb'⟩

/-- Decode half-edge labels of `g` back to vertex labels by cloud plurality. -/
private def decodePreprocess (fallback : C) (default : α) (g : Graph C)
    (halfLabels : List α) : List α :=
  (List.range g.vertices).map fun v =>
    argmaxList (cloudLabelCount fallback default g halfLabels v) (FinEnum.toList α) default 0

omit [Nonempty α] in
private theorem length_decodePreprocess (fallback : C) (default : α) (g : Graph C)
    (halfLabels : List α) :
    (decodePreprocess fallback default g halfLabels).length = g.vertices := by
  simp [decodePreprocess]

omit [Nonempty α] in
private theorem isPolyTime_decodePreprocess {Input : Type} {input : Input ↪ List Bool}
    {enc : C ↪ List Bool} {alphabet : α ↪ List Bool}
    {graph : Input → Graph C} {halfLabels : Input → List α}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding enc))
    (hhalf : ComputableInPolyTime halfLabels input (encList alphabet))
    (fallback : C) (default : α) :
    ComputableInPolyTime (fun x => decodePreprocess fallback default (graph x) (halfLabels x))
      input (encList alphabet) := by
  have hcount (a : α) : ComputableInPolyTime
      (fun p : Input × ℕ => cloudLabelCount fallback default (graph p.1) (halfLabels p.1) p.2 a)
      (encProd input encUnary) encUnary := by
    have _ : ComputableInPolyTime (fun _ : (Input × ℕ) × ℕ => a)
        (encProd (encProd input encUnary) encUnary) alphabet := const a
    have _ : ComputableInPolyTime (fun p : α × α => p.1 == p.2)
        (encProd alphabet alphabet) encBool := .of_finite _
    unfold cloudLabelCount
    exact countPWithInput (by polytime) (by polytime)
  have hargmax : ∀ (l : List α) (best : Input × ℕ → α) (bestVal : Input × ℕ → ℕ),
      ComputableInPolyTime best (encProd input encUnary) alphabet →
      ComputableInPolyTime bestVal (encProd input encUnary) encUnary →
      ComputableInPolyTime
        (fun p : Input × ℕ => argmaxList
          (cloudLabelCount fallback default (graph p.1) (halfLabels p.1) p.2)
          l (best p) (bestVal p))
        (encProd input encUnary) alphabet := by
    intro l
    induction l with
    | nil =>
      intro best _ hbest _
      exact hbest
    | cons a rest ih =>
      intro best bestVal hbest hbestVal
      dsimp only [argmaxList]
      refine ComputableInPolyTime.ite_decide (by polytime) ?_ ?_
      · exact ih (fun _ => a)
          (fun p => cloudLabelCount fallback default (graph p.1) (halfLabels p.1) p.2 a)
          (const a) (hcount a)
      · exact ih best bestVal hbest hbestVal
  unfold decodePreprocess
  exact mapWithInput (by polytime) (hargmax (FinEnum.toList α) (fun _ => default) (fun _ => 0)
    (const default) (const 0))

omit [Nonempty α] in
private theorem cloudLabelCount_eq_card_cloud (g : Graph C) (eval : C → α → α → Bool)
    (fallback : C) (default : α) (halfLabels : List α) (v : ℕ) (a : α) :
    cloudLabelCount fallback default g halfLabels v a =
      (Finset.univ.filter fun x : (g.toGraph eval).Cloud v =>
        halfLabels.getD (Graph.halfEdgeNumber (x.val.1.val, x.val.2)) default = a).card := by
  classical
  unfold cloudLabelCount
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hpred (p : Fin g.edges.length × Bool) :
      ((let e := g.edgeAt fallback (Graph.halfEdgeNumber (p.1.val, p.2) / 2)
        let endpt := if Graph.halfEdgeNumber (p.1.val, p.2) % 2 == 1 then e.dst else e.src
        (endpt == v) && (halfLabels.getD (Graph.halfEdgeNumber (p.1.val, p.2)) default == a)) =
          true) ↔
      ((g.toGraph eval).endpoint p = v ∧
        halfLabels.getD (Graph.halfEdgeNumber (p.1.val, p.2)) default = a) := by
    have hdiv : Graph.halfEdgeNumber (p.1.val, p.2) / 2 = p.1.val :=
      congrArg Prod.fst (Graph.halfEdgeOfNumber_halfEdgeNumber (p.1.val, p.2))
    have hmod : (Graph.halfEdgeNumber (p.1.val, p.2) % 2 == 1) = p.2 :=
      congrArg Prod.snd (Graph.halfEdgeOfNumber_halfEdgeNumber (p.1.val, p.2))
    simp only [hdiv, hmod, Bool.and_eq_true, beq_iff_eq, Graph.edgeAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem p.1.isLt, Option.getD_some]
    rcases p with ⟨e, _ | _⟩ <;> simp [ConstraintGraph.endpoint, Graph.toGraph]
  refine (Finset.card_bij (fun (x : (g.toGraph eval).Cloud v) _ =>
      Graph.halfEdgeNumber (x.val.1.val, x.val.2)) ?_ ?_ ?_).symm
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨Graph.halfEdgeNumber_lt x.val.1.isLt,
      (hpred x.val).mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩⟩
  · intro x₁ _ x₂ _ hEq
    have h := congrArg Graph.halfEdgeOfNumber hEq
    simp only [Graph.halfEdgeOfNumber_halfEdgeNumber, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Fin.ext h.1) h.2)
  · intro u hu
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hu)
    have hlt : u < 2 * g.edges.length := List.mem_range.mp hmem.1
    set p := (Graph.halfEdgeEquiv g.edges.length).symm ⟨u, hlt⟩
    have hnum : Graph.halfEdgeNumber (p.1.val, p.2) = u := by
      rw [← Graph.halfEdgeEquiv_val g.edges.length p]
      exact congrArg Fin.val ((Graph.halfEdgeEquiv g.edges.length).apply_symm_apply ⟨u, hlt⟩)
    obtain ⟨hend, hlab⟩ := (hpred p).mp (hnum.symm ▸ hmem.2)
    exact ⟨⟨p, hend⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlab⟩, hnum⟩

omit [Nonempty α] in
private theorem cloud_disagree_le_right_unsat {V E D : Type*}
    [Fintype E] [DecidableEq V] [Fintype D] {μ : ℝ}
    (G : ConstraintGraph V E α) (H : ∀ v, RotationMap (G.Cloud v) D)
    (hH : ∀ v, (H v).spectralExpansion ≤ μ) (A : E × Bool → α) (σ : V → α)
    (hσ : ∀ v ∈ Finset.univ.image G.endpoint, ∀ b : α,
      (Finset.univ.filter fun x : G.Cloud v => A x.val = b).card ≤
        (Finset.univ.filter fun x : G.Cloud v => A x.val = σ v).card) :
    (1 - μ) * Fintype.card D *
        ((Finset.univ.filter fun p : E × Bool => A p ≠ σ (G.endpoint p)).card : ℝ) ≤
      (((G.degreeReduce H).toConstraintGraph.unsatEdges A |>.filter (·.2.isRight)).card : ℝ) := by
  classical
  set T : Finset V := Finset.univ.image G.endpoint
  set Dis : ∀ v, Finset (G.Cloud v × D) := fun v =>
    Finset.univ.filter fun r => A r.1.val ≠ A ((H v).neighbor r.1 r.2).val
  have hfib : (Finset.univ.filter fun p : E × Bool => A p ≠ σ (G.endpoint p)).card =
      ∑ v ∈ T, (Finset.univ.filter fun x : G.Cloud v => A x.val ≠ σ v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := G.endpoint) (t := T) fun p _ =>
      Finset.mem_image_of_mem _ (Finset.mem_univ p)]
    refine Finset.sum_congr rfl fun v _ => (Finset.card_bij (fun x _ => x.val)
      (fun x hx => by simpa [x.property] using hx) (fun _ _ _ _ => Subtype.ext)
      fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩,
        by simpa [(Finset.mem_filter.mp hp).2] using hp, rfl⟩).symm
  calc (1 - μ) * Fintype.card D *
          ((Finset.univ.filter fun p : E × Bool => A p ≠ σ (G.endpoint p)).card : ℝ)
      = ∑ v ∈ T, (1 - μ) * Fintype.card D *
          ((Finset.univ.filter fun x : G.Cloud v => A x.val ≠ σ v).card : ℝ) := by
        rw [hfib, Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ v ∈ T, ((Dis v).card : ℝ) := by
        gcongr with v hv
        refine le_trans ?_ ((H v).mul_card_filter_ne_le_card_filter_ne_neighbor
          (fun x => A x.val) (hσ v hv))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_sub_left (hH v) 1) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ ≤ _ := by
        rw [← Nat.cast_sum, ← Finset.card_sigma]
        refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun x => (x.2.1.val, .inr x.2.2))
          (fun ⟨v, r⟩ hx => ?_) fun ⟨v, r⟩ _ ⟨v', r'⟩ _ h => ?_)
        · rcases r with ⟨⟨p, hp⟩, d⟩
          subst hp
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and, Dis] at hx
          rw [Finset.mem_coe, Finset.mem_filter, ConstraintGraph.mem_unsatEdges]
          exact ⟨by simpa [ConstraintGraph.degreeReduce, RegularConstraintGraph.toConstraintGraph,
            ConstraintGraph.Satisfies, ConstraintGraph.cloudGraph, RotationMap.neighbor] using
            hx.2, rfl⟩
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
          obtain rfl : v = v' := r.1.property.symm.trans (h.1 ▸ r'.1.property)
          exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext h.1) h.2))

omit [Nonempty α] in
/-- Pointwise soundness of cloud-plurality decoding on `degreeReduce`: if `σ v` maximizes cloud
frequency at every vertex `v` touched by an edge, then `min 1 ((1 - μ) |D|) / (2 (1 + |D|))` times
`G.unsatFrac σ` is at most `(G.degreeReduce H).toConstraintGraph.unsatFrac A`. -/
private theorem le_unsatFrac_degreeReduce_of_plurality {V E D : Type*}
    [Fintype E] [DecidableEq V] [Fintype D] {μ : ℝ}
    (G : ConstraintGraph V E α) (H : ∀ v, RotationMap (G.Cloud v) D)
    (hH : ∀ v, (H v).spectralExpansion ≤ μ) (A : E × Bool → α) (σ : V → α)
    (hσ : ∀ v ∈ Finset.univ.image G.endpoint, ∀ b : α,
      (Finset.univ.filter fun x : G.Cloud v => A x.val = b).card ≤
        (Finset.univ.filter fun x : G.Cloud v => A x.val = σ v).card) :
    min 1 ((1 - μ) * Fintype.card D) / (2 * (1 + Fintype.card D)) * G.unsatFrac σ ≤
      (G.degreeReduce H).toConstraintGraph.unsatFrac A := by
  classical
  set c := (1 - μ) * Fintype.card D
  rcases le_or_gt (min 1 c) 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hm (by positivity))
      (G.unsatFrac_nonneg σ)).trans (ConstraintGraph.unsatFrac_nonneg _ _)
  rcases isEmpty_or_nonempty E with _ | _
  · simp [ConstraintGraph.unsatFrac]
  set U := (G.degreeReduce H).toConstraintGraph.unsatEdges A
  have hedge : ((G.unsatEdges σ).card : ℝ) ≤
      ((U.filter (·.2.isLeft)).card : ℝ) +
        ((Finset.univ.filter fun p : E × Bool => A p ≠ σ (G.endpoint p)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (t :=
        (U.filter (fun q : (E × Bool) × (Unit ⊕ D) => q.2.isLeft)).image
            (fun q : (E × Bool) × (Unit ⊕ D) => q.1.1) ∪
          (Finset.univ.filter fun p : E × Bool => A p ≠ σ (G.endpoint p)).image Prod.fst)
        fun e he => by
      rw [ConstraintGraph.mem_unsatEdges] at he
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases h₀ : A (e, false) = σ (G.src e)
      · by_cases h₁ : A (e, true) = σ (G.dst e)
        · refine Or.inl ⟨((e, false), .inl ()), Finset.mem_filter.mpr
            ⟨ConstraintGraph.mem_unsatEdges.mpr ?_, rfl⟩, rfl⟩
          simp only [ConstraintGraph.degreeReduce, RegularConstraintGraph.toConstraintGraph,
            ConstraintGraph.Satisfies, ConstraintGraph.halfEdgeGraph, RotationMap.union,
            RotationMap.neighbor, RotationMap.ofInvolutive, Sum.elim_inl, Prod.map_apply,
            id_eq, Bool.not_false, h₀, h₁]
          exact he
        · exact Or.inr ⟨(e, true), by simpa using h₁, rfl⟩
      · exact Or.inr ⟨(e, false), by simpa using h₀, rfl⟩).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have hcloud := cloud_disagree_le_right_unsat G H hH A σ hσ
  have hsplit : ((U.filter (·.2.isLeft)).card : ℝ) + ((U.filter (·.2.isRight)).card : ℝ) =
      (U.card : ℝ) := by
    simpa only [Nat.cast_add, Bool.not_eq_true, Sum.isLeft_eq_false] using
      congrArg (Nat.cast (R := ℝ)) (U.card_filter_add_card_filter_not (·.2.isLeft))
  have hU : min 1 c * ((G.unsatEdges σ).card : ℝ) ≤ (U.card : ℝ) := by
    nlinarith [min_le_left 1 c, min_le_right 1 c,
      Nat.cast_nonneg (α := ℝ) (U.filter (·.2.isLeft)).card,
      Nat.cast_nonneg (α := ℝ)
        (Finset.univ.filter fun p : E × Bool => A p ≠ σ (G.endpoint p)).card]
  have hA := (G.degreeReduce H).card_mul_card_mul_unsatFrac A
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_unit,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hA
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_pos (α := ℝ).2 (Fintype.card_pos (α := E)), G.card_mul_unsatFrac σ]

omit [FinEnum α] [Nonempty α] in
private theorem unsatFrac_addTrivial {V D D' : Type*} [Fintype V] [Fintype D] [Fintype D']
    (R : RegularConstraintGraph V D α) (H : RotationMap V D') (σ : V → α) :
    (R.addTrivial H).toConstraintGraph.unsatFrac σ =
      Fintype.card D / (Fintype.card D + Fintype.card D') * R.toConstraintGraph.unsatFrac σ := by
  rw [RegularConstraintGraph.addTrivial, RegularConstraintGraph.toConstraintGraph_union,
    ConstraintGraph.unsatFrac_comap_equiv,
    ConstraintGraph.unsatFrac_union_of_forall_rel _ _ fun _ _ _ => True.intro,
    Fintype.card_prod, Fintype.card_prod]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [ConstraintGraph.unsatFrac]
  · have hV' : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    rw [← mul_add, mul_div_mul_left _ _ hV']

omit [Nonempty α] in
private theorem retention_mul_unsatFrac_decodePreprocess_le {D : Type}
    [Fintype D]
    (g : Graph C) (hg : g.WellFormed) (eval : C → α → α → Bool)
    (fallback : C) (default : α)
    (family : (n : ℕ) → RotationMap (Fin n) D) {μ : ℝ}
    (hgap : ∀ n, (family n).spectralExpansion ≤ μ) (halfLabels : List α) :
    ConstraintGraph.Amplification.retention (Fintype.card D) μ *
        (g.toGraph eval).unsatFrac
          (fun v => (decodePreprocess fallback default g halfLabels).getD v default) ≤
      (g.regularPreprocess eval fallback family).toConstraintGraph.unsatFrac
        (fun p => halfLabels.getD (Graph.halfEdgeNumber (p.1.val, p.2)) default) := by
  classical
  let A : Fin g.edges.length × Bool → α :=
    fun p => halfLabels.getD (Graph.halfEdgeNumber (p.1.val, p.2)) default
  let σ : ℕ → α := fun v => (decodePreprocess fallback default g halfLabels).getD v default
  have hplur : ∀ v ∈ Finset.univ.image (g.toGraph eval).endpoint, ∀ b : α,
      (Finset.univ.filter fun x : (g.toGraph eval).Cloud v => A x.val = b).card ≤
        (Finset.univ.filter fun x : (g.toGraph eval).Cloud v => A x.val = σ v).card := by
    intro v hv b
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hv
    have hvlt : (g.toGraph eval).endpoint p < g.vertices := by
      have he := hg _ (List.getElem_mem p.1.isLt)
      rcases p with ⟨e, _ | _⟩
      · simpa [ConstraintGraph.endpoint, Graph.toGraph] using he.1
      · simpa [ConstraintGraph.endpoint, Graph.toGraph] using he.2
    have hσv : σ ((g.toGraph eval).endpoint p) =
        argmaxList (cloudLabelCount fallback default g halfLabels ((g.toGraph eval).endpoint p))
          (FinEnum.toList α) default 0 := by
      simp [σ, decodePreprocess, List.getD_eq_getElem?_getD, hvlt]
    rw [hσv, ← cloudLabelCount_eq_card_cloud g eval fallback default halfLabels,
      ← cloudLabelCount_eq_card_cloud g eval fallback default halfLabels]
    exact (score_le_argmaxList _ _ default 0 (Nat.zero_le _)).2 b (FinEnum.mem_toList b)
  have hdeg := le_unsatFrac_degreeReduce_of_plurality (g.toGraph eval)
    (g.preprocessExpanders eval fallback family μ hgap).cloud
    (g.preprocessExpanders eval fallback family μ hgap).spectralExpansion_cloud_le A σ hplur
  have hreg : (g.regularPreprocess eval fallback family).toConstraintGraph.unsatFrac A =
      (((g.toGraph eval).degreeReduce
        (g.preprocessExpanders eval fallback family μ hgap).cloud).toConstraintGraph.unsatFrac A) /
        2 := by
    change ((((g.toGraph eval).degreeReduce _).addTrivial _).addLoops
      Unit).toConstraintGraph.unsatFrac A = _
    rw [RegularConstraintGraph.addLoops, unsatFrac_addTrivial, unsatFrac_addTrivial]
    dsimp only [Graph.preprocessExpanders]
    simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [hreg, ConstraintGraph.Amplification.retention,
    show (4 : ℝ) * (1 + Fintype.card D) = 2 * (1 + Fintype.card D) * 2 by ring,
    ← div_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hdeg zero_le_two

end DecodePreprocess

/-! ### Stage 4: Single-round and iterated decoding for `arithmeticAmplify` -/

section DecodeArithmetic

local notation "Constraint" => (SelectedAlphabet → SelectedAlphabet → Bool)
local notation "Label" => RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

/-- Local `FinEnum` instance on `ZMod 257` for concrete arithmetic amplification decoding. -/
@[noinline] private local instance instFinEnumZMod257Decode : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

attribute [local instance] HadamardTester.instFinEnumBool
  Cslib.PCP.HadamardTester.Rand.finEnum Graph.SelectedComposeSlot.finEnum

/-- Decode one concrete arithmetic amplification round from `g.amplify` back to `g`. -/
@[nospecialize, noinline]
private noncomputable def decodeArithmeticRound (g : Graph Constraint)
    (labels : List SelectedAlphabet) : List SelectedAlphabet :=
  let powered := g.powerPreprocess id (fun _ _ => true) RotationMap.arithmeticExpanderRotate
    walkLength killRate (FinEnum.toList _)
  let powLabels := decodeComposeSelected powered labels
  let halfLabels := decodePowerPreprocess (fun _ _ => true) defaultSelectedAlphabet
    RotationMap.arithmeticExpanderRotate walkLength killRate g powLabels
  decodePreprocess (fun _ _ => true) defaultSelectedAlphabet g halfLabels

private theorem length_decodeArithmeticRound (g : Graph Constraint)
    (labels : List SelectedAlphabet) :
    (decodeArithmeticRound g labels).length = g.vertices :=
  length_decodePreprocess _ _ g _

private theorem arith_round_gain_le {u₀ u_prep u_pow u_comp r c B W lam γ : ℝ}
    (hu₀ : 0 ≤ u₀) (hr : 0 < r) (hc : 0 ≤ c) (hγ : 0 < γ) (hlam : lam < 1)
    (hB : 2 * W / (1 - lam) ≤ B) (hprep : r * u₀ ≤ u_prep)
    (hpow : c ^ 2 * u_prep / (c + W ^ 2 * u_prep + 2 * W / (1 - lam)) ≤ u_pow)
    (hcomp : u_pow ≤ 840 * u_comp)
    (hgain : 2 ≤ r * c ^ 2 / (840 * (c + W ^ 2 * (r * γ / 2) + B))) (hW : 0 ≤ W) :
    min (2 * u₀) γ ≤ u_comp := by
  have hmin_pow := (Cslib.mul_min_le_div hc (div_nonneg (by positivity) (sub_pos.mpr hlam).le) hB
    (mul_nonneg hr.le hu₀) hprep (div_nonneg (mul_nonneg hr.le hγ.le) zero_le_two)).trans hpow
  set a : ℝ := c ^ 2 / (c + W ^ 2 * (r * γ / 2) + B) / 840
  have har : 2 ≤ a * r := by
    rw [mul_comm (840 : ℝ), ← div_div] at hgain
    convert hgain using 1
    dsimp only [a]
    ring
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left (by linarith) hr
  have hstep1 : min (2 * u₀) γ ≤ a * min (r * u₀) (r * γ / 2) := by
    rw [mul_min_of_nonneg _ _ ha]
    refine min_le_min ?_ ?_
    · exact (mul_le_mul_of_nonneg_right har hu₀).trans_eq (mul_assoc ..)
    · exact ((by ring : γ = 2 * (γ / 2)).trans_le
        (mul_le_mul_of_nonneg_right har (div_nonneg hγ.le zero_le_two))).trans_eq (by ring)
  have hdiv : a * min (r * u₀) (r * γ / 2) ≤ u_pow / 840 := by
    have heq : a * min (r * u₀) (r * γ / 2) =
        (c ^ 2 / (c + W ^ 2 * (r * γ / 2) + B) * min (r * u₀) (r * γ / 2)) / 840 := by
      dsimp only [a]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hmin_pow (by norm_num)
  linarith

private theorem power_unsatFrac_concrete_le {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    (R : RegularConstraintGraph V D SelectedAlphabet)
    (A : V → WalkLabels D walkLength → SelectedAlphabet) (hlam : R.graph.spectralExpansion < 1) :
    let c : ℝ := ((killRate : ℝ) - 1) / (4 * (Fintype.card SelectedAlphabet : ℝ) ^ 2)
    c ^ 2 * R.toConstraintGraph.unsatFrac (R.decode walkLength killRate A) /
        (c + (walkLength : ℝ) ^ 2 * R.toConstraintGraph.unsatFrac (R.decode walkLength killRate A) +
          2 * (walkLength : ℝ) / (1 - R.graph.spectralExpansion)) ≤
      (R.power walkLength killRate).toConstraintGraph.unsatFrac A := by
  intro c
  set K := Fintype.card SelectedAlphabet
  set H := 2 * K * (killRate - 1) - 1
  have hm : 1 ≤ 2 * K * (killRate - 1) :=
    Nat.mul_pos (Nat.mul_pos two_pos Fintype.card_pos) (Nat.sub_pos_of_lt two_le_killRate)
  have hH : 2 * H + 1 < walkLength := by
    have hsub : H + 1 = 2 * Fintype.card SelectedAlphabet * (killRate - 1) := Nat.sub_add_cancel hm
    have hmul : 2 * (2 * Fintype.card SelectedAlphabet * (killRate - 1)) = walkLength := by
      rw [walkLength_eq]
      ring
    omega
  have hsurv : (1 - (killRate : ℝ)⁻¹) ^ (H + 1) ≤ (2 * K : ℝ)⁻¹ :=
    (Nat.sub_add_cancel hm).symm ▸ Cslib.one_sub_inv_pow_le two_le_killRate Fintype.card_pos
  have h2 : (2 : ℝ) ≤ killRate := by exact_mod_cast two_le_killRate
  have hq' : (1 : ℝ) ≤ (killRate : ℝ) - 1 := by linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr Fintype.card_pos
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    positivity
  refine R.le_unsatFrac_power walkLength killRate A hH
    (hsurv.trans (inv_anti₀ hKpos (by linarith))) hc_nonneg ?_ hlam
  calc c = ((killRate : ℝ) - 1) * ((2 * (K : ℝ))⁻¹) ^ 2 := by
        dsimp only [c]
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        linarith [show (K : ℝ)⁻¹ = 2 * (2 * (K : ℝ))⁻¹ by field_simp]

/-- Pointwise single-round doubling inequality for `decodeArithmeticRound`:
`min (2 * unsatFrac g (decodeArithmeticRound g labels)) gap ≤ unsatFrac (g.amplify ...) labels`. -/
private theorem min_le_unsatFrac_decodeArithmeticRound {g : Graph Constraint} (hg : g.WellFormed)
    (labels : List SelectedAlphabet) :
    min (2 * (g.toGraph id).unsatFrac
        (fun v => (decodeArithmeticRound g labels).getD v defaultSelectedAlphabet)) gap ≤
      ((g.amplify id (fun _ _ => true) RotationMap.arithmeticExpanderRotate
        walkLength killRate).toGraph id).unsatFrac
        (fun v => labels.getD v defaultSelectedAlphabet) := by
  let μ : ℝ := 1 - 3 / (10 * 257 ^ 8)
  have hμ : μ < 1 := by norm_num [μ]
  have hspec : ∀ n, (RotationMap.arithmeticExpander n).spectralExpansion ≤ μ := fun n => by
    convert RotationMap.spectralExpansion_arithmeticExpander_le n using 2
  let powered := g.powerPreprocess id (fun _ _ => true) RotationMap.arithmeticExpanderRotate
    walkLength killRate (FinEnum.toList _)
  let powLabels := decodeComposeSelected powered labels
  let halfLabels := decodePowerPreprocess (fun _ _ => true) defaultSelectedAlphabet
    RotationMap.arithmeticExpanderRotate walkLength killRate g powLabels
  let R := g.regularPreprocess id (fun _ _ => true) RotationMap.arithmeticExpander
  let A_pow : Fin g.edges.length × Bool → Graph.PowerAlphabet Label SelectedAlphabet walkLength :=
    fun w => powLabels.getD (Graph.halfEdgeNumber (w.1.val, w.2)) (fun _ => defaultSelectedAlphabet)
  have hcomp := unsatFrac_decodeComposeSelected_le (fun _ => defaultSelectedAlphabet)
    (g.wellFormed_powerPreprocess id (fun _ _ => true) RotationMap.arithmeticExpander
      RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
      walkLength killRate (FinEnum.toList _)) labels
  have hpow_eq : (powered.toGraph id).unsatFrac
      (fun v => powLabels.getD v (fun _ => defaultSelectedAlphabet)) =
      (R.power walkLength killRate).toConstraintGraph.unsatFrac A_pow := by
    rw [Graph.toGraph_powerPreprocess g id (fun _ _ => true) RotationMap.arithmeticExpander
      RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
      walkLength killRate (FinEnum.toList _) FinEnum.nodup_toList FinEnum.mem_toList,
      ConstraintGraph.unsatFrac_comap_equiv, ConstraintGraph.unsatFrac_map]
    rfl
  have hdec_eq : R.decode walkLength killRate A_pow =
      fun w => halfLabels.getD (Graph.halfEdgeNumber (w.1.val, w.2)) defaultSelectedAlphabet :=
    funext fun w => (getD_decodePowerPreprocess_eq_decode g id (fun _ _ => true)
      defaultSelectedAlphabet RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
      RotationMap.arithmeticExpanderRotate_eq walkLength killRate powLabels w).symm
  have hprep := hdec_eq ▸ retention_mul_unsatFrac_decodePreprocess_le g hg id (fun _ _ => true)
    defaultSelectedAlphabet RotationMap.arithmeticExpander hspec halfLabels
  have hRspec : R.graph.spectralExpansion ≤
      1 - (1 - μ) * Fintype.card Label / (2 * Fintype.card Label + 2) :=
    (g.toGraph id).spectralExpansion_preprocessWith_le
      (g.preprocessExpanders id (fun _ _ => true) RotationMap.arithmeticExpander μ hspec)
  have hgap_pos : 0 < (1 - μ) * Fintype.card Label / (2 * Fintype.card Label + 2) :=
    div_pos (mul_pos (sub_pos.mpr hμ) (Nat.cast_pos.mpr Fintype.card_pos)) (by positivity)
  have hlam : R.graph.spectralExpansion < 1 := by linarith
  have h2 : (2 : ℝ) ≤ killRate := by exact_mod_cast two_le_killRate
  have hgain : 2 ≤ ConstraintGraph.Amplification.gain 840 (Fintype.card SelectedAlphabet)
      (Fintype.card Label) walkLength killRate μ gap := by
    have hgain' := gain
    rw [Fintype.card_eq_nat_card (α := SelectedAlphabet),
      Fintype.card_eq_nat_card (α := Label)] at hgain' ⊢
    exact hgain'
  exact arith_round_gain_le (ConstraintGraph.unsatFrac_nonneg _ _)
    (ConstraintGraph.Amplification.retention_pos Fintype.card_pos hμ)
    (div_nonneg (by linarith) (by positivity)) gap_pos hlam
    (div_le_div_of_nonneg_left (by positivity) hgap_pos (by linarith)) hprep
    (power_unsatFrac_concrete_le R A_pow hlam) (hpow_eq ▸ hcomp) hgain (Nat.cast_nonneg _)

private theorem isPolyTime_decodeArithmeticRound {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {labels : Input → List SelectedAlphabet}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding encConstraintTable))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet)) :
    ComputableInPolyTime (fun x => decodeArithmeticRound (graph x) (labels x))
      input (encList encSelectedAlphabet) := by
  have hcost := _root_.Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinEnum Label)
  have heval : ComputableInPolyTime
      (fun p : Constraint × (SelectedAlphabet × SelectedAlphabet) => p.1 p.2.1 p.2.2)
      (encProd (encPi (encPi encBool)) (encProd encSelectedAlphabet encSelectedAlphabet)) encBool :=
    Graph.isPolyTime_constraintTableEval encSelectedAlphabet
  have hpow := Graph.isPolyTime_powerPreprocess (output := encConstraintTable) (eval := id)
    hgraph hcost heval (fun _ _ => true) walkLength killRate
    (FinEnum.toList (Graph.PowerLabel Label walkLength killRate))
  have hdec1 := isPolyTime_decodeComposeSelected
    (alphabet := encPi (Index := WalkLabels (ConstraintGraph.PreprocessLabel Label) walkLength)
      encSelectedAlphabet) hpow hlabels
  have hdec2 := isPolyTime_decodePowerPreprocess
    (alphabet := encSelectedAlphabet) (labelEncoding := encFinEnum Label) (T := walkLength)
    hgraph hdec1 hcost (fun _ _ => true) defaultSelectedAlphabet killRate
  exact isPolyTime_decodePreprocess hgraph hdec2 (fun _ _ => true) defaultSelectedAlphabet

/-- One reverse-decoding iteration step: given `(g₀, r, labels)` where `labels` labels round `r`,
if `r > 0` decodes one round back to `r - 1` using `amplifyIter (r - 1) g₀`. -/
@[nospecialize, noinline]
private noncomputable def decodeArithmeticStep :
    Graph Constraint × (ℕ × List SelectedAlphabet) →
      Graph Constraint × (ℕ × List SelectedAlphabet)
  | (g₀, (0, labels)) => (g₀, (0, labels))
  | (g₀, (r + 1, labels)) =>
    let gPrev := Graph.amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate
      walkLength killRate r g₀
    (g₀, (r, decodeArithmeticRound gPrev labels))

/-- Decode a labelling of `g₀.arithmeticAmplify` back to a labelling of `g₀` by unrolling all
`Nat.clog 2 g₀.edges.length` amplification rounds. -/
@[nospecialize, noinline]
private noncomputable def decodeArithmeticAmplify (g₀ : Graph Constraint)
    (labels : List SelectedAlphabet) : List SelectedAlphabet :=
  let k := Nat.clog 2 g₀.edges.length
  (decodeArithmeticStep^[k] (g₀, (k, labels))).2.2

private theorem decodeArithmeticStep_iterate_fst (k r : ℕ) (g₀ : Graph Constraint)
    (labels : List SelectedAlphabet) :
    (decodeArithmeticStep^[k] (g₀, (r, labels))).1 = g₀ ∧
      (decodeArithmeticStep^[k] (g₀, (r, labels))).2.1 = r - k := by
  induction k generalizing r labels with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | zero => simpa [decodeArithmeticStep] using ih 0 labels
    | succ r =>
      have h := ih r (decodeArithmeticRound
        (Graph.amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate
          walkLength killRate r g₀) labels)
      dsimp only [decodeArithmeticStep]
      rw [Nat.succ_sub_succ_eq_sub]
      exact h

private theorem min_le_unsatFrac_decodeArithmeticStep {g₀ : Graph Constraint} (hg₀ : g₀.WellFormed)
    (k : ℕ) (labels : List SelectedAlphabet) :
    min (2 ^ k * (g₀.toGraph id).unsatFrac
        (fun v => (decodeArithmeticStep^[k] (g₀, (k, labels))).2.2.getD v defaultSelectedAlphabet))
        gap ≤
      ((Graph.amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate
        walkLength killRate k g₀).toGraph id).unsatFrac
        (fun v => labels.getD v defaultSelectedAlphabet) := by
  induction k generalizing labels with
  | zero =>
    unfold Graph.amplifyIter
    simp only [pow_zero, one_mul, Function.iterate_zero_apply]
    exact min_le_left _ gap
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [decodeArithmeticStep]
    set gPrev := Graph.amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate
      walkLength killRate k g₀
    have hgPrev : gPrev.WellFormed := by
      unfold gPrev Graph.amplifyIter
      cases k with
      | zero => exact hg₀
      | succ j =>
        rw [Function.iterate_succ_apply']
        exact Graph.wellFormed_amplify _ id (fun _ _ => true) RotationMap.arithmeticExpander
          RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
          walkLength killRate
    have hround := min_le_unsatFrac_decodeArithmeticRound hgPrev labels
    have hih := ih (decodeArithmeticRound gPrev labels)
    have hstep : Graph.amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate
        walkLength killRate (k + 1) g₀ =
        gPrev.amplify id (fun _ _ => true) RotationMap.arithmeticExpanderRotate
          walkLength killRate := by
      unfold gPrev Graph.amplifyIter
      exact Function.iterate_succ_apply' _ k g₀
    rw [hstep]
    refine le_trans ?_ hround
    calc min (2 ^ (k + 1) * (g₀.toGraph id).unsatFrac
            (fun v =>
              (decodeArithmeticStep^[k] (g₀, (k, decodeArithmeticRound gPrev labels))).2.2.getD v
                defaultSelectedAlphabet)) gap
        = min (2 * min (2 ^ k * (g₀.toGraph id).unsatFrac
            (fun v =>
              (decodeArithmeticStep^[k] (g₀, (k, decodeArithmeticRound gPrev labels))).2.2.getD v
                defaultSelectedAlphabet)) gap) gap := by
          rw [mul_min_of_nonneg _ _ zero_le_two, min_assoc,
            min_eq_right (by linarith [gap_pos] : gap ≤ 2 * gap), pow_succ', mul_assoc]
      _ ≤ min (2 * (gPrev.toGraph id).unsatFrac
            (fun v => (decodeArithmeticRound gPrev labels).getD v
              defaultSelectedAlphabet)) gap := by
          gcongr

private theorem satisfies_decodeArithmeticAmplify_of_unsatFrac_lt {g₀ : Graph Constraint}
    (hg₀ : g₀.WellFormed) (labels : List SelectedAlphabet)
    (hlt : (g₀.arithmeticAmplify.toGraph id).unsatFrac
      (fun v => labels.getD v defaultSelectedAlphabet) < gap)
    (e : Fin g₀.edges.length) :
    (g₀.toGraph id).Satisfies
      (fun v => (decodeArithmeticAmplify g₀ labels).getD v defaultSelectedAlphabet) e := by
  let σ : ℕ → SelectedAlphabet :=
    fun v => (decodeArithmeticAmplify g₀ labels).getD v defaultSelectedAlphabet
  have hmin : min (2 ^ Nat.clog 2 g₀.edges.length * (g₀.toGraph id).unsatFrac σ) gap < gap := by
    refine (min_le_unsatFrac_decodeArithmeticStep hg₀
      (Nat.clog 2 g₀.edges.length) labels).trans_lt ?_
    unfold Graph.arithmeticAmplify at hlt
    exact hlt
  have hlt_gap : 2 ^ Nat.clog 2 g₀.edges.length * (g₀.toGraph id).unsatFrac σ < gap := by
    by_contra! hge
    rw [min_eq_right hge] at hmin
    exact lt_irrefl _ hmin
  have hcard_le : (g₀.edges.length : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 g₀.edges.length := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) g₀.edges.length
  have hmul : (g₀.edges.length : ℝ) * (g₀.toGraph id).unsatFrac σ < 1 := by
    have h1 := mul_le_mul_of_nonneg_right hcard_le ((g₀.toGraph id).unsatFrac_nonneg σ)
    linarith [gap_le_one]
  have hcard_eq : (g₀.edges.length : ℝ) * (g₀.toGraph id).unsatFrac σ =
      (((g₀.toGraph id).unsatEdges σ).card : ℝ) := by
    simpa only [Fintype.card_fin] using (g₀.toGraph id).card_mul_unsatFrac σ
  have hzero : ((g₀.toGraph id).unsatEdges σ).card = 0 := by
    have : (((g₀.toGraph id).unsatEdges σ).card : ℝ) < 1 := hcard_eq ▸ hmul
    exact Nat.lt_one_iff.mp (by exact_mod_cast this)
  exact ((g₀.toGraph id).unsatEdges_eq_empty_iff.mp (Finset.card_eq_zero.mp hzero)) e

private theorem length_encSelectedAlphabet_le (a : SelectedAlphabet) :
    (encSelectedAlphabet a).length ≤ 21 := by
  have hpi : (encPi (Index := Fin 6) encBool a.2).length ≤ 6 * (2 * 1 + 1) :=
    length_encPi_le encBool a.2 fun _ => by simp
  enc_len [encSelectedAlphabet]

private theorem polyBounded_decodeStateBound {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {labels : Input → List SelectedAlphabet}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding encConstraintTable))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet))
    (factor : ℕ) :
    PolyBounded (fun x => (input x).length)
      (fun x => 2 * (input x).length + 2 * (Nat.clog 2 (graph x).edges.length) +
        2 * (encList encSelectedAlphabet (labels x)).length +
        86 * (max factor 1 ^ Nat.clog 2 (graph x).edges.length *
          ((graph x).vertices + (graph x).edges.length)) + 16) := by
  have h1 : ComputableInPolyTime (fun x => (input x).length) input encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_enc_eq .id' fun _ => rfl)
  have h2 : ComputableInPolyTime (fun x => (encList encSelectedAlphabet (labels x)).length)
      input encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_enc_eq hlabels fun _ => rfl)
  apply ComputableInPolyTime.polyBounded
  fun_prop

private theorem length_enc_decodeArithmeticStep_le (g : Graph Constraint)
    (labels : List SelectedAlphabet) {i : ℕ} (hi : i ≤ Nat.clog 2 g.edges.length) :
    (encList encSelectedAlphabet
        (decodeArithmeticStep^[i] (g, (Nat.clog 2 g.edges.length, labels))).2.2).length ≤
      (encList encSelectedAlphabet labels).length +
        43 * (max (Graph.amplifySizeFactor SelectedAlphabet Label walkLength killRate) 1 ^
          Nat.clog 2 g.edges.length * (g.vertices + g.edges.length)) := by
  let factor := Graph.amplifySizeFactor SelectedAlphabet Label walkLength killRate
  have hsz (m : ℕ) :
      ((Graph.amplify id (fun _ _ => true) RotationMap.arithmeticExpanderRotate
          walkLength killRate)^[m] g).vertices +
        ((Graph.amplify id (fun _ _ => true) RotationMap.arithmeticExpanderRotate
          walkLength killRate)^[m] g).edges.length ≤
        max factor 1 ^ m * (g.vertices + g.edges.length) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      calc _ ≤ factor * (_ + _) := Graph.vertices_add_edges_amplify_le id (fun _ _ => true)
            RotationMap.arithmeticExpanderRotate walkLength killRate _
        _ ≤ max factor 1 * (max factor 1 ^ m * (g.vertices + g.edges.length)) :=
            Nat.mul_le_mul (Nat.le_max_left _ _) ih
        _ = max factor 1 ^ (m + 1) * (g.vertices + g.edges.length) := by
            rw [pow_succ', mul_assoc]
  cases i with
  | zero => simp
  | succ j =>
    rw [Function.iterate_succ_apply']
    have hst := decodeArithmeticStep_iterate_fst j (Nat.clog 2 g.edges.length) g labels
    set stj := decodeArithmeticStep^[j] (g, (Nat.clog 2 g.edges.length, labels))
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stj.2.1 ≠ 0)
    have hstj : stj = (g, (r + 1, stj.2.2)) := by ext <;> simp [hst.1, hr]
    rw [hstj]
    dsimp only [decodeArithmeticStep]
    refine (length_encList_le encSelectedAlphabet _ fun a _ =>
      length_encSelectedAlphabet_le a).trans ?_
    rw [length_decodeArithmeticRound]
    have hr_le : r ≤ Nat.clog 2 g.edges.length := by omega
    have hvert : (Graph.amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate
        walkLength killRate r g).vertices ≤
        max factor 1 ^ Nat.clog 2 g.edges.length * (g.vertices + g.edges.length) := by
      unfold Graph.amplifyIter
      exact (Nat.le_add_right _ _).trans <| (hsz r).trans <|
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.le_max_right _ _) hr_le)
    dsimp only [factor] at hvert
    omega

private theorem isPolyTime_decodeArithmeticAmplify {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {labels : Input → List SelectedAlphabet}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding encConstraintTable))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet))
    (hwellFormed : ∀ x, (graph x).WellFormed) :
    ComputableInPolyTime (fun x => decodeArithmeticAmplify (graph x) (labels x))
      input (encList encSelectedAlphabet) := by
  let encState : Input × (ℕ × List SelectedAlphabet) ↪ List Bool :=
    encProd input (encProd encUnary (encList encSelectedAlphabet))
  let step : Input × (ℕ × List SelectedAlphabet) → Input × (ℕ × List SelectedAlphabet) :=
    fun s => if s.2.1 = 0 then s else
      (s.1, (s.2.1 - 1, decodeArithmeticRound (Graph.amplifyIter (fun _ _ => true)
        RotationMap.arithmeticExpanderRotate walkLength killRate
        (min (s.2.1 - 1) (Nat.clog 2 (graph s.1).edges.length)) (graph s.1)) s.2.2))
  have hstep : ComputableInPolyTime step encState encState := by
    refine ComputableInPolyTime.ite_decide (by polytime) .id' ?_
    have hgPrev := Graph.isPolyTime_amplifyIter (hgraph.comp (fst _ _)) (fun s => hwellFormed s.1)
      (by polytime : ComputableInPolyTime
        (fun s : Input × (ℕ × List SelectedAlphabet) =>
          min (s.2.1 - 1) (Nat.clog 2 (graph s.1).edges.length)) encState encUnary)
      (fun _ => Nat.min_le_right _ _)
      RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
      RotationMap.arithmeticExpanderRotate_eq
      (_root_.Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinEnum Label))
      (fun _ _ => true) walkLength killRate
    have hdec := isPolyTime_decodeArithmeticRound hgPrev
      ((snd encUnary (encList encSelectedAlphabet)).comp
        (snd input (encProd encUnary (encList encSelectedAlphabet))))
    exact (fst input (encProd encUnary (encList encSelectedAlphabet))).prod
      ((by polytime : ComputableInPolyTime
        (fun s : Input × (ℕ × List SelectedAlphabet) => s.2.1 - 1) encState encUnary).prod hdec)
  have hiter_eq : ∀ (x : Input) (i : ℕ) (hi : i ≤ Nat.clog 2 (graph x).edges.length),
      step^[i] (x, (Nat.clog 2 (graph x).edges.length, labels x)) =
        (x, (decodeArithmeticStep^[i]
          (graph x, (Nat.clog 2 (graph x).edges.length, labels x))).2) := by
    intro x i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
      have hst := decodeArithmeticStep_iterate_fst i (Nat.clog 2 (graph x).edges.length)
        (graph x) (labels x)
      set st := decodeArithmeticStep^[i] (graph x, (Nat.clog 2 (graph x).edges.length, labels x))
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : st.2.1 ≠ 0)
      have hst' : st = (graph x, (r + 1, st.2.2)) := by ext <;> simp [hst.1, hr]
      conv_rhs => rw [hst']
      simp [step, hr, Nat.min_eq_left (by omega : r ≤ Nat.clog 2 (graph x).edges.length),
        decodeArithmeticStep]
  have hiter := ComputableInPolyTime.iterate
    (by polytime : ComputableInPolyTime (fun x => Nat.clog 2 (graph x).edges.length) input encUnary)
    (ComputableInPolyTime.id'.prod
      ((by polytime : ComputableInPolyTime
        (fun x => Nat.clog 2 (graph x).edges.length) input encUnary).prod hlabels)) hstep
    (polyBounded_decodeStateBound hgraph hlabels
      (Graph.amplifySizeFactor SelectedAlphabet Label walkLength killRate))
    fun x i hi => by
      rw [hiter_eq x i hi]
      have hrem := (decodeArithmeticStep_iterate_fst i (Nat.clog 2 (graph x).edges.length)
        (graph x) (labels x)).2
      have hlen_lbl := length_enc_decodeArithmeticStep_le (graph x) (labels x) hi
      enc_len
  exact (hiter.snd'.snd').of_enc_eq fun x => congrArg (encList encSelectedAlphabet)
    (by simpa [decodeArithmeticAmplify] using
      (congrArg (fun p => p.2.2) (hiter_eq x (Nat.clog 2 (graph x).edges.length) le_rfl)).symm)

end DecodeArithmetic

/-! ### Stage 5: Levin Gap-3SAT and Gap-MAX-2SAT PCP reductions -/

section LevinPCP

attribute [local instance] HadamardTester.instFinEnumBool

/-- Decode a nearly-satisfying labelling of `gapGraph φ` to a `SAT.npRelation` witness for `φ`. -/
private noncomputable def decodeGapGraphToSAT (φ : CNF ℕ) (labels : List SelectedAlphabet) :
    List Bool :=
  let ψ := φ.to3CNF
  let gInit := Graph.ofCompactCNF ψ
  let L₀ := decodeArithmeticAmplify gInit.composeSelectedEnumerated labels
  let Lcnf := decodeComposeSelected gInit L₀
  SAT.padCertificate φ (φ.vars.map fun v =>
    (Lcnf.getD (2 * ψ.vars.idxOf (.inl v)) (fun _ => false)) 0)

private theorem isWitness_decodeGapGraphToSAT {φ : CNF ℕ} {labels : List SelectedAlphabet}
    (hlt : ((gapGraph φ).toGraph id).unsatFrac
      (fun v => labels.getD v defaultSelectedAlphabet) < gap) :
    SAT.npRelation.IsWitness φ (decodeGapGraphToSAT φ labels) := by
  let ψ := φ.to3CNF
  let gInit := Graph.ofCompactCNF ψ
  let L₀ := decodeArithmeticAmplify gInit.composeSelectedEnumerated labels
  let Lcnf := decodeComposeSelected gInit L₀
  have hgInit : gInit.WellFormed := Graph.wellFormed_ofCompactCNF ψ
  have hsat₀ : ∀ e, (gInit.composeSelectedEnumerated.toGraph id).Satisfies
      (fun v => L₀.getD v defaultSelectedAlphabet) e :=
    satisfies_decodeArithmeticAmplify_of_unsatFrac_lt hgInit.composeSelectedEnumerated labels hlt
  have hzero₀ : (gInit.composeSelectedEnumerated.toGraph id).unsatFrac
      (fun v => L₀.getD v defaultSelectedAlphabet) = 0 :=
    (gInit.composeSelectedEnumerated.toGraph id).unsatFrac_eq_zero_iff.mpr hsat₀
  have hzeroInit : (gInit.toGraph id).unsatFrac (fun v => Lcnf.getD v (fun _ => false)) = 0 := by
    have hle := unsatFrac_decodeComposeSelected_le (fun _ => false) hgInit L₀
    rw [hzero₀, mul_zero] at hle
    exact le_antisymm hle (ConstraintGraph.unsatFrac_nonneg _ _)
  have hsatInit : ∀ e, (gInit.toGraph id).Satisfies (fun v => Lcnf.getD v (fun _ => false)) e :=
    (gInit.toGraph id).unsatFrac_eq_zero_iff.mp hzeroInit
  let A_math : ℕ ⊕ Fin ψ.compact.length → Fin 3 → Bool :=
    fun u => Lcnf.getD (Graph.cnfVertexNumber u) (fun _ => false)
  have hsatMath : ∀ idx, (ConstraintGraph.ofCNF ψ.compact).Satisfies A_math idx := by
    intro idx
    let e := (Graph.ofCNFEnumeration ψ.vars.length ψ.compact).equiv.symm idx
    have he := hsatInit e
    dsimp only [gInit, Graph.ofCompactCNF] at he
    rw [Graph.toGraph_ofCNF] at he
    simpa [ConstraintGraph.Satisfies, ConstraintGraph.comap, ConstraintGraph.map, e,
      A_math] using he
  have hcount0 : ψ.compact.countUnsat (ConstraintGraph.cnfAssignment A_math) = 0 := by
    have hle := ConstraintGraph.countUnsat_cnfAssignment_le_card_unsatEdges A_math
    have hemp : (ConstraintGraph.ofCNF ψ.compact).unsatEdges A_math = ∅ :=
      (ConstraintGraph.ofCNF ψ.compact).unsatEdges_eq_empty_iff.mpr hsatMath
    rw [hemp, Finset.card_empty] at hle
    exact Nat.le_zero.mp hle
  have hcompact : ψ.compact.eval (ConstraintGraph.cnfAssignment A_math) = true :=
    CNF.countUnsat_eq_zero_iff.mp hcount0
  have hto3 : ψ.eval (fun v => (Lcnf.getD (2 * ψ.vars.idxOf v) (fun _ => false)) 0) = true := by
    have hbeq : ∀ v : ℕ ⊕ ℕ × ℕ,
        @List.idxOf (ℕ ⊕ ℕ × ℕ) instBEqOfDecidableEq v ψ.vars =
          @List.idxOf (ℕ ⊕ ℕ × ℕ) Sum.instBEq v ψ.vars := fun v =>
      List.idxOf_beq_congr instBEqOfDecidableEq Sum.instBEq v ψ.vars
    simpa [CNF.compact, CNF.eval_relabel, Function.comp_def, ConstraintGraph.cnfAssignment,
      A_math, Graph.cnfVertexNumber, hbeq] using hcompact
  exact SAT.isWitness_padCertificate (CNF.eval_comp_inl_of_eval_to3CNF hto3)

private theorem isPolyTime_decodeGapGraphToSAT {Input : Type} {input : Input ↪ List Bool}
    {formula : Input → CNF ℕ} {labels : Input → List SelectedAlphabet}
    (hformula : ComputableInPolyTime formula input encCNF)
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet)) :
    ComputableInPolyTime (fun x => decodeGapGraphToSAT (formula x) (labels x)) input encBits := by
  let encVar := encSum encNat (encProd encUnary encUnary)
  have hψ : ComputableInPolyTime (fun x => (formula x).to3CNF) input (encCNFOver encVar) :=
    (CNF.isPolyTime_to3CNF encNat).comp hformula
  have hgInit : ComputableInPolyTime (fun x => Graph.ofCompactCNF (formula x).to3CNF)
      input (Graph.encoding encConstraintTable) :=
    Graph.isPolyTime_ofCompactCNF hψ
  have hg₀ : ComputableInPolyTime
      (fun x => (Graph.ofCompactCNF (formula x).to3CNF).composeSelectedEnumerated)
      input (Graph.encoding encConstraintTable) :=
    Graph.isPolyTime_composeSelectedEnumerated hgInit
  have hL₀ : ComputableInPolyTime
      (fun x => decodeArithmeticAmplify
        (Graph.ofCompactCNF (formula x).to3CNF).composeSelectedEnumerated (labels x))
      input (encList encSelectedAlphabet) :=
    isPolyTime_decodeArithmeticAmplify hg₀ hlabels fun x =>
      (Graph.wellFormed_ofCompactCNF (formula x).to3CNF).composeSelectedEnumerated
  have hLcnf : ComputableInPolyTime
      (fun x => decodeComposeSelected (Graph.ofCompactCNF (formula x).to3CNF)
        (decodeArithmeticAmplify
          (Graph.ofCompactCNF (formula x).to3CNF).composeSelectedEnumerated (labels x)))
      input (encList (encPi (Index := Fin 3) encBool)) :=
    isPolyTime_decodeComposeSelected hgInit hL₀
  have hvars : ComputableInPolyTime (fun x => (formula x).to3CNF.vars) input (encList encVar) :=
    (CNF.computableInPolyTime_vars encVar).comp hψ
  unfold decodeGapGraphToSAT
  refine SAT.computableInPolyTime_padCertificate hformula
    (ComputableInPolyTime.mapToBitsWithInput (by polytime) ?_)
  have hidx : ComputableInPolyTime
      (fun p : Input × ℕ => (formula p.1).to3CNF.vars.idxOf (.inl p.2))
      (encProd input encNat) encUnary :=
    idxOfWithInput_beq (hvars.comp (fst _ _))
      ((ComputableInPolyTime.sumInl encNat (encProd encUnary encUnary)).comp (snd _ _))
  polytime

/-- Fixed `7`-bit equivalence on `SelectedAlphabet`. -/
private def selBitEquiv : SelectedAlphabet ≃ (Fin 7 → Bool) :=
  Fin.consEquiv fun _ : Fin 7 => Bool

/-- All `128 × 128` pairs of `SelectedAlphabet` labels. -/
private noncomputable def selAllPairs : List (SelectedAlphabet × SelectedAlphabet) :=
  FinEnum.toList (SelectedAlphabet × SelectedAlphabet)

private theorem mem_selAllPairs (p : SelectedAlphabet × SelectedAlphabet) : p ∈ selAllPairs :=
  FinEnum.mem_toList p

private theorem length_selAllPairs : selAllPairs.length = 128 ^ 2 := by
  have hnodup : selAllPairs.Nodup := FinEnum.nodup_toList
  rw [← List.toFinset_card_of_nodup hnodup,
    show selAllPairs.toFinset = Finset.univ from Finset.ext fun p => by simp [mem_selAllPairs],
    Finset.card_univ]
  simp [SelectedAlphabet, Fintype.card_prod]

/-- Raw Gap-3SAT formula before exact-width padding and compaction. -/
private noncomputable def rawGapThreeSAT (φ : CNF ℕ) : CNF ℕ :=
  toThreeSAT (Graph.toCNF selBitEquiv selAllPairs (gapGraph φ))

/-- Exact-width Gap-3SAT formula before variable compaction. -/
private noncomputable def exactGapThreeSAT (φ : CNF ℕ) : CNF ℕ :=
  toExactThreeSAT (rawGapThreeSAT φ)

/-- Compact exact-width Gap-3SAT formula for `φ`: every clause has length `3` and every variable
index lies below `vars.length`. -/
private noncomputable def compactGapThreeSAT (φ : CNF ℕ) : CNF ℕ :=
  (exactGapThreeSAT φ).compact

private theorem ne_nil_of_mem_splitAux {W : Type*} (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) : ∀ d ∈ Clause.splitAux fresh j carry rest, d ≠ [] := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · exact ih e he
  | case2 j carry rest _ =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    simp

private theorem length_eq_three_of_mem_compactGapThreeSAT {φ : CNF ℕ} {c : Clause ℕ}
    (hc : c ∈ compactGapThreeSAT φ) : c.length = 3 := by
  obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc
  rw [Clause.length_relabel]
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc₁
  have hle3 : c₀.length ≤ 3 := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc₀
    simpa only [Clause.length_relabel] using CNF.length_le_three_of_mem_to3CNF hd
  have hne : c₀ ≠ [] := by
    intro hemp
    subst hemp
    obtain ⟨d, hd, hd0⟩ := List.mem_map.mp hc₀
    have hd_empty : d = [] := by
      cases d with
      | nil => rfl
      | cons _ _ => simp [Clause.relabel] at hd0
    subst hd_empty
    obtain ⟨⟨orig, idx⟩, horig, hsplit⟩ := List.mem_flatMap.mp hd
    have hmemOrig : orig ∈ Graph.toCNF selBitEquiv selAllPairs (gapGraph φ) :=
      List.fst_mem_of_mem_zipIdx horig
    have hlen14 := Graph.length_of_mem_toCNF selBitEquiv selAllPairs hmemOrig
    cases orig with
    | nil => simp at hlen14
    | cons carry rest =>
      exact ne_nil_of_mem_splitAux _ 0 _ _ [] hsplit rfl
  exact ExactThreeSAT.length_padClause hne hle3

/-- Association table assigning each bit-variable `Nat.pair u i` (`u < g.vertices`, `i < 7`)
of `Graph.toCNF selBitEquiv selAllPairs g` to the `i`-th bit of `labels[u]`. -/
private def graphLabelTable (g : Graph (SelectedAlphabet → SelectedAlphabet → Bool))
    (labels : List SelectedAlphabet) : List (ℕ × Bool) :=
  (List.range g.vertices).flatMap fun u =>
    let bits := selBitEquiv (labels.getD u defaultSelectedAlphabet)
    (List.finRange 7).map fun i => (Nat.pair u i.val, bits i)

private theorem lookup_of_nodup_fst {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnodup : (l.map Prod.fst).Nodup) {a : α} {b : β} (hmem : (a, b) ∈ l) :
    l.lookup a = some b := by
  induction l with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [List.lookup]
    · have hne : (a == p.1) = false := beq_false_of_ne fun hEq =>
        hnodup.1 (hEq ▸ List.mem_map.mpr ⟨(a, b), hmem', rfl⟩)
      simp [List.lookup, hne, ih hnodup.2 hmem']

private theorem lookup_graphLabelTable {g : Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    {labels : List SelectedAlphabet} {u : ℕ} (hu : u < g.vertices) (i : Fin 7) :
    (graphLabelTable g labels).lookup (Nat.pair u i.val) =
      some (selBitEquiv (labels.getD u defaultSelectedAlphabet) i) := by
  have hnodup : ((graphLabelTable g labels).map Prod.fst).Nodup := by
    unfold graphLabelTable
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · rw [List.map_map]
      exact (List.nodup_finRange 7).map fun i j hij =>
        Fin.ext (Nat.pair_eq_pair.mp hij).2
    · refine List.nodup_range.pairwise_of_forall_ne fun u₁ _ u₂ _ hne => ?_
      intro x hx₁ hx₂
      simp only [List.map_map, List.mem_map, List.mem_finRange, true_and,
        Function.comp_apply] at hx₁ hx₂
      obtain ⟨i₁, rfl⟩ := hx₁
      obtain ⟨i₂, hEq⟩ := hx₂
      exact hne (Nat.pair_eq_pair.mp hEq).1.symm
  have hmem : (Nat.pair u i.val, selBitEquiv (labels.getD u defaultSelectedAlphabet) i) ∈
      graphLabelTable g labels :=
    List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu,
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  exact lookup_of_nodup_fst hnodup hmem

private theorem isPolyTime_graphLabelTable {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    {labels : Input → List SelectedAlphabet}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding encConstraintTable))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet)) :
    ComputableInPolyTime (fun x => graphLabelTable (graph x) (labels x))
      input (encList (encProd encNat encBool)) := by
  have hsel : ComputableInPolyTime (fun a : SelectedAlphabet => selBitEquiv a)
      encSelectedAlphabet (encPi (Index := Fin 7) encBool) := .of_finite _
  have hpair : ComputableInPolyTime (fun p : (Input × ℕ) × Fin 7 =>
      (Nat.pair p.1.2 p.2.val,
        selBitEquiv ((labels p.1.1).getD p.1.2 defaultSelectedAlphabet) p.2))
      (encProd (encProd input encUnary) (encFinEnum (Fin 7))) (encProd encNat encBool) := by
    have h1 : ComputableInPolyTime (fun p : (Input × ℕ) × Fin 7 => Nat.pair p.1.2 p.2.val)
        (encProd (encProd input encUnary) (encFinEnum (Fin 7))) encNat := by
      have hfst : ComputableInPolyTime (fun p : (Input × ℕ) × Fin 7 => p.1.2)
          (encProd (encProd input encUnary) (encFinEnum (Fin 7))) encNat :=
        unary_to_binary.comp (by polytime)
      have hsnd : ComputableInPolyTime (fun p : (Input × ℕ) × Fin 7 => p.2.val)
          (encProd (encProd input encUnary) (encFinEnum (Fin 7))) encNat :=
        unary_to_binary.comp (by polytime)
      exact binary_pair' hfst hsnd
    have h2 : ComputableInPolyTime
        (fun p : (Input × ℕ) × Fin 7 =>
          selBitEquiv ((labels p.1.1).getD p.1.2 defaultSelectedAlphabet) p.2)
        (encProd (encProd input encUnary) (encFinEnum (Fin 7))) encBool :=
      (hsel.comp (by polytime)).pi_apply' (by polytime)
    exact h1.prod h2
  unfold graphLabelTable
  exact flatMapWithInput (by polytime) (mapWithInput (const (List.finRange 7)) hpair)

/-- Forward witness compiler from a SAT witness `w` for `φ` to a satisfying bitstring of length
`(compactGapThreeSAT φ).vars.length` for `compactGapThreeSAT φ`. -/
private noncomputable def gapThreeSATEnc (φ : CNF ℕ) (w : List Bool) : List Bool :=
  let g := gapGraph φ
  let L := gapGraphLabels φ w
  let φg := Graph.toCNF selBitEquiv selAllPairs g
  let tbl := graphLabelTable g L
  let certG := SAT.padCertificate φg (φg.vars.map fun v => (tbl.lookup v).getD false)
  let cert3 := toThreeSATWitness (φg, certG)
  (exactGapThreeSAT φ).vars.map (SAT.assignment (rawGapThreeSAT φ) cert3)

private theorem length_gapThreeSATEnc (φ : CNF ℕ) (w : List Bool) :
    (gapThreeSATEnc φ w).length = (compactGapThreeSAT φ).vars.length := by
  simp [gapThreeSATEnc, compactGapThreeSAT, CNF.compact, CNF.vars, CNF.relabel,
    List.length_flatten, List.map_map, Function.comp_def, Clause.relabel]

private theorem eval_gapThreeSATEnc {φ : CNF ℕ} {w : List Bool}
    (hw : SAT.npRelation.IsWitness φ w) :
    (compactGapThreeSAT φ).eval (fun v => (gapThreeSATEnc φ w).getD v false) = true := by
  let g := gapGraph φ
  let L := gapGraphLabels φ w
  let φg := Graph.toCNF selBitEquiv selAllPairs g
  let tbl := graphLabelTable g L
  let τg : ℕ → Bool := fun v => (tbl.lookup v).getD false
  have hsatG : ∀ e, (g.toGraph id).Satisfies (fun u => L.getD u defaultSelectedAlphabet) e :=
    satisfies_gapGraphLabels hw
  have hread (u : ℕ) (hu : u < g.vertices) :
      Graph.readLabel selBitEquiv τg u = L.getD u defaultSelectedAlphabet := by
    apply (Equiv.symm_apply_eq selBitEquiv).mpr
    funext i
    simp [τg, tbl, lookup_graphLabelTable hu i]
  have hevalG : φg.eval τg = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨d, hd, ⟨a, b⟩, ⟨-, hp⟩, rfl⟩ := by
      simpa only [φg, Graph.toCNF, Graph.edgeCNF, List.mem_flatMap, List.mem_map,
        List.mem_filter] using hc
    have hwf := wellFormed_gapGraph φ d hd
    obtain ⟨idx, rfl⟩ := List.get_of_mem hd
    rw [Graph.eval_excludeClause_eq_true_iff, hread _ hwf.1, hread _ hwf.2, ← not_and_or]
    rintro ⟨rfl, rfl⟩
    have hi : g.edges[idx.val].constraint
        (L.getD g.edges[idx.val].src defaultSelectedAlphabet)
        (L.getD g.edges[idx.val].dst defaultSelectedAlphabet) = true := hsatG idx
    simp only [List.get_eq_getElem] at hp
    rw [hi] at hp
    exact Bool.false_ne_true hp
  have hcertG : SAT.npRelation.IsWitness φg (SAT.padCertificate φg (φg.vars.map τg)) :=
    SAT.isWitness_padCertificate hevalG
  have hcert3 := isWitness_toThreeSATWitness hcertG
  have hevalRaw : (rawGapThreeSAT φ).eval
      (SAT.assignment (rawGapThreeSAT φ)
        (toThreeSATWitness (φg, SAT.padCertificate φg (φg.vars.map τg)))) = true :=
    SAT.eval_assignment_of_isWitness (ThreeSAT.isWitness_npRelation_iff.mp hcert3).2
  have hevalExact : (exactGapThreeSAT φ).eval
      (SAT.assignment (rawGapThreeSAT φ)
        (toThreeSATWitness (φg, SAT.padCertificate φg (φg.vars.map τg)))) = true := by
    rw [CNF.eval_eq_true_iff] at hevalRaw ⊢
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    rw [ExactThreeSAT.eval_padClause]
    exact hevalRaw c₀ hc₀
  have hget : ∀ i < (exactGapThreeSAT φ).vars.length,
      (gapThreeSATEnc φ w).getD i false =
        (exactGapThreeSAT φ).vars[i]?.elim false
          (SAT.assignment (rawGapThreeSAT φ)
            (toThreeSATWitness (φg, SAT.padCertificate φg (φg.vars.map τg)))) := by
    intro i hi
    simp [gapThreeSATEnc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, g, L, φg, tbl,
      τg]
  have hcompact := CNF.eval_compact (exactGapThreeSAT φ)
    (SAT.assignment (rawGapThreeSAT φ)
      (toThreeSATWitness (φg, SAT.padCertificate φg (φg.vars.map τg))))
  rw [← hcompact.trans hevalExact]
  exact CNF.eval_congr fun v hv => hget v (CNF.mem_vars_compact_lt _ hv)

private theorem isPolyTime_gapThreeSATEnc {Input : Type} {input : Input ↪ List Bool}
    {formula : Input → CNF ℕ} {witness : Input → List Bool}
    (hformula : ComputableInPolyTime formula input encCNF)
    (hwitness : ComputableInPolyTime witness input encBits) :
    ComputableInPolyTime (fun x => gapThreeSATEnc (formula x) (witness x)) input encBits := by
  have hg : ComputableInPolyTime (fun x => gapGraph (formula x))
      input (Graph.encoding encConstraintTable) := isPolyTime_gapGraph hformula
  have hL : ComputableInPolyTime (fun x => gapGraphLabels (formula x) (witness x))
      input (encList encSelectedAlphabet) := isPolyTime_gapGraphLabels hformula hwitness
  have hφg : ComputableInPolyTime
      (fun x => Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x))) input encCNF :=
    (Graph.isPolyTime_toCNF selBitEquiv selAllPairs).comp hg
  have htbl : ComputableInPolyTime
      (fun x => graphLabelTable (gapGraph (formula x)) (gapGraphLabels (formula x) (witness x)))
      input (encList (encProd encNat encBool)) := isPolyTime_graphLabelTable hg hL
  have hφg_vars : ComputableInPolyTime
      (fun x => (Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x))).vars)
      input (encList encNat) :=
    (CNF.computableInPolyTime_vars encNat).comp hφg
  have hcertG : ComputableInPolyTime
      (fun x => SAT.padCertificate
        (Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x)))
        ((Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x))).vars.map fun v =>
          ((graphLabelTable (gapGraph (formula x))
            (gapGraphLabels (formula x) (witness x))).lookup v).getD false))
      input encBits := by
    have hlook : ComputableInPolyTime
        (fun p : Input × ℕ =>
          ((graphLabelTable (gapGraph (formula p.1))
            (gapGraphLabels (formula p.1) (witness p.1))).lookup p.2).getD false)
        (encProd input encNat) encBool :=
      optionGetDWithInput (listLookup_with (htbl.comp (fst _ _)) (snd _ _)) (const false)
    exact SAT.computableInPolyTime_padCertificate hφg
      (ComputableInPolyTime.mapToBitsWithInput hφg_vars hlook)
  have hcert3 : ComputableInPolyTime
      (fun x => toThreeSATWitness
        (Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x)),
          SAT.padCertificate (Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x)))
            ((Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x))).vars.map fun v =>
              ((graphLabelTable (gapGraph (formula x))
                (gapGraphLabels (formula x) (witness x))).lookup v).getD false)))
      input encBits :=
    computableInPolyTime_toThreeSATWitness.comp (hφg.prod hcertG)
  have hraw : ComputableInPolyTime (fun x => rawGapThreeSAT (formula x)) input encCNF :=
    computableInPolyTime_toThreeSAT.comp hφg
  have hexact : ComputableInPolyTime (fun x => exactGapThreeSAT (formula x)) input encCNF :=
    computableInPolyTime_toExactThreeSAT.comp hraw
  have hexact_vars : ComputableInPolyTime (fun x => (exactGapThreeSAT (formula x)).vars)
      input (encList encNat) :=
    (CNF.computableInPolyTime_vars encNat).comp hexact
  unfold gapThreeSATEnc
  exact ComputableInPolyTime.mapToBitsWithInput hexact_vars
    (SAT.computableInPolyTime_assignment.comp
      (((hraw.comp (fst _ _)).prod (hcert3.comp (fst _ _))).prod (snd _ _)))

/-- Backward witness decoder from any assignment `z : List Bool` of `compactGapThreeSAT φ` to a
`SAT.npRelation` witness for `φ`. -/
private noncomputable def gapThreeSATDec (φ : CNF ℕ) (z : List Bool) : List Bool :=
  let g := gapGraph φ
  let vars := (exactGapThreeSAT φ).vars
  let labels : List SelectedAlphabet :=
    (List.range g.vertices).map fun u =>
      selBitEquiv.symm fun i : Fin 7 =>
        z.getD (vars.idxOf (splitVarToNat (.inl (Nat.pair u i.val)))) false
  decodeGapGraphToSAT φ labels

private theorem card_unsatEdges_le_countUnsat_of_mem
    (pairs : List (SelectedAlphabet × SelectedAlphabet)) (hpairs : ∀ p, p ∈ pairs)
    (g : Graph (SelectedAlphabet → SelectedAlphabet → Bool)) (τ : ℕ → Bool) :
    ((g.toGraph id).unsatEdges (Graph.readLabel selBitEquiv τ)).card ≤
      (Graph.toCNF selBitEquiv pairs g).countUnsat τ := by
  rw [Graph.card_unsatEdges_toGraph, CNF.countUnsat, Graph.toCNF, List.countP_flatMap]
  refine List.countP_le_sum_map fun d _ hd => List.countP_pos_iff.mpr
    ⟨Graph.excludeClause selBitEquiv d.src d.dst
        (Graph.readLabel selBitEquiv τ d.src, Graph.readLabel selBitEquiv τ d.dst),
      List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hpairs _, by simpa using hd⟩, rfl⟩,
      by simp [Bool.eq_false_iff, Graph.eval_excludeClause_eq_true_iff]⟩

private theorem isWitness_gapThreeSATDec {φ : CNF ℕ} {z : List Bool}
    (hlt : ((compactGapThreeSAT φ).countUnsat (fun v => z.getD v false) : ℝ) <
        (1 / (3 * 2 ^ 77 : ℝ)) * (compactGapThreeSAT φ).length ∨
      (compactGapThreeSAT φ).countUnsat (fun v => z.getD v false) = 0) :
    SAT.npRelation.IsWitness φ (gapThreeSATDec φ z) := by
  let g := gapGraph φ
  let vars := (exactGapThreeSAT φ).vars
  let τ : ℕ → Bool := fun v => z.getD (vars.idxOf v) false
  let labels : List SelectedAlphabet :=
    (List.range g.vertices).map fun u =>
      selBitEquiv.symm fun i : Fin 7 => τ (splitVarToNat (.inl (Nat.pair u i.val)))
  let σ : ℕ → SelectedAlphabet := Graph.readLabel selBitEquiv (τ ∘ splitVarToNat ∘ Sum.inl)
  have hcount_eq : (rawGapThreeSAT φ).countUnsat τ =
      (compactGapThreeSAT φ).countUnsat (fun v => z.getD v false) := by
    rw [show (compactGapThreeSAT φ).countUnsat (fun v => z.getD v false) =
        (exactGapThreeSAT φ).countUnsat τ by
      simpa [compactGapThreeSAT, CNF.compact, τ, Function.comp_def] using
        CNF.countUnsat_relabel (exactGapThreeSAT φ) vars.idxOf (fun v => z.getD v false)]
    simp only [exactGapThreeSAT, toExactThreeSAT, CNF.countUnsat, List.countP_map]
    exact List.countP_congr fun c _ => by simp [ExactThreeSAT.eval_padClause]
  have hlen_eq : (compactGapThreeSAT φ).length = (rawGapThreeSAT φ).length := by
    simp [compactGapThreeSAT, exactGapThreeSAT, toExactThreeSAT]
  have hfrac_eq : (g.toGraph id).unsatFrac (fun u => labels.getD u defaultSelectedAlphabet) =
      (g.toGraph id).unsatFrac σ := by
    simp only [ConstraintGraph.unsatFrac]
    refine congrArg (fun n : ℕ => (n : ℝ) / Fintype.card (Fin g.edges.length))
      (congrArg Finset.card (Finset.ext fun e => ?_))
    have he : g.edges[e.val].src < g.vertices ∧ g.edges[e.val].dst < g.vertices :=
      wellFormed_gapGraph φ _ (List.getElem_mem e.isLt)
    simp [ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies, Graph.toGraph, labels, σ,
      Graph.readLabel, List.getD_eq_getElem?_getD, he.1, he.2]
  have hcard_le : ((g.toGraph id).unsatEdges σ).card ≤ (rawGapThreeSAT φ).countUnsat τ :=
    (card_unsatEdges_le_countUnsat_of_mem selAllPairs mem_selAllPairs g
      (τ ∘ splitVarToNat ∘ Sum.inl)).trans <|
      (CNF.countUnsat_relabel ..).symm ▸
        CNF.countUnsat_comp_inl_le_countUnsat_to3CNF _ (τ ∘ splitVarToNat)
  have hlen_le : (rawGapThreeSAT φ).length ≤ g.edges.length * (3 * 2 ^ 16) := by
    have hK : selAllPairs.length * max 1 (2 * 7 - 2) = 3 * 2 ^ 16 := by
      rw [length_selAllPairs]
      norm_num
    rw [← hK, rawGapThreeSAT, toThreeSAT, CNF.relabel, List.length_map, CNF.length_to3CNF,
      List.sum_map_eq_length_mul fun c hc => by
        rw [Graph.length_of_mem_toCNF selBitEquiv selAllPairs hc],
      ← Nat.mul_assoc, Graph.toCNF, List.length_flatMap]
    exact Nat.mul_le_mul_right _ <| List.sum_map_le_length_mul fun _ _ =>
      (List.length_map _).trans_le (List.length_filter_le _ _)
  refine isWitness_decodeGapGraphToSAT (hfrac_eq ▸ ?_)
  rcases hlt with hlt | hzero
  · rcases Nat.eq_zero_or_pos g.edges.length with hE0 | hEpos
    · simp [ConstraintGraph.unsatFrac, hE0, gap_pos]
    · rw [ConstraintGraph.unsatFrac, Fintype.card_fin, div_lt_iff₀ (Nat.cast_pos.mpr hEpos)]
      have h1 : (((g.toGraph id).unsatEdges σ).card : ℝ) ≤
          ((compactGapThreeSAT φ).countUnsat (fun v => z.getD v false) : ℝ) := by
        exact_mod_cast hcard_le.trans_eq hcount_eq
      have h2 : ((compactGapThreeSAT φ).length : ℝ) ≤
          (g.edges.length : ℝ) * (3 * 2 ^ 16 : ℝ) := by
        rw [hlen_eq]
        exact_mod_cast hlen_le
      nlinarith [h1, h2, hlt,
        (by norm_num [gap] : (1 / (3 * 2 ^ 77 : ℝ)) * (3 * 2 ^ 16 : ℝ) = gap)]
  · have h0 : ((g.toGraph id).unsatEdges σ).card = 0 :=
      Nat.le_zero.mp (hcard_le.trans (hcount_eq ▸ hzero.le))
    simp [ConstraintGraph.unsatFrac, h0, gap_pos]

private theorem isPolyTime_gapThreeSATDec {Input : Type} {input : Input ↪ List Bool}
    {formula : Input → CNF ℕ} {assign : Input → List Bool}
    (hformula : ComputableInPolyTime formula input encCNF)
    (hassign : ComputableInPolyTime assign input encBits) :
    ComputableInPolyTime (fun x => gapThreeSATDec (formula x) (assign x)) input encBits := by
  have hg : ComputableInPolyTime (fun x => gapGraph (formula x))
      input (Graph.encoding encConstraintTable) := isPolyTime_gapGraph hformula
  have hφg : ComputableInPolyTime
      (fun x => Graph.toCNF selBitEquiv selAllPairs (gapGraph (formula x))) input encCNF :=
    (Graph.isPolyTime_toCNF selBitEquiv selAllPairs).comp hg
  have hexact : ComputableInPolyTime (fun x => exactGapThreeSAT (formula x)) input encCNF :=
    computableInPolyTime_toExactThreeSAT.comp (computableInPolyTime_toThreeSAT.comp hφg)
  have hvars : ComputableInPolyTime (fun x => (exactGapThreeSAT (formula x)).vars)
      input (encList encNat) := (CNF.computableInPolyTime_vars encNat).comp hexact
  have hinv : ComputableInPolyTime (fun f : Fin 7 → Bool => selBitEquiv.symm f)
      (encPi (Index := Fin 7) encBool) encSelectedAlphabet := .of_finite _
  have hlabels : ComputableInPolyTime
      (fun x => (List.range (gapGraph (formula x)).vertices).map fun u =>
        selBitEquiv.symm fun i : Fin 7 =>
          (assign x).getD ((exactGapThreeSAT (formula x)).vars.idxOf
            (splitVarToNat (.inl (Nat.pair u i.val)))) false)
      input (encList encSelectedAlphabet) := by
    refine mapWithInput (by polytime) (hinv.comp (pi fun i => ?_))
    have hvar : ComputableInPolyTime
        (fun p : Input × ℕ => splitVarToNat (.inl (Nat.pair p.2 i.val)))
        (encProd input encUnary) encNat := by
      have hp : ComputableInPolyTime (fun p : Input × ℕ => Nat.pair p.2 i.val)
          (encProd input encUnary) encNat :=
        binary_pair' (unary_to_binary.comp (snd _ _)) (const i.val)
      exact computableInPolyTime_splitVarToNat.comp
        ((ComputableInPolyTime.sumInl encNat (encProd encUnary encUnary)).comp hp)
    have hidx : ComputableInPolyTime
        (fun p : Input × ℕ => (exactGapThreeSAT (formula p.1)).vars.idxOf
          (splitVarToNat (.inl (Nat.pair p.2 i.val))))
        (encProd input encUnary) encUnary := by polytime
    polytime
  exact isPolyTime_decodeGapGraphToSAT hformula hlabels

/-- **Levin Gap-3SAT PCP theorem**: every NP relation `R` admits deterministic polynomial-time
`(red, enc, dec)` producing a compact exact-`3`-CNF formula `red a` (every clause has length `3`,
every variable lies below `(red a).vars.length`) such that:
1. any witness `w` for `a` encodes to a bitstring `enc (a, w)` of length `(red a).vars.length`
   satisfying every clause of `red a`;
2. any bitstring `z` falsifying strictly fewer than `(1 / (3 * 2 ^ 77)) * (red a).length` clauses
   (or `0` clauses when `red a = []`) decodes via `dec (a, z)` to a witness for `a`. -/
public theorem exists_levinGapThreeSAT {α : Type} (encA : α ↪ List Bool) (R : NPRelation encA) :
    ∃ (red : α → CNF ℕ) (enc dec : α × List Bool → List Bool),
      ComputableInPolyTime red encA encCNF ∧
      ComputableInPolyTime enc (encProd encA encBits) encBits ∧
      ComputableInPolyTime dec (encProd encA encBits) encBits ∧
      (∀ a, ∀ c ∈ red a, c.length = 3) ∧
      (∀ a, ∀ v ∈ (red a).vars, v < (red a).vars.length) ∧
      (∀ a w, R.IsWitness a w →
        (enc (a, w)).length = (red a).vars.length ∧
        (red a).eval (fun v => (enc (a, w)).getD v false) = true) ∧
      (∀ a z,
        (((red a).countUnsat (fun v => z.getD v false) : ℝ) <
            (1 / (3 * 2 ^ 77 : ℝ)) * (red a).length ∨
          (red a).countUnsat (fun v => z.getD v false) = 0) →
        R.IsWitness a (dec (a, z))) := by
  obtain ⟨lev⟩ := CookLevin.SAT_levinHard encA R
  refine ⟨fun a => compactGapThreeSAT (lev.toFun a),
    fun p => gapThreeSATEnc (lev.toFun p.1) (lev.forwardWitness p),
    fun p => lev.backwardWitness (p.1, gapThreeSATDec (lev.toFun p.1) p.2),
    ?_, ?_, ?_,
    fun a _ hc => length_eq_three_of_mem_compactGapThreeSAT hc,
    fun a v hv => by
      have hlt := CNF.mem_vars_compact_lt (exactGapThreeSAT (lev.toFun a)) hv
      simpa only [compactGapThreeSAT, CNF.compact, CNF.vars, CNF.relabel, List.length_flatten,
        List.map_map, Function.comp_def, Clause.relabel, List.length_map] using hlt,
    fun a w hw => ⟨length_gapThreeSATEnc _ _,
      eval_gapThreeSATEnc (lev.isWitness_forwardWitness a w hw)⟩,
    fun a z hz => lev.isWitness_backwardWitness a _ (isWitness_gapThreeSATDec hz)⟩
  · have hg := isPolyTime_gapGraph lev.computableInPolyTime_toFun
    have hφg := (Graph.isPolyTime_toCNF selBitEquiv selAllPairs).comp hg
    have hexact := computableInPolyTime_toExactThreeSAT.comp
      (computableInPolyTime_toThreeSAT.comp hφg)
    exact (((CNF.computableInPolyTime_relabel unary_to_binary).comp
      (CNF.isPolyTime_compact encNat)).comp hexact).of_enc_eq fun a => by
        congr 1
        exact (CNF.relabel_id _).symm
  · exact isPolyTime_gapThreeSATEnc
      (lev.computableInPolyTime_toFun.comp (fst _ _)) lev.computableInPolyTime_forwardWitness
  · exact lev.computableInPolyTime_backwardWitness.comp
      ((fst _ _).prod (isPolyTime_gapThreeSATDec
        (lev.computableInPolyTime_toFun.comp (fst _ _)) (snd _ _)))

/-! ### Stage 6: Levin Gap-MAX-2SAT PCP reduction via Garey–Johnson–Stockmeyer gadget -/

/-- Association table assigning each variable of `(toMaxTwoSAT ψ₃).formula` to its majority-extended
truth value from a bitstring `z₃` of length `ψ₃.vars.length` on `ψ₃`. -/
private def maxTwoSATTable (ψ₃ : CNF ℕ) (z₃ : List Bool) : List (ℕ × Bool) :=
  (List.range ψ₃.vars.length).map (fun v => (2 * v, z₃.getD v false)) ++
  (List.range ψ₃.length).map fun j =>
    let c := ψ₃.getD j []
    let τ : ℕ → Bool := fun v => z₃.getD v false
    (2 * j + 1, MaxTwoSAT.majority
      (Literal.eval τ (c.headD (0, true)))
      (Literal.eval τ (c.tail.headD (0, true)))
      (Literal.eval τ (c.tail.tail.headD (0, true))))

private theorem nodup_fst_maxTwoSATTable (ψ₃ : CNF ℕ) (z₃ : List Bool) :
    ((maxTwoSATTable ψ₃ z₃).map Prod.fst).Nodup := by
  unfold maxTwoSATTable
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    exact List.nodup_range.map fun a b h => by
      dsimp only [Function.comp_apply] at h
      omega
  · rw [List.map_map]
    exact List.nodup_range.map fun a b h => by
      dsimp only [Function.comp_apply] at h
      omega
  · intro x hx₁ _ hx₂
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hx₁ hx₂
    obtain ⟨a, -, rfl⟩ := hx₁
    obtain ⟨b, -, hEq⟩ := hx₂
    omega

private theorem lookup_maxTwoSATTable_even (ψ₃ : CNF ℕ) (z₃ : List Bool)
    {v : ℕ} (hv : v < ψ₃.vars.length) :
    (maxTwoSATTable ψ₃ z₃).lookup (2 * v) = some (z₃.getD v false) :=
  lookup_of_nodup_fst (nodup_fst_maxTwoSATTable ψ₃ z₃)
    (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩))

private theorem lookup_maxTwoSATTable_odd (ψ₃ : CNF ℕ) (z₃ : List Bool)
    {j : ℕ} (hj : j < ψ₃.length) :
    (maxTwoSATTable ψ₃ z₃).lookup (2 * j + 1) =
      some (MaxTwoSAT.majority
        (Literal.eval (fun v => z₃.getD v false) ((ψ₃.getD j []).headD (0, true)))
        (Literal.eval (fun v => z₃.getD v false) ((ψ₃.getD j []).tail.headD (0, true)))
        (Literal.eval (fun v => z₃.getD v false) ((ψ₃.getD j []).tail.tail.headD (0, true)))) :=
  lookup_of_nodup_fst (nodup_fst_maxTwoSATTable ψ₃ z₃)
    (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

private theorem isPolyTime_maxTwoSATTable {Input : Type} {input : Input ↪ List Bool}
    {formula : Input → CNF ℕ} {z₃ : Input → List Bool}
    (hformula : ComputableInPolyTime formula input encCNF)
    (hz₃ : ComputableInPolyTime z₃ input encBits) :
    ComputableInPolyTime (fun x => maxTwoSATTable (formula x) (z₃ x))
      input (encList (encProd encNat encBool)) := by
  have heven : ComputableInPolyTime
      (fun x => (List.range (formula x).vars.length).map fun v => (2 * v, (z₃ x).getD v false))
      input (encList (encProd encNat encBool)) := by
    refine mapWithInput (by polytime)
      ((unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : Input × ℕ => 2 * p.2) (encProd input encUnary) encUnary)).prod (by polytime))
  have hlitEval {lit : Input × ℕ → Literal ℕ}
      (hlit : ComputableInPolyTime lit (encProd input encUnary) (encProd encNat encBool)) :
      ComputableInPolyTime
        (fun p : Input × ℕ => Literal.eval (fun v => (z₃ p.1).getD v false) (lit p))
        (encProd input encUnary) encBool := by
    have hidx : ComputableInPolyTime (fun p : Input × ℕ => min (z₃ p.1).length (lit p).1)
        (encProd input encUnary) encUnary :=
      binary_min_unary' (by polytime) hlit.fst'
    have hget : ComputableInPolyTime
        (fun p : Input × ℕ => (z₃ p.1).getD (min (z₃ p.1).length (lit p).1) false == (lit p).2)
        (encProd input encUnary) encBool := by polytime
    refine hget.of_enc_eq fun p => ?_
    congr 1
    dsimp only [Literal.eval]
    congr 1
    by_cases hlt : (lit p).1 < (z₃ p.1).length
    · rw [Nat.min_eq_right hlt.le]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hlt),
        List.getD_eq_default _ _ le_rfl]
  have hodd : ComputableInPolyTime
      (fun x => (List.range (formula x).length).map fun j =>
        let c := (formula x).getD j []
        let τ : ℕ → Bool := fun v => (z₃ x).getD v false
        (2 * j + 1, MaxTwoSAT.majority
          (Literal.eval τ (c.headD (0, true)))
          (Literal.eval τ (c.tail.headD (0, true)))
          (Literal.eval τ (c.tail.tail.headD (0, true)))))
      input (encList (encProd encNat encBool)) := by
    have h1 := hlitEval (lit := fun p : Input × ℕ => ((formula p.1).getD p.2 []).headD (0, true))
      (by polytime)
    have h2 := hlitEval
      (lit := fun p : Input × ℕ => ((formula p.1).getD p.2 []).tail.headD (0, true))
      (by polytime)
    have h3 := hlitEval
      (lit := fun p : Input × ℕ => ((formula p.1).getD p.2 []).tail.tail.headD (0, true))
      (by polytime)
    have hmaj : ComputableInPolyTime
        (fun p : Bool × (Bool × Bool) => MaxTwoSAT.majority p.1 p.2.1 p.2.2)
        (encProd encBool (encProd encBool encBool)) encBool := .of_finite _
    refine mapWithInput (by polytime)
      ((unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun p : Input × ℕ => 2 * p.2 + 1) (encProd input encUnary) encUnary)).prod
        (hmaj.comp (h1.prod (h2.prod h3))))
  unfold maxTwoSATTable
  polytime

private theorem maxTwoSAT_vars_cases {ψ₃ : CNF ℕ} (hlen₃ : ∀ c ∈ ψ₃, c.length = 3)
    {v : ℕ} (hv : v ∈ (toMaxTwoSAT ψ₃).formula.vars) :
    (∃ u ∈ ψ₃.vars, v = 2 * u) ∨ ∃ j < ψ₃.length, v = 2 * j + 1 := by
  have hraw : (toMaxTwoSAT ψ₃).formula =
      ψ₃.zipIdx.flatMap fun p => MaxTwoSAT.clauseGadget p.1 p.2 := by
    dsimp only [toMaxTwoSAT]
    rw [ite_eq_left (by simpa using hlen₃)]
  rw [hraw] at hv
  obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hv
  obtain ⟨cl, hcl, hlit_cl⟩ := List.mem_flatten.mp hlit
  obtain ⟨⟨c₃, j⟩, hj, hcl_g⟩ := List.mem_flatMap.mp hcl
  have hc₃_mem : c₃ ∈ ψ₃ := List.fst_mem_of_mem_zipIdx hj
  have hj_lt : j < ψ₃.length :=
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hj)).1
  obtain ⟨l₁, l₂, l₃, rfl⟩ := List.length_eq_three.mp (hlen₃ c₃ hc₃_mem)
  have hmem_v (l : Literal ℕ) (hl : l ∈ [l₁, l₂, l₃]) : l.1 ∈ ψ₃.vars :=
    List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨[l₁, l₂, l₃], hc₃_mem, hl⟩, rfl⟩
  simp only [MaxTwoSAT.clauseGadget, List.headD_cons, List.tail_cons, MaxTwoSAT.gadget,
    List.mem_cons, List.not_mem_nil, or_false] at hcl_g
  rcases hcl_g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit_cl <;>
    rcases hlit_cl with rfl | rfl <;>
    dsimp only [MaxTwoSAT.doubleLiteral, Std.Internal.Sat.Literal.negate] <;>
    first
    | exact Or.inr ⟨j, hj_lt, rfl⟩
    | exact Or.inl ⟨l₁.1, hmem_v l₁ (by simp), rfl⟩
    | exact Or.inl ⟨l₂.1, hmem_v l₂ (by simp), rfl⟩
    | exact Or.inl ⟨l₃.1, hmem_v l₃ (by simp), rfl⟩

private theorem countP_toMaxTwoSAT_compact_eq {ψ₃ : CNF ℕ} {z₃ : List Bool}
    (hlen₃ : ∀ c ∈ ψ₃, c.length = 3) (hvars₃ : ∀ v ∈ ψ₃.vars, v < ψ₃.vars.length)
    (heval : ψ₃.eval (fun v => z₃.getD v false) = true) :
    let raw₂ := (toMaxTwoSAT ψ₃).formula
    let enc₂ := raw₂.vars.map fun v => ((maxTwoSATTable ψ₃ z₃).lookup v).getD false
    10 * raw₂.compact.countP (Clause.eval fun i => enc₂.getD i false) =
      7 * raw₂.compact.length := by
  intro raw₂ enc₂
  let τ : ℕ → Bool := fun v => z₃.getD v false
  let σ_ideal : ℕ → Bool := fun n =>
    if n % 2 = 0 then τ (n / 2)
    else MaxTwoSAT.majority
      (Literal.eval τ ((ψ₃.getD (n / 2) []).headD (0, true)))
      (Literal.eval τ ((ψ₃.getD (n / 2) []).tail.headD (0, true)))
      (Literal.eval τ ((ψ₃.getD (n / 2) []).tail.tail.headD (0, true)))
  let σ_tbl : ℕ → Bool := fun v => ((maxTwoSATTable ψ₃ z₃).lookup v).getD false
  have hraw_def : raw₂ = ψ₃.zipIdx.flatMap fun p => MaxTwoSAT.clauseGadget p.1 p.2 := by
    dsimp only [raw₂, toMaxTwoSAT]
    rw [ite_eq_left (by simpa using hlen₃)]
  have hagree : ∀ v ∈ raw₂.vars, σ_tbl v = σ_ideal v := fun v hv => by
    rcases maxTwoSAT_vars_cases hlen₃ hv with ⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩
    · simp [σ_tbl, σ_ideal, τ, lookup_maxTwoSATTable_even _ _ (hvars₃ u hu)]
    · simp [σ_tbl, σ_ideal, τ, lookup_maxTwoSATTable_odd _ _ hj, show (2 * j + 1) / 2 = j by omega]
  have hcount_eq : raw₂.compact.countP (Clause.eval fun i => enc₂.getD i false) =
      raw₂.countP (Clause.eval σ_ideal) := by
    simp only [CNF.compact, CNF.relabel, List.countP_map]
    refine List.countP_congr fun c hc => ?_
    rw [Function.comp_apply, Clause.eval_relabel, Clause.eval_congr fun l hl => ?_]
    have hmv : l.1 ∈ raw₂.vars := List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    have hidx_lt : raw₂.vars.idxOf l.1 < raw₂.vars.length := List.idxOf_lt_length_iff.mpr hmv
    simpa [enc₂, List.getD_eq_getElem?_getD, hidx_lt, List.getElem_idxOf hidx_lt, σ_tbl] using
      hagree l.1 hmv
  have hcount_ideal : raw₂.countP (Clause.eval σ_ideal) = 7 * ψ₃.length := by
    rw [hraw_def, List.countP_flatMap]
    have hsum : (ψ₃.zipIdx.map
        (List.countP (Clause.eval σ_ideal) ∘ fun p => MaxTwoSAT.clauseGadget p.1 p.2)).sum =
        (ψ₃.zipIdx.map fun _ => 7).sum := by
      refine congrArg List.sum (List.map_congr_left fun ⟨c, j⟩ hp => ?_)
      have hc_mem := List.fst_mem_of_mem_zipIdx hp
      obtain ⟨l₁, l₂, l₃, rfl⟩ := List.length_eq_three.mp (hlen₃ c hc_mem)
      have hget : ψ₃[j]? = some [l₁, l₂, l₃] := List.mem_zipIdx_iff_getElem?.mp hp
      have hevalc : Clause.eval τ [l₁, l₂, l₃] = true :=
        (CNF.eval_eq_true_iff _ _).mp heval _ hc_mem
      dsimp only [Function.comp_apply, MaxTwoSAT.clauseGadget, List.headD_cons, List.tail_cons]
      rw [MaxTwoSAT.countP_gadget]
      have hlit (l : Literal ℕ) :
          Literal.eval σ_ideal (MaxTwoSAT.doubleLiteral l) = Literal.eval τ l := by
        simp [MaxTwoSAT.doubleLiteral, Literal.eval, σ_ideal]
      rw [hlit, hlit, hlit]
      simp only [σ_ideal, show ¬(2 * j + 1) % 2 = 0 by omega, show (2 * j + 1) / 2 = j by omega,
        ↓reduceIte, List.getD_eq_getElem?_getD, hget, Option.getD_some, List.headD_cons,
        List.tail_cons, MaxTwoSAT.gadgetScore_majority]
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false] at hevalc
      rw [← Bool.or_assoc] at hevalc
      simp [hevalc]
    rw [hsum, List.sum_map_eq_length_mul (c := 7) fun _ _ => rfl, List.length_zipIdx, Nat.mul_comm,
      Nat.cast_id]
  rw [hcount_eq, hcount_ideal, CNF.length_compact, length_formula_toMaxTwoSAT hlen₃]
  ring

private theorem countUnsat_from_maxTwoSAT_compact {ψ₃ : CNF ℕ} {z : List Bool}
    (hlen₃ : ∀ c ∈ ψ₃, c.length = 3) (hvars₃ : ∀ v ∈ ψ₃.vars, v < ψ₃.vars.length)
    (hz : (((7 / 10 : ℝ) - 1 / (30 * 2 ^ 77 : ℝ)) * (toMaxTwoSAT ψ₃).formula.compact.length <
        ((toMaxTwoSAT ψ₃).formula.compact.countP (Clause.eval fun i => z.getD i false) : ℝ) ∨
      (toMaxTwoSAT ψ₃).formula.compact = [])) :
    let z₃ := (List.range ψ₃.vars.length).map fun v =>
      z.getD ((toMaxTwoSAT ψ₃).formula.vars.idxOf (2 * v)) false
    (ψ₃.countUnsat (fun v => z₃.getD v false) : ℝ) < (1 / (3 * 2 ^ 77 : ℝ)) * ψ₃.length ∨
      ψ₃.countUnsat (fun v => z₃.getD v false) = 0 := by
  intro z₃
  let raw₂ := (toMaxTwoSAT ψ₃).formula
  let σ : ℕ → Bool := fun v => z.getD (raw₂.vars.idxOf v) false
  have hcount_compact : raw₂.compact.countP (Clause.eval fun i => z.getD i false) =
      raw₂.countP (Clause.eval σ) := by
    simp only [CNF.compact, CNF.relabel, List.countP_map]
    exact List.countP_congr fun c _ => by simp [Clause.eval_relabel, Function.comp_def, σ]
  have hlen₂ : raw₂.compact.length = 10 * ψ₃.length := by
    simpa only [CNF.length_compact] using length_formula_toMaxTwoSAT hlen₃
  have hagree₃ : ψ₃.countP (Clause.eval fun v => z₃.getD v false) =
      ψ₃.countP (Clause.eval fun v => σ (2 * v)) := by
    refine List.countP_congr fun c hc => ?_
    rw [Clause.eval_congr fun l hl => ?_]
    have hvlt := hvars₃ l.1 (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)
    simp [z₃, List.getD_eq_getElem?_getD, hvlt, σ, raw₂]
  rcases hz with hgt | hemp
  · left
    have hsum : (ψ₃.countUnsat (fun v => z₃.getD v false) : ℝ) +
        (ψ₃.countP (Clause.eval fun v => z₃.getD v false) : ℝ) = ψ₃.length := by
      rw [add_comm]
      exact_mod_cast (List.length_eq_countP_add_countP (Clause.eval fun v => z₃.getD v false)
        (l := ψ₃)).symm
    have hboundR : (raw₂.compact.countP (Clause.eval fun i => z.getD i false) : ℝ) ≤
        6 * (ψ₃.length : ℝ) + (ψ₃.countP (Clause.eval fun v => z₃.getD v false) : ℝ) := by
      rw [hcount_compact, hagree₃]
      exact_mod_cast countP_formula_toMaxTwoSAT_le ψ₃ σ
    have hlen₂R : (raw₂.compact.length : ℝ) = 10 * (ψ₃.length : ℝ) := by exact_mod_cast hlen₂
    linarith
  · right
    have hlen0 : ψ₃.length = 0 := by
      have h := congrArg List.length hemp
      rw [hlen₂, List.length_nil] at h
      omega
    rw [List.length_eq_zero_iff.mp hlen0]
    rfl

/-- **Levin Gap-MAX-2SAT PCP theorem**: every NP relation `R` admits deterministic polynomial-time
`(red, enc, dec)` producing a compact `2`-CNF formula `red a` (every clause has length at most `2`,
every variable lies below `(red a).vars.length`) such that:
1. any witness `w` for `a` encodes to a bitstring `enc (a, w)` of length `(red a).vars.length`
   satisfying exactly `7 / 10` of the clauses of `red a` (`10 * countP = 7 * (red a).length`);
2. any bitstring `z` satisfying strictly more than `(7 / 10 - 1 / (30 * 2 ^ 77)) * (red a).length`
   clauses (or any `z` when `red a = []`) decodes via `dec (a, z)` to a witness for `a`. -/
public theorem exists_levinGapMaxTwoSAT {α : Type} (encA : α ↪ List Bool) (R : NPRelation encA) :
    ∃ (red : α → CNF ℕ) (enc dec : α × List Bool → List Bool),
      ComputableInPolyTime red encA encCNF ∧
      ComputableInPolyTime enc (encProd encA encBits) encBits ∧
      ComputableInPolyTime dec (encProd encA encBits) encBits ∧
      (∀ a, ∀ c ∈ red a, c.length ≤ 2) ∧
      (∀ a, ∀ v ∈ (red a).vars, v < (red a).vars.length) ∧
      (∀ a w, R.IsWitness a w →
        (enc (a, w)).length = (red a).vars.length ∧
        10 * (red a).countP (Clause.eval fun v => (enc (a, w)).getD v false) = 7 * (red a).length) ∧
      (∀ a z,
        (((7 / 10 : ℝ) - 1 / (30 * 2 ^ 77 : ℝ)) * (red a).length <
            ((red a).countP (Clause.eval fun v => z.getD v false) : ℝ) ∨
          red a = []) →
        R.IsWitness a (dec (a, z))) := by
  obtain ⟨red₃, enc₃, dec₃, hred₃, henc₃, hdec₃, hlen₃, hvars₃, hcomp₃, hsound₃⟩ :=
    exists_levinGapThreeSAT encA R
  let raw₂ : α → CNF ℕ := fun a => (toMaxTwoSAT (red₃ a)).formula
  let red₂ : α → CNF ℕ := fun a => (raw₂ a).compact
  let enc₂ : α × List Bool → List Bool := fun p =>
    (raw₂ p.1).vars.map fun v => ((maxTwoSATTable (red₃ p.1) (enc₃ p)).lookup v).getD false
  let dec₂ : α × List Bool → List Bool := fun p =>
    let z₃ := (List.range (red₃ p.1).vars.length).map fun v =>
      p.2.getD ((raw₂ p.1).vars.idxOf (2 * v)) false
    dec₃ (p.1, z₃)
  have hraw₂ : ComputableInPolyTime raw₂ encA encCNF :=
    encMaxTwoSAT_formula_polyTime (computableInPolyTime_toMaxTwoSAT.comp hred₃)
  refine ⟨red₂, enc₂, dec₂,
    (((CNF.computableInPolyTime_relabel unary_to_binary).comp
      (CNF.isPolyTime_compact encNat)).comp hraw₂).of_enc_eq fun a => by
        congr 1
        exact (CNF.relabel_id _).symm,
    ?_, ?_,
    fun a _ hc => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (Clause.length_relabel ..).trans_le (length_le_two_of_mem_formula_toMaxTwoSAT hc₀),
    fun a v hv => by
      simpa only [red₂, CNF.compact, CNF.vars, CNF.relabel, List.length_flatten, List.map_map,
        Function.comp_def, Clause.relabel, List.length_map] using
        CNF.mem_vars_compact_lt (raw₂ a) hv,
    fun a w hw => ⟨by simp [enc₂, red₂, CNF.compact, CNF.vars, CNF.relabel, List.length_flatten,
      List.map_map, Function.comp_def, Clause.relabel],
      countP_toMaxTwoSAT_compact_eq (hlen₃ a) (hvars₃ a) (hcomp₃ a w hw).2⟩,
    fun a z hz => hsound₃ a _ (countUnsat_from_maxTwoSAT_compact (hlen₃ a) (hvars₃ a) hz)⟩
  · have htbl := isPolyTime_maxTwoSATTable (hred₃.comp (fst _ _)) henc₃
    refine ComputableInPolyTime.mapToBitsWithInput
      ((CNF.computableInPolyTime_vars encNat).comp (hraw₂.comp (fst _ _)))
      (optionGetDWithInput (listLookup_with (htbl.comp (fst _ _)) (snd _ _)) (const false))
  · refine hdec₃.comp ((fst _ _).prod (ComputableInPolyTime.mapToBitsWithInput (by polytime) ?_))
    have h2v : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => 2 * p.2)
        (encProd (encProd encA encBits) encUnary) encNat :=
      unary_to_binary.comp (by polytime)
    have hvars2 : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => (raw₂ p.1.1).vars)
        (encProd (encProd encA encBits) encUnary) (encList encNat) :=
      (CNF.computableInPolyTime_vars encNat).comp (hraw₂.comp ((fst _ _).comp (fst _ _)))
    have hidx : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ => (raw₂ p.1.1).vars.idxOf (2 * p.2))
        (encProd (encProd encA encBits) encUnary) encUnary :=
      idxOfWithInput_beq hvars2 h2v
    polytime

end LevinPCP

end Cslib.PCP.Encoded
