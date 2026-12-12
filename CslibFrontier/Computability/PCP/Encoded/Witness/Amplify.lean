/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.Amplification.Iteration
public import CslibFrontier.Computability.PCP.Encoded.Witness.Compose
import CslibFrontier.Computability.PCP.Encoded.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Witness and labelling compilation for powering and iterated amplification

Lifts satisfying vertex-label lists through preprocessing and powering (`powerPreprocessLabels`),
single-round amplification (`amplifyLabels`), and logarithmic-round iterated amplification
(`amplifyIterLabels`) in polynomial time.

## Main definitions

* `Cslib.PCP.Encoded.encAmplifyState`: joint graph and label-list encoding for amplification loops.
* `Cslib.PCP.Encoded.Graph.powerPreprocessLabels`: powered preprocessed labelling compiler.
* `Cslib.PCP.Encoded.Graph.amplifyLabels`, `Cslib.PCP.Encoded.Graph.amplifyIterLabels`:
  single-round and iterated normalized amplification labelling compilers.

## Main results

* `Cslib.PCP.Encoded.Graph.satisfies_powerPreprocessLabels`,
  `Cslib.PCP.Encoded.Graph.isPolyTime_powerPreprocessLabels`: correctness and polynomial-time
  compilation for powered preprocessing.
* `Cslib.PCP.Encoded.Graph.isPolyTime_amplifyLabels`: single-round polynomial-time certification.
* `Cslib.PCP.Encoded.Graph.satisfies_amplifyIterLabels`,
  `Cslib.PCP.Encoded.Graph.isPolyTime_amplifyIterLabels_clog`: correctness and logarithmic-round
  polynomial-time compilation through `amplifyIter`.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM ComputableInPolyTime

namespace Encoded

/-- Encoding of the joint normalized graph and vertex-label list state in amplification loops. -/
noncomputable abbrev encAmplifyState :
    Graph (SelectedAlphabet → SelectedAlphabet → Bool) × List SelectedAlphabet ↪ List Bool :=
  encProd (Graph.encoding encConstraintTable) (encList encSelectedAlphabet)

/-- Encoding of a rotation-map query `(n, (v, d))` with unary sizes and label `d`. -/
abbrev encRotationQuery {D : Type} (label : D ↪ List Bool) : ℕ × (ℕ × D) ↪ List Bool :=
  encProd encUnary (encProd encUnary label)

end Encoded

namespace Encoded.Graph

open Cslib.PCP.HadamardTester ConstraintGraph

variable {C α D : Type}

/-- Lift a vertex-label list `labels` of `g` to truthful walk-opinion labels on
`g.powerPreprocess eval fallback rotate T q walks`. -/
@[expose, nospecialize, noinline]
def powerPreprocessLabels (fallback : C) (default : α) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (T : ℕ) (g : Graph C) (labels : List α) : List (PowerAlphabet D α T) :=
  let rot := fun p : Graph C × ((ℕ × Bool) × PreprocessLabel D) =>
    p.1.preprocessRotation fallback rotate p.2
  (List.range (2 * g.edges.length)).map fun u w =>
    let ((nextIdx, nextDir), _) :=
      RotationMap.powRotWithInput rot w.1.val (g, halfEdgeOfNumber u, w.2)
    let edge := g.edgeAt fallback nextIdx
    labels.getD (if nextDir then edge.dst else edge.src) default

/-- The powered label list has one entry per half-edge of `g`. -/
@[simp]
theorem length_powerPreprocessLabels (fallback : C) (default : α)
    (rotate : ℕ × (ℕ × D) → ℕ × D) (T : ℕ) (g : Graph C) (labels : List α) :
    (powerPreprocessLabels fallback default rotate T g labels).length = 2 * g.edges.length := by
  simp [powerPreprocessLabels]

/-- Every preprocessed dart constraint holds on the endpoint pullback of a satisfying vertex
labelling. -/
private theorem satisfies_regularPreprocess (g : Graph C)
    (eval : C → α → α → Bool) (fallback : C) (family : (n : ℕ) → RotationMap (Fin n) D)
    {σ : ℕ → α} (hsat : ∀ e, (g.toGraph eval).Satisfies σ e)
    (dart : (Fin g.edges.length × Bool) × PreprocessLabel D) :
    (g.regularPreprocess eval fallback family).toConstraintGraph.Satisfies
      (σ ∘ (g.toGraph eval).endpoint) dart := by
  classical
  let R := g.regularPreprocess eval fallback family
  rw [RegularConstraintGraph.satisfies_toConstraintGraph_iff]
  change R.rel dart (σ ((g.toGraph eval).endpoint dart.1))
    (σ ((g.toGraph eval).endpoint (R.graph.neighbor dart.1 dart.2)))
  rw [← preprocessRelation_eq_true g eval fallback family dart.1 dart.2]
  rcases dart with ⟨v, ((u | d) | d) | u⟩
  · have hrot : R.graph.neighbor v (.inl (.inl (.inl u))) = (v.1, !v.2) := by
      simpa [R, regularPreprocess, RegularConstraintGraph.addLoops,
        RegularConstraintGraph.addTrivial, RegularConstraintGraph.union,
        RotationMap.neighbor] using neighbor_halfEdgeGraph v.1 v.2 u
    have hsatv := hsat v.1
    simp only [ConstraintGraph.Satisfies, toGraph, List.get_eq_getElem] at hsatv
    rcases v with ⟨e, side⟩
    have hedge : g.edgeAt fallback e.val = g.edges[e.val] :=
      g.edgeAt_eq_getElem fallback e.val e.isLt
    cases side <;>
      simpa only [preprocessRelation, hrot, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.not_true, ConstraintGraph.endpoint, toGraph, hedge, List.get_eq_getElem] using hsatv
  · rw [preprocessRelation]
    exact decide_eq_true (congrArg σ
      (ConstraintGraph.endpoint_neighbor_cloudGraph (g.cloudFamily eval fallback family) v d).symm)
  all_goals simp [preprocessRelation]

/-- Satisfying vertex labels lift to satisfying walk-opinion labels on
`g.powerPreprocess eval fallback rotate T q walks`. -/
theorem satisfies_powerPreprocessLabels [DecidableEq α] (g : Graph C)
    (eval : C → α → α → Bool) (fallback : C) (family : (n : ℕ) → RotationMap (Fin n) D)
    (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (T q : ℕ) [NeZero q] (walks : List (PowerLabel D T q))
    (hwalks : walks.Nodup) (hmem : ∀ d, d ∈ walks)
    (default : α) {labels : List α}
    (hsat : ∀ e, (g.toGraph eval).Satisfies (fun v => labels.getD v default) e)
    (defaultPow : PowerAlphabet D α T)
    (e : Fin (g.powerPreprocess eval fallback rotate T q walks).edges.length) :
    ((g.powerPreprocess eval fallback rotate T q walks).toGraph id).Satisfies
      (fun u => (powerPreprocessLabels fallback default rotate T g labels).getD u defaultPow)
      e := by
  classical
  let σ : ℕ → α := fun v => labels.getD v default
  let σ_prep : (Fin g.edges.length × Bool) → α := σ ∘ (g.toGraph eval).endpoint
  let R := g.regularPreprocess eval fallback family
  have hl (v : Fin g.edges.length × Bool) :
      (powerPreprocessLabels fallback default rotate T g labels).getD
        (halfEdgeNumber (v.1.val, v.2)) defaultPow = R.truthful T σ_prep v := by
    have hlt : halfEdgeNumber (v.1.val, v.2) < 2 * g.edges.length := halfEdgeNumber_lt v.1.isLt
    simp only [powerPreprocessLabels, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
      halfEdgeOfNumber_halfEdgeNumber]
    funext w
    rw [RotationMap.powRotWithInput_eq
      (fun p : Graph C × ((ℕ × Bool) × PreprocessLabel D) =>
        p.1.preprocessRotation fallback rotate p.2)
      g R.graph (fun p => (p.1.val, p.2))
      (g.preprocessRotation_eq eval fallback family rotate hrotate) w.1.val v w.2]
    rcases hpair : ((R.graph.pow w.1.val).rot (v, w.2)).1 with ⟨idx, side⟩
    cases side <;> simp [RegularConstraintGraph.truthful, σ_prep, σ, ConstraintGraph.endpoint,
      toGraph, RotationMap.neighbor, edgeAt, List.getD_eq_getElem?_getD, hpair]
  rw [toGraph_powerPreprocess g eval fallback family rotate hrotate T q walks hwalks hmem]
  set p := (g.powerPreprocessEnumeration eval fallback rotate T q walks hwalks hmem).equiv e
  dsimp only [ConstraintGraph.Satisfies, ConstraintGraph.comap, ConstraintGraph.map,
    Function.comp_def, RegularConstraintGraph.toConstraintGraph, RegularConstraintGraph.power,
    RotationMap.neighbor]
  rw [hl p.1, hl ((R.graph.killedPow T q).rot p).1]
  exact RegularConstraintGraph.satisfies_power_iff.2 fun _ hi =>
    (R.rel_truthful_iff T q σ_prep p hi).2
      (satisfies_regularPreprocess g eval fallback family hsat _)

/-- Powered-preprocessing label compilation runs in polynomial time. -/
@[fun_prop]
theorem isPolyTime_powerPreprocessLabels [Fintype D] [Finite α]
    {Input : Type} {input : Input ↪ List Bool}
    {enc : C ↪ List Bool} {alphabet : α ↪ List Bool} {labelEncoding : D ↪ List Bool}
    {graph : Input → Graph C} {labels : Input → List α} {rotate : ℕ × (ℕ × D) → ℕ × D}
    (hgraph : ComputableInPolyTime graph input (encoding enc))
    (hlabels : ComputableInPolyTime labels input (encList alphabet))
    (hrotate : ComputableInPolyTime rotate
      (encRotationQuery labelEncoding) (encProd encUnary labelEncoding))
    (fallback : C) (default : α) (T : ℕ) :
    ComputableInPolyTime
      (fun x => powerPreprocessLabels fallback default rotate T (graph x) (labels x))
      input (encList (encPi (Index := WalkLabels (PreprocessLabel D) T) alphabet)) := by
  classical
  let _ := Fintype.ofFinite α
  let encDart : PreprocessLabel D ↪ List Bool := encFinite (PreprocessLabel D)
  have hrot : ComputableInPolyTime
      (fun p : Graph C × ((ℕ × Bool) × PreprocessLabel D) =>
        p.1.preprocessRotation fallback rotate p.2)
      (encProd (encoding enc) (encProd (encProd encUnary encBool) encDart))
      (encProd (encProd encUnary encBool) encDart) := by polytime
  unfold powerPreprocessLabels
  refine mapWithInput (by polytime) (pi fun w => ?_)
  have := rotationMap_powRotWithInput hrot w.1.val
  polytime


section AmplifyLabels

attribute [local instance] HadamardTester.instFinEnumBool HadamardTester.Rand.finEnum
  SelectedComposeSlot.finEnum

local notation "Constraint" => (SelectedAlphabet → SelectedAlphabet → Bool)

variable [FinEnum D]

/-- Lift a vertex-label list through one normalized amplification round `g.amplify`. -/
@[nospecialize, noinline]
def amplifyLabels (fallback : Constraint) (rotate : ℕ × (ℕ × D) → ℕ × D) (T q : ℕ) [NeZero q]
    (g : Graph Constraint) (labels : List SelectedAlphabet) : List SelectedAlphabet :=
  let powered := g.powerPreprocess id fallback rotate T q (FinEnum.toList _)
  let poweredLabels :=
    powerPreprocessLabels fallback defaultSelectedAlphabet rotate T g labels
  composeSelectedLabels (fun _ => defaultSelectedAlphabet) powered poweredLabels

@[simp]
theorem length_amplifyLabels (fallback : Constraint) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (T q : ℕ) [NeZero q] (g : Graph Constraint) (labels : List SelectedAlphabet) :
    (amplifyLabels fallback rotate T q g labels).length =
      (g.amplify id fallback rotate T q).vertices :=
  length_composeSelectedLabels _ _ _

/-- One round of `amplify` preserves satisfaction of explicit label lists. -/
theorem satisfies_amplifyLabels (fallback : Constraint)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (T q : ℕ) [NeZero q] {g : Graph Constraint} {labels : List SelectedAlphabet}
    (hsat : ∀ e, (g.toGraph id).Satisfies (fun v => labels.getD v defaultSelectedAlphabet) e)
    (e : Fin (g.amplify id fallback rotate T q).edges.length) :
    ((g.amplify id fallback rotate T q).toGraph id).Satisfies
      (fun v => (amplifyLabels fallback rotate T q g labels).getD v defaultSelectedAlphabet)
      e :=
  satisfies_composeSelectedLabels (fun _ => defaultSelectedAlphabet)
    (g.wellFormed_powerPreprocess id fallback family rotate hrotate T q (FinEnum.toList _))
    (satisfies_powerPreprocessLabels g id fallback family rotate hrotate T q (FinEnum.toList _)
      FinEnum.nodup_toList FinEnum.mem_toList defaultSelectedAlphabet hsat _) e

/-- Compiling vertex labels through one amplification round runs in polynomial time. -/
@[fun_prop]
theorem isPolyTime_amplifyLabels {Input : Type} {input : Input ↪ List Bool}
    {labelEncoding : D ↪ List Bool}
    {graph : Input → Graph Constraint} {labels : Input → List SelectedAlphabet}
    {rotate : ℕ × (ℕ × D) → ℕ × D}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding encConstraintTable))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet))
    (hrotate : ComputableInPolyTime rotate
      (encRotationQuery labelEncoding) (encProd encUnary labelEncoding))
    (fallback : Constraint) (T q : ℕ) [NeZero q] :
    ComputableInPolyTime (fun x => amplifyLabels fallback rotate T q (graph x) (labels x))
      input (encList encSelectedAlphabet) := by
  unfold amplifyLabels
  exact isPolyTime_composeSelectedLabels (constraintEncoding := encConstraintTable)
    (fun _ => defaultSelectedAlphabet)
    (isPolyTime_powerPreprocess (output := encConstraintTable) hgraph hrotate
      (isPolyTime_constraintTableEval encSelectedAlphabet) fallback T q _)
    (isPolyTime_powerPreprocessLabels hgraph hlabels hrotate fallback defaultSelectedAlphabet T)

/-- Joint graph-and-label step for `amplifyIter`. -/
@[nospecialize, noinline] def amplifyIterStep (fallback : Constraint) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (T q : ℕ) [NeZero q] :
    Graph Constraint × List SelectedAlphabet → Graph Constraint × List SelectedAlphabet
  | (g, labels) =>
    (g.amplify id fallback rotate T q, amplifyLabels fallback rotate T q g labels)

/-- Compile a vertex-label list through `k` rounds of `amplifyIter`. -/
@[nospecialize, noinline]
def amplifyIterLabels (fallback : Constraint) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (T q : ℕ) [NeZero q] (k : ℕ) (g : Graph Constraint) (labels : List SelectedAlphabet) :
    List SelectedAlphabet :=
  ((amplifyIterStep fallback rotate T q)^[k] (g, labels)).2

private theorem fst_amplifyIterStep (fallback : Constraint) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (T q : ℕ) [NeZero q] (k : ℕ) (g : Graph Constraint) (labels : List SelectedAlphabet) :
    ((amplifyIterStep fallback rotate T q)^[k] (g, labels)).1 =
      amplifyIter fallback rotate T q k g := by
  rw [amplifyIter_eq]
  induction k generalizing g labels with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (g.amplify id fallback rotate T q) (amplifyLabels fallback rotate T q g labels)

@[simp]
theorem length_amplifyIterLabels (fallback : Constraint) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (T q : ℕ) [NeZero q] (k : ℕ) {g : Graph Constraint} {labels : List SelectedAlphabet}
    (hlen : labels.length = g.vertices) :
    (amplifyIterLabels fallback rotate T q k g labels).length =
      (amplifyIter fallback rotate T q k g).vertices := by
  rw [amplifyIterLabels, amplifyIter_eq]
  induction k generalizing g labels with
  | zero => exact hlen
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (length_amplifyLabels fallback rotate T q g labels)

/-- Iterated normalized amplification rounds preserve satisfaction of explicit label lists. -/
theorem satisfies_amplifyIterLabels (fallback : Constraint)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (T q : ℕ) [NeZero q] (k : ℕ) {g : Graph Constraint} {labels : List SelectedAlphabet}
    (hsat : ∀ e, (g.toGraph id).Satisfies (fun v => labels.getD v defaultSelectedAlphabet) e)
    (e : Fin (amplifyIter fallback rotate T q k g).edges.length) :
    ((amplifyIter fallback rotate T q k g).toGraph id).Satisfies
      (fun v => (amplifyIterLabels fallback rotate T q k g labels).getD v defaultSelectedAlphabet)
      e := by
  have haux (k : ℕ) (g : Graph Constraint) (labels : List SelectedAlphabet)
      (hsat : ∀ e, (g.toGraph id).Satisfies (fun v => labels.getD v defaultSelectedAlphabet) e) :
      ∀ (e : Fin ((amplify id fallback rotate T q)^[k] g).edges.length),
        (((amplify id fallback rotate T q)^[k] g).toGraph id).Satisfies
          (fun v => (amplifyIterLabels fallback rotate T q k g labels).getD v
            defaultSelectedAlphabet) e := by
    unfold amplifyIterLabels
    induction k generalizing g labels with
    | zero => exact hsat
    | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact @ih (g.amplify id fallback rotate T q)
        (amplifyLabels fallback rotate T q g labels)
        (satisfies_amplifyLabels fallback family rotate hrotate T q hsat)
  have h := haux k g labels hsat
  rw [← amplifyIter_eq] at h
  exact h e

private theorem polyBounded_amplifyStateBound {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (factor descriptorBound : ℕ) :
    PolyBounded (fun x => (input x).length)
      (fun x => 2 * iterationSize factor descriptorBound (Nat.clog 2 (graph x).edges.length)
        (graph x) + 1 + 43 * (max factor 1 ^ Nat.clog 2 (graph x).edges.length *
          ((graph x).vertices + (graph x).edges.length))) := by
  apply ComputableInPolyTime.polyBounded
  unfold iterationSize
  fun_prop

private theorem length_encSelectedAlphabet (a : SelectedAlphabet) :
    (encSelectedAlphabet a).length ≤ 21 := by
  have hpi : (encPi (Index := Fin 6) encBool a.2).length ≤ 6 * (2 * 1 + 1) :=
    length_encPi_le encBool a.2 fun _ => by simp
  enc_len [encSelectedAlphabet]

/-- Iterating normalized label compilation for logarithmically many rounds runs in polynomial
time. -/
@[fun_prop]
theorem isPolyTime_amplifyIterLabels_clog {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {labels : Input → List SelectedAlphabet}
    {labelEncoding : D ↪ List Bool}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (hlabelLen : ∀ x, (labels x).length = (graph x).vertices)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (hcost : ComputableInPolyTime rotate
      (encRotationQuery labelEncoding) (encProd encUnary labelEncoding))
    (fallback : Constraint) (T q : ℕ) [NeZero q] :
    ComputableInPolyTime
      (fun x => amplifyIterLabels fallback rotate T q
        (Nat.clog 2 (graph x).edges.length) (graph x) (labels x))
      input (encList encSelectedAlphabet) := by
  let factor := amplifySizeFactor SelectedAlphabet D T q
  let descriptorBound := Fintype.card SelectedAlphabet * (6 * Fintype.card SelectedAlphabet + 1)
  have hgrowth := vertices_add_edges_amplify_le id fallback rotate T q
  have hstep : ComputableInPolyTime (amplifyIterStep fallback rotate T q)
      encAmplifyState encAmplifyState := by
    have heval' := Graph.isPolyTime_constraintTableEval encSelectedAlphabet
    have hfstEnc := fst (encoding (encConstraintTable (α := SelectedAlphabet)))
      (encList encSelectedAlphabet)
    have hsndEnc := snd (encoding (encConstraintTable (α := SelectedAlphabet)))
      (encList encSelectedAlphabet)
    unfold amplifyIterStep
    exact (isPolyTime_amplify (input := encAmplifyState) (enc := encConstraintTable)
      (alphabet := encSelectedAlphabet) (labelEncoding := labelEncoding)
      (graph := Prod.fst) (eval := id) (rotate := rotate) hfstEnc hcost heval' fallback T q).prod
      (isPolyTime_amplifyLabels hfstEnc hsndEnc hcost fallback T q)
  have hiter := iterate
    (by polytime : ComputableInPolyTime (fun x => Nat.clog 2 (graph x).edges.length) input encUnary)
    (hgraph.prod hlabels) hstep (polyBounded_amplifyStateBound hgraph factor descriptorBound)
    fun x i hi => by
      have hfst : ((amplifyIterStep fallback rotate T q)^[i] (graph x, labels x)).1 =
          (amplify id fallback rotate T q)^[i] (graph x) := by
        simpa [amplifyIter_eq] using fst_amplifyIterStep fallback rotate T q i (graph x) (labels x)
      have hgr := iterate_length_encoding_le (valid := WellFormed) factor descriptorBound
        (fun g _ => g.wellFormed_amplify id fallback family rotate hrotate T q)
        (fun _ h => h) (fun _ _ edge _ => length_constraintTable_le edge.constraint)
        (fun g _ => hgrowth g) (hwellFormed x) hi
      have hl_enc :
          (encList encSelectedAlphabet
            ((amplifyIterStep fallback rotate T q)^[i] (graph x, labels x)).2).length ≤
            43 * (max factor 1 ^ Nat.clog 2 (graph x).edges.length *
              ((graph x).vertices + (graph x).edges.length)) := by
        refine (length_encList_le encSelectedAlphabet _ fun a _ =>
          length_encSelectedAlphabet a).trans ?_
        change (amplifyIterLabels fallback rotate T q i (graph x) (labels x)).length *
          (2 * 21 + 1) ≤ _
        rw [length_amplifyIterLabels fallback rotate T q i (hlabelLen x), amplifyIter_eq]
        have hstep_le : ((amplify id fallback rotate T q)^[i] (graph x)).vertices ≤
            max factor 1 ^ Nat.clog 2 (graph x).edges.length *
              ((graph x).vertices + (graph x).edges.length) :=
          (Nat.le_add_right _ _).trans
            ((iterate_vertices_add_edges_le (valid := fun _ => True) factor
              (fun _ _ => trivial) (fun g _ => hgrowth g) trivial i).2.trans
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.le_max_right _ _) hi)))
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left 43 hstep_le
      rw [← hfst] at hgr
      enc_len
  exact (snd (encoding (encConstraintTable (α := SelectedAlphabet)))
    (encList encSelectedAlphabet)).comp hiter

end AmplifyLabels

end Encoded.Graph

end Cslib.PCP
