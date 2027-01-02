/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Probabilistic.Adaptive
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
public import CslibFrontier.Probability.MarkovChain.Coloring.Count
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.MarkovChain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict PPT frozen-boundary Glauber dynamics for graph colorings

Provides the strict PPT `ProbComp` machinery for approximate counting of proper `q`-colorings on
graphs satisfying `2 * Δ < q` ([LevinPeres2017], Section 14.4.2; [Jerrum1995]):

1. **Instances and restricted domain (`ColoringCountInstance`, `LowDegreeColoringInput`):**
   packages a `Graph` together with a unary color count `numColors` via `enc_structure`, and
   restricts to `2 * x.graph.induced.maxDegree < x.numColors` without changing the encoded words.
2. **List-based coloring codec (`ValidColoring`, `decodeColoring`, `encodeColoring`):** represents
   a coloring `V -> Fin q` of `G.induced` as a `List ℕ` of length `G.distinctVertices.length` with
   entries `< q` encoded in `encList encUnary`.
3. **Polynomial-time greedy initialization (`greedyInitColoring`):** computes a proper `q`-coloring
   whenever `G.induced.maxDegree < q`.
4. **Strict PPT frozen-boundary Glauber step (`allowedColorList`, `glauberStepPPT`,
   `glauberStepFn`):** updates one vertex among the first `k + 1` distinct vertices with an
   allowed color sampled via `Cslib.ProbComp.sampleUniformInterval`, preserves `ValidColoring`,
   runs in strict PPT when iterated (`isPPTOn_simulate_glauberStepPPT`), and stays within one-step
   total-variation distance `(1 / 2) ^ trials` of `Cslib.Probability.MarkovChain.glauberColoringOn`
   for every `0 < q`.

## Main definitions

* `Cslib.Complexity.ColoringCountInstance`, `Cslib.Complexity.encColoringCountInstance`,
  `Cslib.Complexity.LowDegreeColoringInput`, `Cslib.Complexity.encLowDegreeColoringInput`:
  coloring-count instance, encoding, and `2 * Δ < q` subtype.
* `Cslib.Complexity.ValidColoring`, `Cslib.Complexity.decodeColoring`,
  `Cslib.Complexity.encodeColoring`: list representation of colorings of `G.induced`.
* `Cslib.Complexity.greedyInitColoring`: polynomial-time greedy proper coloring initializer.
* `Cslib.Complexity.allowedColorList`, `Cslib.Complexity.GlauberStageInput`,
  `Cslib.Complexity.encGlauberStageInput`, `Cslib.Complexity.glauberStepPPT`,
  `Cslib.Complexity.glauberStepFn`: strict PPT `ProbComp` frozen-boundary Glauber transition step
  and its decoded `V -> Fin q` realization.

## Main results

* `Cslib.Complexity.isProperColoring_decodeColoring_greedyInitColoring`,
  `Cslib.Complexity.computableInPolyTime_greedyInitColoring`: correctness and polynomial-time
  certificate for `greedyInitColoring`.
* `Cslib.Complexity.validColoring_of_mem_support_glauberStepPPT`,
  `Cslib.Complexity.isPPTOn_glauberStepPPT`,
  `Cslib.Complexity.isPPTOn_simulate_glauberStepPPT`: invariant preservation and strict PPT
  simulation certificates.
* `Cslib.Complexity.eval_map_decodeColoring_iterate_glauberStepPPT`,
  `Cslib.Complexity.dist_eval_glauberStepFn_glauberColoringOn_le`,
  `Cslib.Complexity.dist_eval_simulate_glauberStepFn_le`: exact decoded-loop correspondence,
  `(1 / 2) ^ trials` per-step TV error, and `t`-step mixing-plus-drift bound.

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], Section 14.4.2.
* [M. Jerrum, *A Very Simple Algorithm for Estimating the Number of k-Colorings of a Low-Degree
  Graph*][Jerrum1995].
* Builds directly on `CslibFrontier.Probability.PMF.Bind`
  (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth) and `CslibFrontier.Probability.PMF.Uniform`
  (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Renfei Zhou).
-/

public section

open scoped ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Complexity

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.ForMathlib.SimpleGraph
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Instances and restricted `2 * Δ < q` domain -/

/-- An instance of the proper `q`-coloring counting problem: a graph together with a unary color
count `numColors`. -/
@[ext]
structure ColoringCountInstance where
  /-- The underlying graph. -/
  graph : Graph
  /-- The number of available colors `q` (encoded in unary). -/
  numColors : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `ColoringCountInstance`: the graph (`encGraph`) framed before `numColors` in unary
(`encUnary`). -/
enc_structure encColoringCountInstance : ColoringCountInstance where
  graph : encGraph,
  numColors : encUnary

attribute [fun_prop] encColoringCountInstance_graph_polyTime
  encColoringCountInstance_numColors_polyTime encColoringCountInstance_mk_polyTime

/-- Low-degree coloring instances satisfying Jerrum's condition `2 * Δ < q`. -/
abbrev LowDegreeColoringInput : Type :=
  {x : ColoringCountInstance // 2 * x.graph.induced.maxDegree < x.numColors}

/-- Restricted encoding on `LowDegreeColoringInput` preserving the general
`encColoringCountInstance` word layout. -/
abbrev encLowDegreeColoringInput : LowDegreeColoringInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans encColoringCountInstance

/-- Inputs to a frozen-boundary Glauber simulation: instance, stage index `k` (updating the first
`k + 1` vertices), step budget `steps`, and per-draw block-rejection trial budget `trials`. -/
@[ext]
structure GlauberStageInput where
  /-- Underlying coloring-count instance `(G, q)`. -/
  inst : ColoringCountInstance
  /-- Stage index `k`: vertices `0, ..., k` of `G.distinctVertices` are active. -/
  stage : ℕ
  /-- Number of Glauber transitions to execute (unary). -/
  steps : ℕ
  /-- Per-step rejection-sampling trial budget parameter (unary). -/
  trials : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `GlauberStageInput`: `inst` (`encColoringCountInstance`) followed by unary
`stage`, `steps`, and `trials`. -/
enc_structure encGlauberStageInput : GlauberStageInput where
  inst : encColoringCountInstance,
  stage : encUnary,
  steps : encUnary,
  trials : encUnary

attribute [fun_prop] encGlauberStageInput_inst_polyTime encGlauberStageInput_stage_polyTime
  encGlauberStageInput_steps_polyTime encGlauberStageInput_trials_polyTime
  encGlauberStageInput_mk_polyTime

/-! ### List representation of colorings -/

/-- A list `cs` validly represents a `q`-coloring of `G.induced` when its length equals
`G.distinctVertices.length` and every entry is strictly below `q`. -/
def ValidColoring (G : Graph) (q : ℕ) (cs : List ℕ) : Prop :=
  cs.length = G.distinctVertices.length ∧ ∀ c ∈ cs, c < q

/-- Characterization of `ValidColoring`. -/
theorem validColoring_iff {G : Graph} {q : ℕ} {cs : List ℕ} :
    ValidColoring G q cs ↔ cs.length = G.distinctVertices.length ∧ ∀ c ∈ cs, c < q := by rfl

/-- A valid coloring has length `G.distinctVertices.length`. -/
theorem ValidColoring.length_eq {G : Graph} {q : ℕ} {cs : List ℕ} (h : ValidColoring G q cs) :
    cs.length = G.distinctVertices.length := h.1

/-- Every in-bounds entry of a valid coloring is strictly below `q`. -/
theorem ValidColoring.getD_lt {G : Graph} {q : ℕ} {cs : List ℕ} (h : ValidColoring G q cs)
    {i : ℕ} (hi : i < G.distinctVertices.length) : cs.getD i 0 < q := by
  have hi' : i < cs.length := h.1.symm ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact h.2 _ (List.getElem_mem hi')

/-- Setting an entry of a valid coloring to a color `< q` preserves `ValidColoring` (including for
out-of-range indices). -/
theorem ValidColoring.set {G : Graph} {q : ℕ} {cs : List ℕ} (h : ValidColoring G q cs) (w : ℕ)
    {c : ℕ} (hc : c < q) : ValidColoring G q (cs.set w c) := by
  refine ⟨by rw [List.length_set, h.1], fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.getElem_set]
  split_ifs
  · exact hc
  · exact h.2 _ (List.getElem_mem (by rwa [List.length_set] at hi))

/-- Decode a list of natural colors into a total function `{v // v ∈ G.vertices} -> Fin q`, reducing
entries modulo `q` for totality. -/
def decodeColoring (G : Graph) (q : ℕ) (hq : 0 < q) (cs : List ℕ) :
    {v // v ∈ G.vertices} → Fin q :=
  fun v => ⟨cs.getD (G.vertexEquiv.symm v).val 0 % q, Nat.mod_lt _ hq⟩

/-- Encode a coloring `{v // v ∈ G.vertices} -> Fin q` as a list of length
`G.distinctVertices.length` in the order of `G.vertexEquiv`. -/
def encodeColoring (G : Graph) {q : ℕ} (x : {v // v ∈ G.vertices} → Fin q) : List ℕ :=
  List.ofFn fun i : Fin G.distinctVertices.length => (x (G.vertexEquiv i)).val

/-- Unfolding of `decodeColoring` at a declared vertex. -/
theorem decodeColoring_apply (G : Graph) (q : ℕ) (hq : 0 < q) (cs : List ℕ)
    (v : {v // v ∈ G.vertices}) :
    decodeColoring G q hq cs v =
      ⟨cs.getD (G.vertexEquiv.symm v).val 0 % q, Nat.mod_lt _ hq⟩ := by rfl

/-- Length of `encodeColoring`. -/
@[simp, scoped grind =]
theorem length_encodeColoring (G : Graph) {q : ℕ} (x : {v // v ∈ G.vertices} → Fin q) :
    (encodeColoring G x).length = G.distinctVertices.length :=
  List.length_ofFn

/-- `encodeColoring` always produces a `ValidColoring`. -/
theorem validColoring_encodeColoring (G : Graph) {q : ℕ} (x : {v // v ∈ G.vertices} → Fin q) :
    ValidColoring G q (encodeColoring G x) := by
  refine ⟨length_encodeColoring G x, fun c hc => ?_⟩
  rw [encodeColoring, List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  exact (x (G.vertexEquiv i)).isLt

/-- Reading `decodeColoring` at `G.vertexEquiv i` on a valid coloring yields `cs.getD i.val 0`. -/
theorem decodeColoring_vertexEquiv_val {G : Graph} {q : ℕ} (hq : 0 < q) {cs : List ℕ}
    (hcs : ValidColoring G q cs) (i : Fin G.distinctVertices.length) :
    (decodeColoring G q hq cs (G.vertexEquiv i)).val = cs.getD i.val 0 := by
  simp only [decodeColoring_apply, Equiv.symm_apply_apply]
  exact Nat.mod_eq_of_lt (hcs.getD_lt i.isLt)

/-- `decodeColoring` is a left inverse to `encodeColoring`. -/
@[simp, scoped grind =]
theorem decodeColoring_encodeColoring (G : Graph) {q : ℕ} (hq : 0 < q)
    (x : {v // v ∈ G.vertices} → Fin q) :
    decodeColoring G q hq (encodeColoring G x) = x := by
  funext v
  apply Fin.ext
  have hi := (G.vertexEquiv.symm v).isLt
  have hsub : G.vertexEquiv ⟨(G.vertexEquiv.symm v).val, hi⟩ = v := G.vertexEquiv.apply_symm_apply v
  simp only [decodeColoring_apply, encodeColoring, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, hsub]
  exact Nat.mod_eq_of_lt (x v).isLt

/-- `encodeColoring` is a left inverse to `decodeColoring` on every `ValidColoring`. -/
theorem encodeColoring_decodeColoring {G : Graph} {q : ℕ} (hq : 0 < q) {cs : List ℕ}
    (hcs : ValidColoring G q cs) :
    encodeColoring G (decodeColoring G q hq cs) = cs := by
  refine List.ext_getElem (by rw [length_encodeColoring, hcs.1]) fun i hi hi' => ?_
  have hlt : i < G.distinctVertices.length := hcs.1 ▸ hi'
  have hval := decodeColoring_vertexEquiv_val hq hcs ⟨i, hlt⟩
  simpa only [encodeColoring, List.getElem_ofFn, List.getD_eq_getElem _ _ hi'] using hval

/-- Updating a valid list coloring at index `w < n` with color `c < q` corresponds to
`Function.update` on `decodeColoring`. -/
theorem decodeColoring_set {G : Graph} {q : ℕ} (hq : 0 < q) {cs : List ℕ}
    (hcs : ValidColoring G q cs) {w : ℕ} (hw : w < G.distinctVertices.length) {c : ℕ}
    (hc : c < q) :
    decodeColoring G q hq (cs.set w c) =
      Function.update (decodeColoring G q hq cs) (G.vertexEquiv ⟨w, hw⟩) ⟨c, hc⟩ := by
  funext v
  apply Fin.ext
  have hw_len : w < cs.length := hcs.1.symm ▸ hw
  have hv_len : (G.vertexEquiv.symm v).val < cs.length := hcs.1.symm ▸ (G.vertexEquiv.symm v).isLt
  by_cases hvw : v = G.vertexEquiv ⟨w, hw⟩
  · subst hvw
    have hw_set : w < (cs.set w c).length := by
      rw [List.length_set]
      exact hw_len
    rw [decodeColoring_apply, Equiv.symm_apply_apply, Function.update_self,
      List.getD_eq_getElem _ _ hw_set, List.getElem_set_self]
    exact Nat.mod_eq_of_lt hc
  · have hne : (G.vertexEquiv.symm v).val ≠ w := fun heq =>
      hvw (G.vertexEquiv.symm.injective (by simp [Fin.ext_iff, heq]))
    have hv_set : (G.vertexEquiv.symm v).val < (cs.set w c).length := by
      rw [List.length_set]
      exact hv_len
    rw [Function.update_of_ne hvw, decodeColoring_apply, decodeColoring_apply,
      List.getD_eq_getElem _ _ hv_set,
      List.getElem_set_of_ne hne.symm, List.getD_eq_getElem _ _ hv_len]

/-! ### Polynomial-time greedy proper coloring initialization -/

/-- Next greedy color for vertex index `i` of `vs` given the colors `acc` of vertices `0, ...,
acc.length - 1`: least color `< q` unused by any earlier neighbor, defaulting to `0`. -/
private def greedyStepColor (G : Graph) (q : ℕ) (vs acc : List ℕ) (i : ℕ) : ℕ :=
  let v := vs.getD i 0
  ((List.range q).find? fun c =>
    (List.range acc.length).all fun j =>
      !(G.adjBool v (vs.getD j 0) && decide (acc.getD j 0 = c))).getD 0

/-- Polynomial-time greedy `q`-coloring of `G` over `G.distinctVertices`, returning a `List ℕ` of
length `G.distinctVertices.length`. -/
def greedyInitColoring (G : Graph) (q : ℕ) : List ℕ :=
  let vs := G.distinctVertices
  (List.range vs.length).foldl (fun acc i => acc ++ [greedyStepColor G q vs acc i]) []

private theorem greedyStepColor_le (G : Graph) (q : ℕ) (vs acc : List ℕ) (i : ℕ) :
    greedyStepColor G q vs acc i ≤ q := by
  dsimp only [greedyStepColor]
  cases hf : (List.range q).find? (fun c =>
      (List.range acc.length).all fun j =>
        !(G.adjBool (vs.getD i 0) (vs.getD j 0) && decide (acc.getD j 0 = c))) with
  | none => exact Nat.zero_le q
  | some c => exact (List.mem_range.mp (List.mem_of_find?_eq_some hf)).le

private theorem greedyStepColor_lt (G : Graph) {q : ℕ} (hq : 0 < q) (vs acc : List ℕ) (i : ℕ) :
    greedyStepColor G q vs acc i < q := by
  dsimp only [greedyStepColor]
  cases hf : (List.range q).find? (fun c =>
      (List.range acc.length).all fun j =>
        !(G.adjBool (vs.getD i 0) (vs.getD j 0) && decide (acc.getD j 0 = c))) with
  | none => exact hq
  | some c => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

private theorem length_foldl_greedyStep (G : Graph) (q : ℕ) (vs : List ℕ) (k : ℕ) :
    ((List.range k).foldl (fun acc i => acc ++ [greedyStepColor G q vs acc i]) []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, ih]

/-- `greedyInitColoring G q` has length `G.distinctVertices.length`. -/
@[simp, scoped grind =]
theorem length_greedyInitColoring (G : Graph) (q : ℕ) :
    (greedyInitColoring G q).length = G.distinctVertices.length :=
  length_foldl_greedyStep G q G.distinctVertices G.distinctVertices.length

private theorem greedyInitColoring_le (G : Graph) (q : ℕ) :
    ∀ c ∈ greedyInitColoring G q, c ≤ q := by
  suffices ∀ k, ∀ c ∈ (List.range k).foldl
      (fun acc i => acc ++ [greedyStepColor G q G.distinctVertices acc i]) [], c ≤ q from
    this G.distinctVertices.length
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro c hc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_append,
      List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih c hc
    · exact greedyStepColor_le G q _ _ _

/-- For `0 < q`, `greedyInitColoring G q` is a `ValidColoring`. -/
theorem validColoring_greedyInitColoring (G : Graph) {q : ℕ} (hq : 0 < q) :
    ValidColoring G q (greedyInitColoring G q) := by
  refine ⟨length_greedyInitColoring G q, ?_⟩
  suffices ∀ k, ∀ c ∈ (List.range k).foldl
      (fun acc i => acc ++ [greedyStepColor G q G.distinctVertices acc i]) [], c < q from
    this G.distinctVertices.length
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro c hc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_append,
      List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih c hc
    · exact greedyStepColor_lt G hq _ _ _

private theorem greedyStepColor_ne_earlier (G : Graph) {q : ℕ} (hdeg : G.induced.maxDegree < q)
    {k : ℕ} (hk : k < G.distinctVertices.length) {prev : List ℕ} (hprev : prev.length = k) :
    ∀ j < k, G.toSimpleGraph.Adj (G.distinctVertices.getD k 0) (G.distinctVertices.getD j 0) →
      prev.getD j 0 ≠ greedyStepColor G q G.distinctVertices prev k := by
  set vs := G.distinctVertices
  set vk := G.vertexEquiv ⟨k, hk⟩
  let pred : ℕ → Bool := fun c =>
    (List.range prev.length).all fun j =>
      !(G.adjBool (vs.getD k 0) (vs.getD j 0) && decide (prev.getD j 0 = c))
  let used : Finset ℕ := ((Finset.range k).filter fun j =>
    G.adjBool (vs.getD k 0) (vs.getD j 0)).image fun j => prev.getD j 0
  have hcard : used.card < q := by
    refine (Finset.card_image_le.trans ?_).trans_lt hdeg
    let emb : Fin k ↪ {v // v ∈ G.vertices} :=
      ⟨fun j => G.vertexEquiv ⟨j.val, j.isLt.trans hk⟩,
        fun a b hab => Fin.ext (by simpa [Fin.ext_iff] using G.vertexEquiv.injective hab)⟩
    have hsub : ((Finset.univ : Finset (Fin k)).filter fun j =>
        G.adjBool (vs.getD k 0) (vs.getD j.val 0)).map emb ⊆ G.induced.neighborFinset vk := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
      rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
      have h1 := Graph.adjBool_eq_true_iff G _ _ |>.mp (Finset.mem_filter.mp hj).2
      have hk_eq : (vk : ℕ) = vs.getD k 0 := G.vertexEquiv_apply ⟨k, hk⟩
      have hj_eq : (emb j : ℕ) = vs.getD j.val 0 := G.vertexEquiv_apply ⟨j.val, j.isLt.trans hk⟩
      rw [hk_eq, hj_eq]
      exact h1
    have hbij : ((Finset.range k).filter fun j => G.adjBool (vs.getD k 0) (vs.getD j 0)).card =
        ((Finset.univ : Finset (Fin k)).filter fun j =>
          G.adjBool (vs.getD k 0) (vs.getD j.val 0)).card :=
      Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => congrArg Fin.val h) (fun j hj => ⟨j.val,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
    rw [hbij, ← Finset.card_map emb]
    exact (Finset.card_le_card hsub).trans
      ((G.induced.card_neighborFinset_eq_degree vk).trans_le (G.induced.degree_le_maxDegree vk))
  obtain ⟨c0, hc0R, hc0U⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := used) (t := Finset.range q) (by simpa [Finset.card_range] using hcard)
  have hc0_pred : pred c0 = true := by
    simp only [pred, hprev, List.all_eq_true, List.mem_range]
    intro j hj
    by_cases hadj : G.adjBool (vs.getD k 0) (vs.getD j 0) = true
    · simp only [hadj, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      exact hc0U (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hadj⟩, heq⟩)
    · have hfalse : G.adjBool (vs.getD k 0) (vs.getD j 0) = false := Bool.eq_false_iff.mpr hadj
      simp only [hfalse, Bool.false_and, Bool.not_false]
  obtain ⟨c, hc_find⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨c0, List.mem_range.mpr (Finset.mem_range.mp hc0R), hc0_pred⟩)
  have hstep_eq : greedyStepColor G q vs prev k = c := by
    dsimp only [greedyStepColor]
    change ((List.range q).find? pred).getD 0 = c
    rw [hc_find, Option.getD_some]
  intro j hj hadj
  rw [hstep_eq]
  have hc_pred : pred c = true := List.find?_some hc_find
  have hall := List.all_eq_true.mp hc_pred j (List.mem_range.mpr (by omega))
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Graph.adjBool_eq_false_iff,
    decide_eq_false_iff_not] at hall
  exact hall.resolve_left (not_not.mpr hadj)

private theorem greedyInitColoring_prefix_proper (G : Graph) {q : ℕ}
    (hdeg : G.induced.maxDegree < q) :
    ∀ k ≤ G.distinctVertices.length,
      ∀ j₁ < k, ∀ j₂ < k,
        G.toSimpleGraph.Adj (G.distinctVertices.getD j₁ 0) (G.distinctVertices.getD j₂ 0) →
          ((List.range k).foldl
              (fun acc i => acc ++ [greedyStepColor G q G.distinctVertices acc i])
              []).getD j₁ 0 ≠
            ((List.range k).foldl
              (fun acc i => acc ++ [greedyStepColor G q G.distinctVertices acc i])
              []).getD j₂ 0 := by
  intro k hk
  induction k with
  | zero =>
    intro j₁ hj₁
    omega
  | succ k ih =>
    set vs := G.distinctVertices
    set prev := (List.range k).foldl (fun acc i => acc ++ [greedyStepColor G q vs acc i]) []
    set c := greedyStepColor G q vs prev k
    have hprev_len : prev.length = k := length_foldl_greedyStep G q vs k
    have hfold : (List.range (k + 1)).foldl
        (fun acc i => acc ++ [greedyStepColor G q vs acc i]) [] = prev ++ [c] := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hget : ∀ j < k + 1, (prev ++ [c]).getD j 0 = if j < k then prev.getD j 0 else c := by
      intro j hj
      have hj_app : j < (prev ++ [c]).length := by
        rw [List.length_append, hprev_len]
        omega
      by_cases hjk : j < k
      · rw [ite_eq_left hjk, List.getD_eq_getElem _ _ hj_app,
          List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
      · have rfl_j : j = k := by omega
        subst rfl_j
        rw [ite_eq_right (lt_irrefl _), List.getD_eq_getElem _ _ hj_app,
          List.getElem_append_right (by omega)]
        simp [hprev_len]
    intro j₁ hj₁ j₂ hj₂ hadj
    rw [hfold, hget j₁ hj₁, hget j₂ hj₂]
    split_ifs with h1 h2 h2
    · exact ih (Nat.le_of_lt hk) j₁ h1 j₂ h2 hadj
    · have rfl2 : j₂ = k := by omega
      subst rfl2
      exact greedyStepColor_ne_earlier G hdeg hk hprev_len j₁ h1 hadj.symm
    · have rfl1 : j₁ = k := by omega
      subst rfl1
      exact (greedyStepColor_ne_earlier G hdeg hk hprev_len j₂ h2 hadj).symm
    · have rfl1 : j₁ = k := by omega
      have rfl2 : j₂ = k := by omega
      subst rfl1
      subst rfl2
      exact absurd hadj (G.toSimpleGraph.loopless.irrefl _)

/-- Whenever `G.induced.maxDegree < q`, `decodeColoring` of `greedyInitColoring G q` is a proper
coloring of `G.induced`. -/
theorem isProperColoring_decodeColoring_greedyInitColoring (G : Graph) {q : ℕ}
    (hdeg : G.induced.maxDegree < q) :
    G.induced.IsProperColoring
      (decodeColoring G q ((Nat.zero_le _).trans_lt hdeg) (greedyInitColoring G q)) := by
  have hq : 0 < q := (Nat.zero_le _).trans_lt hdeg
  have hval := validColoring_greedyInitColoring G hq
  have hprop := greedyInitColoring_prefix_proper G hdeg G.distinctVertices.length le_rfl
  rw [SimpleGraph.isProperColoring_iff]
  intro u v huv heq
  set i := G.vertexEquiv.symm u
  set j := G.vertexEquiv.symm v
  have h1 : (decodeColoring G q hq (greedyInitColoring G q) u).val =
      (greedyInitColoring G q).getD i.val 0 := by
    simpa only [i, Equiv.apply_symm_apply] using decodeColoring_vertexEquiv_val hq hval i
  have h2 : (decodeColoring G q hq (greedyInitColoring G q) v).val =
      (greedyInitColoring G q).getD j.val 0 := by
    simpa only [j, Equiv.apply_symm_apply] using decodeColoring_vertexEquiv_val hq hval j
  have hadj : G.toSimpleGraph.Adj (G.distinctVertices.getD i.val 0)
      (G.distinctVertices.getD j.val 0) := by
    have hu : (G.vertexEquiv i : ℕ) = G.distinctVertices.getD i.val 0 := G.vertexEquiv_apply i
    have hv : (G.vertexEquiv j : ℕ) = G.distinctVertices.getD j.val 0 := G.vertexEquiv_apply j
    rw [← hu, ← hv]
    simpa only [i, j, Equiv.apply_symm_apply, Graph.induced_adj] using huv
  exact hprop i.val i.isLt j.val j.isLt hadj (by
    change (greedyInitColoring G q).getD i.val 0 = (greedyInitColoring G q).getD j.val 0
    rw [← h1, ← h2, heq])

private theorem computableInPolyTime_greedyStepColor :
    ComputableInPolyTime
      (fun p : (ColoringCountInstance × List ℕ) × ℕ =>
        greedyStepColor p.1.1.graph p.1.1.numColors p.1.1.graph.distinctVertices p.1.2 p.2)
      (encProd (encProd encColoringCountInstance (encList encUnary)) encUnary) encUnary := by
  unfold greedyStepColor
  polytime

/-- `greedyInitColoring` is computable in polynomial time from `ColoringCountInstance` into
`encList encUnary`. -/
@[fun_prop]
theorem computableInPolyTime_greedyInitColoring :
    ComputableInPolyTime (fun x : ColoringCountInstance => greedyInitColoring x.graph x.numColors)
      encColoringCountInstance (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (ColoringCountInstance × List ℕ) × ℕ =>
        p.1.2 ++ [greedyStepColor p.1.1.graph p.1.1.numColors
          p.1.1.graph.distinctVertices p.1.2 p.2])
      (encProd (encProd encColoringCountInstance (encList encUnary)) encUnary)
      (encList encUnary) :=
    listAppend' ((fst _ _).snd') (cons' computableInPolyTime_greedyStepColor (const []))
  have hpoly : PolyBounded (fun x : ColoringCountInstance => (encColoringCountInstance x).length)
      (fun x => 2 * x.numColors + 1) := by
    have hq : ComputableInPolyTime (fun x : ColoringCountInstance => 2 * x.numColors + 1)
        encColoringCountInstance encUnary := by polytime
    simpa only [encUnary_apply, List.length_replicate] using hq.polyBounded_length
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary) (par := id)
    (list := fun x : ColoringCountInstance => List.range x.graph.distinctVertices.length)
    (init := fun _ => [])
    (step := fun x acc i =>
      acc ++ [greedyStepColor x.graph x.numColors x.graph.distinctVertices acc i])
    id' (by polytime) (const []) hstep hpoly fun x acc i _ => by
      dsimp only [id_eq]
      rw [length_encList_append_singleton, encUnary_apply, List.length_replicate]
      have hle := greedyStepColor_le x.graph x.numColors x.graph.distinctVertices acc i
      omega

/-! ### Allowed-color list and strict PPT frozen-boundary Glauber step -/

/-- Computable list of allowed colors `< q` at vertex index `w` of `G.distinctVertices` under the
list coloring `cs`. -/
def allowedColorList (G : Graph) (q : ℕ) (cs : List ℕ) (w : ℕ) : List ℕ :=
  let vs := G.distinctVertices
  let v := vs.getD w 0
  (List.range q).filter fun c =>
    (List.range vs.length).all fun j =>
      !(G.adjBool v (vs.getD j 0) && decide (cs.getD j 0 = c))

/-- `allowedColorList` contains no duplicate colors. -/
theorem nodup_allowedColorList (G : Graph) (q : ℕ) (cs : List ℕ) (w : ℕ) :
    (allowedColorList G q cs w).Nodup :=
  List.nodup_range.filter _

/-- Every color in `allowedColorList G q cs w` is strictly below `q`. -/
theorem lt_of_mem_allowedColorList {G : Graph} {q : ℕ} {cs : List ℕ} {w c : ℕ}
    (hc : c ∈ allowedColorList G q cs w) : c < q :=
  List.mem_range.mp (List.mem_filter.mp hc).1

/-- Membership in `allowedColorList` matches membership in `SimpleGraph.allowedColors` on valid
colorings. -/
theorem mem_allowedColorList_iff {G : Graph} {q : ℕ} (hq : 0 < q) {cs : List ℕ}
    (hcs : ValidColoring G q cs) {w : ℕ} (hw : w < G.distinctVertices.length) (c : ℕ) :
    c ∈ allowedColorList G q cs w ↔
      ∃ hc : c < q, (⟨c, hc⟩ : Fin q) ∈
        allowedColors G.induced (decodeColoring G q hq cs) (G.vertexEquiv ⟨w, hw⟩) := by
  simp only [allowedColorList, List.mem_filter, List.mem_range, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Graph.adjBool_eq_false_iff,
    decide_eq_false_iff_not, mem_allowedColors]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨hc, fun u huv => ?_⟩
    set j := G.vertexEquiv.symm u
    have h1 := decodeColoring_vertexEquiv_val hq hcs j
    have hadj : G.toSimpleGraph.Adj (G.distinctVertices.getD w 0)
        (G.distinctVertices.getD j.val 0) := by
      have hw' : (G.vertexEquiv ⟨w, hw⟩ : ℕ) = G.distinctVertices.getD w 0 :=
        G.vertexEquiv_apply ⟨w, hw⟩
      have hj' : (G.vertexEquiv j : ℕ) = G.distinctVertices.getD j.val 0 :=
        G.vertexEquiv_apply j
      rw [← hw', ← hj']
      simpa only [j, Equiv.apply_symm_apply, Graph.induced_adj] using huv
    have hne := (hall j.val j.isLt).resolve_left (not_not.mpr hadj)
    intro heq
    apply hne
    have hval : (decodeColoring G q hq cs (G.vertexEquiv j)).val = c := by
      simpa only [j, Equiv.apply_symm_apply] using congrArg Fin.val heq
    exact h1.symm.trans hval
  · rintro ⟨hc, hall⟩
    refine ⟨hc, fun j hj => ?_⟩
    by_cases hadj : G.toSimpleGraph.Adj (G.distinctVertices.getD w 0) (G.distinctVertices.getD j 0)
    · refine Or.inr fun heq => ?_
      have huv : G.induced.Adj (G.vertexEquiv ⟨w, hw⟩) (G.vertexEquiv ⟨j, hj⟩) := by
        simpa only [Graph.induced_adj, G.vertexEquiv_apply] using hadj
      have hne := hall (G.vertexEquiv ⟨j, hj⟩) huv
      exact hne (Fin.ext ((decodeColoring_vertexEquiv_val hq hcs ⟨j, hj⟩).trans heq))
    · exact Or.inl hadj

/-- The length of `allowedColorList` equals the cardinality of `SimpleGraph.allowedColors`. -/
theorem length_allowedColorList_eq_card {G : Graph} {q : ℕ} (hq : 0 < q) {cs : List ℕ}
    (hcs : ValidColoring G q cs) {w : ℕ} (hw : w < G.distinctVertices.length) :
    (allowedColorList G q cs w).length =
      (allowedColors G.induced (decodeColoring G q hq cs) (G.vertexEquiv ⟨w, hw⟩)).card := by
  have hmem := mem_allowedColorList_iff hq hcs hw
  rw [← List.toFinset_card_of_nodup (nodup_allowedColorList G q cs w)]
  refine Finset.card_bij
    (fun c hc => ⟨c, (hmem c).mp (List.mem_toFinset.mp hc) |>.choose⟩)
    (fun c hc => (hmem c).mp (List.mem_toFinset.mp hc) |>.choose_spec)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun c hc => ⟨c.val, List.mem_toFinset.mpr ((hmem c.val).mpr ⟨c.isLt, hc⟩), Fin.ext rfl⟩)

/-- `allowedColorList` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_allowedColorList :
    ComputableInPolyTime
      (fun p : (ColoringCountInstance × List ℕ) × ℕ =>
        allowedColorList p.1.1.graph p.1.1.numColors p.1.2 p.2)
      (encProd (encProd encColoringCountInstance (encList encUnary)) encUnary)
      (encList encUnary) := by
  unfold allowedColorList
  polytime

/-- Strict PPT `ProbComp` frozen-boundary Glauber step updating one of the first `k + 1` vertices
of `G.distinctVertices`, using `trials + 1` interval-sampling attempts for the vertex draw and
`trials + 1` attempts for the allowed-color draw (defaulting to index `0` on exhaustion). -/
noncomputable def glauberStepPPT (G : Graph) (q k trials : ℕ) (cs : List ℕ) :
    ProbComp (List ℕ) := do
  let w ← (·.getD 0) <$> ProbComp.sampleUniformInterval (k + 1) (trials + 1)
  let allowed := allowedColorList G q cs w
  if allowed.isEmpty then
    pure cs
  else
    let idx ← (·.getD 0) <$> ProbComp.sampleUniformInterval allowed.length (trials + 1)
    pure (cs.set w (allowed.getD idx 0))

/-- Unfolding of `glauberStepPPT`. -/
theorem glauberStepPPT_eq (G : Graph) (q k trials : ℕ) (cs : List ℕ) :
    glauberStepPPT G q k trials cs = (do
      let w ← (·.getD 0) <$> ProbComp.sampleUniformInterval (k + 1) (trials + 1)
      let allowed := allowedColorList G q cs w
      if allowed.isEmpty then
        pure cs
      else
        let idx ← (·.getD 0) <$> ProbComp.sampleUniformInterval allowed.length (trials + 1)
        pure (cs.set w (allowed.getD idx 0))) := by rfl

/-- Every supported successor `cs'` of `glauberStepPPT G q k trials cs` either equals `cs` or
updates one entry of `cs` to a color `c < q`. -/
theorem mem_support_glauberStepPPT_cases {G : Graph} {q k trials : ℕ} {cs cs' : List ℕ}
    (hcs' : cs' ∈ (ProbComp.eval (glauberStepPPT G q k trials cs)).support) :
    cs' = cs ∨ ∃ w c, c < q ∧ cs' = cs.set w c := by
  rw [glauberStepPPT_eq, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcs'
  obtain ⟨w, -, hbranch⟩ := hcs'
  by_cases hempty : (allowedColorList G q cs w).isEmpty = true
  · simp only [hempty, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hbranch
    exact Or.inl hbranch
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, Functor.map_map,
      ProbComp.eval_map, PMF.mem_support_map_iff] at hbranch
    obtain ⟨o, ho, rfl⟩ := hbranch
    have hpos : 0 < (allowedColorList G q cs w).length := by
      cases hL : allowedColorList G q cs w with
      | nil => simp [hL] at hempty
      | cons _ _ => exact Nat.succ_pos _
    have hidx_lt : o.getD 0 < (allowedColorList G q cs w).length := by
      cases o with
      | none => exact hpos
      | some a => exact ProbComp.lt_of_mem_support_sampleUniformInterval ho
    rw [List.getD_eq_getElem _ _ hidx_lt]
    exact Or.inr ⟨w, _, lt_of_mem_allowedColorList (List.getElem_mem hidx_lt), rfl⟩

/-- Every supported transition of `glauberStepPPT` preserves `ValidColoring G q` unconditionally. -/
theorem validColoring_of_mem_support_glauberStepPPT {G : Graph} {q k trials : ℕ} {cs cs' : List ℕ}
    (hcs : ValidColoring G q cs)
    (hcs' : cs' ∈ (ProbComp.eval (glauberStepPPT G q k trials cs)).support) :
    ValidColoring G q cs' := by
  rcases mem_support_glauberStepPPT_cases hcs' with rfl | ⟨w, c, hc, rfl⟩
  · exact hcs
  · exact hcs.set w hc

/-- `glauberStepPPT` is uniformly strict PPT on `(GlauberStageInput × List ℕ)`. -/
@[program_certificate]
theorem isPPTOn_glauberStepPPT :
    IsPPTOn (encProd encGlauberStageInput (encList encUnary)) (encList encUnary)
      (fun p => glauberStepPPT p.1.inst.graph p.1.inst.numColors p.1.stage p.1.trials p.2) := by
  let encIn := encProd encGlauberStageInput (encList encUnary)
  let encW := encProd encIn encUnary
  have hgetD : ComputableInPolyTime (fun o : Option ℕ => o.getD 0)
      (encSilentOption encUnary) encUnary :=
    (optionGetD encUnary).comp (id'.prod (const 0))
  have hw : IsPPTOn encIn encUnary
      (fun p : GlauberStageInput × List ℕ =>
        (·.getD 0) <$> ProbComp.sampleUniformInterval (p.1.stage + 1) (p.1.trials + 1)) :=
    (isPPTOn_sampleUniformInterval (by polytime) (by polytime)).map hgetD
  have hproj : ComputableInPolyTime
      (fun q : (GlauberStageInput × List ℕ) × ℕ => ((q.1.1.inst, q.1.2), q.2))
      encW (encProd (encProd encColoringCountInstance (encList encUnary)) encUnary) :=
    ((encGlauberStageInput_inst_polyTime ((fst encIn encUnary).fst')).prod
      ((fst encIn encUnary).snd')).prod (snd encIn encUnary)
  have hallow : ComputableInPolyTime
      (fun q : (GlauberStageInput × List ℕ) × ℕ =>
        allowedColorList q.1.1.inst.graph q.1.1.inst.numColors q.1.2 q.2)
      encW (encList encUnary) :=
    computableInPolyTime_allowedColorList.comp hproj
  have hcond : ComputableInPolyTime
      (fun q : (GlauberStageInput × List ℕ) × ℕ =>
        (allowedColorList q.1.1.inst.graph q.1.1.inst.numColors q.1.2 q.2).isEmpty)
      encW encBool := (listIsEmpty' encUnary).comp hallow
  have htr : ComputableInPolyTime
      (fun q : (GlauberStageInput × List ℕ) × ℕ => q.1.1.trials + 1) encW encUnary :=
    unary_add' (encGlauberStageInput_trials_polyTime ((fst encIn encUnary).fst')) (const 1)
  have hidx : IsPPTOn encW encUnary
      (fun q : (GlauberStageInput × List ℕ) × ℕ =>
        (·.getD 0) <$> ProbComp.sampleUniformInterval
          (allowedColorList q.1.1.inst.graph q.1.1.inst.numColors q.1.2 q.2).length
          (q.1.1.trials + 1)) :=
    (isPPTOn_sampleUniformInterval ((length_list encUnary).comp hallow) htr).map hgetD
  have hupd : ComputableInPolyTime
      (fun r : ((GlauberStageInput × List ℕ) × ℕ) × ℕ =>
        r.1.1.2.set r.1.2
          ((allowedColorList r.1.1.1.inst.graph r.1.1.1.inst.numColors r.1.1.2 r.1.2).getD r.2 0))
      (encProd encW encUnary) (encList encUnary) :=
    listSetWithInput encUnary ((fst encW encUnary).fst'.snd') ((fst encW encUnary).snd')
      (listGetDWithInput (hallow.comp (fst encW encUnary)) (snd encW encUnary) 0)
  have hpure : IsPPTOn encW (encList encUnary)
      (fun q : (GlauberStageInput × List ℕ) × ℕ => pure q.1.2) :=
    ((fst encIn encUnary).snd').isPPTOn
  have helse : IsPPTOn encW (encList encUnary)
      (fun q : (GlauberStageInput × List ℕ) × ℕ => do
        let idx ← (·.getD 0) <$> ProbComp.sampleUniformInterval
          (allowedColorList q.1.1.inst.graph q.1.1.inst.numColors q.1.2 q.2).length
          (q.1.1.trials + 1)
        pure (q.1.2.set q.2
          ((allowedColorList q.1.1.inst.graph q.1.1.inst.numColors q.1.2 q.2).getD idx 0))) := by
    simpa only [bind_pure_comp] using hidx.map_with hupd
  exact hw.bind_with (IsPPTOn.cond hcond hpure helse)

/-- Iterating `glauberStepPPT` from `greedyInitColoring` is uniformly strict PPT on
`GlauberStageInput`. -/
theorem isPPTOn_simulate_glauberStepPPT :
    IsPPTOn encGlauberStageInput (encList encUnary)
      (fun a => OracleComp.iterate a.steps
        (glauberStepPPT a.inst.graph a.inst.numColors a.stage a.trials)
        (greedyInitColoring a.inst.graph a.inst.numColors)) := by
  have hinit : ComputableInPolyTime
      (fun a : GlauberStageInput => greedyInitColoring a.inst.graph a.inst.numColors)
      encGlauberStageInput (encList encUnary) :=
    computableInPolyTime_greedyInitColoring.comp (encGlauberStageInput_inst_polyTime id')
  let valid : GlauberStageInput → List ℕ → Prop := fun a cs =>
    cs.length = a.inst.graph.distinctVertices.length ∧ ∀ c ∈ cs, c ≤ a.inst.numColors
  have hclosed : ∀ a cs, valid a cs →
      ∀ cs' ∈ (ProbComp.eval
        (glauberStepPPT a.inst.graph a.inst.numColors a.stage a.trials cs)).support,
        valid a cs' := by
    intro a cs ⟨hlen, hle⟩ cs' hcs'
    rcases mem_support_glauberStepPPT_cases hcs' with rfl | ⟨w, c, hc, rfl⟩
    · exact ⟨hlen, hle⟩
    · refine ⟨by rw [List.length_set, hlen], fun d hd => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      rw [List.getElem_set]
      split_ifs
      · exact hc.le
      · exact hle _ (List.getElem_mem (by rwa [List.length_set] at hi))
  let size : GlauberStageInput → ℕ := fun a =>
    a.inst.graph.distinctVertices.length * (2 * a.inst.numColors + 1)
  have hsize : PolyBounded (fun a => (encGlauberStageInput a).length) size := by
    have hcomp : ComputableInPolyTime size encGlauberStageInput encUnary := by
      dsimp only [size]
      polytime
    simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length
  exact (isPPTOn_simulateChain_of_length_le (encGlauberStageInput_steps_polyTime id') hinit
    isPPTOn_glauberStepPPT valid
    (fun a => ⟨length_greedyInitColoring _ _, greedyInitColoring_le _ _⟩)
    hclosed hsize fun a cs ⟨hlen, hle⟩ => length_encList_unary_le hlen.le hle).1

/-! ### Decoded `V -> Fin q` chain and per-step TV accuracy -/

/-- Decoded frozen-boundary Glauber step on `{v // v ∈ G.vertices} -> Fin q`, conjugating
`glauberStepPPT` by `encodeColoring` and `decodeColoring`. -/
noncomputable def glauberStepFn (G : Graph) (q : ℕ) (hq : 0 < q) (k trials : ℕ)
    (x : {v // v ∈ G.vertices} → Fin q) : ProbComp ({v // v ∈ G.vertices} → Fin q) :=
  decodeColoring G q hq <$> glauberStepPPT G q k trials (encodeColoring G x)

/-- Unfolding of `glauberStepFn`. -/
theorem glauberStepFn_eq (G : Graph) (q : ℕ) (hq : 0 < q) (k trials : ℕ)
    (x : {v // v ∈ G.vertices} → Fin q) :
    glauberStepFn G q hq k trials x =
      decodeColoring G q hq <$> glauberStepPPT G q k trials (encodeColoring G x) := by rfl

/-- Decoding the iterated list-valued Glauber chain from a `ValidColoring` has the exact same law
as iterating `glauberStepFn` from the decoded coloring. -/
theorem eval_map_decodeColoring_iterate_glauberStepPPT {G : Graph} {q : ℕ} (hq : 0 < q)
    (k trials steps : ℕ) {cs : List ℕ} (hcs : ValidColoring G q cs) :
    ProbComp.eval (decodeColoring G q hq <$>
        OracleComp.iterate steps (glauberStepPPT G q k trials) cs) =
      ProbComp.eval (OracleComp.iterate steps (glauberStepFn G q hq k trials)
        (decodeColoring G q hq cs)) := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.map_bind, ← ih, ProbComp.eval_map, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun st hst => ?_
    have hst_val : ValidColoring G q st :=
      ProbComp.iterate_invariant steps (glauberStepPPT G q k trials) cs
        (fun _ s => ValidColoring G q s) hcs
        (fun _ _ _ hs _ hnext => validColoring_of_mem_support_glauberStepPPT hs hnext) st hst
    simp only [Function.comp_apply, glauberStepFn_eq, ProbComp.eval_map,
      encodeColoring_decodeColoring hq hst_val]

private theorem closeTo_eval_sampleUniformInterval_getD (m : ℕ) [NeZero m] (trials : ℕ) :
    CloseTo (ProbComp.eval ((·.getD 0) <$> ProbComp.sampleUniformInterval m trials))
      ((PMF.uniformOfFintype (Fin m)).map Fin.val) ((1 / 2 : ℝ≥0∞) ^ trials) := by
  rw [ProbComp.eval_map]
  refine CloseTo.of_one_sub_mul_le fun a => ?_
  have hhalf : (ProbComp.intervalFailure m : ℝ≥0∞) ≤ 1 / 2 := by
    simpa using ENNReal.coe_le_coe.mpr (ProbComp.intervalFailure_le_half (NeZero.pos m))
  have hsucc : 1 - (1 / 2 : ℝ≥0∞) ^ trials ≤ (ProbComp.intervalSuccess m trials : ℝ≥0∞) := by
    rw [ProbComp.intervalSuccess, ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_pow]
    exact tsub_le_tsub_left (pow_le_pow_left hhalf trials) 1
  have hge : ProbComp.eval (ProbComp.sampleUniformInterval m trials) (some a) ≤
      ((ProbComp.eval (ProbComp.sampleUniformInterval m trials)).map (·.getD 0)) a := by
    rw [PMF.map_apply]
    refine le_trans ?_ (le_tsum _ (some a))
    simp
  calc (1 - (1 / 2 : ℝ≥0∞) ^ trials) * ((PMF.uniformOfFintype (Fin m)).map Fin.val) a
      ≤ (ProbComp.intervalSuccess m trials : ℝ≥0∞) *
          ((PMF.uniformOfFintype (Fin m)).map Fin.val) a := by gcongr
    _ = ProbComp.eval (ProbComp.sampleUniformInterval m trials) (some a) :=
          (ProbComp.eval_sampleUniformInterval_some_eq m trials a).symm
    _ ≤ ((ProbComp.eval (ProbComp.sampleUniformInterval m trials)).map (·.getD 0)) a := hge

private theorem closeTo_recolor_branch {G : Graph} {q : ℕ} (hq : 0 < q)
    (x : {v // v ∈ G.vertices} → Fin q) {w : ℕ} (hw : w < G.distinctVertices.length)
    (trials : ℕ) :
    let cs := encodeColoring G x
    let allowed := allowedColorList G q cs w
    CloseTo
      (ProbComp.eval (decodeColoring G q hq <$>
        if allowed.isEmpty then pure cs
        else (fun idx => cs.set w (allowed.getD idx 0)) <$>
          ((·.getD 0) <$> ProbComp.sampleUniformInterval allowed.length (trials + 1))))
      (recolor G.induced x (G.vertexEquiv ⟨w, hw⟩))
      ((1 / 2 : ℝ≥0∞) ^ (trials + 1)) := by
  intro cs allowed
  have hcs : ValidColoring G q cs := validColoring_encodeColoring G x
  have hcard : allowed.length = (allowedColors G.induced x (G.vertexEquiv ⟨w, hw⟩)).card := by
    simpa only [cs, decodeColoring_encodeColoring G hq x] using
      length_allowedColorList_eq_card hq hcs hw
  by_cases hne : (allowedColors G.induced x (G.vertexEquiv ⟨w, hw⟩)).Nonempty
  · have hpos : 0 < allowed.length := hcard.symm ▸ hne.card_pos
    have : NeZero allowed.length := ⟨hpos.ne'⟩
    have : Nonempty (allowedColors G.induced x (G.vertexEquiv ⟨w, hw⟩)) :=
      Finset.nonempty_coe_sort.mpr hne
    have hnot_empty : allowed.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hpos)
    have hstep := (closeTo_eval_sampleUniformInterval_getD allowed.length (trials + 1)).map
      (fun idx => decodeColoring G q hq (cs.set w (allowed.getD idx 0)))
    have htarget : ((PMF.uniformOfFintype (Fin allowed.length)).map Fin.val).map
        (fun idx => decodeColoring G q hq (cs.set w (allowed.getD idx 0))) =
        recolor G.induced x (G.vertexEquiv ⟨w, hw⟩) := by
      rw [recolor_of_nonempty G.induced hne, PMF.map_comp]
      have hmem := mem_allowedColorList_iff hq hcs hw
      have hcol_mem : ∀ j : Fin allowed.length,
          ∃ hc : allowed[j.val] < q,
            (⟨allowed[j.val], hc⟩ : Fin q) ∈ allowedColors G.induced x (G.vertexEquiv ⟨w, hw⟩) := by
        intro j
        simpa only [cs, decodeColoring_encodeColoring G hq x] using
          (hmem allowed[j.val]).mp (List.getElem_mem j.isLt)
      let e : Fin allowed.length ≃ allowedColors G.induced x (G.vertexEquiv ⟨w, hw⟩) :=
        Equiv.ofBijective
          (fun j => ⟨⟨allowed[j.val], (hcol_mem j).choose⟩, (hcol_mem j).choose_spec⟩)
          ((Fintype.bijective_iff_injective_and_card _).2
            ⟨fun i j hij => Fin.ext (by
              have := List.nodup_iff_injective_getElem.mp (nodup_allowedColorList G q cs w)
                (show allowed[i.val] = allowed[j.val] by
                  simpa [Subtype.ext_iff, Fin.ext_iff] using hij)
              exact congrArg Fin.val this),
            by simp [Fintype.card_coe, hcard]⟩)
      have hunif : (PMF.uniformOfFintype (Fin allowed.length)).map (fun j => (e j).val) =
          PMF.uniformOfFinset (allowedColors G.induced x (G.vertexEquiv ⟨w, hw⟩)) hne := by
        rw [show (fun j => (e j).val) = Subtype.val ∘ e from rfl, ← PMF.map_comp,
          PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_finset_map_val]
      rw [← hunif, PMF.map_comp]
      congr 1 with j : 1
      simp only [Function.comp_apply, List.getD_eq_getElem _ _ j.isLt, e, Equiv.ofBijective_apply]
      rw [decodeColoring_set hq hcs hw (hcol_mem j).choose, decodeColoring_encodeColoring G hq x]
    simpa only [hnot_empty, Bool.false_eq_true, ↓reduceIte, Functor.map_map, ProbComp.eval_map,
      PMF.map_comp, Function.comp_def, htarget] using hstep
  · have hlen0 : allowed.length = 0 :=
      hcard.trans (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne))
    have hempty : allowed.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hlen0
    rw [recolor_of_not_nonempty G.induced hne]
    simp only [hempty, ↓reduceIte, map_pure, ProbComp.eval_pure, cs,
      decodeColoring_encodeColoring G hq x]
    exact (CloseTo.refl _).mono zero_le

private theorem uniformOfFinset_firstVertices_eq {G : Graph} {k : ℕ}
    (hk : k < G.distinctVertices.length) :
    (PMF.uniformOfFintype (Fin (k + 1))).map
        (fun i : Fin (k + 1) => G.vertexEquiv ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
      PMF.uniformOfFinset (firstVertices G.vertexEquiv.symm (k + 1))
        (firstVertices_succ_nonempty G.vertexEquiv.symm ⟨k, hk⟩) := by
  let U := firstVertices G.vertexEquiv.symm (k + 1)
  have : Nonempty U := Finset.nonempty_coe_sort.mpr
    (firstVertices_succ_nonempty G.vertexEquiv.symm ⟨k, hk⟩)
  let e : Fin (k + 1) ≃ U :=
    { toFun := fun i =>
        ⟨G.vertexEquiv ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
          by simpa [U, mem_firstVertices] using i.isLt⟩
      invFun := fun v => ⟨(G.vertexEquiv.symm v.val).val, (mem_firstVertices _).mp v.property⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp) }
  rw [show (fun i : Fin (k + 1) => G.vertexEquiv ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
      Subtype.val ∘ e from rfl, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e,
    PMF.uniformOfFintype_finset_map_val]

/-- **Per-step TV accuracy of `glauberStepFn`**: whenever `0 < q` and
`k < G.distinctVertices.length`, one step of `glauberStepFn` lies within total-variation distance
`(1 / 2) ^ trials` of `glauberColoringOn G.induced q (firstVertices G.vertexEquiv.symm (k + 1))`. -/
theorem dist_eval_glauberStepFn_glauberColoringOn_le {G : Graph} {q : ℕ} (hq : 0 < q)
    {k : ℕ} (hk : k < G.distinctVertices.length) (trials : ℕ)
    (x : {v // v ∈ G.vertices} → Fin q) :
    dist (ProbComp.eval (glauberStepFn G q hq k trials x))
        (glauberColoringOn G.induced q (firstVertices G.vertexEquiv.symm (k + 1))
          (firstVertices_succ_nonempty G.vertexEquiv.symm ⟨k, hk⟩) x) ≤
      (1 / 2 : ℝ) ^ trials := by
  let U := firstVertices G.vertexEquiv.symm (k + 1)
  let hU := firstVertices_succ_nonempty G.vertexEquiv.symm ⟨k, hk⟩
  let cs := encodeColoring G x
  let f : ℕ → PMF ({v // v ∈ G.vertices} → Fin q) := fun w =>
    ProbComp.eval (decodeColoring G q hq <$>
      if (allowedColorList G q cs w).isEmpty then pure cs
      else (fun idx => cs.set w ((allowedColorList G q cs w).getD idx 0)) <$>
        ((·.getD 0) <$>
          ProbComp.sampleUniformInterval (allowedColorList G q cs w).length (trials + 1)))
  let g : ℕ → PMF ({v // v ∈ G.vertices} → Fin q) := fun w =>
    if hw : w < G.distinctVertices.length then
      recolor G.induced x (G.vertexEquiv ⟨w, hw⟩)
    else PMF.pure x
  have hstep_eq : ProbComp.eval (glauberStepFn G q hq k trials x) =
      (ProbComp.eval
        ((·.getD 0) <$> ProbComp.sampleUniformInterval (k + 1) (trials + 1))).bind f := by
    simp only [glauberStepFn_eq, glauberStepPPT_eq, ProbComp.eval_map, ProbComp.eval_bind,
      PMF.map_bind, f, cs]
    congr 1 with w : 1
    by_cases hempty : (allowedColorList G q cs w).isEmpty = true <;> simp [bind_pure_comp]
  have hideal : ((PMF.uniformOfFintype (Fin (k + 1))).map Fin.val).bind g =
      glauberColoringOn G.induced q U hU x := by
    rw [glauberColoringOn_apply, ← uniformOfFinset_firstVertices_eq hk, PMF.bind_map, PMF.bind_map]
    congr 1 with i : 1
    have hi : i.val < G.distinctVertices.length := Nat.lt_of_lt_of_le i.isLt hk
    simp only [Function.comp_apply, g, hi, ↓reduceDIte]
  have hclose : CloseTo (ProbComp.eval (glauberStepFn G q hq k trials x))
      (glauberColoringOn G.induced q U hU x) (ENNReal.ofReal ((1 / 2 : ℝ) ^ trials)) := by
    rw [hstep_eq, ← hideal]
    have hbind := (closeTo_eval_sampleUniformInterval_getD (k + 1) (trials + 1)).bind (f := f)
      (g := g) fun w hw => by
        rw [PMF.mem_support_map_iff] at hw
        obtain ⟨i, -, rfl⟩ := hw
        have hi : i.val < G.distinctVertices.length := Nat.lt_of_lt_of_le i.isLt hk
        simpa only [g, hi, ↓reduceDIte] using closeTo_recolor_branch hq x hi trials
    have hsum : (1 / 2 : ℝ≥0∞) ^ (trials + 1) + (1 / 2 : ℝ≥0∞) ^ (trials + 1) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ trials) := by
      rw [pow_succ', ← two_mul, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    exact hsum ▸ hbind
  exact (closeTo_ofReal_iff_dist_le (by positivity)).mp hclose

/-- **Multi-step simulation accuracy of `glauberStepFn`**: whenever `0 < q` and
`k < G.distinctVertices.length`, `steps` iterations of `glauberStepFn` from a coloring `x₀` lie
within `dist ((glauberColoringOn ^ steps) x₀) π + steps * (1 / 2) ^ trials` of `π`. -/
theorem dist_eval_simulate_glauberStepFn_le {G : Graph} {q : ℕ} (hq : 0 < q)
    {k : ℕ} (hk : k < G.distinctVertices.length) (trials steps : ℕ)
    (x₀ : {v // v ∈ G.vertices} → Fin q) (π : PMF ({v // v ∈ G.vertices} → Fin q)) :
    dist (ProbComp.eval (OracleComp.iterate steps (glauberStepFn G q hq k trials) x₀)) π ≤
      dist ((glauberColoringOn G.induced q (firstVertices G.vertexEquiv.symm (k + 1))
        (firstVertices_succ_nonempty G.vertexEquiv.symm ⟨k, hk⟩) ^ steps) x₀) π +
        (steps : ℝ) * (1 / 2 : ℝ) ^ trials := by
  let U := firstVertices G.vertexEquiv.symm (k + 1)
  let hU := firstVertices_succ_nonempty G.vertexEquiv.symm ⟨k, hk⟩
  refine dist_eval_simulateChain_le_on
    (glauberStepFn G q hq k trials)
    (glauberColoringOn G.induced q U hU) π
    (C := {z | ∀ u ∉ U, z u = x₀ u}) (fun y hy z hz u hu => ?_)
    (fun y _ => (dist_comm _ _).trans_le
      (dist_eval_glauberStepFn_glauberColoringOn_le hq hk trials y))
    steps (fun _ _ => rfl)
  change z ∈ (glauberColoringOn G.induced q U hU y).support at hz
  rw [glauberColoringOn_apply] at hz
  obtain ⟨w, hw, hzw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  have hwU : w ∈ U := (PMF.mem_support_uniformOfFinset_iff hU w).1 hw
  exact (eq_of_mem_support_recolor G.induced hzw fun h : u = w => hu (h ▸ hwU)).trans (hy u hu)

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness on `K₂` with `q = 3 > 2 * 1`: `greedyInitColoring` yields a proper
3-coloring and `glauberStepFn` at `trials = 2` achieves per-step TV error at most `1 / 4 < 1`. -/
private example :
    let G : Graph := ⟨[0, 1], [(0, 1)]⟩
    let x₀ := decodeColoring G 3 (by omega) (greedyInitColoring G 3)
    G.induced.maxDegree < 3 ∧
      G.induced.IsProperColoring x₀ ∧
      dist (ProbComp.eval (glauberStepFn G 3 (by omega) 1 2 x₀))
          (glauberColoringOn G.induced 3 (firstVertices G.vertexEquiv.symm 2)
            (firstVertices_succ_nonempty G.vertexEquiv.symm ⟨1, by decide⟩) x₀) ≤
        (1 / 2 : ℝ) ^ (2 : ℕ) ∧
      (1 / 2 : ℝ) ^ (2 : ℕ) < 1 := by
  intro G x₀
  have hdeg : G.induced.maxDegree < 3 := by
    have hle : G.induced.maxDegree ≤ 2 :=
      G.induced.maxDegree_le_of_forall_degree_le 2 fun v => by
        have hcard : (G.induced.neighborFinset v).card ≤ Fintype.card {u // u ∈ G.vertices} :=
          Finset.card_le_univ _
        rw [SimpleGraph.card_neighborFinset_eq_degree, Graph.card_vertexSubtype] at hcard
        have hfin : G.vertices.toFinset.card ≤ 2 := by decide
        omega
    omega
  exact ⟨hdeg, isProperColoring_decodeColoring_greedyInitColoring G hdeg,
    dist_eval_glauberStepFn_glauberColoringOn_le (by omega) (by decide) 2 x₀, by norm_num⟩

/-- Boundary witness on the empty graph with `q = 1`: `greedyInitColoring` is empty and proper. -/
private example :
    let G : Graph := ⟨[], []⟩
    greedyInitColoring G 1 = [] ∧
      G.induced.IsProperColoring (decodeColoring G 1 Nat.one_pos (greedyInitColoring G 1)) := by
  intro G
  refine ⟨rfl, (SimpleGraph.isProperColoring_iff G.induced).mpr fun u _ _ => ?_⟩
  exact nomatch u.property

end Cslib.Complexity
