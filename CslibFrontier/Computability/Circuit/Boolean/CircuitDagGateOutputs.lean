/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagRealizes
import CslibFrontier.Computability.Circuit.Boolean.BalancedLookup

/-!
# Certify that a circuit DAG node has no input wires among its outputs

A positive cache entry rules out every input number at a node's outputs. At a composition this
lets an input search skip the outputs of the certified subcircuit. A false entry makes no claim.

`Dag.allGates_spec` uses topological order and the arity agreements of the combining nodes.
For raw codes it proves only the lower bound on output indices. A separate upper bound is
needed to conclude that each output names an existing gate.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

/-- The number of inputs of a DAG node, with zero for missing nodes. -/
def Dag.inputs {W S F : Type*} (D : Dag W S F) (i : ℕ) : ℕ :=
  (D.nodes[i]?.map DagNode.inputs).getD 0

theorem Dag.inputs_of_getElem? {W S F : Type*} (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) : D.inputs i = x.inputs := by
  rw [inputs, h]
  rfl

/-- Agreements used to propagate the input threshold through the DAG.
A balanced node uses the unit for an empty family and the operator for two or more members. -/
structure Dag.GateOutputArities {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    (D : Dag W S F) : Prop where
  /-- The outer circuit reads the outputs of the inner one. -/
  comp : ∀ (i : ℕ) n d c, D.nodes[i]? = some (DagNode.comp n d c) →
    D.inputs c = n ∧ D.inputs d = (D.code c).2.length
  /-- Both children read the same input block. -/
  append : ∀ (i : ℕ) n c d, D.nodes[i]? = some (DagNode.append n c d) →
    D.inputs c = n ∧ D.inputs d = n
  /-- Each copy reads one block of the specified size. -/
  replicate : ∀ (i : ℕ) n k c, D.nodes[i]? = some (DagNode.replicate n k c) → D.inputs c = n
  /-- The two children read consecutive blocks of the given sizes. -/
  parallel : ∀ (i : ℕ) n p a b, D.nodes[i]? = some (DagNode.parallel n p a b) →
    D.inputs a = n ∧ D.inputs b = p
  /-- For an empty family the unit reads the node's inputs. -/
  empty : ∀ (i : ℕ) n op unit fam, D.nodes[i]? = some (DagNode.balanced n op unit 0 fam) →
    D.inputs unit = n
  /-- Each join reads two blocks of the common output width. -/
  join : ∀ (i : ℕ) n op unit k fam, D.nodes[i]? = some (DagNode.balanced n op unit k fam) →
    2 ≤ k → D.inputs op = (D.code op).2.length + (D.code op).2.length ∧
      ∀ t < k, (DagCodeFamily.member fam t).2.length = (D.code op).2.length

/-- A sufficient test that the outputs of a family avoid its input block. -/
class DagCodeFamilyGates (F : Type*) [DagCodeFamily F] where
  /-- Test the first `k` members of a family on `n` inputs. -/
  outputsAllGates : F → ℕ → ℕ → Bool
  /-- Soundness of `outputsAllGates`. -/
  outputsAllGates_spec : ∀ (fam : F) (n k : ℕ), outputsAllGates fam n k = true →
    ∀ t < k, ∀ w ∈ (DagCodeFamily.member fam t).2, n ≤ w

/-! ### Cached all-gates table -/

namespace DagNode

variable {W S F : Type*} [DagCodeFamily F] [DagCodeFamilyGates F]

/-- A sufficient test that every output index is at least the input count. -/
def allGatesStep (x : DagNode W S F) (get : ℕ → Bool) : Bool :=
  match x with
  | .leaf n cd => cd.2.all fun w => decide (n ≤ w)
  | .gen n fam t => (DagCodeFamily.member fam t).2.all fun w => decide (n ≤ w)
  | .comp _ d c => get d || get c
  | .append _ c d => get c && get d
  | .replicate _ _ c => get c
  | .parallel _ _ a b => get a && get b
  | .wire _ m _ => m == 0
  | .subst _ m _ => m == 0
  | .pi n k fam => DagCodeFamilyGates.outputsAllGates fam n k
  | .balanced n op unit k fam =>
    if k = 0 then get unit
    else if k = 1 then (DagCodeFamily.member fam 0).2.all fun w => decide (n ≤ w)
    else get op
  | .propagate _ => true

theorem allGatesStep_congr (x : DagNode W S F) {g g' : ℕ → Bool}
    (h : ∀ j ∈ x.children, g j = g' j) : x.allGatesStep g = x.allGatesStep g' := by
  cases x <;> simp_all [allGatesStep, children]

end DagNode

namespace Dag

variable {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyGates F]

/-- Per-node Boolean table: `true` guarantees every output wire of node `i` is `≥ D.inputs i`. -/
def allGates (D : Dag W S F) : List Bool :=
  D.table DagNode.allGatesStep false

omit [DagWireMap W] [DagSubstMap S] in
theorem allGates_getD_eq_fold (D : Dag W S F) (i : ℕ) :
    D.allGates.getD i false = D.fold DagNode.allGatesStep false i :=
  D.getD_table DagNode.allGatesStep false i

private theorem outputs_append {n : ℕ} {a b : List (Op × List ℕ) × List ℕ}
    (ha : ∀ w ∈ a.2, n ≤ w) (hb : ∀ w ∈ b.2, n ≤ w) :
    ∀ w ∈ (Circuit.appendCode n a b).2, n ≤ w := by
  intro w hw
  simp only [Circuit.appendCode, List.mem_append, List.mem_map] at hw
  rcases hw with hw | ⟨u, hu, rfl⟩
  · exact ha w hw
  · have := hb u hu
    simp [shiftCodeWire, show ¬ u < n by omega]; omega

private theorem outputs_appendCodes {n k : ℕ} {B : ℕ → List (Op × List ℕ) × List ℕ}
    (h : ∀ t < k, ∀ w ∈ (B t).2, n ≤ w) :
    ∀ w ∈ (Circuit.appendCodes n ((List.range k).map B)).2, n ≤ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, Circuit.appendCodes_append_singleton]
    exact outputs_append (ih fun t ht => h t (by omega)) (h k (by omega))

/-- A true cache entry excludes all input indices from the outputs of that node. -/
theorem allGates_spec {D : Dag W S F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities) (i : ℕ)
    (h : D.allGates.getD i false = true) :
    ∀ w ∈ (D.code i).2, D.inputs i ≤ w := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [allGates_getD_eq_fold] at h
    rcases hx : D.nodes[i]? with _ | x
    · rw [D.fold_of_getElem?_eq_none _ _ hx] at h; cases h
    · rw [D.fold_of_getElem? _ _ hx (fun _ => hD.lt hx) fun _ _ => x.allGatesStep_congr] at h
      rw [hD.code_eq hx, D.inputs_of_getElem? hx]
      have ih' (j) (hj : j ∈ x.children) (hfj : D.fold DagNode.allGatesStep false j = true) :=
        ih j (hD.lt hx hj) (by rwa [allGates_getD_eq_fold])
      cases x with
      | leaf | gen => simpa [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] using h
      | comp n d c =>
        intro w hw
        simp only [DagNode.eval, Circuit.compCode, List.mem_map] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        simp only [DagNode.allGatesStep, Bool.or_eq_true] at h
        obtain ⟨hcn, hdIn⟩ := hA.comp i n d c hx
        rcases h with hd | hc
        · have hge := ih' d (by simp [DagNode.children]) hd u hu
          rw [hdIn] at hge
          simp only [compCodeWire, show ¬ u < (D.code c).2.length by omega, ↓reduceIte,
            DagNode.inputs]
          omega
        · have hge := ih' c (by simp [DagNode.children]) hc
          simp only [compCodeWire, DagNode.inputs]
          split_ifs with hlt
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hcn ▸ hge _ (List.getElem_mem hlt)
          · omega
      | append n c d =>
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨hcn, hdn⟩ := hA.append i n c d hx
        exact outputs_append (n := n) (a := D.code c) (b := D.code d)
          (hcn ▸ ih' c (by simp [DagNode.children]) h.1)
          (hdn ▸ ih' d (by simp [DagNode.children]) h.2)
      | replicate n k c =>
        intro w hw
        have hcn := hA.replicate i n k c hx
        simp only [DagNode.eval, Circuit.replicateCode, List.mem_flatMap, List.mem_range,
          List.mem_map, DagNode.inputs] at hw ⊢
        obtain ⟨q, hq, u, hu, rfl⟩ := hw
        have := hcn ▸ ih' c (by simp [DagNode.children]) h u hu
        simp [replicateWire, show ¬ u < n by omega]; omega
      | parallel n p a b =>
        intro w hw
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨han, hbp⟩ := hA.parallel i n p a b hx
        simp only [DagNode.eval, parallelCode_eq_shift, shiftCode, Circuit.appendCode,
          List.mem_append, List.mem_map, DagNode.inputs] at hw ⊢
        rcases hw with ⟨u, hu, rfl⟩ | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
        · have := han ▸ ih' a (by simp [DagNode.children]) h.1 u hu
          simp [shiftCodeWire, show ¬ u < n by omega]; omega
        · have := hbp ▸ ih' b (by simp [DagNode.children]) h.2 v hv
          simp only [shiftCodeWire]; split_ifs <;> omega
      | wire | subst =>
        simp only [DagNode.allGatesStep, beq_iff_eq] at h
        subst h
        simp [DagNode.eval]
      | pi n k fam =>
        exact outputs_appendCodes (B := DagCodeFamily.member fam)
          (DagCodeFamilyGates.outputsAllGates_spec fam n k h)
      | balanced n op unit k fam =>
        simp only [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] at h ⊢
        split_ifs at h with hk0 hk1
        · subst hk0
          simpa [balancedCode_eq_balancedFold, hA.empty i n op unit fam hx] using
            ih' unit (by simp [DagNode.children]) h
        · subst hk1
          intro w hw
          simp only [balancedCode_eq_balancedFold, List.range_one, List.map_singleton,
            List.balancedFold_singleton, id_eq] at hw
          simp only [List.all_eq_true, decide_eq_true_eq] at h
          exact h w hw
        · intro w hw
          rw [List.range_eq_range', ← dagBalancedRange,
            dagBalancedRange_split _ _ _ _ (by omega)] at hw
          simp only [Circuit.compCode, List.mem_map] at hw
          obtain ⟨u, hu, rfl⟩ := hw
          have hge := ih' op (by simp [DagNode.children]) h u hu
          obtain ⟨hopIn, hfam⟩ := hA.join i n op unit k fam hx (by omega)
          have subLen (lo len : ℕ) (hlen : 0 < len) (hlo : lo < k) :
              (dagBalancedRange n (D.code op) (D.code unit)
                (DagCodeFamily.member fam) lo len).2.length = (D.code op).2.length := by
            by_cases h1 : len = 1
            · rw [h1, dagBalancedRange_one]; exact hfam lo hlo
            · rw [dagBalancedRange, length_balancedCode_outputs _ _ _ (by simp; omega)]
          have hlen : (Circuit.appendCode n
              (dagBalancedRange n (D.code op) (D.code unit) (DagCodeFamily.member fam) 0 (k / 2))
              (dagBalancedRange n (D.code op) (D.code unit) (DagCodeFamily.member fam) (k / 2)
                (k - k / 2))).2.length = D.inputs op := by
            rw [length_appendCode_outputs, hopIn]
            rw [subLen 0 (k / 2) (by omega) (by omega),
              subLen (k / 2) (k - k / 2) (by omega) (by omega)]
          rw [compCodeWire, ite_eq_right (by rw [Nat.zero_add, hlen]; omega)]
          omega
      | propagate count =>
        intro w hw
        simp only [DagNode.eval, dagPropagateCode, List.mem_map, List.mem_range,
          DagNode.inputs] at hw ⊢
        obtain ⟨j, _, rfl⟩ := hw
        omega

end Dag

end Cslib.Circuits.Boolean
