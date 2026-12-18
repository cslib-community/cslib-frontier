/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagConsumer
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagRealizes
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup
import CslibFrontier.Computability.Circuit.Encoding.FamilyLookup
import CslibFrontier.Algorithms.Lean.Query.BinarySearch.FlatMap

/-!
# Certify DAG nodes whose output wires all come from gates

A positive cache entry rules out every input wire at a node's outputs. At a composition this
lets an input search skip the outputs of the certified subcircuit. A false entry makes no claim.
The soundness proof assumes topological order, bounds on raw wire indices, and the stated
arity agreements.

## Main results

* `Dag.consumerWire_eq_allWires` numbers flattened arguments before the designated outputs.
* `Dag.allGates_spec` proves the soundness of the cached gate test.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit Cslib.Algorithms.Lean

/-- The number of inputs of a DAG node, with zero for missing nodes. -/
def Dag.inputs {W S F : Type*} (D : Dag W S F) (i : ℕ) : ℕ :=
  (D.nodes[i]?.map DagNode.inputs).getD 0

theorem Dag.inputs_of_getElem? {W S F : Type*} (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) : D.inputs i = x.inputs := by
  rw [inputs, h]
  rfl

/-- Locate the block containing position `x` among `k` blocks with prefix sums `S`. -/
def dagLocate (S : ℕ → ℕ) (k x : ℕ) : ℕ :=
  lowerBound (fun j => decide (S (j + 1) ≤ x)) 0 (k - 1)

/-- The prefix interval containing an in-range entry. -/
theorem Dag.dagLocate_prefix {q : List (Op × List ℕ) × List ℕ → ℕ}
    {B : ℕ → List (Op × List ℕ) × List ℕ} {k x : ℕ} (hx : x < dagPrefix q B k) :
    dagLocate (dagPrefix q B) k x < k ∧ dagPrefix q B (dagLocate (dagPrefix q B) k x) ≤ x ∧
      x < dagPrefix q B (dagLocate (dagPrefix q B) k x + 1) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h, dagPrefix] at hx
  obtain ⟨_, hj, hl, hr⟩ := lowerBound_bracket (fun t => dagPrefix q B t ≤ x)
    (Nat.zero_le (k - 1)) (by simp [dagPrefix]) (by simpa [Nat.sub_add_cancel hk] using hx)
  exact ⟨Nat.lt_of_le_pred hk hj, hl, lt_of_not_ge hr⟩

/-- Select an output by subtracting its block prefix and shifting its gate references. -/
theorem familyOutput (n : ℕ) (B : ℕ → List (Op × List ℕ) × List ℕ) {k i j : ℕ}
    (hj : j < k) (hlo : dagPrefix (·.2.length) B j ≤ i)
    (hhi : i < dagPrefix (·.2.length) B (j + 1)) :
    (Circuit.appendCodes n ((List.range k).map B)).2[i]? =
      ((B j).2[i - dagPrefix (·.2.length) B j]?).map
        (shiftCodeWire n (dagPrefix (·.1.length) B j)) := by
  have hmem : ((List.range k).map B)[j]'(by simpa using hj) = B j := by simp
  simpa only [hmem, dagPrefix] using!
    (getElem?_appendCodes_snd n (isCodePrefix_range B k Prod.fst)
      (isCodePrefix_range B k Prod.snd) i).1 j (by simpa using hj) hlo hhi

/-! ### Flat argument wires and previous-index specification -/

/-- All gate argument wires of a raw code, in gate-by-gate operand order. -/
def argWires (cd : List (Op × List ℕ) × List ℕ) : List ℕ :=
  cd.1.flatMap Prod.snd

@[simp] theorem length_argWires (cd : List (Op × List ℕ) × List ℕ) :
    (argWires cd).length = dagArity cd.1 := by
  simp [argWires, dagArity, List.length_flatMap]

@[simp] theorem argWires_nil_fst (outs : List ℕ) : argWires ([], outs) = [] := rfl

@[simp] theorem argWires_cons_fst (x : Op × List ℕ) (xs : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (x :: xs, outs) = x.2 ++ argWires (xs, outs) := rfl

theorem argWires_append_fst (l₁ l₂ : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (l₁ ++ l₂, outs) = argWires (l₁, []) ++ argWires (l₂, []) := by
  simp [argWires, List.flatMap_append]

theorem argWires_map_dagRelabel (f : ℕ → ℕ) (l : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (l.map (dagRelabel f), outs) = (argWires (l, [])).map f := by
  simp [argWires, dagRelabel, List.flatMap_map, List.map_flatMap]

theorem argWires_compCode (n : ℕ) (d c : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.compCode n d c) = argWires c ++ (argWires d).map (compCodeWire n c) := by
  simp only [Circuit.compCode, argWires, List.flatMap_append, List.flatMap_map, List.map_flatMap]

theorem argWires_appendCode (n : ℕ) (c d : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.appendCode n c d) =
      argWires c ++ (argWires d).map (shiftCodeWire n c.1.length) := by
  simp only [Circuit.appendCode, argWires, List.flatMap_append, List.flatMap_map, List.map_flatMap]

theorem argWires_dagParallelCode (n p : ℕ) (a b : List (Op × List ℕ) × List ℕ) :
    argWires (parallelCode n p a b) =
      (argWires a).map (dagParLeft n p) ++
        (argWires b).map (shiftCodeWire (n + p) a.1.length ∘ dagParRight n p) := by
  rw [dagParallelCode_eq, argWires_appendCode, argWires_map_dagRelabel, argWires_map_dagRelabel,
    List.length_map, List.map_map]
  rfl

theorem argWires_replicateCode (n k : ℕ) (c : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.replicateCode n k c) =
      (List.range k).flatMap fun q => (argWires c).map (replicateWire n c.1.length k q) := by
  simp only [Circuit.replicateCode, argWires, List.flatMap_assoc, List.flatMap_map,
    List.map_flatMap]

private theorem argWires_dagPropagateGates (count processed : ℕ) :
    argWires (dagPropagateGates count processed, []) =
      (List.range processed).flatMap fun j =>
        [count + j, 2 * count + 2 * j, j, 2 * count + 2 * j + 1] := by
  induction processed with
  | zero => rfl
  | succ m ih =>
    rw [dagPropagateGates, argWires_append_fst, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    rfl

theorem argWires_dagPropagateCode (count : ℕ) :
    argWires (dagPropagateCode count) =
      (List.range count).flatMap fun j =>
        [count + j, 2 * count + 2 * j, j, 2 * count + 2 * j + 1] :=
  argWires_dagPropagateGates count count

theorem argWires_appendCodes (n : ℕ) (k : ℕ) (B : ℕ → List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.appendCodes n ((List.range k).map B)) =
      (List.range k).flatMap fun t =>
        (argWires (B t)).map (shiftCodeWire n (dagPrefix (·.1.length) B t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton,
      Circuit.appendCodes_append_singleton,
      argWires_appendCode, ih, List.flatMap_append, List.flatMap_singleton]
    simp [List.length_flatMap, dagPrefix, Function.comp_def]

/-- The wire read by consumer `k` of node `i` is entry `k` of
`argWires (D.code i) ++ (D.code i).2`. -/
theorem Dag.consumerWire_eq_allWires {W S F : Type} [DagWireMap W] [DagSubstMap S]
    [DagCodeFamily F] [DagCodeFamilySums F] {D : Dag W S F} (hD : D.ChildrenEarlier) (i k : ℕ) :
    D.consumerWire i k = (argWires (D.code i) ++ (D.code i).2)[k]? := by
  rw [Dag.consumerWire_eq_slots hD, Dag.consumerAt_eq_slots hD, List.getElem?_append,
    List.getElem?_append, List.length_map, length_argSlots, ← dagArity, length_argWires]
  split_ifs with hk
  · change _ = (argWires ((D.code i).1, []))[k]?
    rw [argWires, getElem?_flatMap_args, List.getElem?_map]
    cases (argSlots (D.code i).1)[k]? <;> rfl
  · by_cases ho : k - dagArity (D.code i).1 < (D.code i).2.length
    · rw [List.getElem?_map, List.getElem?_range ho]
      rfl
    · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), Option.map_none,
        Option.bind_none, List.getElem?_eq_none (by omega)]

/-! ### Wire-range invariant for raw codes -/

/-- Every argument wire and every output wire of `cd` lies below `n + cd.1.length`. -/
def CodeBounded (n : ℕ) (cd : List (Op × List ℕ) × List ℕ) : Prop :=
  (∀ w ∈ argWires cd, w < n + cd.1.length) ∧ (∀ w ∈ cd.2, w < n + cd.1.length)

/-- Every typed `Circuit.code` has bounded wires. -/
theorem codeBounded_circuit {n m : ℕ} (C : Circuit signature n m) : CodeBounded n C.code := by
  constructor
  · intro w hw
    simp only [argWires, Circuit.code, Program.code_eq_ofFn_lines, List.mem_flatMap,
      List.mem_ofFn] at hw
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hw
    simp only [Line.code, List.mem_ofFn] at hg
    obtain ⟨a, rfl⟩ := hg
    have hlt := ((C.program.lines g).wires a).toNat_lt
    simp only [Circuit.code, Program.code_eq_ofFn_lines, List.length_ofFn]
    omega
  · intro w hw
    simp only [Circuit.code, List.mem_ofFn] at hw
    obtain ⟨o, rfl⟩ := hw
    simpa [Circuit.code, Program.code_eq_ofFn_lines] using (C.outputs o).toNat_lt

/-- Well-formedness of wire ranges and child input/output arities across a `Dag`. -/
def Dag.WiresBounded {W S F : Type} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    (D : Dag W S F) : Prop :=
  (∀ i : ℕ, CodeBounded (D.inputs i) (D.code i)) ∧
  (∀ (i : ℕ) n d c, D.nodes[i]? = some (DagNode.comp n d c) →
    D.inputs c = n ∧ D.inputs d = (D.code c).2.length) ∧
  (∀ (i : ℕ) n c d, D.nodes[i]? = some (DagNode.append n c d) →
    D.inputs c = n ∧ D.inputs d = n) ∧
  (∀ (i : ℕ) n k c, D.nodes[i]? = some (DagNode.replicate n k c) → D.inputs c = n) ∧
  (∀ (i : ℕ) n p a b, D.nodes[i]? = some (DagNode.parallel n p a b) →
    D.inputs a = n ∧ D.inputs b = p) ∧
  (∀ (i : ℕ) n op unit k fam, D.nodes[i]? = some (DagNode.balanced n op unit k fam) →
    D.inputs unit = n ∧ D.inputs op = (D.code op).2.length + (D.code op).2.length ∧
      (∀ t < k, CodeBounded n (DagCodeFamily.member fam t) ∧
        (DagCodeFamily.member fam t).2.length = (D.code op).2.length)) ∧
  (∀ (i : ℕ) n k fam, D.nodes[i]? = some (DagNode.pi n k fam) →
    ∀ t < k, CodeBounded n (DagCodeFamily.member fam t)) ∧
  (∀ (i : ℕ) n m ρ, D.nodes[i]? = some (DagNode.subst n m ρ) →
    ∀ o < m, ∀ p, DagSubstMap.subst ρ o = .inl p → p < n)

/-! ### Family preimage interface -/

/-- Preimage and output-kind queries on a `DagCodeFamily`, used by `pi` and `balanced` nodes. -/
class DagCodeFamilyPrev (F : Type) [DagCodeFamily F] where
  /-- Members `t < k` whose code can reference input wire `w < n` (in gates or outputs). -/
  inputMembers : F → ℕ → ℕ → ℕ → List ℕ
  /-- Every member `t < k` referencing input wire `w < n` in its outputs or gate arguments is
  listed. -/
  mem_inputMembers : ∀ (fam : F) (n k w t : ℕ), w < n → t < k →
    (w ∈ (DagCodeFamily.member fam t).2 ∨ w ∈ argWires (DagCodeFamily.member fam t)) →
    t ∈ inputMembers fam n k w
  /-- Whether every output wire of every member `t < k` is a gate wire (`≥ n`). -/
  outputsAllGates : F → ℕ → ℕ → Bool
  /-- Soundness of `outputsAllGates`. -/
  outputsAllGates_spec : ∀ (fam : F) (n k : ℕ), outputsAllGates fam n k = true →
    ∀ t < k, ∀ w ∈ (DagCodeFamily.member fam t).2, n ≤ w

/-! ### Cached all-gates table -/

namespace DagNode

variable {W S F : Type} [DagCodeFamily F] [DagCodeFamilyPrev F]

/-- Conservative test: whether every output wire of this node is a gate wire (`≥ inputs`). -/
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
  | .pi n k fam => DagCodeFamilyPrev.outputsAllGates fam n k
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

variable {W S F : Type} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyPrev F]

/-- Per-node Boolean table: `true` guarantees every output wire of node `i` is `≥ D.inputs i`. -/
def allGates (D : Dag W S F) : List Bool :=
  D.table DagNode.allGatesStep false

omit [DagWireMap W] [DagSubstMap S] in
theorem allGates_getD_eq_fold (D : Dag W S F) (i : ℕ) :
    D.allGates.getD i false = D.fold DagNode.allGatesStep false i :=
  D.getD_table DagNode.allGatesStep false i

/-- Soundness of `Dag.allGates`: if entry `i` is `true`, every output of node `i` is a gate wire. -/
theorem allGates_spec {D : Dag W S F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (i : ℕ)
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
      have ⟨_, hComp, hAppend, hRep, hPar, hBal, _⟩ := hB
      cases x with
      | leaf | gen => simpa [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] using h
      | comp n d c =>
        intro w hw
        simp only [DagNode.eval, Circuit.compCode, List.mem_map] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        simp only [DagNode.allGatesStep, Bool.or_eq_true] at h
        obtain ⟨hcn, hdIn⟩ := hComp i n d c hx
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
        intro w hw
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨hcn, hdn⟩ := hAppend i n c d hx
        simp only [DagNode.eval, Circuit.appendCode, List.mem_append, List.mem_map,
          DagNode.inputs] at hw ⊢
        rcases hw with hw | ⟨u, hu, rfl⟩
        · exact hcn ▸ ih' c (by simp [DagNode.children]) h.1 w hw
        · have := hdn ▸ ih' d (by simp [DagNode.children]) h.2 u hu
          simp [shiftCodeWire, show ¬ u < n by omega]; omega
      | replicate n k c =>
        intro w hw
        have hcn := hRep i n k c hx
        simp only [DagNode.eval, Circuit.replicateCode, List.mem_flatMap, List.mem_range,
          List.mem_map, DagNode.inputs] at hw ⊢
        obtain ⟨q, hq, u, hu, rfl⟩ := hw
        have := hcn ▸ ih' c (by simp [DagNode.children]) h u hu
        simp [replicateWire, show ¬ u < n by omega]; omega
      | parallel n p a b =>
        intro w hw
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨han, hbp⟩ := hPar i n p a b hx
        simp only [DagNode.eval, dagParallelCode_eq, Circuit.appendCode, List.mem_append,
          List.mem_map, DagNode.inputs] at hw ⊢
        rcases hw with ⟨u, hu, rfl⟩ | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
        · have := han ▸ ih' a (by simp [DagNode.children]) h.1 u hu
          simp [dagParLeft, show ¬ u < n by omega]
        · have := hbp ▸ ih' b (by simp [DagNode.children]) h.2 v hv
          simp [dagParRight, shiftCodeWire, show ¬ v < p by omega]; omega
      | wire | subst =>
        simp only [DagNode.allGatesStep, beq_iff_eq] at h
        subst h
        simp [DagNode.eval]
      | pi n k fam =>
        intro w hw
        simp only [DagNode.eval, DagNode.inputs] at hw ⊢
        rw [List.mem_iff_getElem?] at hw
        obtain ⟨o, ho⟩ := hw
        by_cases hlt : o < dagPrefix (·.2.length) (DagCodeFamily.member fam) k
        · obtain ⟨ht, hlo, hhi⟩ := dagLocate_prefix hlt
          rw [familyOutput n _ ht hlo hhi] at ho
          simp only [Option.map_eq_some_iff] at ho
          obtain ⟨u, hu, rfl⟩ := ho
          have hge := DagCodeFamilyPrev.outputsAllGates_spec fam n k h _ ht u
            (List.mem_of_getElem? hu)
          simp [shiftCodeWire, show ¬ u < n by omega]; omega
        · rw [List.getElem?_eq_none (by
            simpa [List.length_flatMap, dagPrefix, Function.comp_def] using (not_lt.1 hlt))] at ho
          cases ho
      | balanced n op unit k fam =>
        simp only [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] at h ⊢
        obtain ⟨hunitIn, hopIn, hfam⟩ := hBal i n op unit k fam hx
        split_ifs at h with hk0 hk1
        · subst hk0
          simpa [balancedCode_eq_balancedFold, hunitIn] using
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
          have subLen (lo len : ℕ) (hlen : 0 < len) (hlo : lo < k) :
              (dagBalancedRange n (D.code op) (D.code unit)
                (DagCodeFamily.member fam) lo len).2.length = (D.code op).2.length := by
            by_cases h1 : len = 1
            · rw [h1, dagBalancedRange_one]; exact (hfam lo hlo).2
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
