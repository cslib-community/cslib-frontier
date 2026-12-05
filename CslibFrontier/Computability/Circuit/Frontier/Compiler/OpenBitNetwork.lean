/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Network
import CslibFrontier.Computability.Circuit.Frontier.Compiler
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Constraint
import Mathlib.Algebra.BigOperators.Pi

/-!
# A Boolean circuit as an open bit tensor network

The constraint graph of a circuit checks its unique trace. Place each input wire at the vertex
reading it. For an unread input, supply a vertex with constant table one. The resulting network
has a fixed graph for every input, and its contraction is the indicator of the circuit's output
over any commutative semiring.

* `Compiler.exists_trivalent_openBitNetwork` bounds the network volume for a circuit with
  fan-in at most two. Trivalency counts both internal and exterior wires.
* `Compiler.openGraphNetwork` exposes every input and output; its contraction is the
  graph indicator and its joint product is the indicator of the unique trace.
-/

namespace Cslib.Circuits.Frontier.Compiler

open Set

variable {σ : Signature} {n m : ℕ}

section InputSite

variable (c : Circuit σ n m)

private noncomputable abbrev inputSite (i : Fin n) : Vertex c ⊕ Fin n :=
  (site c i).elim (.inr i) Sum.inl

private theorem inputSite_inl {i : Fin n} {v : Vertex c} :
    inputSite c i = .inl v ↔ site c i = some v := by
  cases h : site c i <;> simp [inputSite, h]

end InputSite

section Acceptance

variable (c : Circuit σ n 1) (I : Interpretation σ Bool)
  (R : Type*) [CommSemiring R]

open Classical in
private noncomputable def openNetwork : OpenBitNetwork R (Fin n) (Vertex c ⊕ Fin n) (Edge c) where
  src e := .inl (src e)
  tgt e := .inl (tgt e)
  site := inputSite c
  tensor v α x := match v with
    | .inl v => ((network c I fun _ => {true}).toTensorNetwork R x).tensor v α
    | .inr _ => 1
  tensor_congr v α β h := by
    funext x
    cases v with
    | inl v =>
      exact TensorNetwork.tensor_congr _ _ _ _ fun e he => h e (he.imp (congrArg _) (congrArg _))
    | inr i => rfl
  exterior_congr v α x y h := by
    cases v with
    | inr i => rfl
    | inl v =>
      let N := network c I fun _ => {true}
      change (if N.Constraint v x α then (1 : R) else 0) = (if N.Constraint v y α then 1 else 0)
      have hxy : ∀ i, N.site i = some v → x i = y i := fun i hi => h i ((inputSite_inl c).2 hi)
      exact if_congr ⟨N.constraint_congr v x y α α hxy (fun _ _ => rfl),
        N.constraint_congr v y x α α (fun i hi => (hxy i hi).symm) (fun _ _ => rfl)⟩ rfl rfl

private theorem openNetwork_trivalent (hfan : c.FanInAtMost 2) : (openNetwork c I R).Trivalent := by
  classical
  intro v
  let N := openNetwork c I R
  have hd : Disjoint {e | N.src e = v} {e | N.tgt e = v} :=
    Set.disjoint_left.2 fun e hs ht => loopless (c := c) e (Sum.inl.inj (hs.trans ht.symm))
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  change (N.incidenceSet v).ncard + {i | inputSite c i = v}.ncard ≤ 3
  cases v with
  | inr i =>
    have he : N.incidenceSet (.inr i) = ∅ := by
      ext e
      simp [Multigraph.mem_incidenceSet, N, openNetwork]
    have hi : {j | inputSite c j = .inr i} ⊆ {i} := by
      intro j hj
      change inputSite c j = .inr i at hj
      cases h : site c j with
      | none => simpa [inputSite, h] using hj
      | some v => simp [inputSite, h] at hj
    rw [he, Set.ncard_empty, zero_add]
    exact (Set.ncard_le_ncard hi).trans (by simp)
  | inl v =>
    let G := network c I fun _ => {true}
    have he : N.incidenceSet (.inl v) = (graph c).incidenceSet v := by
      ext e
      simp [Multigraph.mem_incidenceSet, N, openNetwork]
    have hi : {i | inputSite c i = .inl v} = G.readAt v := Set.ext fun _ => inputSite_inl c
    rw [he, hi]
    rcases (G.readAt v).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [he, Set.ncard_empty, add_zero]
      exact maxDegreeLE (by decide) hfan v
    · have ha := ncard_incidenceSet_site_le_one (c := c) (i := i) (v := v) hi
      have hb : (G.readAt v).ncard ≤ 1 := ncard_readAt_le I (fun _ => {true}) v
      lia

private noncomputable local instance : Fintype (Vertex c) := Fintype.ofFinite _
private noncomputable local instance : Fintype (Edge c) := Fintype.ofFinite _
private noncomputable local instance : DecidableEq (Edge c) := Classical.decEq _

private theorem openNetwork_contraction (x : Fin n → Bool) :
    (openNetwork c I R).contraction x = if c.eval I x 0 then 1 else 0 := by
  classical
  let N := network c I fun _ => {true}
  calc _ = (N.toTensorNetwork R x).contraction := by
         simp [TensorNetwork.contraction, openNetwork, Fintype.prod_sum_type, N]
       _ = _ := by
         rw [Network.contraction_toTensorNetwork]
         have h : {α | N.Satisfies x α} =
             if c.eval I x 0 then {fun e => c.program.trace I x e.signal.val} else ∅ := by
           ext α
           cases hb : c.eval I x 0 <;>
             simp [N, satisfies_iff, Subsingleton.elim (α := Fin 1) _ 0, hb]
         rw [h]
         cases c.eval I x 0 <;> simp

/-- A circuit with `n` input bits, one output and fan-in at most two computes the contraction
of a trivalent open bit network over any commutative semiring. Its volume counts all exterior
bits, internal edges and vertices. Circuit size counts operation gates. -/
public theorem exists_trivalent_openBitNetwork (hfan : c.FanInAtMost 2) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin n) V E), N.Trivalent ∧ N.volume ≤ 2 * n + 8 * c.size + 5 ∧
        ∀ x, N.contraction x = if c.eval I x 0 then 1 else 0 := by
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, openNetwork c I R,
    openNetwork_trivalent c I R hfan, ?_, openNetwork_contraction c I R⟩
  rw [OpenBitNetwork.volume, Nat.card_sum, Nat.card_fin]
  have hv := card_vertex_le hfan
  have he := card_edge_le hfan
  have hg := c.innerSize_le_size
  lia

end Acceptance

section GraphTensor

variable (c : Circuit σ n m) (I : Interpretation σ Bool) (R : Type*) [CommSemiring R]

private noncomputable def graphSite : Fin n ⊕ Fin m → Vertex c ⊕ Fin n
  | .inl i => inputSite c i
  | .inr o => .inl (.output o)

private theorem graphSite_injective : Function.Injective (graphSite c) := by
  rintro (i | o) (j | p) h
  · change inputSite c i = inputSite c j at h
    cases hi : site c i with
    | none =>
      cases hj : site c j with
      | none => exact congrArg Sum.inl (by simpa [inputSite, hi, hj] using h)
      | some v => simp [inputSite, hi, hj] at h
    | some v =>
      have hj : site c j = some v := (inputSite_inl c).mp
        (h.symm.trans ((inputSite_inl c).mpr hi))
      obtain ⟨_, hv⟩ := site_eq_some hi
      obtain ⟨_, hv'⟩ := site_eq_some hj
      exact congrArg Sum.inl
        (Wire.input.inj (congrArg Subtype.val (Vertex.signal.inj (hv.symm.trans hv'))))
  · obtain ⟨_, h⟩ := site_eq_some ((inputSite_inl c).mp h)
    cases h
  · obtain ⟨_, h⟩ := site_eq_some ((inputSite_inl c).mp h.symm)
    cases h
  · exact congrArg Sum.inr (Vertex.output.inj (Sum.inl.inj h))

open Classical in
/-- The graph tensor of a Boolean circuit, with each input and output exposed as a separate bit.
The existing constraint compiler supplies the fan-out chains, gate tables and unique trace.
At an output, the accepting set is the singleton containing its exterior bit. -/
public noncomputable def openGraphNetwork :
    OpenBitNetwork R (Fin n ⊕ Fin m) (Vertex c ⊕ Fin n) (Edge c) where
  src e := .inl (src e)
  tgt e := .inl (tgt e)
  site := graphSite c
  tensor v α z := match v with
    | .inl v =>
      ((network c I fun o => {z (.inr o)}).toTensorNetwork R
        (fun i => z (.inl i))).tensor v α
    | .inr _ => 1
  tensor_congr v α β h := by
    funext z
    cases v with
    | inl v =>
      exact TensorNetwork.tensor_congr _ _ _ _ fun e he =>
        h e (he.imp (congrArg _) (congrArg _))
    | inr i => rfl
  exterior_congr v α x y h := by
    cases v with
    | inr i => rfl
    | inl v =>
      let N := network c I fun o => {x (.inr o)}
      let M := network c I fun o => {y (.inr o)}
      have hxy : ∀ i, N.site i = some v → x (.inl i) = y (.inl i) :=
        fun i hi => h (.inl i) ((inputSite_inl c).mpr hi)
      have h₁ : N.Constraint v (fun i => x (.inl i)) α ↔
          N.Constraint v (fun i => y (.inl i)) α :=
        ⟨N.constraint_congr v _ _ α α hxy (fun _ _ => rfl),
          N.constraint_congr v _ _ α α (fun i hi => (hxy i hi).symm)
            (fun _ _ => rfl)⟩
      have h₂ : N.Constraint v (fun i => y (.inl i)) α ↔
          M.Constraint v (fun i => y (.inl i)) α := by
        cases v with
        | signal w => rfl
        | junction j => rfl
        | output o =>
          change α (outEdge c o) ∈ ({x (.inr o)} : Set Bool) ↔
            α (outEdge c o) ∈ ({y (.inr o)} : Set Bool)
          rw [h (.inr o) rfl]
      change (if N.Constraint v (fun i => x (.inl i)) α then (1 : R) else 0) =
        (if M.Constraint v (fun i => y (.inl i)) α then 1 else 0)
      exact if_congr (h₁.trans h₂) rfl rfl

private theorem incidenceSet_openGraphNetwork_inl (v : Vertex c) :
    (openGraphNetwork c I R).incidenceSet (.inl v) = (graph c).incidenceSet v := by
  ext e
  simp [Multigraph.mem_incidenceSet, openGraphNetwork]

private theorem incidenceSet_openGraphNetwork_inr (i : Fin n) :
    (openGraphNetwork c I R).incidenceSet (.inr i) = ∅ := by
  ext e
  simp [Multigraph.mem_incidenceSet, openGraphNetwork]

private theorem incidenceSet_graphSite_le_one (i : Fin n ⊕ Fin m) :
    ((openGraphNetwork c I R).incidenceSet (graphSite c i)).ncard ≤ 1 := by
  cases i with
  | inl i =>
    cases h : site c i with
    | none =>
      simp [graphSite, inputSite, h, incidenceSet_openGraphNetwork_inr]
    | some v =>
      simpa [graphSite, inputSite, h, incidenceSet_openGraphNetwork_inl] using
        ncard_incidenceSet_site_le_one h
  | inr o =>
    change ((openGraphNetwork c I R).incidenceSet (.inl (.output o))).ncard ≤ 1
    rw [incidenceSet_openGraphNetwork_inl]
    refine (Set.ncard_le_ncard (t := {outEdge c o}) (fun e he => ?_)).trans (by simp)
    rw [Set.mem_singleton_iff]
    rcases he with he | he
    · rcases e with ⟨_, ⟨_ | _, _⟩⟩ | j <;> cases he
    · exact eq_outEdge_of_tgt_eq_output he

/-- A full graph tensor for a fan-in-two circuit is trivalent, including the input and output
ports. Output vertices now compare their internal and exterior bits. -/
public theorem openGraphNetwork_trivalent (hfan : c.FanInAtMost 2) :
    (openGraphNetwork c I R).Trivalent := by
  classical
  intro v
  let N := openGraphNetwork c I R
  have hd : Disjoint {e | N.src e = v} {e | N.tgt e = v} :=
    Set.disjoint_left.2 fun e hs ht => loopless (c := c) e
      (Sum.inl.inj (hs.trans ht.symm))
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  change (N.incidenceSet v).ncard + {i | graphSite c i = v}.ncard ≤ 3
  rcases ({i | graphSite c i = v} : Set (Fin n ⊕ Fin m)).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, Set.ncard_empty, add_zero]
    cases v with
    | inl v =>
      rw [show N.incidenceSet (.inl v) = _ from incidenceSet_openGraphNetwork_inl c I R v]
      exact maxDegreeLE (by decide) hfan v
    | inr i => simp [N, incidenceSet_openGraphNetwork_inr]
  · change graphSite c i = v at hi
    subst v
    have h₁ := incidenceSet_graphSite_le_one c I R i
    have h₂ : {j | graphSite c j = graphSite c i}.ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr
        fun j hj j' hj' => graphSite_injective c (hj.trans hj'.symm)
    change (N.incidenceSet (graphSite c i)).ncard ≤ 1 at h₁
    omega

/-- The joint product of all local tensors is the indicator of the unique circuit trace
and its corresponding outputs, before any internal wire is summed out. -/
public theorem openGraphNetwork_weight [Fintype (Vertex c)] (z : (Fin n ⊕ Fin m) → Bool)
    (α : Edge c → Bool) :
    (∏ v, (openGraphNetwork c I R).tensor v α z) =
      if (∀ o, c.eval I (fun i => z (.inl i)) o = z (.inr o)) ∧
        α = (fun e => c.program.trace I (fun i => z (.inl i)) e.signal.val)
      then 1 else 0 := by
  classical
  let N := network c I fun o => {z (.inr o)}
  rw [Fintype.prod_sum_type]
  simp only [openGraphNetwork, Finset.prod_const_one, mul_one, Network.toTensorNetwork,
    Fintype.prod_boole]
  congr 1
  simpa only [Set.mem_singleton_iff] using
    (satisfies_iff (c := c) (I := I) (Acc := fun o => {z (.inr o)})
      (x := fun i => z (.inl i)) (α := α))

/-- Summing the internal wires gives the graph indicator of circuit evaluation, not merely
the support of that indicator. This holds over every commutative semiring. -/
public theorem openGraphNetwork_contraction [Fintype (Vertex c)] [Fintype (Edge c)]
    [DecidableEq (Edge c)] (z : (Fin n ⊕ Fin m) → Bool) :
    (openGraphNetwork c I R).contraction z =
      if ∀ o, c.eval I (fun i => z (.inl i)) o = z (.inr o) then 1 else 0 := by
  classical
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply,
    openGraphNetwork_weight]
  by_cases h : ∀ o, c.eval I (fun i => z (.inl i)) o = z (.inr o)
  · simp [h, Finset.sum_ite_eq']
  · simp [h]

/-- The graph network charges at most two vertices/wires per input, eight per circuit line,
and six per output. All original output coordinates, including repeated ones, remain visible. -/
public theorem openGraphNetwork_volume_le (hfan : c.FanInAtMost 2) :
    (openGraphNetwork c I R).volume ≤ 2 * n + 8 * c.size + 6 * m := by
  rw [OpenBitNetwork.volume, Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  have hv := card_vertex_le hfan
  have he := card_edge_le hfan
  have hg := c.innerSize_le_size
  omega

end GraphTensor

end Cslib.Circuits.Frontier.Compiler
