/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Complexity.Problems.CircuitValue
import CslibFrontier.Computability.Complexity.Problems.STCON.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Data.Nat.Size

/-!
# Borodin's converse simulation `NL ⊆ NC²` and logspace-uniform `NC ⊆ P`

Complements `CslibFrontier.Computability.Circuit.Boolean.UniformNC` (Borodin's depth-to-space
simulation `LogspaceUniformNC_one_subset_L`, `LogspaceUniformNC_subset_DSPACE_log2_pow`, and
`LogspaceUniformNCAll ⊂ DSPACE id ⊆ PSPACE`) with a direct fan-in-2 De Morgan matrix-squaring proof
that every logspace recognizer lies in `LogspaceUniformNC 2`, the nonuniform containment
`NL ⊆ NC²`, and the polynomial-time upper bound `LogspaceUniformNC ⊆ P` [Borodin1977]
[AroraBarak09] [Vollmer1999].

Whereas `Cslib.Complexity.NL_subset_logspaceUniformNC_two` (in
`CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit`) routes `NL ⊆ LogspaceUniformNC 2`
through unbounded fan-in `LogspaceUniformAC 1` and fan-in reduction,
`Cslib.Circuits.Boolean.mem_LogspaceUniformNC_two_of_recognizesInSpace` constructs the fan-in-2 De
Morgan circuit family directly via `MatrixSquaring.reachCircuit` and assumes only
`Turing.MultiTapeNTM.RecognizesInSpace` (no halting-on-all-branches requirement). Each transition
`(u, v)` of the compact configuration graph with sink (`STCON.configurationInstance`)
reads at most one input bit `q = queryIndex B u`, so it is realized by a single depth-1 De Morgan
gate (`configBaseGate`). Instantiating `MatrixSquaring.reachCircuit` on
`V n = vertexBound (radix D n) + 1 = poly(n)` vertices yields polynomial-size,
`O((⌊log₂ n⌋ + 1)²)`-depth circuits whose serialization `1^n ↦ ⟨n, C n⟩` is emitted in
deterministic logarithmic space via `MatrixSquaring.computableInLogSpace_encCircuit`.

Together with `CslibFrontier.Computability.Circuit.Boolean.UniformNC` and
`CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit`, these establish the canonical
Borodin chain on native binary multi-tape Turing machines (`encBits`) and fan-in-2 De Morgan
circuits:

`LogspaceUniformNC 1 ⊆ L ⊆ NL ⊆ LogspaceUniformNC 2 ⊆ … ⊆ LogspaceUniformNCAll ⊆ P ∩ PolyL`
and `LogspaceUniformNCAll ⊊ DSPACE id ⊆ PSPACE`.

## Main results

* `Cslib.Circuits.Boolean.mem_LogspaceUniformNC_two_of_recognizesInSpace`: any language recognized
  by a `MultiTapeNTM` within logarithmic space (halting branches not required) lies in
  `LogspaceUniformNC 2`, proved directly by fan-in-2 matrix squaring.
* `Cslib.Circuits.Boolean.NL_subset_NC_two`: **`NL ⊆ NC²`** (nonuniform).
* `Cslib.Circuits.Boolean.mem_P_of_isLogspaceUniform`: any language decided by a logspace-uniform
  family of single-output De Morgan circuits lies in `P`.
* `Cslib.Circuits.Boolean.LogspaceUniformNC_subset_P`: **logspace-uniform `NCⁱ ⊆ P`** for every `i`.
* `Cslib.Circuits.Boolean.LogspaceUniformNCAll_subset_P`: **logspace-uniform `NC ⊆ P`**.

## References

* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Boolean.MatrixSquaring Cslib.Complexity
  Cslib.Complexity.CircuitValue Cslib.Complexity.STCON
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  _root_.Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Configuration-graph matrix-squaring circuit family -/

section ConfigCircuit

variable {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) (c : ℕ)

/-- Number of vertices `vertexBound (radix D n) + 1` in the compact configuration graph with sink
for inputs of length `n`. -/
private noncomputable def configVerts (n : ℕ) : ℕ :=
  vertexBound (k := k) (radix (radixExponent State c) n) + 1

/-- Depth-1 De Morgan gate computing the single-step adjacency `sinkAdj` from compact vertex `u`
to `v` on inputs of length `n`, reading at most the single input wire `queryIndex B u`. -/
private noncomputable def configBaseGate (n u v : ℕ) : Op × List ℕ :=
  let B := radix (radixExponent State c) n
  if v < vertexBound (k := k) B then
    let q := queryIndex (k := k) B u
    if q < n then
      let e0 := edgeWithSymbol ntm B n u v (some false)
      let e1 := edgeWithSymbol ntm B n u v (some true)
      if e0 then
        if e1 then (.const true, []) else (.not, [q])
      else
        if e1 then (.or, [q, q]) else (.const false, [])
    else
      (.const (edgeWithSymbol ntm B n u v none), [])
  else
    (.const (bad (k := k) (State := State) B n u), [])

private theorem baseGateWf_configBaseGate (n : ℕ) :
    BaseGateWf n (configVerts (k := k) (State := State) c n) (configBaseGate ntm c n) := by
  intro u _ v _
  dsimp only [configBaseGate]
  split_ifs with hv hq he0 he1 he1'
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun w hw => by simp only [List.mem_singleton] at hw; exact hw ▸ hq⟩
  · exact ⟨rfl, fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact hq⟩
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun _ h => by cases h⟩

private theorem baseGateEval_configBaseGate {n : ℕ} (x : BitString n) (u v : ℕ) :
    baseGateEval x (configBaseGate ntm c n u v) =
      sinkAdj ntm (radixExponent State c) (List.ofFn x) u v := by
  dsimp only [configBaseGate, sinkAdj]
  rw [List.length_ofFn]
  set B := radix (radixExponent State c) n
  by_cases hv : v < vertexBound (k := k) B
  · rw [ite_eq_left hv, ite_eq_left hv]
    set q := queryIndex (k := k) B u
    by_cases hq : q < n
    · rw [ite_eq_left hq]
      have hget : (List.ofFn x)[q]? = some (x ⟨q, hq⟩) := by
        simp only [List.getElem?_ofFn, hq, ↓reduceDIte]
      have hgetD : (List.ofFn x).getD q false = x ⟨q, hq⟩ := by
        rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      have hnot : baseGateEval x (Op.not, [q]) = !(x ⟨q, hq⟩) := by
        change (!((List.ofFn x).getD q false)) = !(x ⟨q, hq⟩)
        rw [hgetD]
      have hor : baseGateEval x (Op.or, [q, q]) = x ⟨q, hq⟩ := by
        change ((List.ofFn x).getD q false || (List.ofFn x).getD q false) = x ⟨q, hq⟩
        rw [hgetD, Bool.or_self]
      rw [hget]
      cases he0 : edgeWithSymbol ntm B n u v (some false) <;>
        cases he1 : edgeWithSymbol ntm B n u v (some true) <;>
        cases hxb : x ⟨q, hq⟩ <;>
        simp only [↓reduceIte, Bool.false_eq_true, hnot, hor, hxb, he0, he1, Bool.not_false,
          Bool.not_true] <;>
        rfl
    · rw [ite_eq_right hq, List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
      rfl
  · rw [ite_eq_right hv, ite_eq_right hv]
    rfl

/-- The matrix-squaring De Morgan circuit deciding reachability from `startID` to the sink vertex
in the compact configuration graph of `ntm` on inputs of length `n`. -/
private noncomputable def configCircuit (n : ℕ) : Circuit signature n 1 :=
  reachCircuit n (configVerts (k := k) (State := State) c n) (configBaseGate ntm c n)
    (baseGateWf_configBaseGate ntm c n)
    (startID ntm (radix (radixExponent State c) n))
    (vertexBound (k := k) (radix (radixExponent State c) n))
    ((startID_lt_vertexBound ntm c n).trans (Nat.lt_succ_self _))
    (Nat.lt_succ_self _)

private theorem eval_configCircuit_eq_true_iff {n : ℕ} (x : BitString n) :
    (configCircuit ntm c n).eval interpretation x 0 = true ↔
      configurationInstance ntm c (List.ofFn x) ∈ STCON := by
  refine (eval_reachCircuit_eq_true_iff _ _ _ _ _ _ _ _ x).trans ?_
  rw [mem_STCON]
  have hrel : (fun u v : Fin (configVerts (k := k) (State := State) c n) =>
      baseGateEval x (configBaseGate ntm c n u.val v.val) = true) =
      fun u v => sinkAdj ntm (radixExponent State c) (List.ofFn x) u.val v.val = true := by
    funext u v
    rw [baseGateEval_configBaseGate]
  rw [hrel]
  have hstcon : ∀ (w : List Bool) (hw : n = w.length),
      Relation.ReflTransGen
        (fun u v : Fin (configVerts (k := k) (State := State) c n) =>
          sinkAdj ntm (radixExponent State c) w u.val v.val = true)
        ⟨startID ntm (radix (radixExponent State c) n),
          (startID_lt_vertexBound ntm c n).trans (Nat.lt_succ_self _)⟩
        ⟨vertexBound (k := k) (radix (radixExponent State c) n), Nat.lt_succ_self _⟩ ↔
      Relation.ReflTransGen (configurationInstance ntm c w).Adj
        (configurationInstance ntm c w).s (configurationInstance ntm c w).t := by
    intro w hw
    subst hw
    rfl
  exact hstcon (List.ofFn x) (List.length_ofFn (f := x)).symm

private theorem depth_configCircuit_le :
    ∃ K : ℕ, ∀ n : ℕ, (configCircuit ntm c n).depth ≤ K * (Nat.log 2 n + 1) ^ 2 := by
  set E := radixExponent State c * Fintype.card (Register k)
  set M := 2 * E + 2
  refine ⟨M ^ 2 + M + 1, fun n => ?_⟩
  have hdepth : (configCircuit ntm c n).depth ≤
      1 + roundCount (configVerts (k := k) (State := State) c n) *
        (1 + roundCount (configVerts (k := k) (State := State) c n)) :=
    depth_reachCircuit_le _ _ _ _ _ _ _ _
  set L := Nat.log 2 n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hn2 : n + 2 ≤ 2 ^ (L + 1) := by
    have hlt : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
    rw [pow_succ']
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  have hV_eq : configVerts (k := k) (State := State) c n = (n + 2) ^ E + 1 := by
    simp only [configVerts, vertexBound, radix, ← pow_mul, E]
  have hV_lt : configVerts (k := k) (State := State) c n < 2 ^ (E * (L + 1) + 2) := by
    have hpow : (n + 2) ^ E ≤ 2 ^ (E * (L + 1)) := by
      calc (n + 2) ^ E ≤ (2 ^ (L + 1)) ^ E := Nat.pow_le_pow_left hn2 E
        _ = 2 ^ ((L + 1) * E) := (pow_mul 2 (L + 1) E).symm
        _ = 2 ^ (E * (L + 1)) := by rw [Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (E * (L + 1)) := Nat.one_le_two_pow
    have hpow4 : 2 ^ (E * (L + 1) + 2) = 4 * 2 ^ (E * (L + 1)) := by ring
    rw [hV_eq, hpow4]
    omega
  have hr_le : roundCount (configVerts (k := k) (State := State) c n) ≤ M * L := by
    have hsize : Nat.size (configVerts (k := k) (State := State) c n) ≤ E * (L + 1) + 2 :=
      Nat.size_le.mpr hV_lt
    dsimp only [roundCount, M]
    nlinarith
  have hmul : roundCount (configVerts (k := k) (State := State) c n) *
      (1 + roundCount (configVerts (k := k) (State := State) c n)) ≤ M * L * (1 + M * L) :=
    Nat.mul_le_mul hr_le (Nat.add_le_add_left hr_le 1)
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have h1_le_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL
  nlinarith

private theorem polynomiallyBounded_configNumGates :
    PolynomiallyBounded fun n => numGates (configVerts (k := k) (State := State) c n) := by
  let V : ℕ → ℕ := configVerts (k := k) (State := State) c
  have hV_poly : PolynomiallyBounded V := by
    have hV_eq : V = fun n => ((n + 2) ^ radixExponent State c) ^ Fintype.card (Register k) + 1 :=
      rfl
    rw [hV_eq]
    fun_prop
  have hdom : PolynomiallyBounded fun n => V n * V n + V n * (V n * V n * (4 * V n)) := by
    fun_prop
  refine hdom.mono_of_le fun n => ?_
  have hr : roundCount (V n) ≤ V n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hP : leafCount (V n) ≤ 2 * V n := leafCount_le_two_mul (Nat.succ_pos _)
  have hts : treeSize (V n) ≤ 4 * V n := by dsimp only [treeSize]; omega
  dsimp only [numGates, roundSize]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul hr (Nat.mul_le_mul_left (V n * V n) hts)) (V n * V n)

private theorem configBaseGate_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n u v : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => configBaseGate ntm c (n x) (u x) (v x))
      encIn encGate Bs := by
  have hB := radix_budget (radixExponent State c) hn
  have hVB := vertexBound_budget (k := k) hB
  have hq := queryIndex_budget (k := k) hB hu
  have he0 := edgeWithSymbol_budget ntm hB hn hu hv
    (budget_const (encB := encOption encBool) (some false))
  have he1 := edgeWithSymbol_budget ntm hB hn hu hv
    (budget_const (encB := encOption encBool) (some true))
  have heNone := edgeWithSymbol_budget ntm hB hn hu hv
    (budget_const (encB := encOption encBool) none)
  have hbad := bad_budget (k := k) (State := State) hB hn hu
  have hconst_of (hb : α → Bool) (hhb : ComputableInSpace hb encIn encBool Bs) :
      ComputableInSpace (fun x => (Op.const (hb x), ([] : List ℕ))) encIn encGate Bs :=
    budget_prod (budget_finite (encC := encOp) Op.const hhb)
      (budget_const (encB := encList encNat) [])
  have hnot_q : ComputableInSpace (fun x =>
      (Op.not, [queryIndex (k := k) (radix (radixExponent State c) (n x)) (u x)]))
      encIn encGate Bs :=
    budget_prod (budget_const (encB := encOp) Op.not) (budget_cons hq (budget_const []))
  have hor_q := binaryGate_inSpace .or hq hq
  have hinner := budget_ite he0
    (budget_ite he1 (budget_const (encB := encGate) (Op.const true, [])) hnot_q)
    (budget_ite he1 hor_q (budget_const (encB := encGate) (Op.const false, [])))
  have hv_lt := budget_ite (budget_natLt hq hn) hinner (hconst_of _ heNone)
  simpa only [configBaseGate, decide_eq_true_eq] using
    budget_ite (budget_natLt hv hVB) hv_lt (hconst_of _ hbad)

private theorem computableInLogSpace_configCircuit :
    Circuit.IsLogspaceUniform encOp (configCircuit ntm c) := by
  have hni := snd' <| (ComputableInSpace.fst encNat3 encBool).weaken (S₁ := fun p => wBudget p.1)
    (.of_le_linear 2 0 fun p => by
      simp only [length_encProd, encBool_apply, List.length_singleton, wBudget]
      omega)
  have hn := fst' hni
  have hi := snd' hni
  have hB := radix_budget (radixExponent State c) hn
  have hVB := vertexBound_budget (k := k) hB
  have hV := budget_natAdd hVB (budget_const 1)
  have hnumG := numGates_inSpace hV
  have hgCode := gateCode_inSpace hn hV hi
    (configBaseGate_inSpace ntm c hn (budget_natDiv hi hV) (budget_natMod hi hV))
  have houtW := matWire_inSpace hn hV (roundCount_inSpace hV) (startID_budget ntm hB) hVB
  refine computableInLogSpace_encCircuit (configCircuit ntm c)
    (fun n => numGates (configVerts (k := k) (State := State) c n))
    (fun n i => gateCode n (configVerts (k := k) (State := State) c n) (configBaseGate ntm c n) i)
    (fun n => matWire n (configVerts (k := k) (State := State) c n)
      (roundCount (configVerts (k := k) (State := State) c n))
      (startID ntm (radix (radixExponent State c) n))
      (vertexBound (k := k) (radix (radixExponent State c) n)))
    (fun n => code_reachCircuit n _ _ _ _ _ _ _)
    (polynomiallyBounded_configNumGates (k := k) (State := State) c)
    hnumG hgCode houtW

end ConfigCircuit

/-! ### Direct matrix-squaring simulation for logspace recognizers and `NL ⊆ NC²` -/

/-- **Logspace recognizers lie in logspace-uniform `NC²`**: any language over `Bool` recognized by
a native nondeterministic multi-tape Turing machine within space `c * (Nat.log2 n + 1)` (halting
branches not required) is decided by a logspace-uniform family of polynomial-size,
`O((⌊log₂ n⌋ + 1)²)`-depth De Morgan circuits, constructed directly via fan-in-2 matrix squaring
[Borodin1977] [AroraBarak09] [Vollmer1999]. -/
theorem mem_LogspaceUniformNC_two_of_recognizesInSpace {k : ℕ} {State : Type} [Finite State]
    {ntm : MultiTapeNTM k Bool State} {A : Language Bool} {c : ℕ}
    (h : ntm.RecognizesInSpace encBits A fun a => c * (Nat.log2 (encBits a).length + 1)) :
    A ∈ LogspaceUniformNC 2 := by
  classical
  let := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := depth_configCircuit_le ntm c
  refine ⟨configCircuit ntm c, computableInLogSpace_configCircuit ntm c, K,
    fun n => ⟨fun x => ?_, hK n⟩⟩
  funext j
  fin_cases j
  change (configCircuit ntm c n).eval interpretation x 0 = A.slice n x
  rw [Bool.eq_iff_iff, eval_configCircuit_eq_true_iff, Language.slice_eq_true_iff]
  have hw : ntm.RunsInSpace (List.ofFn x) (c * (Nat.log2 (List.ofFn x).length + 1)) := (h _).1
  exact (configurationInstance_mem_iff ntm c hw).trans (h (List.ofFn x)).2.symm

/-- **`NL ⊆ NC²`**: nondeterministic logarithmic space is contained in nonuniform `NC²`
[Borodin1977] [AroraBarak09] [Vollmer1999]. -/
theorem NL_subset_NC_two : NL encBits ⊆ NC 2 := by
  rintro A ⟨k, State, _, ntm, c, h⟩
  exact LogspaceUniformDepthClass.subset_depthClass
    (mem_LogspaceUniformNC_two_of_recognizesInSpace h.recognizesInSpace)

/-! ### Polynomial-time upper bound for logspace-uniform circuits -/

/-- Any language decided by a logspace-uniform family of single-output De Morgan circuits lies in
`P`: generate `⟨|x|, C |x|⟩` in logarithmic (hence polynomial) time and evaluate the resulting
circuit with `CircuitValue.computableInPolyTime_eval` [AroraBarak09] [Vollmer1999]. -/
theorem mem_P_of_isLogspaceUniform {A : Language Bool}
    {C : (n : ℕ) → Circuit signature n 1}
    (hgen : Circuit.IsLogspaceUniform encOp C)
    (hC : ∀ n, (C n).Computes interpretation (single (A.slice n))) :
    (A : Set (List Bool)) ∈ P encBits := by
  have hpair : ComputableInLogSpace
      (fun x : List Bool => ((⟨x.length, C x.length⟩ : Σ n, Circuit signature n 1), x))
      encBits (encProd (encCircuit 1) encBits) :=
    ComputableInLogSpace.pair (hgen.comp ComputableInLogSpace.bitsLength) ComputableInLogSpace.id
  let toInst : List Bool → Σ n, Circuit signature n 1 × BitString n :=
    fun x => ⟨x.length, C x.length, fun j => x[j.val]⟩
  have hinst : ComputableInPolyTime toInst encBits encCircuitValue :=
    hpair.computableInPolyTime.of_enc_eq fun x => by
      simp only [toInst, encCircuitValue, Function.Embedding.coeFn_mk, List.ofFn_getElem]
  refine ⟨fun x => (C x.length).eval interpretation (fun j => x[j.val]) 0,
    CircuitValue.computableInPolyTime_eval.comp hinst, fun x => ?_⟩
  have hev := congrFun (hC x.length (fun j : Fin x.length => x[j.val])) 0
  simp only [single] at hev
  change x ∈ A ↔ (C x.length).eval interpretation (fun j : Fin x.length => x[j.val]) 0 = true
  rw [hev, Language.slice_eq_true_iff, List.ofFn_getElem]

/-- **Logspace-uniform `NCⁱ ⊆ P`** for every `i` [AroraBarak09] [Vollmer1999]. -/
theorem LogspaceUniformNC_subset_P (i : ℕ) : LogspaceUniformNC i ⊆ P encBits := by
  rintro A ⟨C, hgen, _, hC⟩
  exact mem_P_of_isLogspaceUniform hgen fun n => (hC n).1

/-- **Logspace-uniform `NC ⊆ P`**: every logspace-uniform `NC` language is decidable in
deterministic polynomial time [AroraBarak09] [Vollmer1999]. -/
theorem LogspaceUniformNCAll_subset_P : LogspaceUniformNCAll ⊆ P encBits :=
  Set.iUnion_subset LogspaceUniformNC_subset_P

end Cslib.Circuits.Boolean
