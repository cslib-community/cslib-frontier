/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.GapTheorem
public import CslibFrontier.Computability.PCP.Encoded.Verifier
public import CslibFrontier.Computability.PCP.Encoded.Witness.Amplify
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT.Levin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time witness and labelling compilers for encoded PCP graphs

Assembles the full witness-compilation pipeline from SAT witnesses to `gapGraph` labels,
re-exporting composition, powering, iterated amplification, and proof-packing compilers:

* `Cslib.PCP.Encoded.ofCompactCNFLabels`: maps a formula `φ : CNF ℕ` and a `SAT.npRelation`
  witness `w` to the vertex labelling of `Graph.ofCompactCNF φ.to3CNF`.
* `Cslib.PCP.Encoded.Graph.arithmeticAmplifyLabels`: lifts label lists through `arithmeticAmplify`.
* `Cslib.PCP.Encoded.gapGraphLabels`: end-to-end SAT-witness-to-`gapGraph` label compiler.

## Main results

* `Cslib.PCP.Encoded.satisfies_ofCompactCNFLabels`,
  `Cslib.PCP.Encoded.isPolyTime_ofCompactCNFLabels`: correctness and efficiency of initial
  3-SAT constraint-graph labellings.
* `Cslib.PCP.Encoded.Graph.satisfies_arithmeticAmplifyLabels`,
  `Cslib.PCP.Encoded.Graph.isPolyTime_arithmeticAmplifyLabels`: correctness and efficiency of
  concrete arithmetic amplification labels.
* `Cslib.PCP.Encoded.satisfies_gapGraphLabels`,
  `Cslib.PCP.Encoded.isPolyTime_gapGraphLabels`: correctness and polynomial-time compilation
  for `gapGraph`.
-/

public section

namespace Cslib.PCP

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace Encoded

/-! ### SAT witness to `Graph.ofCompactCNF φ.to3CNF` labels -/

/-- Explicit list of vertex labels for `Graph.ofCompactCNF φ.to3CNF` from a formula `φ` and its SAT
certificate `w`: even indices hold compacted variable assignments, odd indices hold clause
literal bits. -/
@[expose] def ofCompactCNFLabels (φ : CNF ℕ) (w : List Bool) : List (Fin 3 → Bool) :=
  let ψ := φ.to3CNF
  let τ := φ.to3CNFAssignment (SAT.assignment φ w)
  (List.range (2 * (ψ.vars.length + ψ.length))).map fun v =>
    if v % 2 = 0 then
      fun _ => ψ.vars[v / 2]?.elim false τ
    else
      let κ := ψ.getD (v / 2) []
      fun q => κ[q.val]?.elim false fun lit => τ lit.1

/-- The compiled label list matches the declared vertex count of `Graph.ofCompactCNF φ.to3CNF`. -/
@[simp]
theorem length_ofCompactCNFLabels (φ : CNF ℕ) (w : List Bool) :
    (ofCompactCNFLabels φ w).length = (Graph.ofCompactCNF φ.to3CNF).vertices := by
  simp [ofCompactCNFLabels]

/-- Any `SAT.npRelation` witness `w` for `φ` produces a vertex-label list satisfying every edge of
`(Graph.ofCompactCNF φ.to3CNF).toGraph id`. -/
theorem satisfies_ofCompactCNFLabels {φ : CNF ℕ} {w : List Bool}
    (hw : SAT.npRelation.IsWitness φ w)
    (e : Fin (Graph.ofCompactCNF φ.to3CNF).edges.length) :
    ((Graph.ofCompactCNF φ.to3CNF).toGraph id).Satisfies
      (fun v => (ofCompactCNFLabels φ w).getD v (fun _ => false)) e := by
  let ψ := φ.to3CNF
  let τ := φ.to3CNFAssignment (SAT.assignment φ w)
  let τc : ℕ → Bool := fun i => ψ.vars[i]?.elim false τ
  have hceval : ψ.compact.eval τc = true :=
    (CNF.eval_compact ψ τ).trans
      (CNF.eval_to3CNF_to3CNFAssignment (SAT.eval_assignment_of_isWitness hw))
  have hc3 : ∀ c ∈ ψ.compact, c.length ≤ 3 := fun _ hc =>
    CNF.length_le_of_mem_compact ψ (fun _ h => CNF.length_le_three_of_mem_to3CNF h) hc
  have hsatMath : ∀ edge,
      (ConstraintGraph.ofCNF ψ.compact).Satisfies
        (ConstraintGraph.cnfLabelling ψ.compact τc) edge := by
    simpa [CNF.countUnsat_eq_zero_iff.mpr hceval, ConstraintGraph.unsatEdges_eq_empty_iff] using
      ConstraintGraph.card_unsatEdges_cnfLabelling_le (φ := ψ.compact) hc3 τc
  have hlabel (u : ℕ ⊕ Fin ψ.compact.length)
      (hu : Graph.cnfVertexNumber u < 2 * (ψ.vars.length + ψ.length)) :
      (ofCompactCNFLabels φ w).getD (Graph.cnfVertexNumber u) (fun _ => false) =
        ConstraintGraph.cnfLabelling ψ.compact τc u := by
    rw [ofCompactCNFLabels, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, Option.map_some, Option.getD_some]
    rcases u with x | j
    · simp only [Graph.cnfVertexNumber, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ two_pos, ConstraintGraph.cnfLabelling]
      rfl
    · have hj : j.val < φ.to3CNF.length := by simpa only [CNF.length_compact] using j.isLt
      simp only [Graph.cnfVertexNumber, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt one_lt_two,
        Nat.one_ne_zero, ↓reduceIte, Nat.mul_add_div two_pos, Nat.div_eq_of_lt one_lt_two,
        Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      funext q
      change ψ[j.val][q.val]?.elim false (fun lit => τ lit.1) =
        ψ.compact[j.val][q.val]?.elim false (fun l => ψ.vars[l.1]?.elim false τ)
      simp only [CNF.compact, CNF.relabel, List.getElem_map, Clause.relabel, List.getElem?_map]
      cases hq : ψ[j.val][q.val]? with
      | none => rfl
      | some lit =>
        have hmemVar : lit.1 ∈ ψ.vars := List.mem_map.mpr
          ⟨lit, List.mem_flatten.mpr ⟨ψ[j.val], List.getElem_mem hj, List.mem_of_getElem? hq⟩, rfl⟩
        simp only [Option.map_some, Option.elim_some, Prod.map_fst,
          @List.getElem?_idxOf _ instBEqOfDecidableEq _ _ _ hmemVar]
  have hedge := Graph.wellFormed_ofCompactCNF ψ _ (List.getElem_mem e.isLt)
  dsimp only [Graph.ofCompactCNF]
  rw [Graph.toGraph_ofCNF ψ.vars.length ψ.compact]
  dsimp only [ConstraintGraph.Satisfies, ConstraintGraph.comap, ConstraintGraph.map,
    Function.comp_def]
  set idx := (Graph.ofCNFEnumeration ψ.vars.length ψ.compact).equiv e
  have hgr := (Graph.toGraph_ofCNF ψ.vars.length ψ.compact).symm
  have hsrcIdx := (congrArg (fun g => g.src e) hgr).trans_lt
    (by simpa [Graph.toGraph, Graph.ofCompactCNF, Graph.ofCNF, CNF.length_compact] using hedge.1)
  have hdstIdx := (congrArg (fun g => g.dst e) hgr).trans_lt
    (by simpa [Graph.toGraph, Graph.ofCompactCNF, Graph.ofCNF, CNF.length_compact] using hedge.2)
  rw [hlabel ((ConstraintGraph.ofCNF ψ.compact).src idx) hsrcIdx,
    hlabel ((ConstraintGraph.ofCNF ψ.compact).dst idx) hdstIdx]
  exact hsatMath idx

/-- Compiling `Graph.ofCompactCNF φ.to3CNF` labels from `(φ, w)` runs in polynomial time. -/
@[fun_prop]
theorem isPolyTime_ofCompactCNFLabels :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => ofCompactCNFLabels p.1 p.2)
      (encProd encCNF encBits) (encList (encPi (Index := Fin 3) encBool)) := by
  let encVar := encSum encNat (encProd encUnary encUnary)
  have hψ : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.1.to3CNF)
      (encProd encCNF encBits) (encCNFOver encVar) :=
    (CNF.isPolyTime_to3CNF encNat).comp (by polytime)
  have _ : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.1.to3CNF.vars)
      (encProd encCNF encBits) (encList encVar) :=
    (CNF.computableInPolyTime_vars encVar).comp hψ
  have _ := computableInPolyTime_to3CNFAssignment
  unfold ofCompactCNFLabels
  exact mapWithInput (by polytime)
    (ite_decide (by polytime) (pi fun _ => by polytime) (pi fun _ => by polytime))

end Encoded

namespace Encoded.Graph

/-! ### Concrete arithmetic amplification and `gapGraph` witness compilation -/

section ArithmeticAmplifyLabels

/-- Local `FinEnum` instance for `ZMod 257` used during `arithmeticAmplify` witness compilation. -/
@[noinline] local instance instFinEnumZMod257Witness : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

attribute [local instance] HadamardTester.instFinEnumBool
  Cslib.PCP.HadamardTester.Rand.finEnum SelectedComposeSlot.finEnum

open ConstraintGraph.Amplification.Arithmetic

local notation "Constraint" => (SelectedAlphabet → SelectedAlphabet → Bool)

/-- Lift vertex labels of `g` through the concrete `arithmeticAmplify` pipeline. -/
@[nospecialize, noinline]
def arithmeticAmplifyLabels (g : Graph Constraint) (labels : List SelectedAlphabet) :
    List SelectedAlphabet :=
  amplifyIterLabels (fun _ _ => true) RotationMap.arithmeticExpanderRotate walkLength killRate
    (Nat.clog 2 g.edges.length) g labels

@[simp]
theorem length_arithmeticAmplifyLabels {g : Graph Constraint} {labels : List SelectedAlphabet}
    (hlen : labels.length = g.vertices) :
    (arithmeticAmplifyLabels g labels).length = g.arithmeticAmplify.vertices := by
  unfold arithmeticAmplifyLabels arithmeticAmplify
  exact length_amplifyIterLabels (fun _ _ => true) RotationMap.arithmeticExpanderRotate walkLength
    killRate (Nat.clog 2 g.edges.length) hlen

/-- Concrete arithmetic amplification preserves satisfaction of explicit label lists. -/
theorem satisfies_arithmeticAmplifyLabels {g : Graph Constraint} {labels : List SelectedAlphabet}
    (hsat : ∀ e, (g.toGraph id).Satisfies (fun v => labels.getD v defaultSelectedAlphabet) e)
    (e : Fin g.arithmeticAmplify.edges.length) :
    (g.arithmeticAmplify.toGraph id).Satisfies
      (fun v => (arithmeticAmplifyLabels g labels).getD v defaultSelectedAlphabet) e := by
  unfold arithmeticAmplify at e ⊢
  unfold arithmeticAmplifyLabels
  exact satisfies_amplifyIterLabels (fun _ _ => true) RotationMap.arithmeticExpander
    RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
    walkLength killRate (Nat.clog 2 g.edges.length) hsat e

/-- Concrete arithmetic label compilation runs in polynomial time. -/
@[fun_prop]
theorem isPolyTime_arithmeticAmplifyLabels {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {labels : Input → List SelectedAlphabet}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hlabels : ComputableInPolyTime labels input (encList encSelectedAlphabet))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (hlabelLen : ∀ x, (labels x).length = (graph x).vertices) :
    ComputableInPolyTime (fun x => arithmeticAmplifyLabels (graph x) (labels x))
      input (encList encSelectedAlphabet) := by
  have hcost := _root_.Cslib.RotationMap.polytime_arithmeticExpanderRotate
    (encFinEnum (RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257))
  exact isPolyTime_amplifyIterLabels_clog hgraph hlabels hwellFormed hlabelLen
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq (by fun_prop)
    (fun _ _ => true) walkLength killRate

end ArithmeticAmplifyLabels

end Encoded.Graph

namespace Encoded

open Cslib.Logic.PL Turing.MultiTapeTM

attribute [local instance] HadamardTester.instFinEnumBool

/-- Compile a `SAT.npRelation` witness `w` for CNF formula `φ` into vertex labels of
`gapGraph φ`. -/
@[nospecialize, noinline] def gapGraphLabels (φ : CNF ℕ) (w : List Bool) : List SelectedAlphabet :=
  Graph.arithmeticAmplifyLabels (Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated
    (composeSelectedLabels (fun _ => false) (Graph.ofCompactCNF φ.to3CNF)
      (ofCompactCNFLabels φ w))

/-- The compiled `gapGraphLabels` list matches `(gapGraph φ).vertices`. -/
@[simp]
theorem length_gapGraphLabels (φ : CNF ℕ) (w : List Bool) :
    (gapGraphLabels φ w).length = (gapGraph φ).vertices :=
  Graph.length_arithmeticAmplifyLabels (length_composeSelectedLabels _ _ _)

/-- A `SAT.npRelation` witness compiles to satisfying vertex labels for `gapGraph φ`. -/
theorem satisfies_gapGraphLabels {φ : CNF ℕ} {w : List Bool}
    (hw : SAT.npRelation.IsWitness φ w) (e : Fin (gapGraph φ).edges.length) :
    ((gapGraph φ).toGraph id).Satisfies
      (fun v => (gapGraphLabels φ w).getD v defaultSelectedAlphabet) e :=
  Graph.satisfies_arithmeticAmplifyLabels
    (satisfies_composeSelectedLabels (fun _ => false)
      (Graph.wellFormed_ofCompactCNF φ.to3CNF)
      (satisfies_ofCompactCNFLabels hw)) e

/-- Compiling `gapGraphLabels` from a polynomial-time CNF formula and SAT witness runs in
polynomial time. -/
@[fun_prop]
theorem isPolyTime_gapGraphLabels {Input : Type} {input : Input ↪ List Bool}
    {formula : Input → CNF ℕ} {witness : Input → List Bool}
    (hformula : ComputableInPolyTime formula input encCNF)
    (hwitness : ComputableInPolyTime witness input encBits) :
    ComputableInPolyTime (fun x => gapGraphLabels (formula x) (witness x))
      input (encList encSelectedAlphabet) := by
  exact Graph.isPolyTime_arithmeticAmplifyLabels (by polytime) (by polytime)
    (fun x => (Graph.wellFormed_ofCompactCNF (formula x).to3CNF).composeSelectedEnumerated)
    (fun x => by simp)

end Encoded

end Cslib.PCP
