/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.SelectedComposition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-!
# Witness and labelling compilation for assignment-tester composition

Lifts satisfying vertex-label lists through generic and selected Hadamard assignment-tester
composition (`composeLabels` and `composeSelectedLabels`) in polynomial time.

## Main definitions

* `Cslib.PCP.Encoded.defaultSelectedAlphabet`: canonical `SelectedAlphabet` padding element.
* `Cslib.PCP.Encoded.encSelectedAlphabet`: polynomial-time bit-tuple encoding of
  `SelectedAlphabet`.
* `Cslib.PCP.AssignmentTester.Implementation.composeLabels`: generic composition label compiler.
* `Cslib.PCP.Encoded.composeSelectedLabels`: selected Hadamard composition label compiler.

## Main results

* `Cslib.PCP.AssignmentTester.Implementation.satisfies_composeLabels`,
  `Cslib.PCP.AssignmentTester.Implementation.isPolyTime_composeLabels`: correctness and
  polynomial-time compilation for generic composition.
* `Cslib.PCP.Encoded.satisfies_composeSelectedLabels`,
  `Cslib.PCP.Encoded.isPolyTime_composeSelectedLabels`: correctness and polynomial-time
  compilation for selected composition.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared list-indexing lemma -/

private theorem getD_flatMap_range_finRange {β : Type*} {width : ℕ} :
    ∀ (N : ℕ) (f : ℕ → Fin width → β) (d : β) {owner : ℕ}, owner < N → ∀ (k : Fin width),
      ((List.range N).flatMap fun i => (List.finRange width).map (f i)).getD
        (owner * width + k.val) d = f owner k
  | 0, _, _, _, howner, _ => absurd howner (Nat.not_lt_zero _)
  | N + 1, f, d, owner, howner, k => by
    have hlen : ((List.range N).flatMap fun i => (List.finRange width).map (f i)).length =
        N * width := by simp [List.length_flatMap]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp howner) with hlt | rfl
    · have hidx : owner * width + k.val < N * width :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _)
          ((Nat.succ_mul owner width).symm ▸ Nat.mul_le_mul_right width hlt)
      rw [List.getElem?_append_left (hlen ▸ hidx), ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_range_finRange N f d hlt k
    · rw [List.getElem?_append_right (hlen ▸ Nat.le_add_right _ _), hlen, Nat.add_sub_cancel_left]
      simp

/-! ### Normalized alphabet encoding -/

namespace Encoded

/-- Default symbol of `SelectedAlphabet`. -/
abbrev defaultSelectedAlphabet : SelectedAlphabet := (false, fun _ => false)

/-- Standard bit-tuple encoding of `SelectedAlphabet`. -/
noncomputable abbrev encSelectedAlphabet : SelectedAlphabet ↪ List Bool :=
  encProd encBool (encPi encBool)

end Encoded

/-! ### Generic and selected assignment-tester composition labels -/

namespace AssignmentTester.Implementation

open Encoded Encoded.Graph

variable {α I P R Q Γ : Type} {width : ℕ}

/-- Compute the composed alphabet label of one slot inside owner block `owner`. -/
@[nospecialize, noinline] def composeSlotLabel (encode : α → I → Γ)
    (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ)
    (query : (α → α → Bool) → R → Q → ((Fin 2 × I) ⊕ P)) (γ : Γ)
    (c : α → α → Bool) (vLabel srcLabel dstLabel : α) : ComposeSlot I P R → Γ × (Q → Γ)
  | .inl r => (encode vLabel r, fun _ => γ)
  | .inr (.inl p) => (aux c ![srcLabel, dstLabel] p, fun _ => γ)
  | .inr (.inr ω) =>
    (γ, fun q => match query c ω q with
      | .inl (b, r) => encode (if b = 0 then srcLabel else dstLabel) r
      | .inr p => aux c ![srcLabel, dstLabel] p)

/-- Lift a vertex-label list `labels` along `impl.compose` / `impl.composeTabulated`. -/
@[nospecialize, noinline] def composeLabels (impl : Implementation α I P R Q Γ) (encode : α → I → Γ)
    (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ) (number : ComposeSlot I P R ≃ Fin width)
    (default : α) (γ : Γ) (g : Graph (α → α → Bool)) (labels : List α) :
    List (Γ × (Q → Γ)) :=
  (List.range (g.vertices + g.edges.length)).flatMap fun owner =>
    let edge := g.edgeAt (fun _ _ => false) owner
    let vLabel := labels.getD owner default
    let srcLabel := labels.getD edge.src default
    let dstLabel := labels.getD edge.dst default
    (List.finRange width).map fun k =>
      composeSlotLabel encode aux impl.query γ edge.constraint vLabel srcLabel dstLabel
        (number.symm k)

/-- The compiled composition label list matches the declared vertex count of `composeTabulated`. -/
@[simp]
theorem length_composeLabels (impl : Implementation α I P R Q Γ) (encode : α → I → Γ)
    (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ) (number : ComposeSlot I P R ≃ Fin width)
    (default : α) (γ : Γ) (g : Graph (α → α → Bool)) (labels : List α) :
    (impl.composeLabels encode aux number default γ g labels).length =
      (g.vertices + g.edges.length) * width := by
  simp [composeLabels, List.length_flatMap]

private theorem composeLabels_getD_slot (impl : Implementation α I P R Q Γ)
    (encode : α → I → Γ) (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ)
    (number : ComposeSlot I P R ≃ Fin width) (default : α) (γ : Γ)
    {g : Graph (α → α → Bool)} {labels : List α} (defaultOut : Γ × (Q → Γ))
    {owner : ℕ} (howner : owner < g.vertices + g.edges.length) (slot : ComposeSlot I P R) :
    (impl.composeLabels encode aux number default γ g labels).getD
        (owner * width + (number slot).val) defaultOut =
      let edge := g.edgeAt (fun _ _ => false) owner
      composeSlotLabel encode aux impl.query γ edge.constraint (labels.getD owner default)
        (labels.getD edge.src default) (labels.getD edge.dst default) slot := by
  simp only [composeLabels]
  rw [getD_flatMap_range_finRange (g.vertices + g.edges.length) _ defaultOut howner (number slot)]
  simp only [Equiv.symm_apply_apply]

private theorem composeLabels_src_eq (impl : Implementation α I P R Q Γ)
    {T : AssignmentTester α I P R Q Γ} (hreal : impl.Realizes T) (encode : α → I → Γ)
    (hencode : T.encode = encode) (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ)
    (haux : ∀ c τ p, T.auxiliary (fun a b => c a b = true) τ p = aux c τ p)
    (number : ComposeSlot I P R ≃ Fin width) (default : α) (γ : Γ)
    {g : Graph (α → α → Bool)} {labels : List α} (defaultOut : Γ × (Q → Γ))
    (ed : Fin g.edges.length) (ω : R) :
    (impl.composeLabels encode aux number default γ g labels).getD
        (composeVertex number Fin.val (.inr (ed, ω))) defaultOut =
      (T.composeTest (g.toGraph id)).labellingOf
        (T.composeProof (g.toGraph id) fun v => labels.getD v default) γ (.inr (ed, ω)) := by
  let σ : ℕ → α := fun v => labels.getD v default
  let G := g.toGraph id
  have hedge : g.edgeAt (fun _ _ => false) ed.val = g.edges[ed.val] :=
    g.edgeAt_eq_getElem (fun (_ _ : α) => false) ed.val ed.isLt
  have hends : (fun b : Fin 2 => σ (G.ends ed b)) =
      ![labels.getD g.edges[ed.val].src default, labels.getD g.edges[ed.val].dst default] :=
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  change _ = ((T.composeTest G).labellingOf (T.composeProof G σ) γ) (.inr (ed, ω))
  change (impl.composeLabels encode aux number default γ g labels).getD
    (ed.val * width + (number (.inr (.inr ω))).val) defaultOut = _
  rw [composeLabels_getD_slot impl encode aux number default γ defaultOut
    (ed.isLt.trans_le (Nat.le_add_left _ _)) (.inr (.inr ω)), hedge]
  simp only [LocalTest.labellingOf, composeSlotLabel, Sum.elim_inr]
  congr 1; funext q
  have hrel : G.rel ed = fun a b => g.edges[ed.val].constraint a b = true := by
    simp [G, toGraph, List.get_eq_getElem]
  change _ = (T.composeProof G σ ∘ testerPos G ed) ((T.test (G.rel ed)).query ω q)
  rw [composeProof_comp_testerPos, hrel, ← hreal.query_eq (g.edges[ed.val]).constraint ω q]
  rcases impl.query (g.edges[ed.val]).constraint ω q with ⟨b, r⟩ | p
  · match b with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      simp [AssignmentTester.honestProof, hencode, G, toGraph, ConstraintGraph.ends, σ]
  · simp only [AssignmentTester.honestProof, Sum.elim_inr]
    rw [← hends]
    exact (haux (g.edges[ed.val]).constraint _ p).symm

private theorem composeLabels_dst_eq (impl : Implementation α I P R Q Γ)
    {T : AssignmentTester α I P R Q Γ} (encode : α → I → Γ) (hencode : T.encode = encode)
    (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ)
    (haux : ∀ c τ p, T.auxiliary (fun a b => c a b = true) τ p = aux c τ p)
    (number : ComposeSlot I P R ≃ Fin width) (default : α) (γ : Γ)
    {g : Graph (α → α → Bool)} (hg : g.WellFormed) {labels : List α}
    (defaultOut : Γ × (Q → Γ)) (ed : Fin g.edges.length) (pos : (Fin 2 × I) ⊕ P) :
    (impl.composeLabels encode aux number default γ g labels).getD
        (composeVertex number Fin.val (.inl (testerPos (g.toGraph id) ed pos))) defaultOut =
      (T.composeTest (g.toGraph id)).labellingOf
        (T.composeProof (g.toGraph id) fun v => labels.getD v default) γ
        (.inl (testerPos (g.toGraph id) ed pos)) := by
  let σ : ℕ → α := fun v => labels.getD v default
  let G := g.toGraph id
  have hedge : g.edgeAt (fun _ _ => false) ed.val = g.edges[ed.val] :=
    g.edgeAt_eq_getElem (fun (_ _ : α) => false) ed.val ed.isLt
  have hends : (fun b : Fin 2 => labels.getD (G.ends ed b) default) =
      ![labels.getD g.edges[ed.val].src default, labels.getD g.edges[ed.val].dst default] :=
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rcases pos with ⟨b, r⟩ | p
  · have hend := hg _ (List.getElem_mem ed.isLt)
    have hown : G.ends ed b < g.vertices + g.edges.length := by
      match b with
      | ⟨0, _⟩ => exact hend.1.trans_le (Nat.le_add_right _ _)
      | ⟨1, _⟩ => exact hend.2.trans_le (Nat.le_add_right _ _)
    change (impl.composeLabels encode aux number default γ g labels).getD
      (G.ends ed b * width + (number (.inl r)).val) defaultOut = _
    rw [composeLabels_getD_slot impl encode aux number default γ defaultOut hown (.inl r)]
    match b with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      simp [LocalTest.labellingOf, composeSlotLabel, AssignmentTester.composeProof,
        testerPos, G, toGraph, ConstraintGraph.ends, hencode]
  · change (impl.composeLabels encode aux number default γ g labels).getD
      (ed.val * width + (number (.inr (.inl p))).val) defaultOut = _
    rw [composeLabels_getD_slot impl encode aux number default γ defaultOut
      (ed.isLt.trans_le (Nat.le_add_left _ _)) (.inr (.inl p)), hedge]
    simp only [LocalTest.labellingOf, composeSlotLabel, Sum.elim_inl,
      AssignmentTester.composeProof, testerPos, Prod.mk.injEq, and_true]
    rw [← hends]
    exact (haux (g.edges[ed.val]).constraint _ p).symm

/-- Lifting satisfying vertex labels via `composeLabels` satisfies every edge of
`(impl.composeTabulated number coins queries g).toGraph id`. -/
theorem satisfies_composeLabels (impl : Implementation α I P R Q Γ)
    {T : AssignmentTester α I P R Q Γ} (hreal : impl.Realizes T) (hcomplete : T.IsComplete)
    (encode : α → I → Γ) (hencode : T.encode = encode)
    (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ)
    (haux : ∀ c τ p, T.auxiliary (fun a b => c a b = true) τ p = aux c τ p)
    [BEq Γ] [LawfulBEq Γ] (number : ComposeSlot I P R ≃ Fin width)
    (coins : List R) (queries : List Q)
    (hcoins : coins.Nodup) (hqueries : queries.Nodup)
    (hmemCoins : ∀ ω, ω ∈ coins) (hmemQueries : ∀ q, q ∈ queries)
    (default : α) (γ : Γ) {g : Graph (α → α → Bool)} (hg : g.WellFormed) {labels : List α}
    (hsat : ∀ e, (g.toGraph id).Satisfies (fun v => labels.getD v default) e)
    (defaultOut : Γ × (Q → Γ))
    (e : Fin (impl.composeTabulated number coins queries g).edges.length) :
    ((impl.composeTabulated number coins queries g).toGraph id).Satisfies
      (fun v => (impl.composeLabels encode aux number default γ g labels).getD v defaultOut) e := by
  dsimp only [composeTabulated] at e ⊢
  rw [toGraph_mapConstraints]
  dsimp only [ConstraintGraph.Satisfies, ConstraintGraph.comap, Function.comp_def, id_eq]
  set e' : Fin (impl.compose number coins queries g).edges.length :=
    finCongr (length_edges_mapConstraints _ _) e
  change ((impl.compose number coins queries g).toGraph impl.composeEval).Satisfies
    (fun v => (impl.composeLabels encode aux number default γ g labels).getD v defaultOut) e'
  rw [toGraph_compose impl hreal number coins queries g hcoins hqueries hmemCoins hmemQueries]
  dsimp only [ConstraintGraph.Satisfies, ConstraintGraph.comap, ConstraintGraph.map,
    Function.comp_def, AssignmentTester.compose, AssignmentTester.composeTest,
    LocalTest.toConstraintGraph, LocalTest.mix, LocalTest.map]
  set p := (composeEnumeration impl number coins queries g
    hcoins hqueries hmemCoins hmemQueries).equiv e'
  rw [composeLabels_src_eq impl hreal encode hencode aux haux number default γ defaultOut
        p.1.1 p.1.2,
    composeLabels_dst_eq impl encode hencode aux haux number default γ hg defaultOut p.1.1]
  exact LocalTest.satisfies_labellingOf
    (passes_composeTest_composeProof hcomplete (g.toGraph id) (hsat p.1.1) p.1.2)

/-- Generic composition label compilation is polynomial-time for fixed finite alphabets and
slots. -/
@[fun_prop]
theorem isPolyTime_composeLabels [Finite α] [Fintype Q]
    (impl : Implementation α I P R Q Γ) (encode : α → I → Γ)
    (aux : (α → α → Bool) → (Fin 2 → α) → P → Γ) (number : ComposeSlot I P R ≃ Fin width)
    (default : α) (γ : Γ) {Input : Type} {input : Input ↪ List Bool}
    {constraintEncoding : (α → α → Bool) ↪ List Bool} {alphabet : α ↪ List Bool}
    {gammaEncoding : Γ ↪ List Bool} {graph : Input → Graph (α → α → Bool)}
    {labels : Input → List α}
    (hgraph : ComputableInPolyTime graph input (encoding constraintEncoding))
    (hlabels : ComputableInPolyTime labels input (encList alphabet)) :
    ComputableInPolyTime
      (fun x => impl.composeLabels encode aux number default γ (graph x) (labels x))
      input (encList (encProd gammaEncoding (encPi gammaEncoding))) := by
  let _ := Fintype.ofFinite α
  let encOut := encProd gammaEncoding (encPi (Index := Q) gammaEncoding)
  let encTuple := encProd constraintEncoding (encProd alphabet (encProd alphabet alphabet))
  have hblock : ComputableInPolyTime
      (fun (c, vLabel, srcLabel, dstLabel) =>
        (List.finRange width).map fun k =>
          composeSlotLabel encode aux impl.query γ c vLabel srcLabel dstLabel (number.symm k))
      encTuple (encList encOut) := .of_finite _
  unfold composeLabels
  exact flatMapWithInput (by polytime) (hblock.comp (by polytime : ComputableInPolyTime
    (fun q : Input × ℕ =>
      let e := (graph q.1).edgeAt (fun _ _ => false) q.2
      (e.constraint, (labels q.1).getD q.2 default, (labels q.1).getD e.src default,
        (labels q.1).getD e.dst default))
    (encProd input encUnary) encTuple))

end AssignmentTester.Implementation

namespace Encoded

open Cslib.PCP.HadamardTester

attribute [local instance] HadamardTester.instFinEnumBool HadamardTester.Rand.finEnum
  Graph.SelectedComposeSlot.finEnum

/-- Lift a vertex-label list through `composeSelectedEnumerated`. -/
@[nospecialize, noinline] def composeSelectedLabels {α : Type} [FinEnum α] (default : α)
    (g : Graph (α → α → Bool)) (labels : List α) : List SelectedAlphabet :=
  (SelectedHadamardTester.implementation (α := α)).composeLabels BitString.longCode
    (fun _ σ p => HadamardTester.honestProof σ (.inr p)) FinEnum.equiv default false g labels

/-- The length of `composeSelectedLabels` equals `g.composeSelectedEnumerated.vertices`. -/
@[simp]
theorem length_composeSelectedLabels {α : Type} [FinEnum α] (default : α)
    (g : Graph (α → α → Bool)) (labels : List α) :
    (composeSelectedLabels default g labels).length = g.composeSelectedEnumerated.vertices := by
  rw [composeSelectedLabels, AssignmentTester.Implementation.length_composeLabels,
    Graph.vertices_composeSelectedEnumerated, FinEnum.card_eq_fintypeCard]

/-- Satisfying vertex labels lift to satisfying labels of `g.composeSelectedEnumerated`. -/
theorem satisfies_composeSelectedLabels {α : Type} [FinEnum α] (default : α)
    {g : Graph (α → α → Bool)} (hg : g.WellFormed) {labels : List α}
    (hsat : ∀ e, (g.toGraph id).Satisfies (fun v => labels.getD v default) e)
    (e : Fin g.composeSelectedEnumerated.edges.length) :
    (g.composeSelectedEnumerated.toGraph id).Satisfies
      (fun v => (composeSelectedLabels default g labels).getD v defaultSelectedAlphabet) e :=
  AssignmentTester.Implementation.satisfies_composeLabels
    SelectedHadamardTester.implementation
    SelectedHadamardTester.realizes_implementation
    isComplete_selectedAssignmentTester
    BitString.longCode rfl
    (fun _ σ p => HadamardTester.honestProof σ (.inr p)) (fun _ _ _ => rfl)
    FinEnum.equiv (FinEnum.toList _) (FinEnum.toList _)
    FinEnum.nodup_toList FinEnum.nodup_toList FinEnum.mem_toList FinEnum.mem_toList
    default false hg hsat defaultSelectedAlphabet e

/-- Selected composition label compilation runs in polynomial time. -/
@[fun_prop]
theorem isPolyTime_composeSelectedLabels {α Input : Type} [FinEnum α]
    {input : Input ↪ List Bool} {constraintEncoding : (α → α → Bool) ↪ List Bool}
    {alphabet : α ↪ List Bool} (default : α)
    {graph : Input → Graph (α → α → Bool)} {labels : Input → List α}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding constraintEncoding))
    (hlabels : ComputableInPolyTime labels input (encList alphabet)) :
    ComputableInPolyTime (fun x => composeSelectedLabels default (graph x) (labels x))
      input (encList encSelectedAlphabet) :=
  AssignmentTester.Implementation.isPolyTime_composeLabels
    SelectedHadamardTester.implementation BitString.longCode
    (fun _ σ p => HadamardTester.honestProof σ (.inr p)) FinEnum.equiv default false hgraph hlabels

end Encoded


end Cslib.PCP
