/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Communication.DagProtocol
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DAG-like Query-to-Communication Lifting (Garg–Göös–Kamath–Sokolov)

Formalizes the DAG-like lifting theorem of Garg, Göös, Kamath, and Sokolov
[GargGoosKamathSokolov2020]: lower bounds on Resolution width (via Duplicator strategies in the
existential pebble game [AtseriasDalmau2008]) lift through the index gadget `ind` of polynomial
block size `m = 2 ^ (1000 * ⌈log₂ n⌉)` to exponential lower bounds on the size of binary
triangle-DAGs (`TriangleDag`), binary rectangle-DAGs (`RectangleDag`), and dag-like protocols
(`Cslib.Communication.DagProtocol`) solving the lifted CNF search problem `CnfSearch φ m`.

Our formalization performs a bottom-up density-restoring cleanup along topological order
`u = 0, …, s - 1` using `exists_dense_agreeOn`, greedy `a_u`-maximal peeling inside each Alice
piece, and suffix quantile thresholding on Bob's fibers (`exists_fix_blocks` +
`exists_forall_eq_of_isDense`) to keep cumulative error sets below `1 / 4` of the domain.

Because every monotone Boolean circuit induces a depth-`3` `DagProtocol` solving `CnfSearch` on
an unsatisfiable CNF (`exists_dagProtocol_of_monotone_circuit`), and every arbitrary-weight
semantic or syntactic Cutting Planes refutation (`IsSemanticRefutation` over `Ineq` /
`CuttingPlanes.RefutableInSize`) of the binary-encoded lifted formula `liftedCNF` yields a
`TriangleDag` of the same size (`exists_triangleDag_of_isSemanticRefutation_ineq`), the same
lifting core yields exponential size lower bounds on lifted hard CNFs for both monotone Boolean
circuits and unrestricted-weight semantic Cutting Planes.

## Main definitions

* `Cslib.Communication.Lifting.CnfSearch`: the lifted CNF search relation under `ind`.
* `Cslib.Communication.Lifting.TriangleDag`, `Cslib.Communication.Lifting.RectangleDag`:
  binary triangle-DAGs and rectangle-DAGs refuting a search problem.
* `Cslib.Communication.Lifting.liftedMonoFn`: monotone Boolean function separating Alice's clause
  assignments from Bob's falsified block tables.
* `Cslib.Communication.Lifting.liftedCNF`: propositional CNF encoding `φ ∘ Ind_{2^b}`.

## Main results

* `Cslib.Communication.Lifting.DagProtocol.Solves.exists_triangleDag`: expanding a `DagProtocol`
  of `k` inner nodes and depth `t` to a binary `TriangleDag` of size
  `≤ (k * 2 ^ t + 1) * 2 ^ (t + 1)`.
* `Cslib.Communication.Lifting.two_pow_lt_triangleDag_of_duplicatorStrategy`: **GGKS DAG-like
  lifting** from `CNF.DuplicatorStrategy φ (w₀ + 1)` to `TriangleDag` size `> 2 ^ (K * d)`
  (`K = ⌈log₂ n⌉`), with corollaries for `RectangleDag` and `DagProtocol`.
* `Cslib.Communication.Lifting.exists_dagProtocol_of_monotone_circuit`: compilation from monotone
  Boolean circuits to depth-`3` `DagProtocol`.
* `Cslib.Communication.Lifting.exists_triangleDag_of_isSemanticRefutation_ineq`: compilation from
  unrestricted-weight semantic Cutting Planes refutations to binary `TriangleDag`.
* `Cslib.Communication.Lifting.two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF`:
  exponential size lower bound for syntactic Cutting Planes refutations
  (`CuttingPlanes.RefutableInSize`).
* `Cslib.Communication.Lifting.exists_tseitinExpander_monotone_circuit_lb` and
  `Cslib.Communication.Lifting.exists_tseitinExpander_cuttingPlanes_lb`: unconditional
  `2 ^ (N ^ Ω(1))` monotone Boolean circuit and semantic/syntactic Cutting Planes lower bounds on
  lifted expander Tseitin formulas.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
* [A. Atserias and V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.BitString Cslib.Circuits Cslib.Communication Cslib.Logic.PL
open Finset

/-! ### Search relation, Triangle-DAGs, and Rectangle-DAGs -/

/-- The lifted CNF search relation on `(Fin n → Fin m) × (Fin n → Fin m → Bool)`: witness a
clause `c ∈ φ` falsified by the gadget evaluation `ind x y`. -/
@[expose] def CnfSearch {n : ℕ} (φ : CNF (Fin n)) (m : ℕ)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) (c : Clause (Fin n)) : Prop :=
  c ∈ φ ∧ c.eval (ind x y) = false

/-- A binary **triangle-DAG** with `s` topologically ordered nodes refuting a search problem `R` on
`X × Y`: each node `v` represents `{ (x, y) | aliceWeight v x < bobWeight v y }`, the root covers
`X × Y`, and every node is either a leaf labelled by a valid answer `o` on its triangle or covered
by the union of two earlier nodes `i₁, i₂ < v`. -/
structure TriangleDag {X Y O : Type*} (R : X → Y → O → Prop) (s : ℕ) where
  /-- Alice's integer weight function at each node. -/
  aliceWeight : Fin s → X → ℤ
  /-- Bob's integer weight function at each node. -/
  bobWeight : Fin s → Y → ℤ
  /-- Root node covering all input pairs `X × Y`. -/
  root : Fin s
  /-- Every `(x, y)` lies in the root triangle. -/
  rootUniv : ∀ x y, aliceWeight root x < bobWeight root y
  /-- Each node either solves `R` with a fixed answer `o` on its triangle, or is covered by two
  earlier nodes `i₁, i₂ < v`. -/
  step : ∀ v : Fin s,
    (∃ o : O, ∀ x y, aliceWeight v x < bobWeight v y → R x y o) ∨
      ∃ i₁ i₂ : Fin v.val, ∀ x y,
        aliceWeight v x < bobWeight v y →
          aliceWeight (Fin.castLE v.isLt.le i₁) x < bobWeight (Fin.castLE v.isLt.le i₁) y ∨
            aliceWeight (Fin.castLE v.isLt.le i₂) x < bobWeight (Fin.castLE v.isLt.le i₂) y

/-- A binary **rectangle-DAG** with `s` topologically ordered nodes solving a search problem `R` on
`X × Y`. -/
structure RectangleDag {X Y O : Type*} (R : X → Y → O → Prop) (s : ℕ) where
  /-- Alice's set at each node. -/
  aliceSet : Fin s → Set X
  /-- Bob's set at each node. -/
  bobSet : Fin s → Set Y
  /-- Root node covering all input pairs `X × Y`. -/
  root : Fin s
  /-- Every `(x, y)` lies in the root rectangle. -/
  rootUniv : ∀ x y, x ∈ aliceSet root ∧ y ∈ bobSet root
  /-- Each node either solves `R` with a fixed answer `o` on its rectangle, or is covered by two
  earlier rectangles `i₁, i₂ < v`. -/
  step : ∀ v : Fin s,
    (∃ o : O, ∀ x y, x ∈ aliceSet v ∧ y ∈ bobSet v → R x y o) ∨
      ∃ i₁ i₂ : Fin v.val, ∀ x y,
        x ∈ aliceSet v ∧ y ∈ bobSet v →
          (x ∈ aliceSet (Fin.castLE v.isLt.le i₁) ∧ y ∈ bobSet (Fin.castLE v.isLt.le i₁)) ∨
            (x ∈ aliceSet (Fin.castLE v.isLt.le i₂) ∧ y ∈ bobSet (Fin.castLE v.isLt.le i₂))

/-- Every combinatorial rectangle-DAG embeds into a triangle-DAG of the same size. -/
@[expose] def RectangleDag.toTriangleDag {X Y O : Type*} {R : X → Y → O → Prop} {s : ℕ}
    (D : RectangleDag R s)
    [∀ v x, Decidable (x ∈ D.aliceSet v)] [∀ v y, Decidable (y ∈ D.bobSet v)] :
    TriangleDag R s where
  aliceWeight v x := if x ∈ D.aliceSet v then 0 else 2
  bobWeight v y := if y ∈ D.bobSet v then 1 else -1
  root := D.root
  rootUniv x y := by simp [D.rootUniv x y]
  step v := by
    have hiff : ∀ w x y,
        (if x ∈ D.aliceSet w then (0 : ℤ) else 2) <
            (if y ∈ D.bobSet w then (1 : ℤ) else -1) ↔
          x ∈ D.aliceSet w ∧ y ∈ D.bobSet w := by
      intro w x y
      by_cases hx : x ∈ D.aliceSet w <;> by_cases hy : y ∈ D.bobSet w <;> simp [hx, hy]
    rcases D.step v with ⟨o, ho⟩ | ⟨i₁, i₂, hi⟩
    · exact .inl ⟨o, fun x y h => ho x y ((hiff v x y).1 h)⟩
    · exact .inr ⟨i₁, i₂, fun x y h => by
        rcases hi x y ((hiff v x y).1 h) with h₁ | h₂
        · exact .inl ((hiff _ x y).2 h₁)
        · exact .inr ((hiff _ x y).2 h₂)⟩

/-! ### Converting a ranked DAG and expanding `DagProtocol` -/

section RankedDag

variable {V X Y O : Type*} [Fintype V]

private def lexOrder (rank : V → ℕ) (e₀ : V ≃ Fin (Fintype.card V)) (u v : V) : Prop :=
  rank u < rank v ∨ (rank u = rank v ∧ e₀ u < e₀ v)

private instance (rank : V → ℕ) (e₀ : V ≃ Fin (Fintype.card V)) (u v : V) :
    Decidable (lexOrder rank e₀ u v) :=
  inferInstanceAs (Decidable (rank u < rank v ∨ (rank u = rank v ∧ e₀ u < e₀ v)))

private theorem lexOrder_irrefl (rank : V → ℕ) (e₀ : V ≃ Fin (Fintype.card V)) (u : V) :
    ¬ lexOrder rank e₀ u u := by
  simp [lexOrder]

private theorem lexOrder_trans (rank : V → ℕ) (e₀ : V ≃ Fin (Fintype.card V)) {u v w : V}
    (h₁ : lexOrder rank e₀ u v) (h₂ : lexOrder rank e₀ v w) : lexOrder rank e₀ u w := by
  rcases h₁ with h₁ | ⟨hr₁, he₁⟩ <;> rcases h₂ with h₂ | ⟨hr₂, he₂⟩
  · exact .inl (h₁.trans h₂)
  · exact .inl (hr₂ ▸ h₁)
  · exact .inl (hr₁.symm ▸ h₂)
  · exact .inr ⟨hr₁.trans hr₂, he₁.trans he₂⟩

private theorem lexOrder_trichotomy (rank : V → ℕ) (e₀ : V ≃ Fin (Fintype.card V)) {u v : V}
    (h : u ≠ v) : lexOrder rank e₀ u v ∨ lexOrder rank e₀ v u := by
  rcases Nat.lt_trichotomy (rank u) (rank v) with hlt | heq | hgt
  · exact .inl (.inl hlt)
  · rcases lt_trichotomy (e₀ u) (e₀ v) with hlt' | heq' | hgt'
    · exact .inl (.inr ⟨heq, hlt'⟩)
    · exact absurd (e₀.injective heq') h
    · exact .inr (.inr ⟨heq.symm, hgt'⟩)
  · exact .inr (.inl hgt)

private noncomputable def rankedPreSet (rank : V → ℕ) (v : V) : Finset V :=
  open Classical in
  univ.filter fun u => lexOrder rank (Fintype.equivFin V) u v

private theorem rankedPreSet_lt (rank : V → ℕ) {u v : V}
    (h : lexOrder rank (Fintype.equivFin V) u v) :
    (rankedPreSet rank u).card < (rankedPreSet rank v).card := by
  classical
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨u, mem_filter.2 ⟨mem_univ u, h⟩, fun hu => ?_⟩
    exact lexOrder_irrefl rank (Fintype.equivFin V) u (mem_filter.1 hu).2
  · intro w hw
    exact mem_filter.2
      ⟨mem_univ w, lexOrder_trans rank (Fintype.equivFin V) (mem_filter.1 hw).2 h⟩

private theorem rankedPreSet_card_lt (rank : V → ℕ) (v : V) :
    (rankedPreSet rank v).card < Fintype.card V := by
  classical
  have hss : rankedPreSet rank v ⊂ univ := by
    dsimp only [rankedPreSet]
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨v, mem_univ v, fun hv => lexOrder_irrefl rank (Fintype.equivFin V) v (mem_filter.1 hv).2⟩
  simpa using card_lt_card hss

private theorem rankedPreSet_card_inj (rank : V → ℕ) :
    Function.Injective (fun v : V => (⟨(rankedPreSet rank v).card,
      rankedPreSet_card_lt rank v⟩ : Fin (Fintype.card V))) := by
  intro u v huv
  by_contra hne
  rcases lexOrder_trichotomy rank (Fintype.equivFin V) hne with h₁ | h₂
  · exact (rankedPreSet_lt rank h₁).ne (congrArg Fin.val huv)
  · exact (rankedPreSet_lt rank h₂).ne (congrArg Fin.val huv).symm

private noncomputable def rankedEquiv (rank : V → ℕ) : V ≃ Fin (Fintype.card V) :=
  Equiv.ofBijective
    (fun v => ⟨(rankedPreSet rank v).card, rankedPreSet_card_lt rank v⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨rankedPreSet_card_inj rank, (Fintype.card_fin (Fintype.card V)).symm⟩)

private theorem rankedEquiv_lt_of_rank_lt (rank : V → ℕ) {u v : V} (h : rank u < rank v) :
    (rankedEquiv (V := V) rank u).val < (rankedEquiv (V := V) rank v).val :=
  rankedPreSet_lt rank (.inl h)

private noncomputable def TriangleDag.ofRanked {R : X → Y → O → Prop} (rank : V → ℕ)
    (aliceW : V → X → ℤ) (bobW : V → Y → ℤ) (root : V)
    (hroot : ∀ x y, aliceW root x < bobW root y)
    (hstep : ∀ v : V,
      (∃ o : O, ∀ x y, aliceW v x < bobW v y → R x y o) ∨
        ∃ i₁ i₂ : V, rank i₁ < rank v ∧ rank i₂ < rank v ∧
          ∀ x y, aliceW v x < bobW v y →
            aliceW i₁ x < bobW i₁ y ∨ aliceW i₂ x < bobW i₂ y) :
    TriangleDag R (Fintype.card V) where
  aliceWeight idx x := aliceW ((rankedEquiv rank).symm idx) x
  bobWeight idx y := bobW ((rankedEquiv rank).symm idx) y
  root := rankedEquiv rank root
  rootUniv x y := by simpa using hroot x y
  step idx := by
    set v := (rankedEquiv rank).symm idx
    have hv : rankedEquiv rank v = idx := (rankedEquiv rank).apply_symm_apply idx
    rcases hstep v with ⟨o, ho⟩ | ⟨i₁, i₂, hr₁, hr₂, hi⟩
    · exact .inl ⟨o, ho⟩
    · refine .inr ⟨⟨(rankedEquiv rank i₁).val, hv ▸ rankedEquiv_lt_of_rank_lt rank hr₁⟩,
        ⟨(rankedEquiv rank i₂).val, hv ▸ rankedEquiv_lt_of_rank_lt rank hr₂⟩, fun x y h => ?_⟩
      simpa using hi x y h

end RankedDag

section ExpandDagProtocol

private inductive ProtoPos {X Y Z : Type*} : Protocol X Y Z → Type _
  | here (p : Protocol X Y Z) : ProtoPos p
  | left {send : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₀ → ProtoPos (.alice send p₀ p₁)
  | right {send : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₁ → ProtoPos (.alice send p₀ p₁)
  | leftB {send : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₀ → ProtoPos (.bob send p₀ p₁)
  | rightB {send : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtoPos p₁ → ProtoPos (.bob send p₀ p₁)

private def protoPosEquivOutput {X Y Z : Type*} (z : Z) :
    ProtoPos (Protocol.output (X := X) (Y := Y) z) ≃ Unit where
  toFun _ := ()
  invFun _ := .here (.output z)
  left_inv u := by cases u; rfl
  right_inv _ := rfl

private def protoPosEquivAlice {X Y Z : Type*} (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    ProtoPos (.alice s p₀ p₁) ≃ Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁ where
  toFun
    | .here _ => .inl ()
    | .left u => .inr (.inl u)
    | .right u => .inr (.inr u)
  invFun
    | .inl () => .here (.alice s p₀ p₁)
    | .inr (.inl u) => .left u
    | .inr (.inr u) => .right u
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with ⟨⟩ | (u | u) <;> rfl

private def protoPosEquivBob {X Y Z : Type*} (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    ProtoPos (.bob s p₀ p₁) ≃ Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁ where
  toFun
    | .here _ => .inl ()
    | .leftB u => .inr (.inl u)
    | .rightB u => .inr (.inr u)
  invFun
    | .inl () => .here (.bob s p₀ p₁)
    | .inr (.inl u) => .leftB u
    | .inr (.inr u) => .rightB u
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with ⟨⟩ | (u | u) <;> rfl

private noncomputable instance instFintypeProtoPos {X Y Z : Type*} (p : Protocol X Y Z) :
    Fintype (ProtoPos p) := by
  induction p with
  | output z => exact Fintype.ofEquiv Unit (protoPosEquivOutput z).symm
  | alice s p₀ p₁ ih₀ ih₁ =>
    letI := ih₀; letI := ih₁
    exact Fintype.ofEquiv (Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁)
      (protoPosEquivAlice s p₀ p₁).symm
  | bob s p₀ p₁ ih₀ ih₁ =>
    letI := ih₀; letI := ih₁
    exact Fintype.ofEquiv (Unit ⊕ ProtoPos p₀ ⊕ ProtoPos p₁)
      (protoPosEquivBob s p₀ p₁).symm

private theorem card_protoPos_le {X Y Z : Type*} (p : Protocol X Y Z) :
    Fintype.card (ProtoPos p) ≤ 2 * p.leafCount - 1 := by
  classical
  induction p with
  | output z =>
    rw [Fintype.card_congr (protoPosEquivOutput z)]
    simp [Protocol.leafCount]
  | alice s p₀ p₁ ih₀ ih₁ =>
    rw [Fintype.card_congr (protoPosEquivAlice s p₀ p₁)]
    simp only [Fintype.card_sum, Fintype.card_unit, Protocol.leafCount_alice]
    have h0 := p₀.leafCount_pos
    have h1 := p₁.leafCount_pos
    omega
  | bob s p₀ p₁ ih₀ ih₁ =>
    rw [Fintype.card_congr (protoPosEquivBob s p₀ p₁)]
    simp only [Fintype.card_sum, Fintype.card_unit, Protocol.leafCount_bob]
    have h0 := p₀.leafCount_pos
    have h1 := p₁.leafCount_pos
    omega

private def protoSub {X Y Z : Type*} :
    {p : Protocol X Y Z} → ProtoPos p → Protocol X Y Z × Set X × Set Y
  | p, .here _ => (p, Set.univ, Set.univ)
  | .alice send _ _, .left u =>
    let r := protoSub u
    (r.1, {x | send x = false} ∩ r.2.1, r.2.2)
  | .alice send _ _, .right u =>
    let r := protoSub u
    (r.1, {x | send x = true} ∩ r.2.1, r.2.2)
  | .bob send _ _, .leftB u =>
    let r := protoSub u
    (r.1, r.2.1, {y | send y = false} ∩ r.2.2)
  | .bob send _ _, .rightB u =>
    let r := protoSub u
    (r.1, r.2.1, {y | send y = true} ∩ r.2.2)

private def protoLeaf {X Y Z : Type*} :
    {p : Protocol X Y Z} → ProtoPos p → Fin p.leafCount
  | .output _, .here _ => ⟨0, Nat.zero_lt_one⟩
  | .alice _ p₀ _, .here _ => Fin.castAdd _ ⟨0, p₀.leafCount_pos⟩
  | .bob _ p₀ _, .here _ => Fin.castAdd _ ⟨0, p₀.leafCount_pos⟩
  | .alice _ _ p₁, .left u => Fin.castAdd p₁.leafCount (protoLeaf u)
  | .alice _ p₀ _, .right u => Fin.natAdd p₀.leafCount (protoLeaf u)
  | .bob _ _ p₁, .leftB u => Fin.castAdd p₁.leafCount (protoLeaf u)
  | .bob _ p₀ _, .rightB u => Fin.natAdd p₀.leafCount (protoLeaf u)

private theorem protoLeaf_left {X Y Z : Type*} {s : X → Bool} {p₀ p₁ : Protocol X Y Z}
    (u : ProtoPos p₀) :
    protoLeaf (.left (send := s) (p₁ := p₁) u) = Fin.castAdd p₁.leafCount (protoLeaf u) := rfl

private theorem protoLeaf_right {X Y Z : Type*} {s : X → Bool} {p₀ p₁ : Protocol X Y Z}
    (u : ProtoPos p₁) :
    protoLeaf (.right (send := s) (p₀ := p₀) u) = Fin.natAdd p₀.leafCount (protoLeaf u) := rfl

private theorem protoLeaf_leftB {X Y Z : Type*} {s : Y → Bool} {p₀ p₁ : Protocol X Y Z}
    (u : ProtoPos p₀) :
    protoLeaf (.leftB (send := s) (p₁ := p₁) u) = Fin.castAdd p₁.leafCount (protoLeaf u) := rfl

private theorem protoLeaf_rightB {X Y Z : Type*} {s : Y → Bool} {p₀ p₁ : Protocol X Y Z}
    (u : ProtoPos p₁) :
    protoLeaf (.rightB (send := s) (p₀ := p₀) u) = Fin.natAdd p₀.leafCount (protoLeaf u) := rfl

private theorem protoSub_eq_leafRect {X Y Z : Type*} :
    ∀ {p : Protocol X Y Z} (u : ProtoPos p) {z : Z}, (protoSub u).1 = .output z →
      p.leafOutput (protoLeaf u) = z ∧
        (protoSub u).2.1 = p.leafAlice (protoLeaf u) ∧
        (protoSub u).2.2 = p.leafBob (protoLeaf u)
  | .output w, .here _, z, hq => by
    simp only [protoSub, Protocol.output.injEq] at hq
    simp [protoSub, Protocol.leafOutput, Protocol.leafAlice, Protocol.leafBob, hq]
  | .alice _ _ _, .here _, _, hq => by simp [protoSub] at hq
  | .bob _ _ _, .here _, _, hq => by simp [protoSub] at hq
  | .alice s p₀ p₁, .left u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf_left, Protocol.leafOutput_alice_castAdd]
      exact ho
    · simp only [protoSub, protoLeaf_left, Protocol.leafAlice_alice_castAdd, ha]
    · simp only [protoSub, protoLeaf_left, Protocol.leafBob_alice_castAdd, hb]
  | .alice s p₀ p₁, .right u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf_right, Protocol.leafOutput_alice_natAdd]
      exact ho
    · simp only [protoSub, protoLeaf_right, Protocol.leafAlice_alice_natAdd, ha]
    · simp only [protoSub, protoLeaf_right, Protocol.leafBob_alice_natAdd, hb]
  | .bob s p₀ p₁, .leftB u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf_leftB, Protocol.leafOutput_bob_castAdd]
      exact ho
    · simp only [protoSub, protoLeaf_leftB, Protocol.leafAlice_bob_castAdd, ha]
    · simp only [protoSub, protoLeaf_leftB, Protocol.leafBob_bob_castAdd, hb]
  | .bob s p₀ p₁, .rightB u, z, hq => by
    obtain ⟨ho, ha, hb⟩ := protoSub_eq_leafRect u hq
    refine ⟨?_, ?_, ?_⟩
    · rw [protoLeaf_rightB, Protocol.leafOutput_bob_natAdd]
      exact ho
    · simp only [protoSub, protoLeaf_rightB, Protocol.leafAlice_bob_natAdd, ha]
    · simp only [protoSub, protoLeaf_rightB, Protocol.leafBob_bob_natAdd, hb]

private theorem protoStep_alice_here {X Y Z : Type*} (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    ∃ u₀ u₁ : ProtoPos (.alice s p₀ p₁),
      (protoSub u₀).1.leafCount < (protoSub (.here (.alice s p₀ p₁))).1.leafCount ∧
      (protoSub u₁).1.leafCount < (protoSub (.here (.alice s p₀ p₁))).1.leafCount ∧
      (∀ x ∈ (protoSub (.here (.alice s p₀ p₁))).2.1,
        ∀ y ∈ (protoSub (.here (.alice s p₀ p₁))).2.2,
          (x ∈ (protoSub u₀).2.1 ∧ y ∈ (protoSub u₀).2.2) ∨
            (x ∈ (protoSub u₁).2.1 ∧ y ∈ (protoSub u₁).2.2)) := by
  refine ⟨.left (.here p₀), .right (.here p₁), ?_, ?_, ?_⟩
  · simp only [protoSub, Protocol.leafCount_alice]
    have := p₁.leafCount_pos
    omega
  · simp only [protoSub, Protocol.leafCount_alice]
    have := p₀.leafCount_pos
    omega
  · intro x _ y _
    cases hs : s x
    · exact .inl ⟨⟨hs, trivial⟩, trivial⟩
    · exact .inr ⟨⟨hs, trivial⟩, trivial⟩

private theorem protoStep_bob_here {X Y Z : Type*} (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    ∃ u₀ u₁ : ProtoPos (.bob s p₀ p₁),
      (protoSub u₀).1.leafCount < (protoSub (.here (.bob s p₀ p₁))).1.leafCount ∧
      (protoSub u₁).1.leafCount < (protoSub (.here (.bob s p₀ p₁))).1.leafCount ∧
      (∀ x ∈ (protoSub (.here (.bob s p₀ p₁))).2.1,
        ∀ y ∈ (protoSub (.here (.bob s p₀ p₁))).2.2,
          (x ∈ (protoSub u₀).2.1 ∧ y ∈ (protoSub u₀).2.2) ∨
            (x ∈ (protoSub u₁).2.1 ∧ y ∈ (protoSub u₁).2.2)) := by
  refine ⟨.leftB (.here p₀), .rightB (.here p₁), ?_, ?_, ?_⟩
  · simp only [protoSub, Protocol.leafCount_bob]
    have := p₁.leafCount_pos
    omega
  · simp only [protoSub, Protocol.leafCount_bob]
    have := p₀.leafCount_pos
    omega
  · intro x _ y _
    cases hs : s y
    · exact .inl ⟨trivial, ⟨hs, trivial⟩⟩
    · exact .inr ⟨trivial, ⟨hs, trivial⟩⟩

private theorem protoStep {X Y Z : Type*} :
    ∀ {p : Protocol X Y Z} (u : ProtoPos p),
      (∃ z : Z, (protoSub u).1 = .output z) ∨
      ∃ u₀ u₁ : ProtoPos p,
        (protoSub u₀).1.leafCount < (protoSub u).1.leafCount ∧
        (protoSub u₁).1.leafCount < (protoSub u).1.leafCount ∧
        (∀ x ∈ (protoSub u).2.1, ∀ y ∈ (protoSub u).2.2,
          (x ∈ (protoSub u₀).2.1 ∧ y ∈ (protoSub u₀).2.2) ∨
            (x ∈ (protoSub u₁).2.1 ∧ y ∈ (protoSub u₁).2.2))
  | .output z, .here _ => .inl ⟨z, rfl⟩
  | .alice s p₀ p₁, .here _ => .inr (protoStep_alice_here s p₀ p₁)
  | .bob s p₀ p₁, .here _ => .inr (protoStep_bob_here s p₀ p₁)
  | .alice s p₀ p₁, .left u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.left u₀, .left u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx.2 y hy with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨⟨hx.1, h0a⟩, h0b⟩
        · exact .inr ⟨⟨hx.1, h1a⟩, h1b⟩⟩
  | .alice s p₀ p₁, .right u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.right u₀, .right u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx.2 y hy with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨⟨hx.1, h0a⟩, h0b⟩
        · exact .inr ⟨⟨hx.1, h1a⟩, h1b⟩⟩
  | .bob s p₀ p₁, .leftB u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.leftB u₀, .leftB u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx y hy.2 with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨h0a, ⟨hy.1, h0b⟩⟩
        · exact .inr ⟨h1a, ⟨hy.1, h1b⟩⟩⟩
  | .bob s p₀ p₁, .rightB u => by
    rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
    · exact .inl ⟨z, hz⟩
    · exact .inr ⟨.rightB u₀, .rightB u₁, hl₀, hl₁, fun x hx y hy => by
        simp only [protoSub] at hx hy ⊢
        rcases hcov x hx y hy.2 with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
        · exact .inl ⟨h0a, ⟨hy.1, h0b⟩⟩
        · exact .inr ⟨h1a, ⟨hy.1, h1b⟩⟩⟩

private theorem protoSub_leafCount_le {X Y Z : Type*} :
    ∀ {p : Protocol X Y Z} (u : ProtoPos p), (protoSub u).1.leafCount ≤ p.leafCount
  | _, .here _ => le_rfl
  | .alice _ _ _, .left u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])
  | .alice _ _ _, .right u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])
  | .bob _ _ _, .leftB u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])
  | .bob _ _ _, .rightB u => (protoSub_leafCount_le u).trans (by simp [Protocol.leafCount])

private def dagTarget {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k)
    (j : Fin k) (ℓ : Fin (P.step j).leafCount) : Fin k :=
  match (P.step j).leafOutput ℓ with
  | some (.inl i) => ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
  | _ => j

private theorem dagTarget_lt {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k)
    {j : Fin k} {ℓ : Fin (P.step j).leafCount} {i : Fin j.val}
    (h : (P.step j).leafOutput ℓ = some (.inl i)) :
    (dagTarget P j ℓ).val < j.val := by
  simp [dagTarget, h, i.isLt]

private inductive DagExpandV {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k) (j₀ : Fin k)
    : Type _
  | rootNode (u : ProtoPos (P.step j₀))
  | edgeNode (j : Fin k) (ℓ : Fin (P.step j).leafCount)
      (u : ProtoPos (P.step (dagTarget P j ℓ)))

private noncomputable instance instFintypeDagExpandV {X Y O : Type*} {k : ℕ}
    (P : DagProtocol X Y O k) (j₀ : Fin k) : Fintype (DagExpandV P j₀) :=
  Fintype.ofEquiv
    (ProtoPos (P.step j₀) ⊕
      Σ (j : Fin k) (ℓ : Fin (P.step j).leafCount), ProtoPos (P.step (dagTarget P j ℓ)))
    { toFun := fun
        | .inl u => .rootNode u
        | .inr ⟨j, ℓ, u⟩ => .edgeNode j ℓ u
      invFun := fun
        | .rootNode u => .inl u
        | .edgeNode j ℓ u => .inr ⟨j, ℓ, u⟩
      left_inv := fun v => by rcases v with u | ⟨j, ℓ, u⟩ <;> rfl
      right_inv := fun v => by cases v <;> rfl }

private def dagExpandRank {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k) (j₀ : Fin k)
    (M : ℕ) : DagExpandV P j₀ → ℕ
  | .rootNode u => k * M + (protoSub u).1.leafCount
  | .edgeNode j _ u => j.val * M + (protoSub u).1.leafCount

private def dagExpandSetA {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k) (j₀ : Fin k) :
    DagExpandV P j₀ → Set X
  | .rootNode u => (protoSub u).2.1
  | .edgeNode j ℓ u => match (P.step j).leafOutput ℓ with
    | some (.inl _) => (P.step j).leafAlice ℓ ∩ (protoSub u).2.1
    | _ => ∅

private def dagExpandSetB {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k) (j₀ : Fin k) :
    DagExpandV P j₀ → Set Y
  | .rootNode u => (protoSub u).2.2
  | .edgeNode j ℓ u => match (P.step j).leafOutput ℓ with
    | some (.inl _) => (P.step j).leafBob ℓ ∩ (protoSub u).2.2
    | _ => ∅

private noncomputable def dagExpandAliceW {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k)
    (j₀ : Fin k) (v : DagExpandV P j₀) (x : X) : ℤ :=
  open Classical in if x ∈ dagExpandSetA P j₀ v then 0 else 2

private noncomputable def dagExpandBobW {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k)
    (j₀ : Fin k) (v : DagExpandV P j₀) (y : Y) : ℤ :=
  open Classical in if y ∈ dagExpandSetB P j₀ v then 1 else -1

private theorem dagExpand_lt_iff {X Y O : Type*} {k : ℕ} (P : DagProtocol X Y O k)
    (j₀ : Fin k) (v : DagExpandV P j₀) (x : X) (y : Y) :
    dagExpandAliceW P j₀ v x < dagExpandBobW P j₀ v y ↔
      x ∈ dagExpandSetA P j₀ v ∧ y ∈ dagExpandSetB P j₀ v := by
  classical
  dsimp only [dagExpandAliceW, dagExpandBobW]
  by_cases hx : x ∈ dagExpandSetA P j₀ v <;>
    by_cases hy : y ∈ dagExpandSetB P j₀ v <;> simp [hx, hy]

private theorem mul_add_lt_of_lt_of_succ_le {a b c d M : ℕ}
    (ha : a < M) (hbc : b + 1 ≤ c) (hd : 0 < d) : b * M + a < c * M + d := by
  calc b * M + a < b * M + M := Nat.add_lt_add_left ha _
    _ = (b + 1) * M := by ring
    _ ≤ c * M := Nat.mul_le_mul_right M hbc
    _ < c * M + d := Nat.lt_add_of_pos_right hd

private theorem dagExpand_step_rootNode {X Y O : Type*} [Nonempty O] {k t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop} {j₀ : Fin k}
    (hroot : P.root = .inl j₀) (hP : P.Solves R Set.univ Set.univ)
    (hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)), (protoSub u).1.leafCount < 2 ^ (t + 1))
    (u : ProtoPos (P.step j₀)) :
    (∃ o : O, ∀ x y, dagExpandAliceW P j₀ (.rootNode u) x <
        dagExpandBobW P j₀ (.rootNode u) y → R x y o) ∨
      ∃ i₁ i₂ : DagExpandV P j₀,
        dagExpandRank P j₀ (2 ^ (t + 1)) i₁ < dagExpandRank P j₀ (2 ^ (t + 1)) (.rootNode u) ∧
        dagExpandRank P j₀ (2 ^ (t + 1)) i₂ < dagExpandRank P j₀ (2 ^ (t + 1)) (.rootNode u) ∧
        ∀ x y, dagExpandAliceW P j₀ (.rootNode u) x < dagExpandBobW P j₀ (.rootNode u) y →
          dagExpandAliceW P j₀ i₁ x < dagExpandBobW P j₀ i₁ y ∨
            dagExpandAliceW P j₀ i₂ x < dagExpandBobW P j₀ i₂ y := by
  let o₀ : O := Classical.arbitrary O
  let M : ℕ := 2 ^ (t + 1)
  rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
  · obtain ⟨hout, ha, hb⟩ := protoSub_eq_leafRect u hz
    cases z with
    | none =>
      refine .inl ⟨o₀, fun x y h => ?_⟩
      obtain ⟨hx, hy⟩ := (dagExpand_lt_iff P j₀ (.rootNode u) x y).1 h
      dsimp only [dagExpandSetA, dagExpandSetB] at hx hy
      rw [ha] at hx
      rw [hb] at hy
      have hrun : (P.step j₀).run x y = none := by
        rw [Protocol.run_eq_leafOutput hx hy, hout]
      have hcons := hP.1 x trivial y trivial
      simp only [DagProtocol.Consistent, hroot] at hcons
      exact absurd hrun hcons
    | some s =>
      cases s with
      | inr o =>
        refine .inl ⟨o, fun x y h => ?_⟩
        obtain ⟨hx, hy⟩ := (dagExpand_lt_iff P j₀ (.rootNode u) x y).1 h
        dsimp only [dagExpandSetA, dagExpandSetB] at hx hy
        rw [ha] at hx
        rw [hb] at hy
        have hrun : (P.step j₀).run x y = some (.inr o) := by
          rw [Protocol.run_eq_leafOutput hx hy, hout]
        simpa [DagProtocol.Consistent] using hP.2 j₀ x trivial y trivial (.inr o) hrun
      | inl i =>
        let ℓ₀ := protoLeaf u
        let w : DagExpandV P j₀ := .edgeNode j₀ ℓ₀ (.here (P.step (dagTarget P j₀ ℓ₀)))
        have hrank : dagExpandRank P j₀ M w < dagExpandRank P j₀ M (.rootNode u) :=
          mul_add_lt_of_lt_of_succ_le (hleaf_lt (dagTarget P j₀ ℓ₀) (.here _)) j₀.isLt
            (protoSub u).1.leafCount_pos
        refine .inr ⟨w, w, hrank, hrank, fun x y h => ?_⟩
        obtain ⟨hx, hy⟩ := (dagExpand_lt_iff P j₀ (.rootNode u) x y).1 h
        dsimp only [dagExpandSetA, dagExpandSetB] at hx hy
        rw [ha] at hx
        rw [hb] at hy
        refine .inl ((dagExpand_lt_iff P j₀ w x y).2 ⟨?_, ?_⟩)
        · dsimp only [w, dagExpandSetA]
          rw [hout]
          exact ⟨hx, trivial⟩
        · dsimp only [w, dagExpandSetB]
          rw [hout]
          exact ⟨hy, trivial⟩
  · exact .inr ⟨.rootNode u₀, .rootNode u₁, Nat.add_lt_add_left hl₀ _, Nat.add_lt_add_left hl₁ _,
      fun x y h => by
        obtain ⟨hx, hy⟩ := (dagExpand_lt_iff P j₀ (.rootNode u) x y).1 h
        rcases hcov x hx y hy with h0 | h1
        · exact .inl ((dagExpand_lt_iff P j₀ (.rootNode u₀) x y).2 h0)
        · exact .inr ((dagExpand_lt_iff P j₀ (.rootNode u₁) x y).2 h1)⟩

private theorem dagExpand_edge_leaf {X Y O : Type*} [Nonempty O] {k t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop} {j₀ j : Fin k}
    {ℓ : Fin (P.step j).leafCount} {i : Fin j.val}
    (hP : P.Solves R Set.univ Set.univ)
    (hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)), (protoSub u).1.leafCount < 2 ^ (t + 1))
    (hℓ : (P.step j).leafOutput ℓ = some (.inl i))
    (u : ProtoPos (P.step (dagTarget P j ℓ))) {z : Option (Fin (dagTarget P j ℓ).val ⊕ O)}
    (hz : (protoSub u).1 = .output z) :
    (∃ o : O, ∀ x y, dagExpandAliceW P j₀ (.edgeNode j ℓ u) x <
        dagExpandBobW P j₀ (.edgeNode j ℓ u) y → R x y o) ∨
      ∃ i₁ i₂ : DagExpandV P j₀,
        dagExpandRank P j₀ (2 ^ (t + 1)) i₁ < dagExpandRank P j₀ (2 ^ (t + 1)) (.edgeNode j ℓ u) ∧
        dagExpandRank P j₀ (2 ^ (t + 1)) i₂ < dagExpandRank P j₀ (2 ^ (t + 1)) (.edgeNode j ℓ u) ∧
        ∀ x y, dagExpandAliceW P j₀ (.edgeNode j ℓ u) x < dagExpandBobW P j₀ (.edgeNode j ℓ u) y →
          dagExpandAliceW P j₀ i₁ x < dagExpandBobW P j₀ i₁ y ∨
            dagExpandAliceW P j₀ i₂ x < dagExpandBobW P j₀ i₂ y := by
  let o₀ : O := Classical.arbitrary O
  let M : ℕ := 2 ^ (t + 1)
  let i' : Fin k := dagTarget P j ℓ
  obtain ⟨hout, ha, hb⟩ := protoSub_eq_leafRect u hz
  have extractRun : ∀ x y, dagExpandAliceW P j₀ (.edgeNode j ℓ u) x <
      dagExpandBobW P j₀ (.edgeNode j ℓ u) y →
      (x ∈ (P.step j).leafAlice ℓ ∧ x ∈ (P.step i').leafAlice (protoLeaf u)) ∧
      (y ∈ (P.step j).leafBob ℓ ∧ y ∈ (P.step i').leafBob (protoLeaf u)) := by
    intro x y h
    obtain ⟨hx, hy⟩ := (dagExpand_lt_iff P j₀ (.edgeNode j ℓ u) x y).1 h
    simp only [dagExpandSetA, dagExpandSetB, hℓ] at hx hy
    rw [ha] at hx
    rw [hb] at hy
    exact ⟨hx, hy⟩
  cases z with
  | none =>
    refine .inl ⟨o₀, fun x y h => ?_⟩
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := extractRun x y h
    have hrunj : (P.step j).run x y = some (.inl i) := by
      rw [Protocol.run_eq_leafOutput hx1 hy1, hℓ]
    have hcons : P.Consistent R (.inl (Fin.castLE j.isLt.le i)) x y := by
      simpa [DagProtocol.node] using hP.2 j x trivial y trivial (.inl i) hrunj
    have hieq : Fin.castLE j.isLt.le i = i' := by
      ext
      simp [i', dagTarget, hℓ]
    rw [hieq, DagProtocol.consistent_inl] at hcons
    have hruni : (P.step i').run x y = none := by
      rw [Protocol.run_eq_leafOutput hx2 hy2, hout]
    exact absurd hruni hcons
  | some s =>
    cases s with
    | inr o =>
      refine .inl ⟨o, fun x y h => ?_⟩
      obtain ⟨⟨_, hx2⟩, ⟨_, hy2⟩⟩ := extractRun x y h
      have hruni : (P.step i').run x y = some (.inr o) := by
        rw [Protocol.run_eq_leafOutput hx2 hy2, hout]
      simpa [DagProtocol.Consistent] using hP.2 i' x trivial y trivial (.inr o) hruni
    | inl i₂ =>
      let ℓ' := protoLeaf u
      let w : DagExpandV P j₀ := .edgeNode i' ℓ' (.here (P.step (dagTarget P i' ℓ')))
      have hrank : dagExpandRank P j₀ M w < dagExpandRank P j₀ M (.edgeNode j ℓ u) :=
        mul_add_lt_of_lt_of_succ_le (hleaf_lt (dagTarget P i' ℓ') (.here _)) (dagTarget_lt P hℓ)
          (protoSub u).1.leafCount_pos
      refine .inr ⟨w, w, hrank, hrank, fun x y h => ?_⟩
      obtain ⟨⟨_, hx2⟩, ⟨_, hy2⟩⟩ := extractRun x y h
      refine .inl ((dagExpand_lt_iff P j₀ w x y).2 ⟨?_, ?_⟩)
      · dsimp only [w, dagExpandSetA]
        rw [hout]
        exact ⟨hx2, trivial⟩
      · dsimp only [w, dagExpandSetB]
        rw [hout]
        exact ⟨hy2, trivial⟩

private theorem dagExpand_step_edgeNode {X Y O : Type*} [Nonempty O] {k t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop} {j₀ : Fin k}
    (hP : P.Solves R Set.univ Set.univ)
    (hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)), (protoSub u).1.leafCount < 2 ^ (t + 1))
    (j : Fin k) (ℓ : Fin (P.step j).leafCount) (u : ProtoPos (P.step (dagTarget P j ℓ))) :
    (∃ o : O, ∀ x y, dagExpandAliceW P j₀ (.edgeNode j ℓ u) x <
        dagExpandBobW P j₀ (.edgeNode j ℓ u) y → R x y o) ∨
      ∃ i₁ i₂ : DagExpandV P j₀,
        dagExpandRank P j₀ (2 ^ (t + 1)) i₁ < dagExpandRank P j₀ (2 ^ (t + 1)) (.edgeNode j ℓ u) ∧
        dagExpandRank P j₀ (2 ^ (t + 1)) i₂ < dagExpandRank P j₀ (2 ^ (t + 1)) (.edgeNode j ℓ u) ∧
        ∀ x y, dagExpandAliceW P j₀ (.edgeNode j ℓ u) x < dagExpandBobW P j₀ (.edgeNode j ℓ u) y →
          dagExpandAliceW P j₀ i₁ x < dagExpandBobW P j₀ i₁ y ∨
            dagExpandAliceW P j₀ i₂ x < dagExpandBobW P j₀ i₂ y := by
  let o₀ : O := Classical.arbitrary O
  cases hℓ : (P.step j).leafOutput ℓ with
  | none =>
    exact .inl ⟨o₀, fun x y h => by
      obtain ⟨hx, _⟩ := (dagExpand_lt_iff P j₀ (.edgeNode j ℓ u) x y).1 h
      simp [dagExpandSetA, hℓ] at hx⟩
  | some sℓ =>
    cases sℓ with
    | inr o =>
      exact .inl ⟨o₀, fun x y h => by
        obtain ⟨hx, _⟩ := (dagExpand_lt_iff P j₀ (.edgeNode j ℓ u) x y).1 h
        simp [dagExpandSetA, hℓ] at hx⟩
    | inl i =>
      rcases protoStep u with ⟨z, hz⟩ | ⟨u₀, u₁, hl₀, hl₁, hcov⟩
      · exact dagExpand_edge_leaf hP hleaf_lt hℓ u hz
      · refine .inr ⟨.edgeNode j ℓ u₀, .edgeNode j ℓ u₁, Nat.add_lt_add_left hl₀ _,
          Nat.add_lt_add_left hl₁ _, fun x y h => ?_⟩
        obtain ⟨hx, hy⟩ := (dagExpand_lt_iff P j₀ (.edgeNode j ℓ u) x y).1 h
        simp only [dagExpandSetA, dagExpandSetB, hℓ] at hx hy
        rcases hcov x hx.2 y hy.2 with h0 | h1
        · refine .inl ((dagExpand_lt_iff P j₀ (.edgeNode j ℓ u₀) x y).2 ⟨?_, ?_⟩)
          · dsimp only [dagExpandSetA]
            rw [hℓ]
            exact ⟨hx.1, h0.1⟩
          · dsimp only [dagExpandSetB]
            rw [hℓ]
            exact ⟨hy.1, h0.2⟩
        · refine .inr ((dagExpand_lt_iff P j₀ (.edgeNode j ℓ u₁) x y).2 ⟨?_, ?_⟩)
          · dsimp only [dagExpandSetA]
            rw [hℓ]
            exact ⟨hx.1, h1.1⟩
          · dsimp only [dagExpandSetB]
            rw [hℓ]
            exact ⟨hy.1, h1.2⟩

private theorem card_dagExpandV_le {X Y O : Type*} {k t : ℕ}
    (P : DagProtocol X Y O k) (j₀ : Fin k) (ht : P.depth ≤ t) :
    Fintype.card (DagExpandV P j₀) ≤ (k * 2 ^ t + 1) * 2 ^ (t + 1) := by
  let eqv : DagExpandV P j₀ ≃ ProtoPos (P.step j₀) ⊕
      Σ (j : Fin k) (ℓ : Fin (P.step j).leafCount),
        ProtoPos (P.step (dagTarget P j ℓ)) :=
    { toFun := fun
        | .rootNode u => .inl u
        | .edgeNode j ℓ u => .inr ⟨j, ℓ, u⟩
      invFun := fun
        | .inl u => .rootNode u
        | .inr ⟨j, ℓ, u⟩ => .edgeNode j ℓ u
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun v => by rcases v with u | ⟨j, ℓ, u⟩ <;> rfl }
  rw [Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_sigma]
  have hcard_l : ∀ j : Fin k, (P.step j).leafCount ≤ 2 ^ t := fun j =>
    (P.step j).leafCount_le_two_pow_depth.trans
      (Nat.pow_le_pow_right (by decide) ((P.depth_step_le j).trans ht))
  have hcard_p : ∀ j : Fin k, Fintype.card (ProtoPos (P.step j)) ≤ 2 ^ (t + 1) := fun j => by
    refine (card_protoPos_le (P.step j)).trans ((Nat.sub_le _ 1).trans ?_)
    rw [pow_succ, mul_comm (2 ^ t) 2]
    exact Nat.mul_le_mul_left 2 (hcard_l j)
  have hsum : (∑ j : Fin k, Fintype.card
      (Σ ℓ : Fin (P.step j).leafCount, ProtoPos (P.step (dagTarget P j ℓ)))) ≤
      k * (2 ^ t * 2 ^ (t + 1)) := by
    calc (∑ j : Fin k, Fintype.card
            (Σ ℓ : Fin (P.step j).leafCount, ProtoPos (P.step (dagTarget P j ℓ))))
        = ∑ j : Fin k, ∑ ℓ : Fin (P.step j).leafCount,
            Fintype.card (ProtoPos (P.step (dagTarget P j ℓ))) := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ j : Fin k, ∑ _ℓ : Fin (P.step j).leafCount, 2 ^ (t + 1) := by
          gcongr with j _ ℓ
          exact hcard_p _
      _ ≤ ∑ _j : Fin k, 2 ^ t * 2 ^ (t + 1) := by
          gcongr with j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hcard_l j)
      _ = k * (2 ^ t * 2 ^ (t + 1)) := by
          simp [Finset.sum_const, smul_eq_mul]
  calc Fintype.card (ProtoPos (P.step j₀)) + _
      ≤ 2 ^ (t + 1) + k * (2 ^ t * 2 ^ (t + 1)) := Nat.add_le_add (hcard_p j₀) hsum
    _ = (k * 2 ^ t + 1) * 2 ^ (t + 1) := by ring

/-- Expand a `DagProtocol` with `k` inner nodes and depth at most `t` solving `R` on
`Set.univ × Set.univ` into a binary `TriangleDag` of size at most
`(k * 2 ^ t + 1) * 2 ^ (t + 1)`. -/
theorem DagProtocol.Solves.exists_triangleDag {X Y O : Type*} [Nonempty O] {k t : ℕ}
    {P : DagProtocol X Y O k} {R : X → Y → O → Prop}
    (hP : P.Solves R Set.univ Set.univ) (ht : P.depth ≤ t) :
    ∃ (s : ℕ) (_ : TriangleDag R s), s ≤ (k * 2 ^ t + 1) * 2 ^ (t + 1) := by
  classical
  cases hroot : P.root with
  | inr o =>
    refine ⟨1, ⟨fun _ _ => 0, fun _ _ => 1, 0, fun _ _ => by omega, fun v => ?_⟩, ?_⟩
    · refine .inl ⟨o, fun x y _ => ?_⟩
      simpa [DagProtocol.Consistent, hroot] using hP.1 x trivial y trivial
    · have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      exact this.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | inl j₀ =>
    have hleaf_lt : ∀ (j : Fin k) (u : ProtoPos (P.step j)),
        (protoSub u).1.leafCount < 2 ^ (t + 1) := by
      intro j u
      have h1 := protoSub_leafCount_le u
      have h2 := (P.step j).leafCount_le_two_pow_depth
      have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((P.depth_step_le j).trans ht)
      have h4 : 2 ^ t < 2 ^ (t + 1) := by
        rw [pow_succ]
        exact lt_mul_of_one_lt_right (by positivity) (by decide)
      omega
    have hstep : ∀ v : DagExpandV P j₀,
        (∃ o : O, ∀ x y, dagExpandAliceW P j₀ v x < dagExpandBobW P j₀ v y → R x y o) ∨
          ∃ i₁ i₂ : DagExpandV P j₀,
            dagExpandRank P j₀ (2 ^ (t + 1)) i₁ < dagExpandRank P j₀ (2 ^ (t + 1)) v ∧
            dagExpandRank P j₀ (2 ^ (t + 1)) i₂ < dagExpandRank P j₀ (2 ^ (t + 1)) v ∧
            ∀ x y, dagExpandAliceW P j₀ v x < dagExpandBobW P j₀ v y →
              dagExpandAliceW P j₀ i₁ x < dagExpandBobW P j₀ i₁ y ∨
                dagExpandAliceW P j₀ i₂ x < dagExpandBobW P j₀ i₂ y := fun v => by
      cases v with
      | rootNode u => exact dagExpand_step_rootNode hroot hP hleaf_lt u
      | edgeNode j ℓ u => exact dagExpand_step_edgeNode hP hleaf_lt j ℓ u
    exact ⟨Fintype.card (DagExpandV P j₀),
      TriangleDag.ofRanked (dagExpandRank P j₀ (2 ^ (t + 1))) (dagExpandAliceW P j₀)
        (dagExpandBobW P j₀) (.rootNode (.here (P.step j₀)))
        (fun x y => (dagExpand_lt_iff P j₀ (.rootNode (.here (P.step j₀))) x y).2
          ⟨trivial, trivial⟩) hstep,
      card_dagExpandV_le P j₀ ht⟩

end ExpandDagProtocol

/-! ### GGKS Bottom-Up Error-Stripping & Triangle-DAG Lifting -/

section GGKSProof

private theorem exists_median_threshold {X : Type*} {P₀ : Finset X} (hP₀ : P₀.Nonempty)
    (a : X → ℤ) :
    ∃ θ : ℤ,
      P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card ∧
      P₀.card ≤ 2 * (P₀.filter fun x => θ ≤ a x).card := by
  classical
  let T := P₀.image a
  have hT : T.Nonempty := hP₀.image a
  let S := T.filter fun θ => P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card
  have hS : S.Nonempty := by
    refine ⟨T.max' hT, mem_filter.2 ⟨max'_mem T hT, ?_⟩⟩
    have hsub : P₀.filter (fun x => a x ≤ T.max' hT) = P₀ :=
      filter_true_of_mem fun x hx => le_max' T _ (mem_image_of_mem _ hx)
    rw [hsub]
    omega
  let θ := S.min' hS
  refine ⟨θ, (mem_filter.1 (min'_mem S hS)).2, ?_⟩
  let Plt := P₀.filter fun x => a x < θ
  have hpart : Plt.card + (P₀.filter fun x => θ ≤ a x).card = P₀.card := by
    have hdisj : Disjoint Plt (P₀.filter fun x => θ ≤ a x) := by
      rw [disjoint_filter]
      intro x _ h1 h2
      omega
    have hunion : Plt ∪ P₀.filter (fun x => θ ≤ a x) = P₀ := by
      ext x
      simp only [Plt, mem_union, mem_filter]
      exact ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx => by
        rcases lt_or_ge (a x) θ with h | h
        · exact .inl ⟨hx, h⟩
        · exact .inr ⟨hx, h⟩⟩
    rw [← card_union_of_disjoint hdisj, hunion]
  by_cases hPlt : Plt.Nonempty
  · let Tlt := Plt.image a
    have hTlt : Tlt.Nonempty := hPlt.image a
    let θ' := Tlt.max' hTlt
    obtain ⟨x₀, hx₀, hax₀⟩ := mem_image.1 (max'_mem Tlt hTlt)
    have hθ'_mem_T : θ' ∈ T := mem_image.2 ⟨x₀, (mem_filter.1 hx₀).1, hax₀⟩
    have hθ'_lt : θ' < θ := by
      have hxlt : a x₀ < θ := (mem_filter.1 hx₀).2
      omega
    have hθ'_not_S : θ' ∉ S := fun hm => (not_lt_of_ge (min'_le S θ' hm)) hθ'_lt
    have hPlt_eq : Plt = P₀.filter fun x => a x ≤ θ' := by
      ext x
      simp only [Plt, mem_filter, and_congr_right_iff]
      intro hx
      exact ⟨fun h => le_max' Tlt _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, h⟩, rfl⟩),
        fun h => lt_of_le_of_lt h hθ'_lt⟩
    simp only [S, mem_filter, hθ'_mem_T, true_and, not_le] at hθ'_not_S
    rw [← hPlt_eq] at hθ'_not_S
    omega
  · rw [not_nonempty_iff_eq_empty.1 hPlt, card_empty, zero_add] at hpart
    omega

private theorem exists_subrectangle_of_triangle_union {X Y : Type*}
    {P₀ : Finset X} {Q₀ : Finset Y} (hP₀ : P₀.Nonempty) (_hQ₀ : Q₀.Nonempty)
    (a₁ a₂ : X → ℤ) (b₁ b₂ : Y → ℤ)
    (hcov : ∀ x ∈ P₀, ∀ y ∈ Q₀, a₁ x < b₁ y ∨ a₂ x < b₂ y) :
    ∃ (useFirst : Bool) (A' : Finset X) (B' : Finset Y),
      A' ⊆ P₀ ∧ B' ⊆ Q₀ ∧ P₀.card ≤ 2 * A'.card ∧ Q₀.card ≤ 2 * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', (if useFirst then a₁ x < b₁ y else a₂ x < b₂ y) := by
  classical
  obtain ⟨θ, hle_θ, hge_θ⟩ := exists_median_threshold hP₀ a₁
  by_cases hQ1 : Q₀.card ≤ 2 * (Q₀.filter fun y => θ < b₁ y).card
  · refine ⟨true, P₀.filter (fun x => a₁ x ≤ θ), Q₀.filter (fun y => θ < b₁ y),
      filter_subset _ _, filter_subset _ _, hle_θ, hQ1, fun x hx y hy => ?_⟩
    simp only [↓reduceIte]
    exact lt_of_le_of_lt (mem_filter.1 hx).2 (mem_filter.1 hy).2
  · have hQpart : (Q₀.filter fun y => θ < b₁ y).card +
        (Q₀.filter fun y => b₁ y ≤ θ).card = Q₀.card := by
      have hdisj : Disjoint (Q₀.filter fun y => θ < b₁ y) (Q₀.filter fun y => b₁ y ≤ θ) := by
        rw [disjoint_filter]
        intro y _ h1 h2
        omega
      have hunion : Q₀.filter (fun y => θ < b₁ y) ∪ Q₀.filter (fun y => b₁ y ≤ θ) = Q₀ := by
        ext y
        simp only [mem_union, mem_filter]
        refine ⟨by rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy, fun hy => ?_⟩
        rcases lt_or_ge θ (b₁ y) with h | h
        · exact .inl ⟨hy, h⟩
        · exact .inr ⟨hy, h⟩
      rw [← card_union_of_disjoint hdisj, hunion]
    refine ⟨false, P₀.filter (fun x => θ ≤ a₁ x), Q₀.filter (fun y => b₁ y ≤ θ),
      filter_subset _ _, filter_subset _ _, hge_θ, by omega, fun x hx y hy => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx' := mem_filter.1 hx
    have hy' := mem_filter.1 hy
    rcases hcov x hx'.1 y hy'.1 with h1 | h2
    · exact absurd h1 (by omega)
    · exact h2

private abbrev SmallTriple (n m r : ℕ) : Type :=
  Σ I : {I : Finset (Fin n) // I.card ≤ r}, (I.val → Fin m) × (I.val → Bool)

private def smallTripleEncode {n m r : ℕ} :
    SmallTriple n m r → (Fin r → Option (Fin n × Fin m × Bool)) :=
  fun ⟨⟨I, _⟩, α, β⟩ k =>
    if hk : k.val < I.card then
      let v := I.orderIsoOfFin rfl ⟨k.val, hk⟩
      some (v.val, α v, β v)
    else none

private theorem smallTripleEncode_injective {n m r : ℕ} :
    Function.Injective (@smallTripleEncode n m r) := by
  intro ⟨⟨I₁, hI₁⟩, α₁, β₁⟩ ⟨⟨I₂, hI₂⟩, α₂, β₂⟩ h
  have hcard : I₁.card = I₂.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h0 := congrFun h ⟨I₁.card, lt_of_lt_of_le hlt hI₂⟩
      simp [smallTripleEncode, hlt] at h0
    · have h0 := congrFun h ⟨I₂.card, lt_of_lt_of_le hlt hI₁⟩
      simp [smallTripleEncode, hlt] at h0
  let e₁ := I₁.orderIsoOfFin rfl
  let e₂ := I₂.orderIsoOfFin rfl
  have hext : ∀ t : Fin I₁.card, (e₁ t).val = (e₂ (Fin.cast hcard t)).val := fun t => by
    have ht := congrFun h ⟨t.val, lt_of_lt_of_le t.isLt hI₁⟩
    have ht1 : t.val < I₁.card := t.isLt
    have ht2 : t.val < I₂.card := hcard ▸ t.isLt
    simp only [smallTripleEncode, dite_eq_left, ht1, ht2, Option.some.injEq, Prod.mk.injEq] at ht
    exact ht.1
  have hIeq : I₁ = I₂ := by
    ext v
    constructor
    · intro hv
      have he1 := hext (e₁.symm ⟨v, hv⟩)
      have hv1 : (e₁ (e₁.symm ⟨v, hv⟩)).val = v := by simp [e₁]
      rw [hv1] at he1
      rw [he1]
      exact (e₂ _).property
    · intro hv
      have h1 := hext (Fin.cast hcard.symm (e₂.symm ⟨v, hv⟩))
      have h2 : (e₂ (Fin.cast hcard (Fin.cast hcard.symm (e₂.symm ⟨v, hv⟩)))).val = v := by
        simp [e₂]
      rw [h2] at h1
      rw [← h1]
      exact (e₁ _).property
  subst hIeq
  have hα : α₁ = α₂ := by
    ext v
    have ht := congrFun h ⟨(e₁.symm v).val, lt_of_lt_of_le (e₁.symm v).isLt hI₁⟩
    simp only [smallTripleEncode, dite_eq_left, (e₁.symm v).isLt, Option.some.injEq,
      Prod.mk.injEq] at ht
    simpa [e₁] using congrArg Fin.val ht.2.1
  have hβ : β₁ = β₂ := by
    funext v
    have ht := congrFun h ⟨(e₁.symm v).val, lt_of_lt_of_le (e₁.symm v).isLt hI₁⟩
    simp only [smallTripleEncode, dite_eq_left, (e₁.symm v).isLt, Option.some.injEq,
      Prod.mk.injEq] at ht
    simpa [e₁] using ht.2.2
  subst hα
  subst hβ
  rfl

private theorem card_smallTriple_le {n m r d K : ℕ} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (hr : r ≤ d / 46) :
    Fintype.card (SmallTriple n m r) ≤ 2 ^ (22 * K * d) := by
  classical
  have hcard_le : Fintype.card (SmallTriple n m r) ≤
      Fintype.card (Fin r → Option (Fin n × Fin m × Bool)) :=
    Fintype.card_le_of_injective smallTripleEncode smallTripleEncode_injective
  have htarget :
      Fintype.card (Fin r → Option (Fin n × Fin m × Bool)) = (n * m * 2 + 1) ^ r := by
    simp [Fintype.card_option, Fintype.card_prod]
    ring
  have hbase : n * m * 2 + 1 ≤ 2 ^ (1003 * K) := by
    have hK0 : K ≠ 0 := by omega
    have h2K : 2 ≤ 2 ^ K := Nat.le_self_pow hK0 2
    calc n * m * 2 + 1
        ≤ 2 ^ K * 2 ^ (1000 * K) * 2 + 2 ^ K := by
          have : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
          rw [hm]
          gcongr
      _ ≤ 2 ^ (1002 * K) + 2 ^ K := by
          have h1 : 2 ^ K * 2 ^ (1000 * K) * 2 ≤ 2 ^ K * 2 ^ (1000 * K) * 2 ^ K :=
            Nat.mul_le_mul_left _ h2K
          have h2 : 2 ^ K * 2 ^ (1000 * K) * 2 ^ K = 2 ^ (1002 * K) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          linarith
      _ ≤ 2 ^ (1002 * K) + 2 ^ (1002 * K) :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)) _
      _ = 2 * 2 ^ (1002 * K) := by ring
      _ ≤ 2 ^ K * 2 ^ (1002 * K) := Nat.mul_le_mul_right _ h2K
      _ = 2 ^ (1003 * K) := by
          rw [← pow_add]
          congr 1
          omega
  have hexp : 1003 * K * r ≤ 22 * K * d := by
    have hdiv : 1003 * r ≤ 22 * d := by
      have h1 : 1003 * r ≤ 1003 * (d / 46) := Nat.mul_le_mul_left _ hr
      have h2 : 46 * (d / 46) ≤ d := Nat.mul_div_le d 46
      omega
    calc 1003 * K * r = K * (1003 * r) := by ring
      _ ≤ K * (22 * d) := Nat.mul_le_mul_left K hdiv
      _ = 22 * K * d := by ring
  refine hcard_le.trans ?_
  rw [htarget]
  calc (n * m * 2 + 1) ^ r
      ≤ (2 ^ (1003 * K)) ^ r := Nat.pow_le_pow_left hbase r
    _ = 2 ^ (1003 * K * r) := by rw [← pow_mul]
    _ ≤ 2 ^ (22 * K * d) := Nat.pow_le_pow_right (by decide) hexp

private theorem fixed_coord_card_le {n m : ℕ} {P : Finset (Fin n → Fin m)}
    {I : Finset (Fin n)} {α : Fin n → Fin m} (hfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i) :
    P.card ≤ m ^ (n - I.card) := by
  classical
  let proj : (Fin n → Fin m) → (↥Iᶜ → Fin m) := fun x i => x i.val
  have hinj : Set.InjOn proj (P : Set (Fin n → Fin m)) := by
    intro x hx y hy heq
    funext i
    by_cases hi : i ∈ I
    · rw [hfix x hx i hi, hfix y hy i hi]
    · exact congrFun heq ⟨i, mem_compl.2 hi⟩
  have hle : P.card ≤ Fintype.card (↥Iᶜ → Fin m) := by
    rw [← card_image_of_injOn hinj]
    exact card_le_univ _
  simpa [Fintype.card_fun, card_compl] using hle

private theorem coord_bound_of_dense {n m K E : ℕ} (hm : m = 2 ^ (1000 * K)) (_hK : 1 ≤ K)
    {I : Finset (Fin n)} {α : Fin n → Fin m} {P : Finset (Fin n → Fin m)}
    (hfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i)
    (hlt : ((m : ℝ) ^ n) < (2 : ℝ) ^ E * (P.card * ((2 : ℝ) ^ (20 * K)) ^ I.card)) :
    980 * K * I.card < E := by
  have hP_le : (P.card : ℝ) ≤ (m : ℝ) ^ (n - I.card) := by
    exact_mod_cast fixed_coord_card_le hfix
  have hI_le : I.card ≤ n := (card_le_univ I).trans_eq (Fintype.card_fin n)
  have hm_pos : (0 : ℝ) < m := by
    rw [hm]; positivity
  have hm_eq : (m : ℝ) ^ n = (m : ℝ) ^ (n - I.card) * (m : ℝ) ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel hI_le]
  have hlt1 : (m : ℝ) ^ (n - I.card) * (m : ℝ) ^ I.card <
      (2 : ℝ) ^ E * ((m : ℝ) ^ (n - I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card) := by
    rw [← hm_eq]
    have hτnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (20 * K)) ^ I.card := by positivity
    have hmul : (P.card : ℝ) * ((2 : ℝ) ^ (20 * K)) ^ I.card ≤
        (m : ℝ) ^ (n - I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card :=
      mul_le_mul_of_nonneg_right hP_le hτnn
    exact hlt.trans_le (mul_le_mul_of_nonneg_left hmul (by positivity))
  have hlt2 : (m : ℝ) ^ I.card < (2 : ℝ) ^ E * ((2 : ℝ) ^ (20 * K)) ^ I.card := by
    have hm_sub_pos : (0 : ℝ) < (m : ℝ) ^ (n - I.card) := pow_pos hm_pos _
    nlinarith
  have hpow : (2 : ℝ) ^ (980 * K * I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card =
      (m : ℝ) ^ I.card := by
    rw [hm]
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [← hpow] at hlt2
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (20 * K)) ^ I.card := by positivity
  have hlt3 : (2 : ℝ) ^ (980 * K * I.card) < (2 : ℝ) ^ E := lt_of_mul_lt_mul_right hlt2 hpos.le
  by_contra hge
  push Not at hge
  exact absurd (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) (not_le_of_gt hlt3)

private structure OuterPiece (n m : ℕ) where
  I : Finset (Fin n)
  α : Fin n → Fin m
  P : Finset (Fin n → Fin m)

private noncomputable def outerDecomp {n m K : ℕ} (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (thresh : ℕ) (W : Finset (Fin n → Fin m)) :
      { res : List (OuterPiece n m) × Finset (Fin n → Fin m) //
        res.2 ⊆ W ∧ res.2.card ≤ thresh ∧
        (∀ q ∈ res.1, q.P ⊆ W ∧ q.P.Nonempty ∧
          (∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i) ∧
          IsDense ((2 : ℝ) ^ (20 * K)) q.Iᶜ q.P ∧
          ((thresh + 1 : ℕ) : ℝ) ≤ q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card) ∧
        (∀ x ∈ W, x ∈ res.2 ∨ ∃ q ∈ res.1, x ∈ q.P) ∧
        res.1.Pairwise (fun q₁ q₂ => Disjoint q₁.P q₂.P) ∧
        (res.1.map fun q => q.P.card).sum ≤ W.card } :=
  if hW : W.card ≤ thresh then
    ⟨([], W), Subset.rfl, hW, by simp, fun x hx => .inl hx, List.Pairwise.nil, by simp⟩
  else by
    have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    have hex := exists_dense_agreeOn (τ := (2 : ℝ) ^ (20 * K)) (F := univ) (W := W)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (20 * K)) hWne
    let I := hex.choose
    let α := hex.choose_spec.choose
    let P := agreeOn W I α
    have hP_sub : P ⊆ W := filter_subset _ _
    have hP_ne : P.Nonempty := hex.choose_spec.choose_spec.2.1
    have hW_lt : (W \ P).card < W.card :=
      card_lt_card (sdiff_ssubset hP_sub hP_ne)
    let rest := outerDecomp hK hm thresh (W \ P)
    let q₀ : OuterPiece n m := ⟨I, α, P⟩
    refine ⟨(q₀ :: rest.val.1, rest.val.2), rest.property.1.trans sdiff_subset, rest.property.2.1,
        ?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · refine ⟨hP_sub, hP_ne, fun x hx i hi => (mem_filter.1 hx).2 i hi, ?_, ?_⟩
        · simpa only [compl_eq_univ_sdiff] using hex.choose_spec.choose_spec.2.2.2.2.1
        · have hth : ((thresh + 1 : ℕ) : ℝ) ≤ W.card := by
            exact_mod_cast (by omega : thresh + 1 ≤ W.card)
          exact hth.trans (hex.choose_spec.choose_spec.2.2.2.2.2)
      · obtain ⟨hs, hne, hfx, hdn, hbd⟩ := rest.property.2.2.1 q hq'
        exact ⟨hs.trans sdiff_subset, hne, hfx, hdn, hbd⟩
    · intro x hx
      by_cases hxP : x ∈ P
      · exact .inr ⟨q₀, List.mem_cons_self, hxP⟩
      · rcases rest.property.2.2.2.1 x (mem_sdiff.2 ⟨hx, hxP⟩) with herr | ⟨q, hq, hxq⟩
        · exact .inl herr
        · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
    · refine List.pairwise_cons.2 ⟨fun q hq => ?_, rest.property.2.2.2.2.1⟩
      exact disjoint_sdiff_self_right.mono_right (rest.property.2.2.1 q hq).1
    · have hpart := card_sdiff_add_card_eq_card hP_sub
      have hsum := rest.property.2.2.2.2.2
      simp only [List.map_cons, List.sum_cons, q₀]
      omega
termination_by W.card
decreasing_by all_goals exact hW_lt

private noncomputable def innerPeel {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (a_u : (Fin n → Fin m) → ℤ)
    (q : OuterPiece n m) (hq_card : m ^ n ≤ 2 ^ (11 * K * d) * q.P.card)
    (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (thresh : ℕ) (hthresh : q.P.card < 2 ^ (10 * K * d) * (thresh + 1))
    (W : Finset (Fin n → Fin m)) (hWsub : W ⊆ q.P) :
      { W_err : Finset (Fin n → Fin m) //
        W_err ⊆ W ∧ W_err.card ≤ thresh ∧
        ∀ x ∈ W \ W_err, ∃ (I' : Finset (Fin n)) (α' : Fin n → Fin m)
          (P' : Finset (Fin n → Fin m)),
          P' ⊆ q.P ∧ x ∈ P' ∧ P'.Nonempty ∧ I'.card ≤ d / 46 ∧
          (∀ z ∈ P', ∀ i ∈ I', z i = α' i) ∧
          IsDense ((2 : ℝ) ^ (20 * K)) I'ᶜ P' ∧
          (∀ z ∈ P', a_u z ≤ a_u x) } :=
  if hW : W.card ≤ thresh then
    ⟨W, Subset.rfl, hW, fun x hx => absurd (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2⟩
  else by
    have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    have hτ1 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * K) := one_le_pow₀ (by norm_num)
    have hex := exists_dense_agreeOn (τ := (2 : ℝ) ^ (20 * K)) (F := q.Iᶜ) (W := W)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (20 * K)) hWne
    let I₁ := hex.choose
    let α₁ := hex.choose_spec.choose
    let P' := agreeOn W I₁ α₁
    have hI₁_sub : I₁ ⊆ q.Iᶜ := hex.choose_spec.choose_spec.1
    have hP'_sub_W : P' ⊆ W := filter_subset _ _
    have hP'_ne : P'.Nonempty := hex.choose_spec.choose_spec.2.1
    let hexMax := Finset.exists_max_image P' a_u hP'_ne
    let zStar := hexMax.choose
    have hzStar_P' : zStar ∈ P' := hexMax.choose_spec.1
    have hzStar_W : zStar ∈ W := hP'_sub_W hzStar_P'
    have hzStar_max : ∀ z ∈ P', a_u z ≤ a_u zStar := hexMax.choose_spec.2
    have hW_erase_lt : (W.erase zStar).card < W.card := card_erase_lt_of_mem hzStar_W
    let rest := innerPeel d hK hm a_u q hq_card hq_fix thresh hthresh (W.erase zStar)
      ((erase_subset _ _).trans hWsub)
    refine ⟨rest.val, rest.property.1.trans (erase_subset _ _), rest.property.2.1, fun x hx => ?_⟩
    obtain ⟨hxW, hxErr⟩ := mem_sdiff.1 hx
    by_cases hxz : x = zStar
    · subst hxz
      let I' := q.I ∪ I₁
      let α' := fun i => if i ∈ q.I then q.α i else α₁ i
      have hdisj : Disjoint q.I I₁ := disjoint_compl_right.mono_right hI₁_sub
      have hfix' : ∀ z ∈ P', ∀ i ∈ I', z i = α' i := fun z hz i hi => by
        dsimp only [α']
        split_ifs with hiq
        · exact hq_fix z (hP'_sub_W.trans hWsub hz) i hiq
        · have hi1 : i ∈ I₁ := (mem_union.1 hi).resolve_left hiq
          exact (mem_filter.1 hz).2 i hi1
      refine ⟨I', α', P', hP'_sub_W.trans hWsub, hzStar_P', hP'_ne, ?_, hfix', ?_, hzStar_max⟩
      · have hI'_card : I'.card = q.I.card + I₁.card := card_union_of_disjoint hdisj
        have hW_ge : ((thresh + 1 : ℕ) : ℝ) ≤ W.card := by
          exact_mod_cast (by omega : thresh + 1 ≤ W.card)
        have hmn_lt : (m : ℝ) ^ n <
            (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ I'.card) := by
          have h1 : (m : ℝ) ^ n < (2 : ℝ) ^ (21 * K * d) * W.card := by
            have hqR : (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := by
              exact_mod_cast hq_card
            have htR : (q.P.card : ℝ) < (2 : ℝ) ^ (10 * K * d) * (thresh + 1 : ℕ) := by
              exact_mod_cast hthresh
            calc (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := hqR
              _ < (2 : ℝ) ^ (11 * K * d) * ((2 : ℝ) ^ (10 * K * d) * (thresh + 1 : ℕ)) :=
                  mul_lt_mul_of_pos_left htR (pow_pos (by norm_num) _)
              _ ≤ (2 : ℝ) ^ (11 * K * d) * ((2 : ℝ) ^ (10 * K * d) * W.card) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hW_ge (pow_nonneg (by norm_num) _))
                    (pow_nonneg (by norm_num) _)
              _ = (2 : ℝ) ^ (21 * K * d) * W.card := by
                  rw [← mul_assoc, ← pow_add]; congr 2; ring
          have h2 := hex.choose_spec.choose_spec.2.2.2.2.2
          have hτI : ((2 : ℝ) ^ (20 * K)) ^ I₁.card ≤ ((2 : ℝ) ^ (20 * K)) ^ I'.card :=
            pow_le_pow_right₀ hτ1 (by rw [hI'_card]; omega)
          calc (m : ℝ) ^ n < (2 : ℝ) ^ (21 * K * d) * W.card := h1
            _ ≤ (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ I₁.card) :=
                mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
            _ ≤ (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ I'.card) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hτI (Nat.cast_nonneg _))
                  (pow_nonneg (by norm_num) _)
        have hbound := coord_bound_of_dense hm hK hfix' hmn_lt
        have hdiv : 980 * I'.card < 21 * d := by nlinarith
        omega
      · have hcompl : I'ᶜ = q.Iᶜ \ I₁ := by
          dsimp only [I']
          rw [compl_union, ← sdiff_eq_inter_compl]
        rw [hcompl]
        exact hex.choose_spec.choose_spec.2.2.2.2.1
    · exact rest.property.2.2 x (mem_sdiff.2 ⟨mem_erase.2 ⟨hxz, hxW⟩, hxErr⟩)
termination_by W.card
decreasing_by all_goals exact hW_erase_lt

private theorem outerPiece_card_lower {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (q : OuterPiece n m) (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (hbd : (m : ℝ) ^ n <
      (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card)) :
    m ^ n ≤ 2 ^ (11 * K * d) * q.P.card := by
  have hI_bound := coord_bound_of_dense hm hK hq_fix hbd
  have hdiv : 980 * q.I.card < 10 * d := by nlinarith
  have hτ_le : ((2 : ℝ) ^ (20 * K)) ^ q.I.card ≤ (2 : ℝ) ^ (K * d) := by
    rw [← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : 20 * q.I.card ≤ d := by omega
    calc 20 * K * q.I.card = K * (20 * q.I.card) := by ring
      _ ≤ K * d := Nat.mul_le_mul_left K this
  have hR : (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := by
    calc (m : ℝ) ^ n
        ≤ (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card) := hbd.le
      _ ≤ (2 : ℝ) ^ (10 * K * d) * (q.P.card * (2 : ℝ) ^ (K * d)) := by gcongr
      _ = (2 : ℝ) ^ (11 * K * d) * q.P.card := by
          have : (2 : ℝ) ^ (10 * K * d) * (q.P.card * (2 : ℝ) ^ (K * d)) =
              ((2 : ℝ) ^ (10 * K * d) * (2 : ℝ) ^ (K * d)) * q.P.card := by ring
          rw [this, ← pow_add]
          congr 2; ring
  exact_mod_cast hR

private theorem card_foldr_union_le {α β : Type*} [DecidableEq β]
    (L : List α) (f : α → Finset β) :
    (L.foldr (fun q acc => f q ∪ acc) ∅).card ≤ (L.map fun q => (f q).card).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem subset_foldr_union {α β : Type*} [DecidableEq β]
    {L : List α} (f : α → Finset β) {q : α} (hq : q ∈ L) :
    f q ⊆ L.foldr (fun r acc => f r ∪ acc) ∅ := by
  induction L with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.1 hq with rfl | hrs
    · exact subset_union_left
    · exact (ih hrs).trans subset_union_right

private theorem outerDecomp_piece_card_lower {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (X' : Finset (Fin n → Fin m)) {q : OuterPiece n m}
    (hq : q ∈ (outerDecomp (n := n) (m := m) (K := K) hK hm (m ^ n / 2 ^ (10 * K * d)) X').val.1) :
    m ^ n ≤ 2 ^ (11 * K * d) * q.P.card := by
  have hthresh_lt : (m : ℝ) ^ n <
      (2 : ℝ) ^ (10 * K * d) * (((m ^ n / 2 ^ (10 * K * d) + 1 : ℕ)) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (m ^ n) (Nat.two_pow_pos (10 * K * d))
  obtain ⟨_, _, hfx, _, hbd⟩ :=
    (outerDecomp (n := n) (m := m) (K := K) hK hm (m ^ n / 2 ^ (10 * K * d)) X').property.2.2.1 q hq
  exact outerPiece_card_lower d hK hm q hfx (hthresh_lt.trans_le (by gcongr))

private noncomputable def stepNodeXPeel {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) (q : OuterPiece n m) : Finset (Fin n → Fin m) :=
  open Classical in
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp (n := n) (m := m) (K := K) hK hm (m ^ n / 2 ^ (10 * K * d)) X'
  if hq : q ∈ out.val.1 then
    (innerPeel d hK hm a_u q (outerDecomp_piece_card_lower d hK hm X' hq)
      (out.property.2.2.1 q hq).2.2.1 (q.P.card / 2 ^ (10 * K * d))
      (Nat.lt_mul_div_succ q.P.card (Nat.two_pow_pos (10 * K * d))) q.P Subset.rfl).val
  else ∅

private noncomputable def stepNodeXSet {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) : Finset (Fin n → Fin m) :=
  open Classical in
  let out := outerDecomp (n := n) (m := m) (K := K) hK hm (m ^ n / 2 ^ (10 * K * d))
    ((univ : Finset (Fin n → Fin m)) \ prevX)
  out.val.2 ∪ out.val.1.foldr (fun q acc => stepNodeXPeel d hK hm a_u prevX q ∪ acc) ∅

private theorem stepNodeXSet_card_le {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) :
    (stepNodeXSet d hK hm a_u prevX).card * 2 ^ (10 * K * d) ≤ 2 * m ^ n := by
  classical
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp (n := n) (m := m) (K := K) hK hm (m ^ n / 2 ^ (10 * K * d)) X'
  let peel := stepNodeXPeel d hK hm a_u prevX
  let errIn := out.val.1.foldr (fun q acc => peel q ∪ acc) ∅
  have houtC : out.val.2.card * 2 ^ (10 * K * d) ≤ m ^ n :=
    (Nat.mul_le_mul_right _ out.property.2.1).trans (Nat.div_mul_le_self _ _)
  have hpeelC : ∀ q ∈ out.val.1, (peel q).card * 2 ^ (10 * K * d) ≤ q.P.card := by
    intro q hq
    dsimp only [peel, stepNodeXPeel]
    split_ifs with h
    · have hle := (innerPeel d hK hm a_u q (outerDecomp_piece_card_lower d hK hm X' h)
        (out.property.2.2.1 q h).2.2.1 (q.P.card / 2 ^ (10 * K * d))
        (Nat.lt_mul_div_succ q.P.card (Nat.two_pow_pos (10 * K * d))) q.P Subset.rfl).property.2.1
      exact (Nat.mul_le_mul_right _ hle).trans (Nat.div_mul_le_self _ _)
    · exact absurd hq h
  have hlistC : ∀ (Ls : List (OuterPiece n m)), (∀ q ∈ Ls, q ∈ out.val.1) →
      (Ls.map fun q => (peel q).card).sum * 2 ^ (10 * K * d) ≤
        (Ls.map fun q => q.P.card).sum := by
    intro Ls
    induction Ls with
    | nil =>
      intro _
      simp
    | cons q qs ih =>
      intro hqs
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact Nat.add_le_add (hpeelC q (hqs q List.mem_cons_self))
        (ih fun r hr => hqs r (List.mem_cons_of_mem _ hr))
  have hinC : errIn.card * 2 ^ (10 * K * d) ≤ m ^ n := by
    calc errIn.card * 2 ^ (10 * K * d)
        ≤ (out.val.1.map fun q => (peel q).card).sum * 2 ^ (10 * K * d) :=
          Nat.mul_le_mul_right _ (card_foldr_union_le out.val.1 peel)
      _ ≤ (out.val.1.map fun q => q.P.card).sum := hlistC out.val.1 fun _ h => h
      _ ≤ X'.card := out.property.2.2.2.2.2
      _ ≤ m ^ n := by simpa [Fintype.card_fun] using card_le_univ X'
  calc (stepNodeXSet d hK hm a_u prevX).card * 2 ^ (10 * K * d)
      ≤ (out.val.2.card + errIn.card) * 2 ^ (10 * K * d) :=
        Nat.mul_le_mul_right _ (card_union_le _ _)
    _ = out.val.2.card * 2 ^ (10 * K * d) + errIn.card * 2 ^ (10 * K * d) := add_mul _ _ _
    _ ≤ m ^ n + m ^ n := Nat.add_le_add houtC hinC
    _ = 2 * m ^ n := by ring

private theorem stepNodeXSet_lookup {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) {x : Fin n → Fin m}
    (hxPrev : x ∉ prevX) (hxErr : x ∉ stepNodeXSet d hK hm a_u prevX) :
    ∃ (I' : Finset (Fin n)) (α' : Fin n → Fin m) (P' : Finset (Fin n → Fin m)),
      P' ⊆ univ \ prevX ∧ x ∈ P' ∧ P'.Nonempty ∧ I'.card ≤ d / 46 ∧
      (∀ z ∈ P', ∀ i ∈ I', z i = α' i) ∧
      IsDense ((2 : ℝ) ^ (20 * K)) I'ᶜ P' ∧
      (∀ z ∈ P', a_u z ≤ a_u x) := by
  classical
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp (n := n) (m := m) (K := K) hK hm (m ^ n / 2 ^ (10 * K * d)) X'
  let peel := stepNodeXPeel d hK hm a_u prevX
  have hxNotOut : x ∉ out.val.2 := fun h => hxErr (mem_union_left _ h)
  have hxNotIn : x ∉ out.val.1.foldr (fun q acc => peel q ∪ acc) ∅ :=
    fun h => hxErr (mem_union_right _ h)
  rcases out.property.2.2.2.1 x (mem_sdiff.2 ⟨mem_univ x, hxPrev⟩) with h | ⟨q, hqL, hxq⟩
  · exact absurd h hxNotOut
  · have hnotPeel : x ∉ peel q := fun h => hxNotIn (subset_foldr_union peel hqL h)
    let inRes := innerPeel d hK hm a_u q (outerDecomp_piece_card_lower d hK hm X' hqL)
      (out.property.2.2.1 q hqL).2.2.1 (q.P.card / 2 ^ (10 * K * d))
      (Nat.lt_mul_div_succ q.P.card (Nat.two_pow_pos (10 * K * d))) q.P Subset.rfl
    have hnotIn : x ∉ inRes.val := by
      dsimp only [peel, stepNodeXPeel] at hnotPeel
      split_ifs at hnotPeel with h
      · exact hnotPeel
      · exact absurd hqL h
    obtain ⟨I', α', P', hPq, hxP', hP'ne, hIc, hfix', hdn', hmax⟩ :=
      inRes.property.2.2 x (mem_sdiff.2 ⟨hxq, hnotIn⟩)
    exact ⟨I', α', P', hPq.trans (out.property.2.2.1 q hqL).1, hxP', hP'ne, hIc, hfix', hdn', hmax⟩

private noncomputable def stepNodeYAllow {n m : ℕ} (d : ℕ)
    (prevY : Finset (Fin n → Fin m → Bool)) (t : SmallTriple n m (d / 46)) :
    Finset (Fin n → Fin m → Bool) :=
  open Classical in
  ((univ : Finset (Fin n → Fin m → Bool)) \ prevY).filter fun y =>
    ∀ i : t.1.val, y i.val (t.2.1 i) = t.2.2 i

private noncomputable def stepNodeYBad {n m K : ℕ} (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool))
    (t : SmallTriple n m (d / 46)) : Finset (Fin n → Fin m → Bool) :=
  open Classical in
  (stepNodeYAllow d prevY t).filter fun y =>
    ((stepNodeYAllow d prevY t).filter fun y' => b_u y ≤ b_u y').card * 2 ^ (40 * K * d) <
      2 ^ (m * n)

private noncomputable def stepNodeYSet {n m K : ℕ} (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool)) :
    Finset (Fin n → Fin m → Bool) :=
  open Classical in
  (univ : Finset (SmallTriple n m (d / 46))).biUnion (stepNodeYBad (K := K) d b_u prevY)

private theorem stepNodeYSet_card_le {n m K : ℕ} (d : ℕ) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (b_u : (Fin n → Fin m → Bool) → ℤ)
    (prevY : Finset (Fin n → Fin m → Bool)) :
    (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (18 * K * d) ≤ 2 ^ (m * n) := by
  classical
  have hbad_card : ∀ t : SmallTriple n m (d / 46),
      (stepNodeYBad (K := K) d b_u prevY t).card * 2 ^ (40 * K * d) ≤ 2 ^ (m * n) := by
    intro t
    by_cases hne : (stepNodeYBad (K := K) d b_u prevY t).Nonempty
    · obtain ⟨yMin, hyMin, hmin⟩ :=
        Finset.exists_min_image (stepNodeYBad (K := K) d b_u prevY t) b_u hne
      have hsub : stepNodeYBad (K := K) d b_u prevY t ⊆
          (stepNodeYAllow d prevY t).filter fun y' => b_u yMin ≤ b_u y' :=
        fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, hmin y hy⟩
      exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (mem_filter.1 hyMin).2.le
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, zero_mul]
      exact Nat.zero_le _
  have hsum_le : (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (40 * K * d) ≤
      2 ^ (22 * K * d) * 2 ^ (m * n) := by
    calc (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (40 * K * d)
        ≤ (∑ t : SmallTriple n m (d / 46),
            (stepNodeYBad (K := K) d b_u prevY t).card) * 2 ^ (40 * K * d) :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ t : SmallTriple n m (d / 46),
            (stepNodeYBad (K := K) d b_u prevY t).card * 2 ^ (40 * K * d) := sum_mul _ _ _
      _ ≤ ∑ _t : SmallTriple n m (d / 46), 2 ^ (m * n) := sum_le_sum fun t _ => hbad_card t
      _ = Fintype.card (SmallTriple n m (d / 46)) * 2 ^ (m * n) := by simp [smul_eq_mul]
      _ ≤ 2 ^ (22 * K * d) * 2 ^ (m * n) :=
          Nat.mul_le_mul_right _ (card_smallTriple_le hn hK hm le_rfl)
  have hsplit : 2 ^ (40 * K * d) = 2 ^ (18 * K * d) * 2 ^ (22 * K * d) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc, mul_comm (2 ^ (22 * K * d)) (2 ^ (m * n))] at hsum_le
  exact Nat.le_of_mul_le_mul_right hsum_le (by positivity)

private theorem stepNodeYSet_lower {n m K : ℕ} (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool))
    {I : Finset (Fin n)} {α : Fin n → Fin m} {β : Fin n → Bool} (hI : I.card ≤ d / 46)
    {y : Fin n → Fin m → Bool} (hyPrev : y ∉ prevY)
    (hyErr : y ∉ stepNodeYSet (K := K) d b_u prevY) (hyAllow : ∀ i ∈ I, y i (α i) = β i) :
    2 ^ (m * n) ≤ 2 ^ (40 * K * d) *
      (((univ \ prevY).filter fun y' =>
        (∀ i ∈ I, y' i (α i) = β i) ∧ b_u y ≤ b_u y')).card := by
  classical
  let t : SmallTriple n m (d / 46) := ⟨⟨I, hI⟩, fun i => α i.val, fun i => β i.val⟩
  have hyAllowT : y ∈ stepNodeYAllow d prevY t :=
    mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ y, hyPrev⟩, fun i => hyAllow i.val i.property⟩
  have hyNotBad : y ∉ stepNodeYBad (K := K) d b_u prevY t :=
    fun h => hyErr (mem_biUnion.2 ⟨t, mem_univ t, h⟩)
  simp only [stepNodeYBad, mem_filter, not_and, not_lt] at hyNotBad
  have hyNotBad' := hyNotBad hyAllowT
  have heq : ((stepNodeYAllow d prevY t).filter fun y' => b_u y ≤ b_u y') =
      (univ \ prevY).filter fun y' => (∀ i ∈ I, y' i (α i) = β i) ∧ b_u y ≤ b_u y' := by
    ext y'
    simp only [stepNodeYAllow, mem_filter]
    exact ⟨fun ⟨⟨hy1, hy2⟩, hy3⟩ => ⟨hy1, fun i hi => hy2 ⟨i, hi⟩, hy3⟩,
      fun ⟨hy1, hy2, hy3⟩ => ⟨⟨hy1, fun i => hy2 i.val i.property⟩, hy3⟩⟩
  rw [← heq]
  linarith

private noncomputable def cumErrors {n m K s : ℕ} {φ : CNF (Fin n)} (d : ℕ)
    (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch (n := n) φ m) s) :
    ℕ → Finset (Fin n → Fin m) × Finset (Fin n → Fin m → Bool)
  | 0 => (∅, ∅)
  | u + 1 =>
    let prev := cumErrors d hK hm D u
    if hu : u < s then
      (prev.1 ∪ stepNodeXSet d hK hm (D.aliceWeight ⟨u, hu⟩) prev.1,
       prev.2 ∪ stepNodeYSet (K := K) d (D.bobWeight ⟨u, hu⟩) prev.2)
    else prev

private theorem cumErrors_mono {n m K s : ℕ} {φ : CNF (Fin n)} (d : ℕ)
    (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) {u v : ℕ} (huv : u ≤ v) :
    (cumErrors d hK hm D u).1 ⊆ (cumErrors d hK hm D v).1 ∧
      (cumErrors d hK hm D u).2 ⊆ (cumErrors d hK hm D v).2 := by
  induction huv with
  | refl => exact ⟨Subset.rfl, Subset.rfl⟩
  | @step k _ ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
    · dsimp only [cumErrors]
      split_ifs <;> [exact subset_union_left; exact Subset.rfl]
    · dsimp only [cumErrors]
      split_ifs <;> [exact subset_union_left; exact Subset.rfl]

private theorem cumErrors_card_le {n m K s : ℕ} {φ : CNF (Fin n)} (d : ℕ)
    (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) (u : ℕ) :
    (cumErrors d hK hm D u).1.card * 2 ^ (10 * K * d) ≤ u * (2 * m ^ n) ∧
      (cumErrors d hK hm D u).2.card * 2 ^ (18 * K * d) ≤ u * 2 ^ (m * n) := by
  induction u with
  | zero => simp [cumErrors]
  | succ u ih =>
    have stepCard : ∀ {α : Type} [DecidableEq α] (prev step : Finset α) (W M : ℕ),
        prev.card * W ≤ u * M → step.card * W ≤ M → (prev ∪ step).card * W ≤ (u + 1) * M :=
      fun prev step W M h1 h2 =>
        calc (prev ∪ step).card * W ≤ (prev.card + step.card) * W :=
              Nat.mul_le_mul_right _ (card_union_le prev step)
          _ = prev.card * W + step.card * W := add_mul _ _ _
          _ ≤ u * M + M := Nat.add_le_add h1 h2
          _ = (u + 1) * M := by ring
    dsimp only [cumErrors]
    split_ifs with hu
    · exact ⟨stepCard _ _ _ _ ih.1 (stepNodeXSet_card_le d hK hm (D.aliceWeight ⟨u, hu⟩) _),
        stepCard _ _ _ _ ih.2 (stepNodeYSet_card_le d hn hK hm (D.bobWeight ⟨u, hu⟩) _)⟩
    · exact ⟨ih.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ u)),
        ih.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩

private theorem stepNodeX_lookup_below {n m K s : ℕ} {φ : CNF (Fin n)} (d : ℕ)
    (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s)
    {u : Fin s} {x : Fin n → Fin m} (hx : x ∉ (cumErrors d hK hm D (u.val + 1)).1) :
    ∃ (I' : Finset (Fin n)) (α' : Fin n → Fin m) (P' : Finset (Fin n → Fin m)),
      P' ⊆ univ \ (cumErrors d hK hm D u.val).1 ∧
      x ∈ P' ∧ P'.Nonempty ∧ I'.card ≤ d / 46 ∧
      (∀ z ∈ P', ∀ i ∈ I', z i = α' i) ∧
      IsDense ((2 : ℝ) ^ (20 * K)) I'ᶜ P' ∧
      (∀ z ∈ P', D.aliceWeight u z ≤ D.aliceWeight u x) := by
  have hx' : x ∉ (cumErrors d hK hm D u.val).1 ∪
      stepNodeXSet d hK hm (D.aliceWeight u) (cumErrors d hK hm D u.val).1 := by
    simpa [cumErrors, dite_eq_left, u.isLt] using hx
  exact stepNodeXSet_lookup d hK hm (D.aliceWeight u) (cumErrors d hK hm D u.val).1
    (fun h => hx' (mem_union_left _ h)) (fun h => hx' (mem_union_right _ h))

private theorem stepNodeY_below {n m K s : ℕ} {φ : CNF (Fin n)} (d : ℕ)
    (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s)
    {u : Fin s} {I : Finset (Fin n)} {α : Fin n → Fin m} {β : Fin n → Bool}
    (hI : I.card ≤ d / 46) {y : Fin n → Fin m → Bool}
    (hy : y ∉ (cumErrors d hK hm D (u.val + 1)).2)
    (hyAllow : ∀ i ∈ I, y i (α i) = β i) :
    2 ^ (m * n) ≤ 2 ^ (40 * K * d) *
      (((univ \ (cumErrors d hK hm D u.val).2).filter fun y' =>
        (∀ i ∈ I, y' i (α i) = β i) ∧ D.bobWeight u y ≤ D.bobWeight u y')).card := by
  have hy' : y ∉ (cumErrors d hK hm D u.val).2 ∪
      stepNodeYSet (K := K) d (D.bobWeight u) (cumErrors d hK hm D u.val).2 := by
    simpa [cumErrors, dite_eq_left, u.isLt] using hy
  exact stepNodeYSet_lower (K := K) d (D.bobWeight u) (cumErrors d hK hm D u.val).2 hI
    (fun h => hy' (mem_union_left _ h)) (fun h => hy' (mem_union_right _ h)) hyAllow

private structure GoodState {n m K s w₀ : ℕ} (d : ℕ) (φ : CNF (Fin n))
    (S : CNF.DuplicatorStrategy φ (w₀ + 1)) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) (v : Fin s) where
  I : Finset (Fin n)
  hI : I.card ≤ d / 46
  α : Fin n → Fin m
  ρ : Fin n → Bool
  hMem : S.Mem ρ I
  P : Finset (Fin n → Fin m)
  hPne : P.Nonempty
  hPsub : P ⊆ univ \ (cumErrors d hK hm D v.val).1
  hPfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i
  hPdense : IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) Iᶜ P
  Q : Finset (Fin n → Fin m → Bool)
  hQsub : Q ⊆ univ \ (cumErrors d hK hm D v.val).2
  hQallow : ∀ y ∈ Q, ∀ i ∈ I, y i (α i) = ρ i
  hQcard : 2 ^ (m * n) ≤ 2 ^ (40 * K * d) * Q.card
  hTri : ∀ x ∈ P, ∀ y ∈ Q, D.aliceWeight v x < D.bobWeight v y

private theorem spread_condition {n K d : ℕ} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hd : d ≤ n) :
    16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
  have hd2K : d ≤ 2 ^ K := hd.trans hn
  have hK2K : K ≤ 2 ^ K := (Nat.lt_pow_self (a := 2) (n := K) (by decide)).le
  have h1_le : 1 ≤ 2 ^ K * 2 ^ K :=
    (Nat.one_le_pow K 2 (by decide)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos K))
  have hKd : K * d ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul hK2K hd2K
  have h40 : 40 * K * d + 2 ≤ 42 * (2 ^ K * 2 ^ K) := by nlinarith
  have hnat : 8 * (16 * n * (40 * K * d + 2)) ≤ 3 * 2 ^ (20 * K) := by
    have h13 : 16 * n * (40 * K * d + 2) ≤ 2 ^ (13 * K) :=
      calc 16 * n * (40 * K * d + 2)
          ≤ 16 * 2 ^ K * (42 * (2 ^ K * 2 ^ K)) := by gcongr
        _ = 672 * 2 ^ (3 * K) := by ring
        _ ≤ 2 ^ 10 * 2 ^ (3 * K) := by gcongr; decide
        _ ≤ 2 ^ (10 * K) * 2 ^ (3 * K) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (13 * K) := by
            rw [← pow_add]
            congr 1
            ring
    have hpow : 8 * 2 ^ (13 * K) ≤ 2 ^ (20 * K) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 8 * (16 * n * (40 * K * d + 2))
        ≤ 8 * 2 ^ (13 * K) := Nat.mul_le_mul_left 8 h13
      _ ≤ 2 ^ (20 * K) := hpow
      _ ≤ 3 * 2 ^ (20 * K) := by omega
  have hR : (8 : ℝ) * (16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)) ≤
      3 * (2 : ℝ) ^ (20 * K) := by
    push_cast
    cast_linarith [hnat]
  linarith

private theorem isDense_mono_rate {n m : ℕ} {τ τ' : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} (h : τ' ≤ τ) (h0 : 0 ≤ τ') (hd : IsDense τ F X) :
    IsDense τ' F X := by
  intro J hJ hJne α
  have h1 := hd J hJ hJne α
  have h2 : τ' ^ J.card ≤ τ ^ J.card := pow_le_pow_left₀ h0 h _
  have h3 : (0 : ℝ) ≤ ((X.filter fun x => ∀ i ∈ J, x i = α i).card : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left h2 h3).trans h1

private theorem exists_fix_blocks_of_card_ge {n m : ℕ}
    (B : Finset (Fin n → Fin m → Bool)) (I : Finset (Fin n))
    (α : Fin n → Fin m) (ρ : Fin n → Bool) (D_Q : ℕ)
    (hBallow : ∀ y ∈ B, ∀ i ∈ I, y i (α i) = ρ i)
    (hBcard : 2 ^ (m * n) ≤ 2 ^ D_Q * B.card) :
    ∃ Yf ⊆ B, (∀ y ∈ Yf, ∀ y' ∈ Yf, ∀ i ∉ Iᶜ, y i = y' i) ∧
      (2 : ℝ) ^ (Iᶜ.card * m) ≤ (2 : ℝ) ^ D_Q * Yf.card := by
  classical
  have hB_eq : allowing B I α ρ = B := filter_true_of_mem hBallow
  obtain ⟨η, _, hYf_card⟩ := exists_fix_blocks B I α ρ
  let Yf := B.filter fun y => ∀ i ∈ I, y i = η i
  rw [hB_eq] at hYf_card
  refine ⟨Yf, filter_subset _ _, fun y hy y' hy' i hi => ?_, ?_⟩
  · simp only [mem_compl, not_not] at hi
    rw [(mem_filter.1 hy).2 i hi, (mem_filter.1 hy').2 i hi]
  · have hsplit : m * n = Iᶜ.card * m + I.card * m := by
      have : Iᶜ.card + I.card = n := by rw [card_compl_add_card, Fintype.card_fin]
      calc m * n = n * m := mul_comm _ _
        _ = (Iᶜ.card + I.card) * m := by rw [this]
        _ = Iᶜ.card * m + I.card * m := add_mul _ _ _
    have h1 : (2 : ℝ) ^ (Iᶜ.card * m) * (2 : ℝ) ^ (I.card * m) ≤
        (2 : ℝ) ^ D_Q * (Yf.card * (2 : ℝ) ^ (m * I.card)) := by
      have hA : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ D_Q * B.card := by exact_mod_cast hBcard
      have hC : (B.card : ℝ) ≤ (Yf.card : ℝ) * (2 : ℝ) ^ (m * I.card) := by
        simpa only [Yf] using hYf_card
      rw [← pow_add, ← hsplit]
      exact hA.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    rw [mul_comm m I.card] at h1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (I.card * m) := by positivity
    nlinarith

private theorem GoodState.q_nonempty {n m K s w₀ d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} {hK : 1 ≤ K} {hm : m = 2 ^ (1000 * K)}
    {D : TriangleDag (CnfSearch φ m) s} {v : Fin s} (hv : GoodState d φ S hK hm D v) :
    hv.Q.Nonempty := by
  refine card_pos.1 ?_
  by_contra hq0
  simp only [not_lt, Nat.le_zero] at hq0
  have hq := hv.hQcard
  rw [hq0, mul_zero] at hq
  exact absurd hq (not_le_of_gt (Nat.two_pow_pos (m * n)))

private theorem goodState_leaf_false {n K s w₀ cWidth d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1) (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    {D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {c : Clause (Fin n)}
    (hcLeaf : ∀ x y, D.aliceWeight v x < D.bobWeight v y → CnfSearch φ (2 ^ (1000 * K)) x y c) :
    False := by
  classical
  let I_c := c.toFinset.image Prod.fst
  have hIc_le : I_c.card ≤ c.width := card_image_le
  have hQne := hv.q_nonempty
  have hcφ : c ∈ φ := (hcLeaf hv.hPne.choose hQne.choose
    (hv.hTri _ hv.hPne.choose_spec _ hQne.choose_spec)).1
  obtain ⟨ρ', hMem', hρ'⟩ := S.exists_extend_union hv.hMem I_c (by
    have := hv.hI.trans (Nat.div_le_self d 46)
    have := hcw c hcφ
    omega)
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ :=
    exists_fix_blocks_of_card_ge hv.Q hv.I hv.α hv.ρ (40 * K * d) hv.hQallow hv.hQcard
  have hXfix : ∀ x ∈ hv.P, ∀ x' ∈ hv.P, ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x hx i hi, hv.hPfix x' hx' i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    have h2 : (40 * K * d : ℕ) ≤ 40 * K * d + 1 := Nat.le_succ _
    calc 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d : ℕ) + 1 : ℝ)
        ≤ 16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) := by gcongr
      _ ≤ (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := spread_condition hn hK hd
      _ ≤ (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) := by positivity
          linarith
  obtain ⟨x, hxP, y, hyYf, hind⟩ := exists_forall_eq_of_isDense (by positivity) hv.hPne hXfix
    hv.hPdense hYf_fix hYf_card hrD (fun _ i => ρ' i)
  have hyQ : y ∈ hv.Q := hYf_sub hyYf
  have hfal : CNF.Falsifies (ind x y) (hv.I ∪ I_c) c := by
    have heval := (hcLeaf x y (hv.hTri x hxP y hyQ)).2
    intro l hl
    refine ⟨mem_union_right _ (mem_image.2 ⟨l, List.mem_toFinset.2 hl, rfl⟩), fun heq => ?_⟩
    have ht : c.eval (ind x y) = true := (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, heq⟩
    rw [ht] at heval
    contradiction
  have hcongr : ∀ i ∈ hv.I ∪ I_c, ind x y i = ρ' i := fun i _ => by
    by_cases hi : i ∈ hv.I
    · rw [ind_apply, hv.hPfix x hxP i hi, hv.hQallow y hyQ i hi, hρ' i hi]
    · exact hind i (mem_compl.2 hi)
  have hfal' : CNF.Falsifies ρ' (hv.I ∪ I_c) c := fun l hl => by
    obtain ⟨hlm, hln⟩ := hfal l hl
    exact ⟨hlm, by rw [← hcongr l.1 hlm]; exact hln⟩
  exact S.not_falsifies hMem' c hcφ hfal'

private theorem goodState_choose_child {n K s w₀ d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} {hK : 1 ≤ K}
    {D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ (u : Fin s) (A' : Finset (Fin n → Fin (2 ^ (1000 * K))))
      (B' : Finset (Fin n → Fin (2 ^ (1000 * K)) → Bool)),
      u.val < v.val ∧ A' ⊆ hv.P ∧ B' ⊆ hv.Q ∧ A'.Nonempty ∧
      IsDense ((3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K)) hv.Iᶜ A' ∧
      2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d + 1) * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', D.aliceWeight u x < D.bobWeight u y := by
  obtain ⟨useFirst, A', B', hA'P, hB'Q, hPA', hQB', hAB⟩ :=
    exists_subrectangle_of_triangle_union hv.hPne hv.q_nonempty
      (D.aliceWeight (Fin.castLE v.isLt.le i₁)) (D.aliceWeight (Fin.castLE v.isLt.le i₂))
      (D.bobWeight (Fin.castLE v.isLt.le i₁)) (D.bobWeight (Fin.castLE v.isLt.le i₂))
      (fun x hx y hy => hcov x y (hv.hTri x hx y hy))
  let u : Fin s := if useFirst then Fin.castLE v.isLt.le i₁ else Fin.castLE v.isLt.le i₂
  refine ⟨u, A', B', by dsimp only [u]; split_ifs <;> [exact i₁.isLt; exact i₂.isLt],
    hA'P, hB'Q, card_pos.1 (by have := hv.hPne.card_pos; omega), ?_, ?_, ?_⟩
  · have hsub := hv.hPdense.of_subset (τ := (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K))
      (c := 2) (by positivity) (by norm_num) hA'P (by exact_mod_cast hPA')
    simpa [show ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) / 2 =
        (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) by ring] using hsub
  · calc 2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d) * hv.Q.card := hv.hQcard
      _ ≤ 2 ^ (40 * K * d) * (2 * B'.card) := Nat.mul_le_mul_left _ hQB'
      _ = 2 ^ (40 * K * d + 1) * B'.card := by rw [pow_succ]; ring
  · intro x hx y hy
    have h := hAB x hx y hy
    dsimp only [u]
    cases useFirst <;> simpa using h

private theorem goodState_step_next {n K s w₀ cWidth d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    {D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ u : Fin s, u.val < v.val ∧ Nonempty (GoodState d φ S hK rfl D u) := by
  classical
  obtain ⟨u, A', B', huv_lt, hA'P, hB'Q, hA'ne, hA'dense, hB'card, hAB'⟩ :=
    goodState_choose_child hv hcov
  have hcumX := (cumErrors_mono d hK rfl D huv_lt).1
  have hcumY := (cumErrors_mono d hK rfl D huv_lt).2
  have hxNode : ∀ x ∈ A', ∃ (I₁ : Finset (Fin n)) (α₁ : Fin n → Fin (2 ^ (1000 * K)))
      (P₁ : Finset (Fin n → Fin (2 ^ (1000 * K)))),
      P₁ ⊆ univ \ (cumErrors d hK rfl D u.val).1 ∧
      x ∈ P₁ ∧ P₁.Nonempty ∧ I₁.card ≤ d / 46 ∧
      (∀ z ∈ P₁, ∀ i ∈ I₁, z i = α₁ i) ∧ IsDense ((2 : ℝ) ^ (20 * K)) I₁ᶜ P₁ ∧
      (∀ z ∈ P₁, D.aliceWeight u z ≤ D.aliceWeight u x) := fun x hx =>
    stepNodeX_lookup_below d hK rfl D fun h => (mem_sdiff.1 (hv.hPsub (hA'P hx))).2 (hcumX h)
  choose! I₁ α₁ P₁ hP₁_spec using hxNode
  have hρ_ext : ∀ x ∈ A', ∃ ρ' : Fin n → Bool,
      S.Mem ρ' (hv.I ∪ I₁ x) ∧ ∀ i ∈ hv.I, ρ' i = hv.ρ i := fun x hx =>
    S.exists_extend_union hv.hMem (I₁ x) (by
      have h1 := hv.hI
      have h2 := (hP₁_spec x hx).2.2.2.1
      omega)
  choose! ρ' hρ'_spec using hρ_ext
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ := exists_fix_blocks_of_card_ge B' hv.I hv.α hv.ρ
    (40 * K * d + 1) (fun y hy => hv.hQallow y (hB'Q hy)) hB'card
  have hXfix : ∀ x ∈ A', ∀ x' ∈ A', ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x (hA'P hx) i hi, hv.hPfix x' (hA'P hx') i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    exact (by gcongr : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)).trans (spread_condition hn hK hd)
  obtain ⟨x, hxA', y, hyYf, hind⟩ := exists_forall_eq_of_isDense (by positivity) hA'ne
    hXfix hA'dense hYf_fix hYf_card hrD (fun x i => ρ' x i)
  have hyB' : y ∈ B' := hYf_sub hyYf
  have hxP₁ := hP₁_spec x hxA'
  have hy_not_err : y ∉ (cumErrors d hK rfl D (u.val + 1)).2 := fun h =>
    (mem_sdiff.1 (hv.hQsub (hB'Q hyB'))).2 (hcumY h)
  have hy_allow : ∀ i ∈ I₁ x, y i (α₁ x i) = ρ' x i := fun i hi => by
    rw [← hxP₁.2.2.2.2.1 x hxP₁.2.1 i hi]
    by_cases hiv : i ∈ hv.I
    · rw [hv.hPfix x (hA'P hxA') i hiv, hv.hQallow y (hB'Q hyB') i hiv, (hρ'_spec x hxA').2 i hiv]
    · exact hind i (mem_compl.2 hiv)
  refine ⟨u, huv_lt, ⟨{
    I := I₁ x, hI := hxP₁.2.2.2.1, α := α₁ x, ρ := ρ' x
    hMem := S.restrict (hρ'_spec x hxA').1 subset_union_right
    P := P₁ x, hPne := hxP₁.2.2.1, hPsub := hxP₁.1, hPfix := hxP₁.2.2.2.2.1
    hPdense := isDense_mono_rate
      (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) by positivity])
      (by positivity) hxP₁.2.2.2.2.2.1
    Q := (univ \ (cumErrors d hK rfl D u.val).2).filter fun y' =>
      (∀ i ∈ I₁ x, y' i (α₁ x i) = ρ' x i) ∧ D.bobWeight u y ≤ D.bobWeight u y'
    hQsub := filter_subset _ _, hQallow := fun _ hy' => (mem_filter.1 hy').2.1
    hQcard := stepNodeY_below d hK rfl D hxP₁.2.2.2.1 hy_not_err hy_allow
    hTri := fun z hz y' hy' => by
      have h1 := hxP₁.2.2.2.2.2.2 z hz
      have h2 := hAB' x hxA' y hyB'
      have h3 := (mem_filter.1 hy').2.2
      omega }⟩⟩

private theorem goodState_contradiction {n K s w₀ cWidth : ℕ} (d : ℕ) {φ : CNF (Fin n)}
    (S : CNF.DuplicatorStrategy φ (w₀ + 1)) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s)
    (v : Fin s) (hv : GoodState d φ S hK rfl D v) : False := by
  have hmain : ∀ k (v : Fin s), v.val = k → GoodState d φ S hK rfl D v → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hvk hv
      rcases D.step v with ⟨c, hcLeaf⟩ | ⟨i₁, i₂, hcov⟩
      · exact goodState_leaf_false hn hK hd hdc hcw hv hcLeaf
      · obtain ⟨u, huv_lt, ⟨hgood_u⟩⟩ := goodState_step_next hn hK hd hdc hv hcov
        exact ih u.val (hvk ▸ huv_lt) u rfl hgood_u
  exact hmain v.val v rfl hv

private theorem four_mul_le_of_cumError_bound {c u K d M : ℕ} (e s₀ : ℕ)
    (hu : u ≤ 2 ^ (K * d)) (he : 2 + s₀ + K * d ≤ e * K * d)
    (hcum : c * 2 ^ (e * K * d) ≤ u * (2 ^ s₀ * M)) : 4 * c ≤ M := by
  have hpow : 4 * 2 ^ s₀ * 2 ^ (K * d) ≤ 2 ^ (e * K * d) := by
    calc 4 * 2 ^ s₀ * 2 ^ (K * d)
        = 2 ^ (2 + s₀ + K * d) := by
          rw [pow_add, pow_add]
          norm_num
      _ ≤ 2 ^ (e * K * d) := Nat.pow_le_pow_right (by decide) he
  have hmul : (4 * c) * (2 ^ s₀ * 2 ^ (K * d)) ≤ M * (2 ^ s₀ * 2 ^ (K * d)) := by
    calc (4 * c) * (2 ^ s₀ * 2 ^ (K * d))
        = c * (4 * 2 ^ s₀ * 2 ^ (K * d)) := by ring
      _ ≤ c * 2 ^ (e * K * d) := Nat.mul_le_mul_left c hpow
      _ ≤ u * (2 ^ s₀ * M) := hcum
      _ ≤ 2 ^ (K * d) * (2 ^ s₀ * M) := Nat.mul_le_mul_right _ hu
      _ = M * (2 ^ s₀ * 2 ^ (K * d)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private theorem root_dense_sdiff {n K : ℕ}
    {E : Finset (Fin n → Fin (2 ^ (1000 * K)))}
    (hE : 4 * E.card ≤ (2 ^ (1000 * K)) ^ n) :
    IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ (univ \ E) := by
  let m := 2 ^ (1000 * K)
  have hP₀_card : 3 * m ^ n ≤ 4 * (univ \ E).card := by
    have hE' : 4 * E.card ≤ m ^ n := hE
    have h1 : (univ \ E).card + E.card = m ^ n := by
      simpa [m, Fintype.card_fun] using card_sdiff_add_card_eq_card (subset_univ E)
    omega
  have hm_pos : (2 : ℝ) ^ (20 * K) ≤ m := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 20 * K ≤ 1000 * K)
  have hUdense : IsDense ((2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ
      (univ : Finset (Fin n → Fin m)) := by
    rw [compl_empty]
    exact isDense_univ (by positivity) hm_pos _
  have hsub := hUdense.of_subset (c := (4 : ℝ) / 3) (by positivity) (by norm_num)
    (subset_univ (univ \ E)) (by
      have hR : (3 : ℝ) * ((univ : Finset (Fin n → Fin m)).card : ℝ) ≤ 4 * (univ \ E).card := by
        have hmR : (3 * m ^ n : ℝ) ≤ 4 * (univ \ E).card := by exact_mod_cast hP₀_card
        simpa [Fintype.card_fun] using hmR
      linarith)
  simpa [show ((2 : ℝ) ^ (20 * K)) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) by ring]
    using hsub

/-- **GGKS DAG-like lifting for `TriangleDag`**: if `S` is a Duplicator strategy for `φ` with
`w₀ + 1` pebbles, `2 ≤ n`, `1 ≤ d ≤ n`, `d + cWidth ≤ w₀ + 1`, and every clause of `φ` has width at
most `cWidth`, then every binary `TriangleDag` solving `CnfSearch φ (2 ^ (1000 * ⌈log₂ n⌉))` has
strictly more than `2 ^ (⌈log₂ n⌉ * d)` nodes. -/
theorem two_pow_lt_triangleDag_of_duplicatorStrategy {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  classical
  by_contra hs
  push Not at hs
  let K := Nat.clog 2 n
  have hK : 1 ≤ K := Nat.clog_pos (by decide) (by omega)
  have hn : n ≤ 2 ^ K := Nat.le_pow_clog (by decide) n
  let m := 2 ^ (1000 * K)
  have hcum := cumErrors_card_le d hn hK (rfl : m = 2 ^ (1000 * K)) D D.root.val
  have hu : D.root.val ≤ 2 ^ (K * d) := (Nat.lt_of_lt_of_le D.root.isLt hs).le
  have hXerr4 : 4 * (cumErrors d hK rfl D D.root.val).1.card ≤ m ^ n :=
    four_mul_le_of_cumError_bound 10 1 hu (by nlinarith) (by simpa using hcum.1)
  have hYerr4 : 4 * (cumErrors d hK rfl D D.root.val).2.card ≤ 2 ^ (m * n) :=
    four_mul_le_of_cumError_bound 18 0 hu (by nlinarith) (by simpa using hcum.2)
  let P₀ : Finset (Fin n → Fin m) := univ \ (cumErrors d hK rfl D D.root.val).1
  let Q₀ : Finset (Fin n → Fin m → Bool) := univ \ (cumErrors d hK rfl D D.root.val).2
  have hP₀ne : P₀.Nonempty := card_pos.1 (by
    have h1 : P₀.card + (cumErrors d hK rfl D D.root.val).1.card = m ^ n := by
      simpa [P₀, Fintype.card_fun] using
        card_sdiff_add_card_eq_card (subset_univ (cumErrors d hK rfl D D.root.val).1)
    have : 0 < m ^ n := by positivity
    omega)
  have hQ₀_card : 3 * 2 ^ (m * n) ≤ 4 * Q₀.card := by
    have hcard_univ : (univ : Finset (Fin n → Fin m → Bool)).card = 2 ^ (m * n) := by
      simp [← pow_mul, mul_comm]
    have h1 : Q₀.card + (cumErrors d hK rfl D D.root.val).2.card = 2 ^ (m * n) := by
      simpa [Q₀, hcard_univ] using
        card_sdiff_add_card_eq_card (subset_univ (cumErrors d hK rfl D D.root.val).2)
    omega
  have hQ₀bound : 2 ^ (m * n) ≤ 2 ^ (40 * K * d) * Q₀.card := by
    have hpow : 2 ≤ 2 ^ (40 * K * d) := Nat.le_self_pow (by nlinarith) 2
    nlinarith
  obtain ⟨σ₀, d₀, hσ₀⟩ := S.nonempty
  exact goodState_contradiction d S hn hK hd hdc hcw D D.root
    { I := ∅, hI := by simp, α := fun _ => ⟨0, by positivity⟩, ρ := σ₀
      hMem := S.restrict hσ₀ (empty_subset d₀), P := P₀, hPne := hP₀ne
      hPsub := Subset.rfl, hPfix := by simp, hPdense := root_dense_sdiff hXerr4
      Q := Q₀, hQsub := Subset.rfl, hQallow := by simp, hQcard := hQ₀bound
      hTri := fun x _ y _ => D.rootUniv x y }

/-- GGKS DAG-like lifting from Resolution refutation width (`¬ φ.RefutableInWidth w₀` with no
clause of width `w₀ + 1`) to `TriangleDag` size. -/
theorem two_pow_lt_triangleDag_of_not_refutableInWidth {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (hwidth : ¬ φ.RefutableInWidth w₀)
    (hne : ∀ c ∈ φ, c.width ≠ w₀ + 1)
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s :=
  two_pow_lt_triangleDag_of_duplicatorStrategy
    (CNF.DuplicatorStrategy.ofNotRefutableInWidth hne hwidth) hn2 hd1 hd hdc hcw D

/-- **GGKS DAG-like lifting for `RectangleDag`**: every binary rectangle-DAG solving
`CnfSearch φ m` has strictly more than `2 ^ (⌈log₂ n⌉ * d)` nodes. -/
theorem two_pow_lt_rectangleDag_of_duplicatorStrategy {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : RectangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  classical
  exact two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw D.toTriangleDag

/-- **GGKS DAG-like lifting for `DagProtocol`**: every dag-like protocol with `k` inner nodes and
depth `t` solving `CnfSearch φ (2 ^ (1000 * ⌈log₂ n⌉))` satisfies
`2 ^ (⌈log₂ n⌉ * d) < (k * 2 ^ t + 1) * 2 ^ (t + 1)`. -/
theorem two_pow_lt_dagProtocol_of_duplicatorStrategy {n w₀ d cWidth k t : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    {P : DagProtocol (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)))
      (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)) → Bool) (Clause (Fin n)) k}
    (hP : P.Solves (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) Set.univ Set.univ)
    (ht : P.depth ≤ t) :
    2 ^ (Nat.clog 2 n * d) < (k * 2 ^ t + 1) * 2 ^ (t + 1) := by
  obtain ⟨s, D, hs⟩ := DagProtocol.Solves.exists_triangleDag hP ht
  exact (two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw D).trans_le hs

end GGKSProof

/-! ### Monotone Boolean circuits from `DagProtocol` -/

section MonotoneCircuits

/-- Variable domain for the monotone CSP function separating Alice's local clause assignments from
Bob's falsifying block truth tables. -/
@[expose] def liftedMonoInput {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) : Type :=
  Σ i : Fin φ.length, ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m)

noncomputable instance instFintypeLiftedMonoInput {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    Fintype (liftedMonoInput φ m) := by
  unfold liftedMonoInput; infer_instance

/-- Boolean input length of the monotone CSP function for `(φ, m)`. -/
@[expose] noncomputable def liftedMonoDim {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) : ℕ :=
  Fintype.card (liftedMonoInput φ m)

/-- Cardinality bound on `liftedMonoDim φ m` when `0 < m` and every clause of `φ` has length
at most `W`. -/
theorem liftedMonoDim_le {n : ℕ} (φ : CNF (Fin n)) {m : ℕ} (hm : 0 < m) (W : ℕ)
    (hW : ∀ c ∈ φ, c.length ≤ W) : liftedMonoDim φ m ≤ φ.length * m ^ W := by
  classical
  unfold liftedMonoDim liftedMonoInput
  rw [Fintype.card_sigma]
  have hclause : ∀ i : Fin φ.length,
      Fintype.card ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m) ≤ m ^ W := by
    intro i
    rw [Fintype.card_fun, Fintype.card_fin]
    have hcard_le : Fintype.card {v : Fin n // ∃ b, (v, b) ∈ φ[i]} ≤ W := by
      have h1 : Fintype.card {v : Fin n // ∃ b, (v, b) ∈ φ[i]} =
          ((φ[i]).toFinset.image Prod.fst).card := by
        refine Fintype.card_of_subtype ((φ[i]).toFinset.image Prod.fst) fun v => ?_
        simp [mem_image, List.mem_toFinset]
      rw [h1]
      exact (card_image_le.trans (List.toFinset_card_le _)).trans (hW _ (List.getElem_mem i.isLt))
    exact Nat.pow_le_pow_right hm hcard_le
  calc (∑ i : Fin φ.length, Fintype.card ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m))
      ≤ ∑ _i : Fin φ.length, m ^ W := sum_le_sum fun i _ => hclause i
    _ = φ.length * m ^ W := by simp [smul_eq_mul]

/-- Alice's monotone CSP encoding `u_x`. -/
@[expose] noncomputable def aliceEncode {n : ℕ} (φ : CNF (Fin n)) (m : ℕ)
    (x : Fin n → Fin m) : BitString (liftedMonoDim φ m) :=
  let e := Fintype.equivFin (liftedMonoInput φ m)
  fun idx =>
    let p := e.symm idx
    decide (∀ v, x v.val = p.2 v)

/-- Bob's monotone CSP encoding `v_y`: bit `(i, α)` is `true` iff `φ[i]` holds under `y` at `α`. -/
@[expose] noncomputable def bobEncode {n : ℕ} (φ : CNF (Fin n)) (m : ℕ)
    (y : Fin n → Fin m → Bool) : BitString (liftedMonoDim φ m) :=
  let e := Fintype.equivFin (liftedMonoInput φ m)
  fun idx =>
    let p := e.symm idx
    φ[p.1].eval fun v => if h : ∃ b, (v, b) ∈ φ[p.1] then y v (p.2 ⟨v, h⟩) else false

/-- The canonical monotone Boolean function separating `Set.range (aliceEncode φ m)` (`true`) from
`Set.range (bobEncode φ m)` (`false`) whenever `φ` is unsatisfiable. -/
@[expose] noncomputable def liftedMonoFn {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    BitString (liftedMonoDim φ m) → Bool :=
  fun w => decide (∃ x : Fin n → Fin m, ∀ idx, aliceEncode φ m x idx ≤ w idx)

theorem monotone_liftedMonoFn {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    Monotone (liftedMonoFn φ m) := by
  intro w₁ w₂ hw
  simp only [liftedMonoFn]
  by_cases h : ∃ x, ∀ idx, aliceEncode φ m x idx ≤ w₁ idx
  · rcases h with ⟨x, hx⟩
    have h2 : decide (∃ x, ∀ idx, aliceEncode φ m x idx ≤ w₂ idx) = true :=
      decide_eq_true ⟨x, fun idx => (hx idx).trans (hw idx)⟩
    rw [h2]
    exact Bool.le_true _
  · have h1 : decide (∃ x, ∀ idx, aliceEncode φ m x idx ≤ w₁ idx) = false := decide_eq_false h
    rw [h1]
    exact Bool.false_le _

theorem liftedMonoFn_aliceEncode {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) (x : Fin n → Fin m) :
    liftedMonoFn φ m (aliceEncode φ m x) = true :=
  decide_eq_true ⟨x, fun _ => le_rfl⟩

private theorem cnfSearch_of_alice_le_not_bob {n : ℕ} {φ : CNF (Fin n)} {m : ℕ}
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {idx : Fin (liftedMonoDim φ m)}
    (ha : aliceEncode φ m x idx = true) (hb : bobEncode φ m y idx = false) :
    CnfSearch φ m x y (φ[((Fintype.equivFin (liftedMonoInput φ m)).symm idx).1]) := by
  classical
  let p : liftedMonoInput φ m := (Fintype.equivFin (liftedMonoInput φ m)).symm idx
  let i : Fin φ.length := p.1
  have hax : ∀ v, x v.val = p.2 v := by simpa [aliceEncode] using ha
  have heq : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (p.2 ⟨v, h⟩) else false) =
      φ[i].eval (ind x y) := by
    refine Clause.eval_congr fun l hl => ?_
    have hex : ∃ b, (l.1, b) ∈ φ[i] := ⟨l.2, hl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), ind_apply, hax ⟨l.1, hex⟩]
  refine ⟨List.getElem_mem i.isLt, ?_⟩
  have hb' : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (p.2 ⟨v, h⟩) else false) =
      false := by
    simpa [bobEncode, p, i] using hb
  rw [heq] at hb'
  exact hb'

private theorem aliceEncode_eq_of_eq {n : ℕ} {φ : CNF (Fin n)} {m : ℕ}
    (x : Fin n → Fin m) {p₁ p₂ : liftedMonoInput φ m} (h : p₁ = p₂) :
    decide (∀ v, x v.val = p₁.2 v) = decide (∀ v, x v.val = p₂.2 v) := by
  subst h; rfl

private theorem bobEncode_eq_of_eq {n : ℕ} {φ : CNF (Fin n)} {m : ℕ}
    (y : Fin n → Fin m → Bool) {p₁ p₂ : liftedMonoInput φ m} (h : p₁ = p₂) :
    φ[p₁.1].eval
        (fun v => if h : ∃ b, (v, b) ∈ φ[p₁.1] then y v (p₁.2 ⟨v, h⟩) else false) =
      φ[p₂.1].eval
        (fun v => if h : ∃ b, (v, b) ∈ φ[p₂.1] then y v (p₂.2 ⟨v, h⟩) else false) := by
  subst h; rfl

theorem liftedMonoFn_bobEncode {n : ℕ} {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable) (m : ℕ)
    (y : Fin n → Fin m → Bool) : liftedMonoFn φ m (bobEncode φ m y) = false := by
  by_contra h
  simp only [liftedMonoFn, Bool.not_eq_false, decide_eq_true_eq] at h
  obtain ⟨x, hx⟩ := h
  refine hunsat ⟨ind x y, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  let e := Fintype.equivFin (liftedMonoInput φ m)
  let idx := e ⟨⟨i, hi⟩, fun v => x v.val⟩
  have hp : e.symm idx = ⟨⟨i, hi⟩, fun v => x v.val⟩ := Equiv.symm_apply_apply e _
  have ha : aliceEncode φ m x idx = true := by
    dsimp only [aliceEncode]
    rw [aliceEncode_eq_of_eq x hp]
    exact decide_eq_true (fun _ => rfl)
  have hb : bobEncode φ m y idx = true := by
    have hle := hx idx
    rw [ha] at hle
    cases hb' : bobEncode φ m y idx
    · rw [hb'] at hle; exact absurd hle (by decide)
    · rfl
  have heval : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (x v) else false) =
      true := by
    dsimp only [bobEncode] at hb
    rw [bobEncode_eq_of_eq y hp] at hb
    exact hb
  have heq : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (x v) else false) =
      φ[i].eval (ind x y) := by
    refine Clause.eval_congr fun l hl => ?_
    have hex : ∃ b, (l.1, b) ∈ φ[i] := ⟨l.2, hl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), ind_apply]
  rw [← heq]; exact heval

private def programLineAt {M : ℕ} :
    ∀ {g : ℕ}, Program Monotone.signature M g → (j : Fin g) → Line Monotone.signature M j.val
  | 0, _, j => Fin.elim0 j
  | g + 1, .gate p line, j =>
    Fin.lastCases (motive := fun x => Line Monotone.signature M x.val)
      (Fin.val_last g ▸ line) (fun j' => programLineAt p j') j

private theorem programLineAt_eval {M : ℕ} :
    ∀ {g : ℕ} (p : Program Monotone.signature M g) (u : Fin M → Bool) (j : Fin g),
      (programLineAt p j).eval Monotone.interpretation u
          (fun i => p.eval Monotone.interpretation u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) =
        p.eval Monotone.interpretation u j
  | 0, _, _, j => Fin.elim0 j
  | g + 1, .gate p line, u, j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [programLineAt, Fin.lastCases_last]
      rw [Program.eval_gate_last]
      congr 1
      funext i
      exact Program.eval_gate_castSucc p line Monotone.interpretation u ⟨i.val, i.isLt⟩
    · simp only [programLineAt, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
      convert programLineAt_eval p u j' using 2
      · exact Fin.val_castSucc j'
      · funext i
        exact Program.eval_gate_castSucc p line Monotone.interpretation u
          ⟨i.val, Nat.lt_trans i.isLt j'.isLt⟩

private theorem line_eval_eq_of_op {M g : ℕ} (l : Line Monotone.signature M g)
    {op : Monotone.signature.Op} (hop : l.op = op) (u : Fin M → Bool) (v : Fin g → Bool) :
    l.eval Monotone.interpretation u v =
      Monotone.interpretation op (fun k => Wire.elim u v (l.wires (hop ▸ k))) := by
  subst hop; rfl

private noncomputable def monoCircuitEvalW {n m : ℕ} {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    (u : Fin (liftedMonoDim φ m) → Bool) (j : Fin C.size) :
    Wire (liftedMonoDim φ m) j.val → Bool :=
  Wire.elim u fun i =>
    C.program.eval Monotone.interpretation u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩

private noncomputable def monoCircuitTgt {n m : ℕ} (φ : CNF (Fin n))
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1) (j : Fin C.size) :
    Wire (liftedMonoDim φ m) j.val → Option (Fin j.val ⊕ Clause (Fin n))
  | .input idx => some (.inr φ[((Fintype.equivFin (liftedMonoInput φ m)).symm idx).1])
  | .gate i => some (.inl i)

private noncomputable def monoCircuitDagProtocol {n m : ℕ} (φ : CNF (Fin n))
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1) :
    DagProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n)) C.size :=
  let stepProto (j : Fin C.size) :
      Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Option (Fin j.val ⊕ Clause (Fin n))) :=
    let l := programLineAt C.program j
    let branch :=
      if hand : l.op = .and then
        .bob (fun y => monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (0 : Fin 2))))
          (.output (monoCircuitTgt φ C j (l.wires (hand ▸ (0 : Fin 2)))))
          (.output (monoCircuitTgt φ C j (l.wires (hand ▸ (1 : Fin 2)))))
      else if hor : l.op = .or then
        .alice (fun x => monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (0 : Fin 2))))
          (.output (monoCircuitTgt φ C j (l.wires (hor ▸ (1 : Fin 2)))))
          (.output (monoCircuitTgt φ C j (l.wires (hor ▸ (0 : Fin 2)))))
      else .output none
    .alice (fun x => C.program.eval Monotone.interpretation (aliceEncode φ m x) j) (.output none)
      (.bob (fun y => !(C.program.eval Monotone.interpretation (bobEncode φ m y) j))
        (.output none) branch)
  let rootNode : Fin C.size ⊕ Clause (Fin n) := match C.outputs 0 with
    | .input idx => .inr φ[((Fintype.equivFin (liftedMonoInput φ m)).symm idx).1]
    | .gate j => .inl j
  ⟨stepProto, rootNode⟩

private theorem monoCircuitDagProtocol_depth_le {n m : ℕ} (φ : CNF (Fin n))
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1) :
    (monoCircuitDagProtocol φ C).depth ≤ 3 := by
  refine Finset.sup_le fun j _ => ?_
  dsimp only [monoCircuitDagProtocol]
  simp only [Protocol.depth_alice, Protocol.depth_output, Protocol.depth_bob]
  split_ifs <;> simp [Protocol.depth]

private theorem monoCircuitDagProtocol_run_ne_none {n m : ℕ} {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {j : Fin C.size}
    (hne : ((monoCircuitDagProtocol φ C).step j).run x y ≠ none) :
    C.program.eval Monotone.interpretation (aliceEncode φ m x) j = true ∧
      C.program.eval Monotone.interpretation (bobEncode φ m y) j = false := by
  dsimp only [monoCircuitDagProtocol] at hne
  cases ha : C.program.eval Monotone.interpretation (aliceEncode φ m x) j
  · simp [ha] at hne
  · cases hb : C.program.eval Monotone.interpretation (bobEncode φ m y) j
    · exact ⟨rfl, rfl⟩
    · simp [ha, hb] at hne

private theorem monoCircuitDagProtocol_consistent_gate {n m : ℕ} {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {j : Fin C.size}
    (ha : C.program.eval Monotone.interpretation (aliceEncode φ m x) j = true)
    (hb : C.program.eval Monotone.interpretation (bobEncode φ m y) j = false) :
    (monoCircuitDagProtocol φ C).Consistent (CnfSearch φ m) (.inl j) x y := by
  rw [DagProtocol.consistent_inl]
  dsimp only [monoCircuitDagProtocol]
  simp only [Protocol.run_alice, ha, Bool.cond_true, Protocol.run_bob, hb, Bool.not_false]
  let l := programLineAt C.program j
  have hla := (programLineAt_eval C.program (aliceEncode φ m x) j).trans ha
  have hlb := (programLineAt_eval C.program (bobEncode φ m y) j).trans hb
  have htgt_ne : ∀ w, monoCircuitTgt φ C j w ≠ none := fun w => by
    cases w <;> simp [monoCircuitTgt]
  by_cases hand : l.op = .and
  · rw [dite_eq_left hand]
    simp only [Protocol.run_bob, Protocol.run_output]
    cases monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (0 : Fin 2))) <;> exact htgt_ne _
  · by_cases hor : l.op = .or
    · rw [dite_eq_right hand, dite_eq_left hor]
      simp only [Protocol.run_alice, Protocol.run_output]
      cases monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (0 : Fin 2))) <;>
        exact htgt_ne _
    · have hconst : ∃ b : Bool, l.op = .const b := by
        cases h : l.op with
        | const b => exact ⟨b, rfl⟩
        | and => exact absurd h hand
        | or => exact absurd h hor
      rcases hconst with ⟨b, hbop⟩
      rw [line_eval_eq_of_op l hbop] at hla hlb
      simp only [Monotone.interpretation] at hla hlb
      rw [hla] at hlb
      exact absurd hlb (by decide)

private theorem monoCircuitDagProtocol_step_wire {n m : ℕ} {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {j : Fin C.size}
    {s : Fin j.val ⊕ Clause (Fin n)} (w : Wire (liftedMonoDim φ m) j.val)
    (hw : monoCircuitTgt φ C j w = some s)
    (hwa : monoCircuitEvalW C (aliceEncode φ m x) j w = true)
    (hwb : monoCircuitEvalW C (bobEncode φ m y) j w = false) :
    (monoCircuitDagProtocol φ C).Consistent (CnfSearch φ m) (DagProtocol.node j s) x y := by
  cases w with
  | input idx =>
    simp only [monoCircuitTgt, Option.some.injEq] at hw
    subst hw
    exact cnfSearch_of_alice_le_not_bob hwa hwb
  | gate i =>
    simp only [monoCircuitTgt, Option.some.injEq] at hw
    subst hw
    exact monoCircuitDagProtocol_consistent_gate C hwa hwb

private theorem monoCircuitDagProtocol_step_consistent {n m : ℕ} {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {j : Fin C.size} {x : Fin n → Fin m} {y : Fin n → Fin m → Bool}
    {s : Fin j.val ⊕ Clause (Fin n)}
    (hs : ((monoCircuitDagProtocol φ C).step j).run x y = some s) :
    (monoCircuitDagProtocol φ C).Consistent (CnfSearch φ m) (DagProtocol.node j s) x y := by
  obtain ⟨ha, hb⟩ := monoCircuitDagProtocol_run_ne_none C (by rw [hs]; simp)
  dsimp only [monoCircuitDagProtocol] at hs
  simp only [Protocol.run_alice, ha, Bool.cond_true, Protocol.run_bob, hb, Bool.not_false] at hs
  let l := programLineAt C.program j
  have hla := (programLineAt_eval C.program (aliceEncode φ m x) j).trans ha
  have hlb := (programLineAt_eval C.program (bobEncode φ m y) j).trans hb
  by_cases hand : l.op = .and
  · rw [dite_eq_left hand] at hs
    rw [line_eval_eq_of_op l hand] at hla hlb
    simp only [Monotone.interpretation, Bool.and_eq_true, Bool.and_eq_false_iff] at hla hlb
    simp only [Protocol.run_bob, Protocol.run_output] at hs
    cases hb0 : monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (0 : Fin 2)))
    · rw [hb0, Bool.cond_false] at hs
      exact monoCircuitDagProtocol_step_wire C _ hs hla.1 hb0
    · have hb1 : monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (1 : Fin 2))) = false :=
        hlb.resolve_left (by dsimp only [monoCircuitEvalW] at hb0; simp [hb0])
      rw [hb0, Bool.cond_true] at hs
      exact monoCircuitDagProtocol_step_wire C _ hs hla.2 hb1
  · by_cases hor : l.op = .or
    · rw [dite_eq_right hand, dite_eq_left hor] at hs
      rw [line_eval_eq_of_op l hor] at hla hlb
      simp only [Monotone.interpretation, Bool.or_eq_true, Bool.or_eq_false_iff] at hla hlb
      simp only [Protocol.run_alice, Protocol.run_output] at hs
      cases ha0 : monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (0 : Fin 2)))
      · have ha1 :
            monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (1 : Fin 2))) = true :=
          hla.resolve_left (by dsimp only [monoCircuitEvalW] at ha0; simp [ha0])
        rw [ha0, Bool.cond_false] at hs
        exact monoCircuitDagProtocol_step_wire C _ hs ha1 hlb.2
      · rw [ha0, Bool.cond_true] at hs
        exact monoCircuitDagProtocol_step_wire C _ hs ha0 hlb.1
    · rw [dite_eq_right hand, dite_eq_right hor, Protocol.run_output] at hs
      simp at hs

/-- Any monotone Boolean circuit separating Alice's encodings from Bob's encodings compiles to a
depth-`3` `DagProtocol` with `C.size` inner nodes solving `CnfSearch φ m`. -/
theorem exists_dagProtocol_of_monotone_circuit {n m : ℕ} {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    (hU : ∀ x, C.eval Monotone.interpretation (aliceEncode φ m x) 0 = true)
    (hV : ∀ y, C.eval Monotone.interpretation (bobEncode φ m y) 0 = false) :
    ∃ P : DagProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n)) C.size,
      P.depth ≤ 3 ∧ P.Solves (CnfSearch φ m) Set.univ Set.univ := by
  refine ⟨monoCircuitDagProtocol φ C, monoCircuitDagProtocol_depth_le φ C, ?_, ?_⟩
  · intro x _ y _
    have hua := hU x
    have hvb := hV y
    dsimp only [Circuit.eval, Function.comp_apply, Program.trace] at hua hvb
    dsimp only [monoCircuitDagProtocol]
    cases hc : C.outputs 0 with
    | input idx =>
      rw [hc] at hua hvb
      exact cnfSearch_of_alice_le_not_bob hua hvb
    | gate j =>
      rw [hc] at hua hvb
      exact monoCircuitDagProtocol_consistent_gate C hua hvb
  · intro j x _ y _ s hs
    exact monoCircuitDagProtocol_step_consistent C hs

/-- Exponential monotone Boolean circuit size lower bound from Duplicator strategy width. -/
theorem two_pow_lt_monotone_circuit_size_of_duplicatorStrategy {n w₀ d cWidth : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (C : Circuit Monotone.signature (liftedMonoDim φ (2 ^ (1000 * Nat.clog 2 n))) 1)
    (hU : ∀ x, C.eval Monotone.interpretation (aliceEncode φ _ x) 0 = true)
    (hV : ∀ y, C.eval Monotone.interpretation (bobEncode φ _ y) 0 = false) :
    2 ^ (Nat.clog 2 n * d) < (C.size * 8 + 1) * 16 := by
  obtain ⟨P, ht, hP⟩ := exists_dagProtocol_of_monotone_circuit C hU hV
  simpa using two_pow_lt_dagProtocol_of_duplicatorStrategy S hn2 hd1 hd hdc hcw hP ht

end MonotoneCircuits

/-! ### Lifted CNFs & Unrestricted-Weight Semantic Cutting Planes -/

section CuttingPlanesLifting

private def bitsToNat : {b : ℕ} → (Fin b → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (Fin.tail f)

private def natToBits (b k : ℕ) (j : Fin b) : Bool := k.testBit j.val

private theorem bitsToNat_lt : ∀ {b : ℕ} (f : Fin b → Bool), bitsToNat f < 2 ^ b
  | 0, _ => by simp [bitsToNat]
  | b + 1, f => by
    have ih := bitsToNat_lt (Fin.tail f)
    simp only [bitsToNat, pow_succ']
    cases f 0 <;> simp <;> omega

private theorem bitsToNat_natToBits :
    ∀ (b k : ℕ), k < 2 ^ b → bitsToNat (natToBits b k) = k
  | 0, k, hk => by simp [bitsToNat]; omega
  | b + 1, k, hk => by
    have hk2 : k / 2 < 2 ^ b := by
      rw [pow_succ'] at hk; exact Nat.div_lt_of_lt_mul hk
    have htail : Fin.tail (natToBits (b + 1) k) = natToBits b (k / 2) := by
      funext j
      simp [Fin.tail, natToBits, Nat.testBit_div_two]
    have h0 : natToBits (b + 1) k 0 = decide (k % 2 = 1) := by
      simp [natToBits, Nat.testBit_zero]
    rw [bitsToNat, htail, bitsToNat_natToBits b (k / 2) hk2, h0]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega

private theorem natToBits_bitsToNat :
    ∀ {b : ℕ} (f : Fin b → Bool), natToBits b (bitsToNat f) = f
  | 0, _ => Subsingleton.elim _ _
  | b + 1, f => by
    have ih := natToBits_bitsToNat (Fin.tail f)
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [natToBits, bitsToNat, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    · simp only [natToBits, bitsToNat, Fin.val_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat (Fin.tail f)) / 2 =
          bitsToNat (Fin.tail f) := by
        (cases f 0 <;> simp); omega
      have htb : ∀ n i, Nat.testBit n (i + 1) = Nat.testBit (n / 2) i := fun n i => by
        rw [Nat.testBit_div_two]
      rw [htb, hdiv]
      exact congrFun ih j'

private theorem natToBits_inj {b : ℕ} {a₁ a₂ : Fin (2 ^ b)}
    (h : natToBits b a₁.val = natToBits b a₂.val) : a₁ = a₂ := by
  ext
  rw [← bitsToNat_natToBits b a₁.val a₁.isLt, ← bitsToNat_natToBits b a₂.val a₂.isLt, h]

private def allMaps : (k m : ℕ) → List (Fin k → Fin m)
  | 0, _ => [Fin.elim0]
  | k + 1, m => (List.finRange m).flatMap fun a => (allMaps k m).map fun f => Fin.cons a f

private theorem length_allMaps (k m : ℕ) : (allMaps k m).length = m ^ k := by
  induction k with
  | zero => simp [allMaps]
  | succ k ih =>
    simp [allMaps, List.length_flatMap, ih, pow_succ']

private theorem mem_allMaps : ∀ {k m : ℕ} (f : Fin k → Fin m), f ∈ allMaps k m
  | 0, _, f => by simp [allMaps, Subsingleton.elim f Fin.elim0]
  | k + 1, m, f => by
    simp only [allMaps, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨f 0, Fin.tail f, mem_allMaps _, Fin.cons_self_tail f⟩

/-- Variable namespace `(Fin n × Fin b) ⊕ (Fin n × Fin (2 ^ b))` for the binary-encoded lifted
formula `liftedCNF φ b`. -/
abbrev liftedVar (n b : ℕ) : Type :=
  (Fin n × Fin b) ⊕ (Fin n × Fin (2 ^ b))

/-- Alice's binary-encoded assignment to the `(n × b)` pointer variables of `liftedVar n b`. -/
@[expose] def aliceAssign {n b : ℕ} (x : Fin n → Fin (2 ^ b)) : (Fin n × Fin b) → Bool :=
  fun p => (x p.1).val.testBit p.2.val

/-- Bob's assignment to the `(n × 2 ^ b)` block table variables of `liftedVar n b`. -/
@[expose] def bobAssign {n b : ℕ} (y : Fin n → Fin (2 ^ b) → Bool) :
    (Fin n × Fin (2 ^ b)) → Bool :=
  fun p => y p.1 p.2

/-- A single lifted clause of `c ∈ φ` under assignment `f` to `vs = (c.map Prod.fst).dedup`. -/
@[expose] def liftedClause {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b)) : Clause (liftedVar n b) :=
  let vs := (c.map Prod.fst).dedup
  ((List.finRange vs.length).flatMap fun i =>
    (List.finRange b).map fun j => (Sum.inl (vs[i], j), !((f i).val.testBit j.val))) ++
  c.map fun l =>
    (Sum.inr (l.1, if h : l.1 ∈ vs then
      f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 h⟩ else ⟨0, by positivity⟩), l.2)

/-- Clause-by-clause binary gadget composition `φ ∘ Ind_{2 ^ b}`: each clause `c ∈ φ` expands over
all assignments to its variables into `(2 ^ b) ^ |(vars c)|` clauses over `liftedVar n b`. -/
def liftedCNF {n : ℕ} (φ : CNF (Fin n)) (b : ℕ) : CNF (liftedVar n b) :=
  φ.flatMap fun c =>
    (allMaps (c.map Prod.fst).dedup.length (2 ^ b)).map (liftedClause c)

/-- Membership in `liftedCNF φ b` characterizes the expanded clauses `liftedClause c f` over
clauses `c ∈ φ` and assignments `f` to `(c.map Prod.fst).dedup`. -/
theorem mem_liftedCNF_iff {n b : ℕ} {φ : CNF (Fin n)} {c' : Clause (liftedVar n b)} :
    c' ∈ liftedCNF φ b ↔
      ∃ c ∈ φ, ∃ f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b),
        c' = liftedClause c f := by
  simp only [liftedCNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, f, -, rfl⟩
    exact ⟨c, hc, f, rfl⟩
  · rintro ⟨c, hc, f, rfl⟩
    exact ⟨c, hc, f, mem_allMaps f, rfl⟩

theorem liftedCNF_length_le {n : ℕ} (φ : CNF (Fin n)) (b W : ℕ)
    (hW : ∀ c ∈ φ, c.length ≤ W) :
    (liftedCNF φ b).length ≤ φ.length * (2 ^ b) ^ W := by
  classical
  simp only [liftedCNF, List.length_flatMap, List.length_map, length_allMaps]
  have hterm : ∀ c ∈ φ, (2 ^ b) ^ (c.map Prod.fst).dedup.length ≤ (2 ^ b) ^ W := by
    intro c hc
    refine Nat.pow_le_pow_right (by positivity) ?_
    exact le_trans (List.dedup_sublist (l := c.map Prod.fst)).length_le
      (by simpa only [List.length_map] using hW c hc)
  have hsum : ∀ (φ' : CNF (Fin n)),
      (∀ c ∈ φ', (2 ^ b) ^ (c.map Prod.fst).dedup.length ≤ (2 ^ b) ^ W) →
        (φ'.map fun c => (2 ^ b) ^ (c.map Prod.fst).dedup.length).sum ≤
          φ'.length * (2 ^ b) ^ W := by
    intro φ'
    induction φ' with
    | nil => intro _; simp
    | cons c cs ih =>
      intro hcs
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [add_comm (cs.length * (2 ^ b) ^ W) ((2 ^ b) ^ W)]
      exact Nat.add_le_add (hcs c List.mem_cons_self)
        (ih fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
  exact hsum φ hterm

private theorem liftedClause_alice_eval_iff {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :
    (∀ i : Fin (c.map Prod.fst).dedup.length, ∀ j : Fin b,
      Literal.eval (Sum.elim (aliceAssign x) (bobAssign y))
        (Sum.inl ((c.map Prod.fst).dedup[i], j), !(natToBits b (f i).val j)) = false) ↔
      ∀ i : Fin (c.map Prod.fst).dedup.length, x (c.map Prod.fst).dedup[i] = f i := by
  constructor
  · intro h i
    apply natToBits_inj
    funext j
    have hj := h i j
    simp only [Literal.eval, Sum.elim_inl, aliceAssign, natToBits] at hj ⊢
    cases hx : (x (c.map Prod.fst).dedup[i]).val.testBit j.val <;>
      cases hf : (f i).val.testBit j.val <;> simp_all
  · intro h i j
    simp only [Literal.eval, Sum.elim_inl, aliceAssign, natToBits, h i]
    cases (f i).val.testBit j.val <;> rfl

private theorem liftedClause_eval_false_mp {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool)
    (heval : (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) = false) :
    (∀ i : Fin (c.map Prod.fst).dedup.length,
      x (c.map Prod.fst).dedup[i] = f i) ∧ c.eval (ind x y) = false := by
  classical
  let vs := (c.map Prod.fst).dedup
  let σ := Sum.elim (aliceAssign x) (bobAssign y)
  have hall : ∀ l ∈ liftedClause c f, Literal.eval σ l = false := fun l hl => by
    by_contra hnt
    have ht : Literal.eval σ l = true := by cases h' : Literal.eval σ l <;> simp_all
    have hct : (liftedClause c f).eval σ = true :=
      (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, (Literal.eval_eq_true_iff _ _).1 ht⟩
    rw [hct] at heval
    contradiction
  have hxEq : ∀ i : Fin vs.length, x vs[i] = f i :=
    (liftedClause_alice_eval_iff c f x y).1 fun i j => by
      refine hall _ ?_
      dsimp only [liftedClause]
      refine List.mem_append_left _ ?_
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩
  refine ⟨hxEq, ?_⟩
  by_contra hc_true
  have hct : c.eval (ind x y) = true := by cases h' : c.eval (ind x y) <;> simp_all
  obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff _ _).1 hct
  have hmem : l.1 ∈ vs := List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
  have hfl : f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩ = x l.1 := by
    have hi := (hxEq ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩).symm
    simpa [List.getElem_idxOf] using hi
  have hmem_l : (Sum.inr (l.1, f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩), l.2) ∈
      liftedClause c f := by
    dsimp only [liftedClause]
    refine List.mem_append_right _ (List.mem_map.2 ⟨l, hl, ?_⟩)
    split_ifs with h
    · rfl
    · exact absurd hmem h
  have hl_false := hall _ hmem_l
  simp only [Literal.eval, σ, Sum.elim_inr, bobAssign, hfl] at hl_false
  have hl_true : (y l.1 (x l.1) == l.2) = true := by
    simp only [ind_apply] at hlv
    simp [hlv]
  rw [hl_true] at hl_false
  contradiction

theorem liftedClause_eval_iff {n b : ℕ} (c : Clause (Fin n))
    (f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :
    (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) = false ↔
      (∀ i : Fin (c.map Prod.fst).dedup.length,
        x (c.map Prod.fst).dedup[i] = f i) ∧ c.eval (ind x y) = false := by
  classical
  refine ⟨liftedClause_eval_false_mp c f x y, ?_⟩
  let vs := (c.map Prod.fst).dedup
  let σ := Sum.elim (aliceAssign x) (bobAssign y)
  rintro ⟨hxEq, hc_false⟩
  by_contra hne
  have hct : (liftedClause c f).eval σ = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨lit, hlit, hlit_eq⟩ := (Clause.eval_eq_true_iff _ _).1 hct
  dsimp only [liftedClause] at hlit
  rcases List.mem_append.1 hlit with hL | hR
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hL
    obtain ⟨i, j, rfl⟩ := hL
    have hf := (liftedClause_alice_eval_iff c f x y).2 hxEq i j
    have ht : Literal.eval σ (Sum.inl (vs[i], j), !(natToBits b (f i).val j)) = true :=
      (Literal.eval_eq_true_iff _ _).2 hlit_eq
    rw [ht] at hf
    contradiction
  · simp only [List.mem_map] at hR
    obtain ⟨l, hl, rfl⟩ := hR
    have hmem : l.1 ∈ vs := List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
    have hfl : f ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩ = x l.1 := by
      have hi := (hxEq ⟨vs.idxOf l.1, List.idxOf_lt_length_iff.2 hmem⟩).symm
      simpa [vs, List.getElem_idxOf] using hi
    have hlit_eq' : y l.1 (x l.1) = l.2 := by
      simpa only [vs, σ, Sum.elim_inr, bobAssign, hmem, ↓reduceDIte, hfl] using hlit_eq
    have hct' : c.eval (ind x y) = true :=
      (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, by simpa [ind_apply] using hlit_eq'⟩
    rw [hct'] at hc_false
    contradiction

theorem liftedCNF_eval_iff {n b : ℕ} (φ : CNF (Fin n))
    (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :
    (liftedCNF φ b).eval (Sum.elim (aliceAssign x) (bobAssign y)) = true ↔
      φ.eval (ind x y) = true := by
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [liftedCNF, List.mem_flatMap, List.mem_map]
  constructor
  · intro h c hc
    let vs := (c.map Prod.fst).dedup
    let f : Fin vs.length → Fin (2 ^ b) := fun i => x vs[i]
    have hcl := h (liftedClause c f) ⟨c, hc, f, mem_allMaps f, rfl⟩
    by_contra hcf
    have hcf' : c.eval (ind x y) = false := by cases hc' : c.eval (ind x y) <;> simp_all
    have hfalse := (liftedClause_eval_iff c f x y).2 ⟨fun _ => rfl, hcf'⟩
    rw [hcl] at hfalse; contradiction
  · rintro h cl ⟨c, hc, f, _, rfl⟩
    by_contra hclf
    have hclf' : (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) = false := by
      cases hc' : (liftedClause c f).eval (Sum.elim (aliceAssign x) (bobAssign y)) <;> simp_all
    have hbad := (liftedClause_eval_iff c f x y).1 hclf'
    rw [h c hc] at hbad
    exact absurd hbad.2 (by decide)

/-- Every linear inequality `J : Ineq (X ⊕ Y)` over finite variable sets admits integer weight
functions on `X → Bool` and `Y → Bool` characterizing `¬ J.Holds (Sum.elim x y)` as a strict
comparison `a x < b y`. -/
theorem exists_weights_not_holds_iff {X Y : Type*} [Finite X] [Finite Y] (J : Ineq (X ⊕ Y)) :
    ∃ (a : (X → Bool) → ℤ) (b : (Y → Bool) → ℤ),
      ∀ x y, a x < b y ↔ ¬ J.Holds (Sum.elim x y) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine ⟨fun x => ∑ u : X, J.coeff (.inl u) * (x u).toInt,
          fun y => J.bound - ∑ w : Y, J.coeff (.inr w) * (y w).toInt, fun x y => ?_⟩
  have hs : J.lhs (Sum.elim x y) =
      (∑ u : X, J.coeff (.inl u) * (x u).toInt) +
      (∑ w : Y, J.coeff (.inr w) * (y w).toInt) := by
    rw [Ineq.lhs_eq_sum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [Ineq.Holds, hs, not_le]
  omega

private theorem isSemanticRefutation_ineq_step {X Y : Type*}
    [DecidableEq X] [DecidableEq Y] {φ : CNF (X ⊕ Y)} {k : ℕ}
    {D : Fin k → Set ((X ⊕ Y) → Bool)} {I : Fin k → Ineq (X ⊕ Y)}
    (hderiv : IsSemanticDerivation ((fun J : Ineq (X ⊕ Y) => {σ | J.Holds σ}) '' φ.toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ})
    {lhsX : Fin k → (X → Bool) → ℤ} {rhsY : Fin k → (Y → Bool) → ℤ}
    (hlt_iff : ∀ j x y, lhsX j x < rhsY j y ↔ ¬ (I j).Holds (Sum.elim x y))
    (c₀ : Clause (X ⊕ Y)) (j : Fin k) :
    (∃ c, ∀ x y, lhsX j x < rhsY j y → c ∈ φ ∧ c.eval (Sum.elim x y) = false) ∨
      ∃ i₁ i₂ : Fin j.val, ∀ x y, lhsX j x < rhsY j y →
        lhsX (Fin.castLE j.isLt.le i₁) x < rhsY (Fin.castLE j.isLt.le i₁) y ∨
        lhsX (Fin.castLE j.isLt.le i₂) x < rhsY (Fin.castLE j.isLt.le i₂) y := by
  rcases hderiv j with hinit | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
  · obtain ⟨_, ⟨c, hc, rfl⟩, hJeq⟩ := hinit
    refine .inl ⟨c, fun x y hlt => ⟨hc, ?_⟩⟩
    rw [hlt_iff] at hlt
    have hnotMem : Sum.elim x y ∉ D j := by
      rw [hI]
      exact hlt
    rw [← hJeq] at hnotMem
    change ¬ c.toIneq.Holds (Sum.elim x y) at hnotMem
    rw [Clause.holds_toIneq_iff] at hnotMem
    cases hc' : c.eval (Sum.elim x y)
    · rfl
    · exact absurd hc' hnotMem
  · refine .inl ⟨c₀, fun x y hlt => ?_⟩
    exfalso
    rw [hlt_iff] at hlt
    apply hlt
    change Sum.elim x y ∈ {σ | (I j).Holds σ}
    rw [← hI j, huniv]
    trivial
  · refine .inr ⟨⟨i₁.val, hi₁⟩, ⟨i₂.val, hi₂⟩, fun x y hlt => ?_⟩
    rw [hlt_iff] at hlt
    by_contra hboth
    push Not at hboth
    have h₁ : (I i₁).Holds (Sum.elim x y) := by
      by_contra hn
      exact absurd ((hlt_iff i₁ x y).2 hn) (not_lt_of_ge hboth.1)
    have h₂ : (I i₂).Holds (Sum.elim x y) := by
      by_contra hn
      exact absurd ((hlt_iff i₂ x y).2 hn) (not_lt_of_ge hboth.2)
    have hm : Sum.elim x y ∈ D j := hsub ⟨by rw [hI]; exact h₁, by rw [hI]; exact h₂⟩
    rw [hI] at hm
    exact hlt hm

/-- Every `k`-line semantic refutation (`IsSemanticRefutation`) of
`(fun J => {σ | J.Holds σ}) '' φ.toIneqs` over a variable bipartition `X ⊕ Y` whose lines are
arbitrary-weight integer inequalities yields a binary `TriangleDag` of size `k` solving the
falsified-clause search relation on `(X → Bool) × (Y → Bool)`. -/
theorem exists_triangleDag_search_of_isSemanticRefutation_ineq {X Y : Type*}
    [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] {φ : CNF (X ⊕ Y)} {k : ℕ}
    {D : Fin k → Set ((X ⊕ Y) → Bool)} {I : Fin k → Ineq (X ⊕ Y)}
    (hD : IsSemanticRefutation ((fun J : Ineq (X ⊕ Y) => {σ | J.Holds σ}) '' φ.toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ}) :
    Nonempty (TriangleDag (fun (x : X → Bool) (y : Y → Bool) c =>
      c ∈ φ ∧ c.eval (Sum.elim x y) = false) k) := by
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨σ, hσ⟩
    refine hD.not_exists_forall_mem ⟨σ, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    exact (CNF.holds_toIneqs_iff σ φ).2 hσ J hJ
  have hne : φ ≠ [] := by
    intro h0
    subst h0
    exact hunsat ⟨fun _ => false, rfl⟩
  let c₀ : Clause (X ⊕ Y) := φ.head hne
  obtain ⟨hderiv, root, hrootEmpty⟩ := hD
  let wPair (j : Fin k) := exists_weights_not_holds_iff (I j)
  let lhsX : Fin k → (X → Bool) → ℤ := fun j => (wPair j).choose
  let rhsY : Fin k → (Y → Bool) → ℤ := fun j => (wPair j).choose_spec.choose
  have hlt_iff : ∀ j x y, lhsX j x < rhsY j y ↔ ¬ (I j).Holds (Sum.elim x y) :=
    fun j => (wPair j).choose_spec.choose_spec
  refine ⟨⟨lhsX, rhsY, root, ?_, isSemanticRefutation_ineq_step hderiv hI hlt_iff c₀⟩⟩
  intro x y
  rw [hlt_iff]
  intro holds
  have hm : Sum.elim x y ∈ D root := by
    rw [hI]
    exact holds
  rw [hrootEmpty] at hm
  exact hm

/-- Every `k`-line semantic refutation (`IsSemanticRefutation`) of
`(fun I => {σ | I.Holds σ}) '' (liftedCNF φ b).toIneqs` whose lines are arbitrary-weight integer
inequalities `I : Fin k → Ineq (liftedVar n b)` yields a binary `TriangleDag` of size `k` solving
`CnfSearch φ (2 ^ b)`. -/
theorem exists_triangleDag_of_isSemanticRefutation_ineq {n b k : ℕ} {φ : CNF (Fin n)}
    (hunsat : ¬ φ.Satisfiable) {D : Fin k → Set (liftedVar n b → Bool)}
    {I : Fin k → Ineq (liftedVar n b)}
    (hD : IsSemanticRefutation
      ((fun J : Ineq (liftedVar n b) => {σ | J.Holds σ}) '' (liftedCNF φ b).toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ}) :
    Nonempty (TriangleDag (CnfSearch φ (2 ^ b)) k) := by
  classical
  obtain ⟨TD⟩ := exists_triangleDag_search_of_isSemanticRefutation_ineq hD hI
  have hnonempty_φ : φ ≠ [] := by
    intro h0; subst h0; exact hunsat ⟨fun _ => false, rfl⟩
  let c₀ : Clause (Fin n) := φ.head hnonempty_φ
  refine ⟨{
    aliceWeight := fun v x => TD.aliceWeight v (aliceAssign x)
    bobWeight := fun v y => TD.bobWeight v (bobAssign y)
    root := TD.root
    rootUniv := fun x y => TD.rootUniv (aliceAssign x) (bobAssign y)
    step := fun v => ?_
  }⟩
  rcases TD.step v with ⟨c', hc'⟩ | ⟨i₁, i₂, hi⟩
  · by_cases hne : ∃ x y, TD.aliceWeight v (aliceAssign x) < TD.bobWeight v (bobAssign y)
    · obtain ⟨x₀, y₀, hlt₀⟩ := hne
      obtain ⟨c, hcφ, f, rfl⟩ := mem_liftedCNF_iff.1 (hc' (aliceAssign x₀) (bobAssign y₀) hlt₀).1
      exact .inl ⟨c, fun x y hlt => ⟨hcφ,
        ((liftedClause_eval_iff c f x y).1 (hc' (aliceAssign x) (bobAssign y) hlt).2).2⟩⟩
    · exact .inl ⟨c₀, fun x y hlt => False.elim (hne ⟨x, y, hlt⟩)⟩
  · exact .inr ⟨i₁, i₂, fun x y hlt => hi (aliceAssign x) (bobAssign y) hlt⟩

/-- Lifting an unsatisfiable CNF preserves unsatisfiability under the binary-encoded index
gadget `liftedCNF`. -/
theorem liftedCNF_not_satisfiable {n b : ℕ} {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable) :
    ¬ (liftedCNF φ b).Satisfiable := by
  rintro ⟨σ, hσ⟩
  let x : Fin n → Fin (2 ^ b) := fun i => ⟨bitsToNat fun j => σ (.inl (i, j)), bitsToNat_lt _⟩
  let y : Fin n → Fin (2 ^ b) → Bool := fun i v => σ (.inr (i, v))
  have hσeq : Sum.elim (aliceAssign x) (bobAssign y) = σ := by
    funext w
    cases w with
    | inl p =>
      dsimp only [Sum.elim_inl, aliceAssign, x]
      have hb := congrFun (natToBits_bitsToNat fun j => σ (.inl (p.1, j))) p.2
      simpa [natToBits] using hb
    | inr p => rfl
  have heval : (liftedCNF φ b).eval (Sum.elim (aliceAssign x) (bobAssign y)) = true := by
    rw [hσeq]; exact hσ
  exact hunsat ⟨ind x y, (liftedCNF_eval_iff φ x y).1 heval⟩

/-- Exponential size lower bound for arbitrary-weight semantic Cutting Planes refutations of
`liftedCNF φ (1000 * ⌈log₂ n⌉)`. -/
theorem two_pow_lt_of_isSemanticRefutation_liftedCNF {n w₀ d cWidth k : ℕ}
    {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable) (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    {D : Fin k → Set (liftedVar n (1000 * Nat.clog 2 n) → Bool)}
    {I : Fin k → Ineq (liftedVar n (1000 * Nat.clog 2 n))}
    (hD : IsSemanticRefutation
      ((fun J : Ineq _ => {σ | J.Holds σ}) '' (liftedCNF φ (1000 * Nat.clog 2 n)).toIneqs) D)
    (hI : ∀ j, D j = {σ | (I j).Holds σ}) :
    2 ^ (Nat.clog 2 n * d) < k := by
  obtain ⟨TD⟩ := exists_triangleDag_of_isSemanticRefutation_ineq hunsat hD hI
  exact two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw TD

private theorem cuttingPlanes_step_derivation {V : Type*} {Γ : Set (Ineq V)}
    {ls : List (Ineq V)} {head : Ineq V}
    (ih : IsSemanticDerivation ((fun J : Ineq V => {σ | J.Holds σ}) '' Γ)
      (fun j : Fin ls.length =>
        {σ | (ls.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt)).Holds σ}))
    (hhead :
      ({σ | head.Holds σ} ∈ (fun J : Ineq V => {σ | J.Holds σ}) '' Γ) ∨
      ({σ | head.Holds σ} = Set.univ) ∨
      ∃ i₁ i₂ : Fin ls.length,
        {σ | (ls.reverse[i₁.val]'(by rw [List.length_reverse]; exact i₁.isLt)).Holds σ} ∩
          {σ | (ls.reverse[i₂.val]'(by rw [List.length_reverse]; exact i₂.isLt)).Holds σ} ⊆
            {σ | head.Holds σ}) :
    IsSemanticDerivation ((fun J : Ineq V => {σ | J.Holds σ}) '' Γ)
      (fun j : Fin (head :: ls).length =>
        {σ | ((head :: ls).reverse[j.val]'(by
          rw [List.length_reverse]; exact j.isLt)).Holds σ}) := by
  have hget : ∀ (k : ℕ) (hk : k < ls.length),
      (head :: ls).reverse[k]'(by rw [List.length_reverse]; exact Nat.lt_succ_of_lt hk) =
        ls.reverse[k]'(by rw [List.length_reverse]; exact hk) := by
    intro k hk
    simp only [List.reverse_cons]
    exact List.getElem_append_left (by rw [List.length_reverse]; exact hk)
  intro j
  dsimp only
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 j.isLt) with hj | hj
  · have hlen : ls.length < (head :: ls).length := by simp
    rcases ih ⟨j.val, hj⟩ with hinit | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
    · exact .inl (by dsimp only at hinit; rwa [hget j.val hj])
    · exact .inr (.inl (by dsimp only at huniv; rwa [hget j.val hj]))
    · refine .inr (.inr ⟨⟨i₁.val, i₁.isLt.trans hlen⟩, ⟨i₂.val, i₂.isLt.trans hlen⟩, hi₁, hi₂, ?_⟩)
      dsimp only at hsub
      rw [hget j.val hj, hget i₁.val (Nat.lt_trans hi₁ hj), hget i₂.val (Nat.lt_trans hi₂ hj)]
      exact hsub
  · have hj' : j.val = ls.reverse.length := by rw [hj, List.length_reverse]
    have hlast : (head :: ls).reverse[j.val]'(by
        rw [List.length_reverse]; exact j.isLt) = head := by
      simp [List.reverse_cons, hj']
    rcases hhead with hinit | huniv | ⟨i₁, i₂, hsub⟩
    · exact .inl (by rwa [hlast])
    · exact .inr (.inl (by rwa [hlast]))
    · have hlen : ls.length < (head :: ls).length := by simp
      refine .inr (.inr ⟨⟨i₁.val, i₁.isLt.trans hlen⟩, ⟨i₂.val, i₂.isLt.trans hlen⟩,
        Fin.mk_lt_mk.2 (Nat.lt_of_lt_of_eq i₁.isLt hj.symm),
        Fin.mk_lt_mk.2 (Nat.lt_of_lt_of_eq i₂.isLt hj.symm), ?_⟩)
      rw [hlast, hget i₁.val i₁.isLt, hget i₂.val i₂.isLt]
      exact hsub

private theorem cuttingPlanes_isProof_derivation {V : Type*} {Γ : Set (Ineq V)}
    {ls : List (Ineq V)} (h : CuttingPlanes.IsProof Γ ls) :
    IsSemanticDerivation ((fun J : Ineq V => {σ | J.Holds σ}) '' Γ)
      (fun j : Fin ls.length =>
        {σ | (ls.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt)).Holds σ}) := by
  induction h with
  | nil =>
    intro j
    exact j.elim0
  | hyp _ hΓ ih => exact cuttingPlanes_step_derivation ih (.inl ⟨_, hΓ, rfl⟩)
  | nonneg _ v ih =>
    exact cuttingPlanes_step_derivation ih
      (.inr (.inl (Set.eq_univ_of_forall fun σ => Ineq.holds_nonneg σ v)))
  | leOne _ v ih =>
    exact cuttingPlanes_step_derivation ih
      (.inr (.inl (Set.eq_univ_of_forall fun σ => Ineq.holds_leOne σ v)))
  | @add ls I J _ hI hJ ih =>
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hI)
    obtain ⟨i₂, hi₂, hi₂_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hJ)
    have hi₁' : i₁ < ls.length := List.length_reverse (as := ls) ▸ hi₁
    have hi₂' : i₂ < ls.length := List.length_reverse (as := ls) ▸ hi₂
    refine cuttingPlanes_step_derivation ih
      (.inr (.inr ⟨⟨i₁, hi₁'⟩, ⟨i₂, hi₂'⟩, fun σ ⟨h1, h2⟩ => ?_⟩))
    change (ls.reverse[i₁]).Holds σ at h1
    change (ls.reverse[i₂]).Holds σ at h2
    rw [hi₁_eq] at h1
    rw [hi₂_eq] at h2
    exact Ineq.Holds.add h1 h2
  | @smul ls I _ c _ hI ih =>
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hI)
    have hi₁' : i₁ < ls.length := List.length_reverse (as := ls) ▸ hi₁
    refine cuttingPlanes_step_derivation ih
      (.inr (.inr ⟨⟨i₁, hi₁'⟩, ⟨i₁, hi₁'⟩, fun σ ⟨h1, _⟩ => ?_⟩))
    exact Ineq.Holds.nsmul c (hi₁_eq ▸ h1)
  | @div ls I _ c _ hdvd hI ih =>
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hI)
    have hi₁' : i₁ < ls.length := List.length_reverse (as := ls) ▸ hi₁
    refine cuttingPlanes_step_derivation ih
      (.inr (.inr ⟨⟨i₁, hi₁'⟩, ⟨i₁, hi₁'⟩, fun σ ⟨h1, _⟩ => ?_⟩))
    exact Ineq.Holds.div hdvd (hi₁_eq ▸ h1)

/-- Exponential size lower bound for syntactic Cutting Planes refutations
(`CuttingPlanes.RefutableInSize`) of `liftedCNF φ (1000 * ⌈log₂ n⌉)`. -/
theorem two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable) (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (href : CuttingPlanes.RefutableInSize (liftedCNF φ (1000 * Nat.clog 2 n)).toIneqs s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  obtain ⟨ls, hproof, hcontra, hlen⟩ := href
  obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hcontra)
  let root : Fin ls.length := ⟨r, by rw [← List.length_reverse]; exact hr⟩
  have hroot_empty : ({σ | (ls.reverse[root.val]'(by
        rw [List.length_reverse]; exact root.isLt)).Holds σ} :
      Set (liftedVar n (1000 * Nat.clog 2 n) → Bool)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ => ?_
    change ¬ (ls.reverse[r]).Holds σ
    rw [hr_eq]
    exact Ineq.not_holds_contra σ
  have hlt := two_pow_lt_of_isSemanticRefutation_liftedCNF hunsat S hn2 hd1 hd hdc hcw
    (D := fun j : Fin ls.length =>
      {σ | (ls.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt)).Holds σ})
    (I := fun j : Fin ls.length =>
      ls.reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt))
    ⟨cuttingPlanes_isProof_derivation hproof, root, hroot_empty⟩
    (fun _ => rfl)
  exact lt_of_lt_of_le hlt hlen

end CuttingPlanesLifting

/-! ### Unconditional `2 ^ (N ^ Ω(1))` Lower Bounds on Expander Tseitin Formulas -/

section TseitinExpanderLowerBounds

private theorem pow_lifted_block_le {m n : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 120 * n) :
    2 ^ (1000 * Nat.clog 2 m) ≤ (240 * n) ^ 1000 := by
  have hKpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by decide)).1 (Nat.sub_lt hKpos (by decide))
  have h2K : 2 ^ Nat.clog 2 m ≤ 240 * n := by
    calc 2 ^ Nat.clog 2 m = 2 ^ (Nat.clog 2 m - 1 + 1) := by rw [Nat.sub_add_cancel hKpos]
      _ = 2 * 2 ^ (Nat.clog 2 m - 1) := by rw [pow_succ']
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hlt.le
      _ ≤ 2 * (120 * n) := Nat.mul_le_mul_left 2 hm
      _ = 240 * n := by ring
  calc 2 ^ (1000 * Nat.clog 2 m) = (2 ^ Nat.clog 2 m) ^ 1000 := by rw [mul_comm, pow_mul]
    _ ≤ (240 * n) ^ 1000 := by gcongr

private theorem pow_lifted_size_le {L m n : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 120 * n)
    (hL : L ≤ 2 ^ 120 * n) :
    L * (2 ^ (1000 * Nat.clog 2 m)) ^ 120 ≤ (480 * n) ^ 120001 := by
  have hb := pow_lifted_block_le hm2 hm
  have hb120 : (2 ^ (1000 * Nat.clog 2 m)) ^ 120 ≤ (240 * n) ^ 120000 := by
    calc (2 ^ (1000 * Nat.clog 2 m)) ^ 120
        ≤ ((240 * n) ^ 1000) ^ 120 := by gcongr
      _ = (240 * n) ^ 120000 := by rw [← pow_mul]
  have hcoeff : 2 ^ 120 ≤ 2 ^ 120001 * 240 := by
    have h1 : 2 ^ 120 ≤ 2 ^ 120001 := by gcongr; decide
    exact h1.trans (Nat.le_mul_of_pos_right _ (by decide))
  have hpow : (480 * n) ^ 120001 = (2 ^ 120001 * 240) * (n * (240 * n) ^ 120000) := by
    calc (480 * n) ^ 120001 = (2 * (240 * n)) ^ 120001 := by congr 1; ring
      _ = 2 ^ 120001 * (240 * n) ^ 120001 := mul_pow _ _ _
      _ = 2 ^ 120001 * (240 * n * (240 * n) ^ 120000) := by rw [pow_succ' (240 * n) 120000]
      _ = (2 ^ 120001 * 240) * (n * (240 * n) ^ 120000) := by
          rw [mul_assoc 240 n _, ← mul_assoc (2 ^ 120001) 240 _]
  calc L * (2 ^ (1000 * Nat.clog 2 m)) ^ 120
      ≤ (2 ^ 120 * n) * (240 * n) ^ 120000 := Nat.mul_le_mul hL hb120
    _ = 2 ^ 120 * (n * (240 * n) ^ 120000) := mul_assoc _ _ _
    _ ≤ (2 ^ 120001 * 240) * (n * (240 * n) ^ 120000) := Nat.mul_le_mul_right _ hcoeff
    _ = (480 * n) ^ 120001 := hpow.symm

private theorem rpow_le_const_mul {N : ℕ} (C E n : ℕ) (hE : 0 < E)
    (hN : N ≤ (C * n) ^ E) : (N : ℝ) ^ ((1 : ℝ) / E) ≤ C * n := by
  have hNR : (N : ℝ) ≤ ((C : ℝ) * n) ^ E := by exact_mod_cast hN
  have hpos : (0 : ℝ) < E := Nat.cast_pos.2 hE
  calc (N : ℝ) ^ ((1 : ℝ) / E)
      ≤ (((C : ℝ) * n) ^ E) ^ ((1 : ℝ) / E) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hNR (by positivity)
    _ = (((C : ℝ) * n) ^ (E : ℝ)) ^ ((1 : ℝ) / E) := by rw [← Real.rpow_natCast]
    _ = ((C : ℝ) * n) ^ ((E : ℝ) * (1 / E)) := by rw [← Real.rpow_mul (by positivity)]
    _ = C * n := by rw [mul_one_div_cancel hpos.ne', Real.rpow_one]

private theorem lin_20000_sub {n : ℕ} (hn : 25000000 ≤ n) (C D s₀ : ℕ) (hD0 : 0 < D)
    (h1 : 20000 * C ≤ D) (h2 : (s₀ + 1) * 20000 * D ≤ (D - 20000 * C) * 25000000) :
    ((C : ℕ) : ℝ) * n / ((D : ℕ) : ℝ) ≤ ((n / 20000 : ℕ) : ℝ) - s₀ := by
  have hmul : 20000 * C * n + (s₀ + 1) * 20000 * D ≤ D * n := by
    have hdiff : (D - 20000 * C) * 25000000 ≤ (D - 20000 * C) * n :=
      Nat.mul_le_mul_left _ hn
    have hD_eq : D * n = 20000 * C * n + (D - 20000 * C) * n := by
      rw [← add_mul, Nat.add_sub_cancel' h1]
    omega
  have hdiv : n ≤ 20000 * (n / 20000) + 20000 := by
    have := Nat.lt_mul_div_succ n (by decide : 0 < 20000)
    omega
  have hmulR : (20000 : ℝ) * C * n + (s₀ + 1 : ℝ) * 20000 * D ≤ D * n := by exact_mod_cast hmul
  have hdivR : (n : ℝ) ≤ 20000 * ((n / 20000 : ℕ) : ℝ) + 20000 := by exact_mod_cast hdiv
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.2 hD0
  have hDn : (D : ℝ) * n ≤ D * (20000 * ((n / 20000 : ℕ) : ℝ) + 20000) :=
    mul_le_mul_of_nonneg_left hdivR hDpos.le
  rw [div_le_iff₀ hDpos]
  linarith

private theorem rpow_exp_lt_of_exp_lt {n N B K d : ℕ} (C E D s₀ : ℕ) (hE : 0 < E)
    (hK : 1 ≤ K) (hN : N ≤ (C * n) ^ E)
    (hLin : ((C : ℕ) : ℝ) * n / ((D : ℕ) : ℝ) ≤ (d : ℝ) - s₀) (hs₀ : s₀ ≤ K * d)
    (hB : 2 ^ (K * d - s₀) < B) :
    (2 : ℝ) ^ ((N : ℝ) ^ ((1 : ℝ) / ((E : ℕ) : ℝ)) / ((D : ℕ) : ℝ)) < B := by
  have hrp : (N : ℝ) ^ ((1 : ℝ) / ((E : ℕ) : ℝ)) / ((D : ℕ) : ℝ) ≤ (K * d - s₀ : ℕ) := by
    have h1 := rpow_le_const_mul C E n hE hN
    have h2 : (N : ℝ) ^ ((1 : ℝ) / ((E : ℕ) : ℝ)) / ((D : ℕ) : ℝ) ≤ (C : ℝ) * n / D :=
      div_le_div_of_nonneg_right h1 (Nat.cast_nonneg D)
    have hKd : (d : ℝ) ≤ (K * d : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left d hK
    have hcast : ((K * d - s₀ : ℕ) : ℝ) = (K * d : ℕ) - s₀ := Nat.cast_sub hs₀
    linarith [h2, hLin, hKd, hcast]
  have hpow : (2 : ℝ) ^ ((N : ℝ) ^ ((1 : ℝ) / E) / D) ≤ ((2 ^ (K * d - s₀) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((N : ℝ) ^ ((1 : ℝ) / E) / D)
        ≤ (2 : ℝ) ^ ((K * d - s₀ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hrp
      _ = ((2 ^ (K * d - s₀) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
  exact hpow.trans_lt (by exact_mod_cast hB)

/-- Explicit expander Tseitin family carrying a linear-width Duplicator strategy in the existential
pebble game (`d = n / 20000`, `d + 120 ≤ w₀ + 1`, constant clause width `≤ 120`). -/
theorem exists_expander_tseitin_duplicatorStrategy (n : ℕ) (hn : 25000000 ≤ n) :
    ∃ m ≤ 120 * n, ∃ (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool) (w₀ : ℕ),
      let φ := CNF.tseitinFormula ends χ
      2 ≤ m ∧
      (∀ v : Fin n, (Multigraph.incidence ends v).card ≤ 120) ∧
      φ.length ≤ 2 ^ 120 * n ∧
      (∀ c ∈ φ, c.length ≤ 120) ∧
      (∀ c ∈ φ, c.width ≤ 120) ∧
      ¬ φ.Satisfiable ∧
      1 ≤ n / 20000 ∧
      n / 20000 ≤ m ∧
      n / 20000 + 120 ≤ w₀ + 1 ∧
      Nonempty (φ.DuplicatorStrategy (w₀ + 1)) := by
  obtain ⟨m, hm_le, ends, χ, hdeg, hconn, hcut, hlen, hclen, hcw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  let φ := CNF.tseitinFormula ends χ
  let cut := Multigraph.minBalancedCut ends
  have hm_cut : cut ≤ m := by
    obtain ⟨S_cut, _, _, hcard⟩ :=
      Multigraph.exists_card_edgeCut_eq_minBalancedCut ends (by simpa using (by omega : 2 ≤ n))
    dsimp only [cut]
    rw [← hcard]
    exact (card_le_univ (Multigraph.edgeCut ends S_cut)).trans_eq (Fintype.card_fin m)
  have hn_cut : n ≤ 18000 * cut := by
    have hR : (n : ℝ) ≤ 18000 * (cut : ℝ) := by
      rw [div_le_iff₀ (by norm_num)] at hcut
      linarith
    exact_mod_cast hR
  have hcut_pos : 1 ≤ cut := by omega
  let w₀ := cut - 1
  have hw_eq : w₀ + 1 = cut := Nat.sub_add_cancel hcut_pos
  have hdc : n / 20000 + 120 ≤ w₀ + 1 := by
    have hdiv : 20000 * (n / 20000) ≤ n := Nat.mul_div_le n 20000
    omega
  have hc_ne : ∀ c ∈ φ, c.width ≠ w₀ + 1 := fun c hc => by
    have hw := hcw c hc
    omega
  have hnref : ¬ φ.RefutableInWidth w₀ := fun href => by
    have hle := Tseitin.minBalancedCut_le_of_refutableInWidth hconn href
    omega
  refine ⟨m, hm_le, ends, χ, w₀, by omega, hdeg, hlen, hclen, hcw, hunsat, by omega,
    by omega, hdc, ⟨CNF.DuplicatorStrategy.ofNotRefutableInWidth hc_ne hnref⟩⟩

private theorem exists_nonempty_clause_of_duplicatorStrategy {m w₀ : ℕ} {φ : CNF (Fin m)}
    (hunsat : ¬ φ.Satisfiable) (S : φ.DuplicatorStrategy (w₀ + 1)) :
    ∃ c ∈ φ, c ≠ [] := by
  have hne : φ ≠ [] := fun h => hunsat ⟨fun _ => false, by subst h; rfl⟩
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨c, by simp, fun hc => ?_⟩
  subst hc
  obtain ⟨σ, d, hσ⟩ := S.nonempty
  exact S.not_falsifies hσ [] (by simp) (CNF.falsifies_nil σ d)

private theorem le_liftedMonoDim_of_exists_nonempty {m M : ℕ} {φ : CNF (Fin m)}
    (hM : 0 < M) (hc : ∃ c ∈ φ, c ≠ []) :
    M ≤ liftedMonoDim φ M := by
  obtain ⟨c, hc_mem, hc_ne⟩ := hc
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.1 hc_mem
  obtain ⟨l, ls, hcls⟩ := List.exists_cons_of_ne_nil hc_ne
  unfold liftedMonoDim liftedMonoInput
  rw [Fintype.card_sigma]
  let j : Fin φ.length := ⟨i, hi_lt⟩
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [Fintype.card_fun, Fintype.card_fin]
  have hpos : 1 ≤ Fintype.card {v : Fin m // ∃ pol, (v, pol) ∈ φ[j]} := by
    refine Fintype.card_pos_iff.2 ⟨⟨l.1, l.2, ?_⟩⟩
    change (l.1, l.2) ∈ φ[i]
    rw [hi_eq, hcls]
    exact List.mem_cons_self
  calc M = M ^ 1 := (pow_one M).symm
    _ ≤ M ^ Fintype.card {v : Fin m // ∃ pol, (v, pol) ∈ φ[j]} := Nat.pow_le_pow_right hM hpos

private theorem two_pow_le_liftedCNF_length_of_exists_nonempty {m b : ℕ} {φ : CNF (Fin m)}
    (hc : ∃ c ∈ φ, c ≠ []) :
    2 ^ b ≤ (liftedCNF φ b).length := by
  classical
  obtain ⟨c, hc_mem, hc_ne⟩ := hc
  obtain ⟨l, ls, hcls⟩ := List.exists_cons_of_ne_nil hc_ne
  have hpos : 1 ≤ (c.map Prod.fst).dedup.length := by
    have hmem : l.1 ∈ (c.map Prod.fst).dedup := by
      rw [List.mem_dedup, List.mem_map]
      exact ⟨l, by rw [hcls]; simp, rfl⟩
    exact List.length_pos_of_mem hmem
  have hpow : 2 ^ b ≤ (2 ^ b) ^ (c.map Prod.fst).dedup.length := by
    calc 2 ^ b = (2 ^ b) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ b) ^ (c.map Prod.fst).dedup.length := Nat.pow_le_pow_right (by positivity) hpos
  simp only [liftedCNF, List.length_flatMap, List.length_map, length_allMaps]
  exact hpow.trans (List.le_sum_of_mem (List.mem_map_of_mem hc_mem))

private theorem pow_le_two_pow_block {d m : ℕ} (hd_m : d ≤ m) :
    d ^ 1000 ≤ 2 ^ (1000 * Nat.clog 2 m) := by
  have hm_pow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hdm : d ≤ 2 ^ Nat.clog 2 m := hd_m.trans hm_pow
  calc d ^ 1000 ≤ (2 ^ Nat.clog 2 m) ^ 1000 := by gcongr
    _ = 2 ^ (1000 * Nat.clog 2 m) := by rw [mul_comm, pow_mul]

/-- Unconditional `2 ^ (N ^ Ω(1))` (and `2 ^ (n / 20000 - 8)`) monotone Boolean circuit size lower
bound for the lifted expander Tseitin CSP (`liftedMonoFn`), with linearly growing edge count
`n / 20000 ≤ m ≤ 120 * n` and polynomially growing input dimension
`(n / 20000) ^ 1000 ≤ N ≤ (480 * n) ^ 120001`. -/
theorem exists_tseitinExpander_monotone_circuit_lb (n : ℕ) (hn : 25000000 ≤ n) :
    ∃ m ≤ 120 * n, ∃ (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool),
      let φ := CNF.tseitinFormula ends χ
      let b := 1000 * Nat.clog 2 m
      let N := liftedMonoDim φ (2 ^ b)
      n / 20000 ≤ m ∧
      ¬ φ.Satisfiable ∧
      (n / 20000) ^ 1000 ≤ N ∧
      N ≤ (480 * n) ^ 120001 ∧
      Monotone (liftedMonoFn φ (2 ^ b)) ∧
      (∀ x, liftedMonoFn φ (2 ^ b) (aliceEncode φ (2 ^ b) x) = true) ∧
      (∀ y, liftedMonoFn φ (2 ^ b) (bobEncode φ (2 ^ b) y) = false) ∧
      ∀ C : Circuit Monotone.signature N 1,
        (∀ x, C.eval Monotone.interpretation (aliceEncode φ (2 ^ b) x) 0 = true) →
        (∀ y, C.eval Monotone.interpretation (bobEncode φ (2 ^ b) y) 0 = false) →
        2 ^ (n / 20000 - 8) < C.size ∧
        (2 : ℝ) ^ ((N : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < (C.size : ℝ) := by
  obtain ⟨m, hm_le, ends, χ, w₀, hm2, _, hlen, hclen, hcw, hunsat, hd1, hd_m, hdc, ⟨S⟩⟩ :=
    exists_expander_tseitin_duplicatorStrategy n hn
  let φ := CNF.tseitinFormula ends χ
  let K := Nat.clog 2 m
  let b := 1000 * K
  let N := liftedMonoDim φ (2 ^ b)
  have hN_ge : (n / 20000) ^ 1000 ≤ N :=
    (pow_le_two_pow_block hd_m).trans
      (le_liftedMonoDim_of_exists_nonempty (by positivity)
        (exists_nonempty_clause_of_duplicatorStrategy hunsat S))
  have hN_le : N ≤ (480 * n) ^ 120001 := by
    have hdim := liftedMonoDim_le φ (by positivity : 0 < 2 ^ b) 120 hclen
    exact hdim.trans (pow_lifted_size_le hm2 hm_le hlen)
  refine ⟨m, hm_le, ends, χ, hd_m, hunsat, hN_ge, hN_le, monotone_liftedMonoFn φ (2 ^ b),
    liftedMonoFn_aliceEncode φ (2 ^ b), liftedMonoFn_bobEncode hunsat (2 ^ b),
    fun C hU hV => ?_⟩
  have hbig : 2 ^ (K * (n / 20000)) < (C.size * 8 + 1) * 16 :=
    two_pow_lt_monotone_circuit_size_of_duplicatorStrategy S hm2 hd1 hd_m hdc hcw C hU hV
  have hKpos : 1 ≤ K := Nat.clog_pos (by decide) (by omega)
  have hKd8 : 8 ≤ K * (n / 20000) := by
    have h1 : 1250 ≤ n / 20000 := by omega
    nlinarith
  have hCsize : 2 ^ (K * (n / 20000) - 8) < C.size := by
    have hCpos : 1 ≤ C.size := by
      by_contra h0
      have hC0 : C.size = 0 := by omega
      rw [hC0] at hbig
      have h256 : 256 ≤ 2 ^ (K * (n / 20000)) := by
        calc 256 = 2 ^ 8 := by decide
          _ ≤ 2 ^ (K * (n / 20000)) := Nat.pow_le_pow_right (by decide) hKd8
      omega
    have hmul : (C.size * 8 + 1) * 16 ≤ 2 ^ 8 * C.size := by omega
    have hpow : 2 ^ (K * (n / 20000)) = 2 ^ 8 * 2 ^ (K * (n / 20000) - 8) := by
      rw [← pow_add, Nat.add_sub_cancel' hKd8]
    have hlt : 2 ^ 8 * 2 ^ (K * (n / 20000) - 8) < 2 ^ 8 * C.size := by
      rw [← hpow]; exact lt_of_lt_of_le hbig hmul
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hCsize_n : 2 ^ (n / 20000 - 8) < C.size := by
    have hle : n / 20000 - 8 ≤ K * (n / 20000) - 8 :=
      Nat.sub_le_sub_right (Nat.le_mul_of_pos_left _ hKpos) 8
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hle) hCsize
  have hLin := lin_20000_sub hn 480 20000000 8 (by decide) (by decide) (by decide)
  have hres := rpow_exp_lt_of_exp_lt 480 120001 20000000 8 (by decide) hKpos hN_le hLin hKd8 hCsize
  exact ⟨hCsize_n, by simpa only [Nat.cast_ofNat] using hres⟩

private theorem card_liftedVar_le {m n : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 120 * n) :
    Fintype.card (liftedVar m (1000 * Nat.clog 2 m)) ≤ (240 * n) ^ 1001 := by
  let b := 1000 * Nat.clog 2 m
  have hb_le : b ≤ 2 ^ b := by
    have hk_lt : ∀ t : ℕ, t < 2 ^ t := fun t => by
      induction t with
      | zero => decide
      | succ t ih => rw [pow_succ]; omega
    exact (hk_lt b).le
  have h2b := pow_lifted_block_le hm2 hm
  have hcard : Fintype.card (liftedVar m b) = m * b + m * 2 ^ b := by
    simp only [liftedVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  calc Fintype.card (liftedVar m b) = m * b + m * 2 ^ b := hcard
    _ ≤ m * 2 ^ b + m * 2 ^ b := by gcongr
    _ = 2 * m * 2 ^ b := by ring
    _ ≤ 2 * (120 * n) * (240 * n) ^ 1000 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) h2b
    _ = (240 * n) ^ 1001 := by rw [show 2 * (120 * n) = 240 * n by ring, ← pow_succ']

/-- Unconditional `2 ^ (N ^ Ω(1))` (and `2 ^ (n / 20000)`) unrestricted-weight semantic AND
syntactic Cutting Planes refutation size lower bound for lifted expander Tseitin CNFs, with
linearly growing edge count `n / 20000 ≤ m ≤ 120 * n` and polynomially growing variable and clause
counts. -/
theorem exists_tseitinExpander_cuttingPlanes_lb (n : ℕ) (hn : 25000000 ≤ n) :
    ∃ m ≤ 120 * n, ∃ (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool),
      let φ := CNF.tseitinFormula ends χ
      let b := 1000 * Nat.clog 2 m
      let F := liftedCNF φ b
      n / 20000 ≤ m ∧
      ¬ F.Satisfiable ∧
      (n / 20000) ^ 1001 ≤ Fintype.card (liftedVar m b) ∧
      Fintype.card (liftedVar m b) ≤ (240 * n) ^ 1001 ∧
      (n / 20000) ^ 1000 ≤ F.length ∧
      F.length ≤ (480 * n) ^ 120001 ∧
      (∀ {k : ℕ} {D : Fin k → Set (liftedVar m b → Bool)} {I : Fin k → Ineq (liftedVar m b)},
        IsSemanticRefutation ((fun J : Ineq _ => {σ | J.Holds σ}) '' F.toIneqs) D →
        (∀ j, D j = {σ | (I j).Holds σ}) →
        2 ^ (n / 20000) < k ∧
        (2 : ℝ) ^ ((Fintype.card (liftedVar m b) : ℝ) ^ (1 / 1001 : ℝ) / 5000000) < k ∧
        (2 : ℝ) ^ ((F.length : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < k) ∧
      (∀ {s : ℕ}, CuttingPlanes.RefutableInSize F.toIneqs s →
        2 ^ (n / 20000) < s ∧
        (2 : ℝ) ^ ((Fintype.card (liftedVar m b) : ℝ) ^ (1 / 1001 : ℝ) / 5000000) < s ∧
        (2 : ℝ) ^ ((F.length : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < s) := by
  obtain ⟨m, hm_le, ends, χ, w₀, hm2, _, hlen, hclen, hcw, hunsat, hd1, hd_m, hdc, ⟨S⟩⟩ :=
    exists_expander_tseitin_duplicatorStrategy n hn
  let φ := CNF.tseitinFormula ends χ
  let K := Nat.clog 2 m
  let b := 1000 * K
  let F := liftedCNF φ b
  have hKpos : 1 ≤ K := Nat.clog_pos (by decide) (by omega)
  have hV_ge : (n / 20000) ^ 1001 ≤ Fintype.card (liftedVar m b) := by
    have hcard : Fintype.card (liftedVar m b) = m * b + m * 2 ^ b := by
      simp only [liftedVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hmul : (n / 20000) * (n / 20000) ^ 1000 ≤ m * 2 ^ b :=
      Nat.mul_le_mul hd_m (pow_le_two_pow_block hd_m)
    rw [hcard, pow_succ']
    omega
  have hV_le : Fintype.card (liftedVar m b) ≤ (240 * n) ^ 1001 := card_liftedVar_le hm2 hm_le
  have hF_ge : (n / 20000) ^ 1000 ≤ F.length :=
    (pow_le_two_pow_block hd_m).trans
      (two_pow_le_liftedCNF_length_of_exists_nonempty
        (exists_nonempty_clause_of_duplicatorStrategy hunsat S))
  have hF_le : F.length ≤ (480 * n) ^ 120001 :=
    (liftedCNF_length_le φ b 120 hclen).trans (pow_lifted_size_le hm2 hm_le hlen)
  have hLinV := lin_20000_sub hn 240 5000000 0 (by decide) (by decide) (by decide)
  have hLinF := lin_20000_sub hn 480 20000000 0 (by decide) (by decide) (by decide)
  have fromPow : ∀ {u : ℕ}, 2 ^ (K * (n / 20000)) < u →
      2 ^ (n / 20000) < u ∧
      (2 : ℝ) ^ ((Fintype.card (liftedVar m b) : ℝ) ^ (1 / 1001 : ℝ) / 5000000) < u ∧
      (2 : ℝ) ^ ((F.length : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < u := fun {u} hu => by
    have hu_n : 2 ^ (n / 20000) < u :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hKpos)) hu
    have h1 := rpow_exp_lt_of_exp_lt 240 1001 5000000 0 (by decide) hKpos hV_le hLinV
      (Nat.zero_le _) (by simpa only [Nat.sub_zero] using hu)
    have h2 := rpow_exp_lt_of_exp_lt 480 120001 20000000 0 (by decide) hKpos hF_le hLinF
      (Nat.zero_le _) (by simpa only [Nat.sub_zero] using hu)
    exact ⟨hu_n, by simpa only [Nat.cast_ofNat] using h1, by simpa only [Nat.cast_ofNat] using h2⟩
  refine ⟨m, hm_le, ends, χ, hd_m, liftedCNF_not_satisfiable hunsat, hV_ge, hV_le, hF_ge, hF_le,
    fun hD hI => fromPow (two_pow_lt_of_isSemanticRefutation_liftedCNF hunsat S hm2 hd1 hd_m hdc
      hcw hD hI),
    fun href => fromPow (two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF hunsat S hm2 hd1 hd_m
      hdc hcw href)⟩

end TseitinExpanderLowerBounds

end Cslib.Communication.Lifting
