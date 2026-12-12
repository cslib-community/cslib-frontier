/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.XORSATDense
public import CslibFrontier.Computability.Complexity.Classes.P.WordRAM
public import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Rigid Twisted Multipede Obstructions and Twin-Affine Coset Graph Isomorphism

This module formalizes the algebraic structure of uncolored spine-anchored rigid twisted multipede
graphs (after Gurevich 1997, adapting the `k`-WL pebble-bijection mechanism of
[Cai, Fürer, and Immerman, Section 6][CaiFurerImmerman1992] from base graphs to `3`-uniform
hypergraphs) together with a deterministic polynomial-time twin-affine coset Graph Isomorphism
solver on canonical `MultiTapeTM` (`Cslib.Complexity.P`) and `WordRAM` (`Basis.standard`).

## Algebraic multipede structure and obstructions

For a parity-check matrix `A : Matrix (Fin m) (Fin s) (ZMod 2)` (with `0 < s` and every row of
weight at least `2`) and a twist vector `b : Fin m → ZMod 2`, the uncolored spine-anchored
multipede `multipedeGraph A b` on `MultipedeVertex m s A b` consists of:
* `2 * s` segment foot vertices `foot seg bit` (`seg : Fin s`, `bit : ZMod 2`), with each twin
  pair joined to each other and to its spine hub `segHub seg`;
* parity gadget vertices `parity cls assign hsum` for each clause `cls : Fin m` and assignment
  `assign` on `{i : Fin s // A cls i ≠ 0}` summing to `b cls`, joined to `clsHub cls` and to the
  selected foot of each segment in the support of row `cls`;
* a `2`-vertex asymmetric spine anchor `tailLeaf`–`tailMid` attached to `segHub 0`, chaining
  `segHub 0 — … — segHub (s - 1) — clsHub 0 — … — clsHub (m - 1)`.

Every graph isomorphism `multipedeGraph A b₁ ≃g multipedeGraph A b₂` fixes the entire spine,
preserves every foot pair by a flip vector `γ : Fin s → ZMod 2`, and satisfies
`A.mulVec γ = b₁ - b₂`:
* the automorphism group `multipedeGraph A b ≃g multipedeGraph A b` is isomorphic to
  `Multiplicative (LinearMap.ker A.mulVecLin)` (`multipedeAutMulEquiv`), so injective
  `A.mulVecLin` yields strict rigidity (`subsingleton_aut_multipedeGraph_of_injective`), which
  graph-based CFI constructions cannot achieve whenever `2`-WL fails (`ker(∂) = H₁(B; 𝔽₂) ≠ 0`,
  Gurevich 1997);
* isomorphism is classified by `b₁ - b₂ ∈ LinearMap.range A.mulVecLin`
  (`nonempty_iso_multipedeGraph_iff_sub_mem_range`);
* an explicit rational doubly-stochastic matrix `multipedeFractionalIsoMatrix` intertwines the
  adjacency matrices of `multipedeGraph A b₁` and `multipedeGraph A b₂` for every `b₁, b₂`
  (`isFractionalIso_multipedeFractionalIsoMatrix`), defeating fractional isomorphism (LP, Sinkhorn,
  and Sherali–Adams level-1) relaxations (cf. [AtseriasManeva2013]);
* whenever `A` is linear `3`-uniform (`IsLinearThreeUniform A`), `2`-WL collapses every foot pair
  inside a single rigid graph (`wlColoring_two_feet_eq_of_isLinearThreeUniform`) and produces
  identical `2`-WL histograms on `multipedeGraph A b₁` and `multipedeGraph A b₂` in every round
  (`wlHistogram_two_multipedeGraph_eq`, [CaiFurerImmerman1992], Section 6).

The `12 × 9` Steiner triple system `AG(2, 3)` (`STS(9)`) incidence matrix `sts9Matrix` instantiates
an explicit `89`-vertex strictly rigid non-isomorphic pair exhibiting all of these obstructions
simultaneously (`sts9_multipede_obstruction`, halving the `170`-vertex `24 × 16` hypergraph
multipede baseline).

## Algorithmic scope and machine-model boundary

* **Native `MultiTapeTM` end-to-end solver (`computableInPolyTime_twinAffineGIDecide`,
  `mem_P_twinAffineGIDecide`):** `twinAffineGIDecide` runs `2 * n` rounds of joint `1`-WL color
  refinement directly on raw `Cslib.Complexity.GraphIsomorphismInstance` inputs encoded by
  `encGraphIsomorphism` ([Arora and Barak, Section 8.1.3][AroraBarak09], with no auxiliary coloring
  or gadget decomposition supplied in the input), extracts the dense `𝔽₂` coset system
  `twinAffineSystem`, solves it via `XORSAT.Dense.decide` and self-reducible `solveBits` recovery,
  reconstructs a candidate bijection across singletons, `K₂` twin pairs, and arbitrary-rank
  `𝔽₂`-affine gadget flats (extending color refinement beyond class size `≤ 2`), and checks
  `n × n` adjacency preservation (`0 TimeM`).
* **`WordRAM` simulation bridge (`uniformPolynomialTime_twinAffineGIDecide`):** end-to-end
  `UniformPolynomialTime .standard` on bit-per-word input `(encGraphIsomorphism x).map Bool.toNat`
  is obtained directly from `mem_P_twinAffineGIDecide` via
  `Cslib.WordRAM.mem_P_iff_uniformPolynomialTime_standard` (`OfTuring.simProgram` multi-tape TM
  simulation lifted to `Basis.standard`, not a hand-written native `WordRAM` refinement program).
* **Packed `WordRAM` coset-elimination kernel (`decidesInTime_twinAffineXORSAT`):** executes the
  native word-parallel `XORSATDense.program` in `30 * (m + 1) * (2 * n + 1)` standard-basis
  instructions at fitting word width `w ≥ 2 * n + 1` on the **pre-extracted** `𝔽₂` coset system
  `twinAffineXORSATInstance x` (`1`-WL refinement and row extraction occur inside `encode`, outside
  that instruction count, and `XORSATDense.program` decides `Satisfiable` of `twinAffineSystem x`
  rather than full `twinAffineGIDecide`).
* `twinAffinePackedCalls_spec` also accounts for the elimination calls made during witness
  recovery. Its bound sums separate packed runs and excludes preparing their inputs.

## Main definitions

* `MultipedeVertex`, `multipedeGraph`: vertices and adjacency of uncolored spine-anchored
  multipedes.
* `IsThreeUniform`, `IsLinearThreeUniform`: `3`-uniformity and linear `3`-uniformity of `𝔽₂`
  matrices.
* `multipedeAutMulEquiv`: explicit group isomorphism between `multipedeGraph A b ≃g
  multipedeGraph A b` and `Multiplicative (LinearMap.ker A.mulVecLin)`.
* `IsFractionalIso`, `multipedeFractionalIsoMatrix`: rational doubly-stochastic fractional
  isomorphism predicate and explicit block-uniform intertwiner between twists `b₁, b₂`.
* `sts9Matrix`: concrete `12 × 9` full-column-rank linear `3`-uniform matrix over `ZMod 2`.
* `IsTwinAffineResolved`, `TwinAffineResolvedGI`: structural characterization of graphs whose
  stable `1`-WL color classes decompose into singletons, `K₂` twin pairs, and independent
  `𝔽₂`-affine-flat parity gadgets.
* `twinAffineSystem`, `twinAffineXORSATInstance`, `twinAffineGIDecide`: dense `𝔽₂` coset system
  extractor and deterministic polynomial-time twin-affine Graph Isomorphism solver.
* `encodeSimpleGraph`, `encodeSimpleGraphInducedIso`: canonical `Graph` serialization of a finite
  `SimpleGraph` along `Fin n ≃ V` and its induced-graph isomorphism.

## Main results

* `card_multipedeVertex_of_isThreeUniform`: exact vertex count `3 * s + 5 * m + 2`.
* `subsingleton_aut_multipedeGraph_of_injective`: strict rigidity (`|Aut| = 1`) for injective `A`.
* `nonempty_iso_multipedeGraph_iff_sub_mem_range`: exact `im(A)` classification of multipede
  isomorphism.
* `multipedeFractionalIsoMatrix_nonneg`, `multipedeFractionalIsoMatrix_row_sum`,
  `multipedeFractionalIsoMatrix_col_sum`, `multipedeFractionalIsoMatrix_mul_adj`,
  `isFractionalIso_multipedeFractionalIsoMatrix`: exact rational doubly-stochastic fractional
  isomorphism across arbitrary twists.
* `wlColoring_two_feet_eq_of_isLinearThreeUniform`, `wlHistogram_two_multipedeGraph_eq`:
  single-graph `2`-WL foot collapse and two-graph `2`-WL histogram indistinguishability.
* `sts9_multipede_obstruction`: concrete `89`-vertex rigid witness combining all obstructions.
* `isTwinAffineResolved_multipedeGraph`: every spine-anchored multipede (`0 < s`, row weights
  `≥ 2`) satisfies `IsTwinAffineResolved`.
* `twinAffineGIDecide_sound`, `twinAffineGIDecide_eq_true_iff_of_twinAffineResolved`,
  `twinAffineGIDecide_multipedeInstance_eq_true_iff`: unconditional soundness on all graphs and
  exact completeness on `TwinAffineResolvedGI` and all encoded multipede pairs.
* `computableInPolyTime_twinAffineGIDecide`, `mem_P_twinAffineGIDecide`,
  `uniformPolynomialTime_twinAffineGIDecide`, `decidesInTime_twinAffineXORSAT`: polynomial-time
  `MultiTapeTM` and `WordRAM` (`Basis.standard`) decision certificates (`0 TimeM`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 8.1.3
* [A. Atserias, E. Maneva, *Sherali–Adams relaxations and indistinguishability in counting
  logics*][AtseriasManeva2013]
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

open SimpleGraph Finset

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem zmod2_ne_add_one (x : ZMod 2) : x ≠ x + 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-! ## Uncolored spine-anchored multipede algebra -/

/-- Vertices of the uncolored spine-anchored multipede over `A : Matrix (Fin m) (Fin s) (ZMod 2)`
and twist `b : Fin m → ZMod 2`. When `A` is `3`-uniform, there are `3 * s + 5 * m + 2` vertices
(`170` at `s = 16, m = 24`; `89` at `s = 9, m = 12`). -/
inductive MultipedeVertex (m s : ℕ) (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b : Fin m → ZMod 2) : Type
  /-- One of the two foot vertices of segment `seg : Fin s`, labeled by `bit : ZMod 2`. -/
  | foot (seg : Fin s) (bit : ZMod 2)
  /-- A parity-`b cls` assignment on the nonzero support of row `cls` of `A`. -/
  | parity (cls : Fin m) (assign : {i : Fin s // A cls i ≠ 0} → ZMod 2)
      (hsum : ∑ u, assign u = b cls)
  /-- Spine hub for segment `seg : Fin s`. -/
  | segHub (seg : Fin s)
  /-- Spine hub for clause `cls : Fin m`. -/
  | clsHub (cls : Fin m)
  /-- Penultimate vertex on the asymmetric spine anchor. -/
  | tailMid
  /-- Unique degree-`1` leaf on the asymmetric spine anchor. -/
  | tailLeaf

private def ParityAssign {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b : Fin m → ZMod 2) (j : Fin m) : Type :=
  {α : {i : Fin s // A j i ≠ 0} → ZMod 2 // ∑ u, α u = b j}

section MultipedeInstances

variable {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2}

private instance (j : Fin m) : Fintype (ParityAssign A b j) :=
  Subtype.fintype _

instance : DecidableEq (MultipedeVertex m s A b)
  | .foot i₁ x₁, .foot i₂ x₂ =>
    decidable_of_iff (i₁ = i₂ ∧ x₁ = x₂) (by simp)
  | .parity j₁ α₁ _, .parity j₂ α₂ _ =>
    if hj : j₁ = j₂ then by
      subst hj
      exact decidable_of_iff (α₁ = α₂) (by simp)
    else isFalse (by intro h; injection h with h'; exact hj h')
  | .segHub i₁, .segHub i₂ =>
    decidable_of_iff (i₁ = i₂) (by simp)
  | .clsHub j₁, .clsHub j₂ =>
    decidable_of_iff (j₁ = j₂) (by simp)
  | .tailMid, .tailMid => isTrue rfl
  | .tailLeaf, .tailLeaf => isTrue rfl
  | .foot _ _, .parity _ _ _ | .foot _ _, .segHub _ | .foot _ _, .clsHub _
  | .foot _ _, .tailMid | .foot _ _, .tailLeaf
  | .parity _ _ _, .foot _ _ | .parity _ _ _, .segHub _ | .parity _ _ _, .clsHub _
  | .parity _ _ _, .tailMid | .parity _ _ _, .tailLeaf
  | .segHub _, .foot _ _ | .segHub _, .parity _ _ _ | .segHub _, .clsHub _
  | .segHub _, .tailMid | .segHub _, .tailLeaf
  | .clsHub _, .foot _ _ | .clsHub _, .parity _ _ _ | .clsHub _, .segHub _
  | .clsHub _, .tailMid | .clsHub _, .tailLeaf
  | .tailMid, .foot _ _ | .tailMid, .parity _ _ _ | .tailMid, .segHub _
  | .tailMid, .clsHub _ | .tailMid, .tailLeaf
  | .tailLeaf, .foot _ _ | .tailLeaf, .parity _ _ _ | .tailLeaf, .segHub _
  | .tailLeaf, .clsHub _ | .tailLeaf, .tailMid =>
    isFalse (by intro h; cases h)

instance : Inhabited (MultipedeVertex m s A b) := ⟨.tailLeaf⟩

private def multipedeVertexEquivSum (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b : Fin m → ZMod 2) :
    ((Fin s × ZMod 2) ⊕ ((j : Fin m) × ParityAssign A b j) ⊕
      Fin s ⊕ Fin m ⊕ Bool) ≃ MultipedeVertex m s A b where
  toFun
    | .inl (i, x) => .foot i x
    | .inr (.inl ⟨j, y⟩) => .parity j y.val y.property
    | .inr (.inr (.inl i)) => .segHub i
    | .inr (.inr (.inr (.inl j))) => .clsHub j
    | .inr (.inr (.inr (.inr false))) => .tailMid
    | .inr (.inr (.inr (.inr true))) => .tailLeaf
  invFun
    | .foot i x => .inl (i, x)
    | .parity j α hα => .inr (.inl ⟨j, ⟨α, hα⟩⟩)
    | .segHub i => .inr (.inr (.inl i))
    | .clsHub j => .inr (.inr (.inr (.inl j)))
    | .tailMid => .inr (.inr (.inr (.inr false)))
    | .tailLeaf => .inr (.inr (.inr (.inr true)))
  left_inv y := by
    rcases y with ⟨_, _⟩ | ⟨_, ⟨_, _⟩⟩ | _ | _ | (_ | _) <;> rfl
  right_inv x := by
    cases x <;> rfl

instance : Fintype (MultipedeVertex m s A b) :=
  letI (j : Fin m) : Fintype {α : {i : Fin s // A j i ≠ 0} → ZMod 2 // ∑ u, α u = b j} :=
    Subtype.fintype _
  Fintype.ofEquiv
    ((Fin s × ZMod 2) ⊕ ((j : Fin m) × {α : {i : Fin s // A j i ≠ 0} → ZMod 2 // ∑ u, α u = b j}) ⊕
      Fin s ⊕ Fin m ⊕ Bool)
    { toFun
        | .inl (i, x) => .foot i x
        | .inr (.inl ⟨j, y⟩) => .parity j y.val y.property
        | .inr (.inr (.inl i)) => .segHub i
        | .inr (.inr (.inr (.inl j))) => .clsHub j
        | .inr (.inr (.inr (.inr false))) => .tailMid
        | .inr (.inr (.inr (.inr true))) => .tailLeaf
      invFun
        | .foot i x => .inl (i, x)
        | .parity j α hα => .inr (.inl ⟨j, ⟨α, hα⟩⟩)
        | .segHub i => .inr (.inr (.inl i))
        | .clsHub j => .inr (.inr (.inr (.inl j)))
        | .tailMid => .inr (.inr (.inr (.inr false)))
        | .tailLeaf => .inr (.inr (.inr (.inr true)))
      left_inv y := by rcases y with ⟨_, _⟩ | ⟨_, ⟨_, _⟩⟩ | _ | _ | (_ | _) <;> rfl
      right_inv x := by cases x <;> rfl }

end MultipedeInstances

/-- Row-support cardinality predicate: every clause of `A` has support size `3`. -/
@[expose] def IsThreeUniform {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) : Prop :=
  ∀ j : Fin m, (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card = 3

/-- Linear `3`-uniformity: every row of `A` has weight `3`, and any two distinct rows share at
most one column. -/
@[expose] def IsLinearThreeUniform {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) : Prop :=
  IsThreeUniform A ∧
    ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      (Finset.univ.filter fun i : Fin s => A j₁ i ≠ 0 ∧ A j₂ i ≠ 0).card ≤ 1

private theorem nonempty_row_support {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card) (j : Fin m) :
    Nonempty {i : Fin s // A j i ≠ 0} := by
  have hc : 2 ≤ Fintype.card {i : Fin s // A j i ≠ 0} := by
    rw [Fintype.card_subtype]; exact hrow j
  exact Fintype.card_pos_iff.1 (by omega)

private theorem zmod2_add_one_eq_iff (a b : ZMod 2) : a + 1 = b ↔ ¬ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private theorem two_mul_card_filter_of_involution {α : Type*}
    (S : Finset α) (Q : α → Prop) [DecidablePred Q] (τ : α → α)
    (hmem : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x)
    (hflip : ∀ x ∈ S, Q (τ x) ↔ ¬ Q x) :
    2 * (S.filter Q).card = S.card := by
  have hbij : (S.filter Q).card = (S.filter (fun x => ¬ Q x)).card := by
    refine Finset.card_bij (fun x _ => τ x) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      (fun y hy => ?_)
    · obtain ⟨hxS, hxQ⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hmem x hxS, fun hQ => (hflip x hxS).1 hQ hxQ⟩
    · have hxS := (Finset.mem_filter.1 hx).1
      have hyS := (Finset.mem_filter.1 hy).1
      rw [← hinv x hxS, hxy, hinv y hyS]
    · obtain ⟨hyS, hnyQ⟩ := Finset.mem_filter.1 hy
      refine ⟨τ y, Finset.mem_filter.2 ⟨hmem y hyS, ?_⟩, hinv y hyS⟩
      by_contra hnot
      have hiff := hflip (τ y) (hmem y hyS)
      rw [hinv y hyS] at hiff
      exact hnyQ (hiff.2 hnot)
  have htot := Finset.card_filter_add_card_filter_not (s := S) Q
  omega

private theorem flip_coord_invol {ι : Type*} [DecidableEq ι] (i₀ : ι) (α : ι → ZMod 2) :
    Function.update (Function.update α i₀ (α i₀ + 1)) i₀
      (Function.update α i₀ (α i₀ + 1) i₀ + 1) = α := by
  rw [Function.update_self, Function.update_idem, add_assoc, CharTwo.add_self_eq_zero, add_zero,
    Function.update_eq_self]

private theorem sum_flip_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (α : ι → ZMod 2) :
    (∑ i, Function.update α i₀ (α i₀ + 1) i) = (∑ i, α i) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ α (Finset.mem_univ i₀)]
  ring

private theorem card_parity_subtype_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (c : ZMod 2) :
    Fintype.card {α : ι → ZMod 2 // ∑ i, α i = c} = 2 ^ (Fintype.card ι - 1) := by
  rw [Fintype.card_subtype]
  have h2 := two_mul_card_filter_of_involution Finset.univ (fun α : ι → ZMod 2 => ∑ i, α i = c)
    (fun α => Function.update α i₀ (α i₀ + 1)) (fun _ _ => Finset.mem_univ _)
    (fun α _ => flip_coord_invol i₀ α)
    (fun α _ => by rw [sum_flip_coord, zmod2_add_one_eq_iff])
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  have hcard : (Finset.univ : Finset (ι → ZMod 2)).card = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega, pow_succ']
  omega

private theorem card_parity_subtype_fixed_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (c x : ZMod 2) :
    Fintype.card {α : {α : ι → ZMod 2 // ∑ i, α i = c} // α.val i₀ = x} =
      2 ^ (Fintype.card ι - 2) := by
  have heqv : {α : {α : ι → ZMod 2 // ∑ i, α i = c} // α.val i₀ = x} ≃
      {α : ι → ZMod 2 // α i₀ = x ∧ ∑ i, α i = c} :=
    { toFun := fun ⟨⟨α, hc⟩, hx⟩ => ⟨α, hx, hc⟩
      invFun := fun ⟨α, hx, hc⟩ => ⟨⟨α, hc⟩, hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.card_congr heqv, Fintype.card_subtype, ← Finset.filter_filter]
  let S₀ : Finset (ι → ZMod 2) := Finset.univ.filter fun α => α i₀ = x
  have hS0 : 2 * S₀.card = (Finset.univ : Finset (ι → ZMod 2)).card :=
    two_mul_card_filter_of_involution Finset.univ (fun α : ι → ZMod 2 => α i₀ = x)
      (fun α => Function.update α i₀ (α i₀ + 1)) (fun _ _ => Finset.mem_univ _)
      (fun α _ => flip_coord_invol i₀ α)
      (fun α _ => by rw [Function.update_self, zmod2_add_one_eq_iff])
  have hS1 : 2 * (S₀.filter fun α => ∑ i, α i = c).card = S₀.card :=
    two_mul_card_filter_of_involution S₀ (fun α => ∑ i, α i = c)
      (fun α => Function.update α i₁ (α i₁ + 1))
      (fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rw [Function.update_of_ne hne, (Finset.mem_filter.1 hα).2]⟩)
      (fun α _ => flip_coord_invol i₁ α)
      (fun α _ => by rw [sum_flip_coord, zmod2_add_one_eq_iff])
  change (S₀.filter fun α => ∑ i, α i = c).card = 2 ^ (Fintype.card ι - 2)
  have hge2 : 2 ≤ Fintype.card ι := by
    have : Nontrivial ι := ⟨⟨i₀, i₁, hne⟩⟩
    exact Fintype.one_lt_card
  have hcard : (Finset.univ : Finset (ι → ZMod 2)).card = 4 * 2 ^ (Fintype.card ι - 2) := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 2) + 2 by omega, pow_add]
    ring
  omega

/-- Exact vertex count of a `3`-uniform spine-anchored multipede: `3 * s + 5 * m + 2`. -/
theorem card_multipedeVertex_of_isThreeUniform {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (h3 : IsThreeUniform A) (b : Fin m → ZMod 2) :
    Fintype.card (MultipedeVertex m s A b) = 3 * s + 5 * m + 2 := by
  rw [Fintype.card_congr (multipedeVertexEquivSum A b).symm]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    ZMod.card, Fintype.card_bool]
  have hsum : (∑ j : Fin m, Fintype.card (ParityAssign A b j)) = 4 * m := by
    have heach : ∀ j : Fin m, Fintype.card (ParityAssign A b j) = 4 := by
      intro j
      have hc : Fintype.card {i : Fin s // A j i ≠ 0} = 3 := by
        rw [Fintype.card_subtype]
        exact h3 j
      have hne : Nonempty {i : Fin s // A j i ≠ 0} :=
        Fintype.card_pos_iff.1 (by omega)
      obtain ⟨i₀⟩ := hne
      change Fintype.card {α : {i : Fin s // A j i ≠ 0} → ZMod 2 // ∑ u, α u = b j} = 4
      rw [card_parity_subtype_eq i₀ (b j), hc]
      norm_num
    simp [heach, Nat.mul_comm]
  rw [hsum]
  omega

private def multipedeAdj {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → MultipedeVertex m s A b → Prop
  | .tailLeaf, .tailMid => True
  | .tailMid, .tailLeaf => True
  | .tailMid, .segHub i => i.val = 0
  | .segHub i, .tailMid => i.val = 0
  | .segHub i₁, .segHub i₂ => i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val
  | .segHub i, .clsHub j => i.val + 1 = s ∧ j.val = 0
  | .clsHub j, .segHub i => i.val + 1 = s ∧ j.val = 0
  | .clsHub j₁, .clsHub j₂ => j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val
  | .segHub i₁, .foot i₂ _ => i₁ = i₂
  | .foot i₁ _, .segHub i₂ => i₁ = i₂
  | .foot i₁ x₁, .foot i₂ x₂ => i₁ = i₂ ∧ x₁ ≠ x₂
  | .clsHub j₁, .parity j₂ _ _ => j₁ = j₂
  | .parity j₁ _ _, .clsHub j₂ => j₁ = j₂
  | .parity j α _, .foot i bit => ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = bit
  | .foot i bit, .parity j α _ => ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = bit
  | _, _ => False

private theorem multipedeAdj_symm {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} {x y : MultipedeVertex m s A b} (h : multipedeAdj x y) :
    multipedeAdj y x := by
  cases x <;> cases y <;> simp only [multipedeAdj] at h ⊢
  all_goals first
    | exact h
    | exact h.symm
    | exact ⟨h.1.symm, h.2.symm⟩

private theorem multipedeAdj_irrefl {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} (x : MultipedeVertex m s A b) : ¬ multipedeAdj x x := by
  cases x <;> simp only [multipedeAdj, ne_eq, not_true_eq_false, and_false, not_false_eq_true]
  · omega
  · omega

/-- The uncolored spine-anchored multipede simple graph over `A` and twist `b`. -/
def multipedeGraph {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b : Fin m → ZMod 2) : SimpleGraph (MultipedeVertex m s A b) where
  Adj := multipedeAdj
  symm := ⟨fun _ _ => multipedeAdj_symm⟩
  loopless := ⟨multipedeAdj_irrefl⟩

section MultipedeAdjSimp

variable {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2}

@[simp] theorem multipedeGraph_adj_tailLeaf_tailMid :
    (multipedeGraph A b).Adj .tailLeaf .tailMid ↔ True := Iff.rfl

@[simp] theorem multipedeGraph_adj_tailMid_tailLeaf :
    (multipedeGraph A b).Adj .tailMid .tailLeaf ↔ True := Iff.rfl

@[simp] theorem multipedeGraph_adj_tailMid_segHub (i : Fin s) :
    (multipedeGraph A b).Adj .tailMid (.segHub i) ↔ i.val = 0 := Iff.rfl

@[simp] theorem multipedeGraph_adj_segHub_tailMid (i : Fin s) :
    (multipedeGraph A b).Adj (.segHub i) .tailMid ↔ i.val = 0 := Iff.rfl

@[simp] theorem multipedeGraph_adj_segHub_segHub (i₁ i₂ : Fin s) :
    (multipedeGraph A b).Adj (.segHub i₁) (.segHub i₂) ↔
      i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val := Iff.rfl

@[simp] theorem multipedeGraph_adj_segHub_clsHub (i : Fin s) (j : Fin m) :
    (multipedeGraph A b).Adj (.segHub i) (.clsHub j) ↔ i.val + 1 = s ∧ j.val = 0 := Iff.rfl

@[simp] theorem multipedeGraph_adj_clsHub_segHub (j : Fin m) (i : Fin s) :
    (multipedeGraph A b).Adj (.clsHub j) (.segHub i) ↔ i.val + 1 = s ∧ j.val = 0 := Iff.rfl

@[simp] theorem multipedeGraph_adj_clsHub_clsHub (j₁ j₂ : Fin m) :
    (multipedeGraph A b).Adj (.clsHub j₁) (.clsHub j₂) ↔
      j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val := Iff.rfl

@[simp] theorem multipedeGraph_adj_segHub_foot (i₁ i₂ : Fin s) (x : ZMod 2) :
    (multipedeGraph A b).Adj (.segHub i₁) (.foot i₂ x) ↔ i₁ = i₂ := Iff.rfl

@[simp] theorem multipedeGraph_adj_foot_segHub (i₁ : Fin s) (x : ZMod 2) (i₂ : Fin s) :
    (multipedeGraph A b).Adj (.foot i₁ x) (.segHub i₂) ↔ i₁ = i₂ := Iff.rfl

@[simp] theorem multipedeGraph_adj_foot_foot (i₁ : Fin s) (x₁ : ZMod 2) (i₂ : Fin s) (x₂ : ZMod 2) :
    (multipedeGraph A b).Adj (.foot i₁ x₁) (.foot i₂ x₂) ↔ i₁ = i₂ ∧ x₁ ≠ x₂ := Iff.rfl

@[simp] theorem multipedeGraph_adj_clsHub_parity (j₁ j₂ : Fin m)
    (α : {i : Fin s // A j₂ i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j₂) :
    (multipedeGraph A b).Adj (.clsHub j₁) (.parity j₂ α hα) ↔ j₁ = j₂ := Iff.rfl

@[simp] theorem multipedeGraph_adj_parity_clsHub (j₁ : Fin m)
    (α : {i : Fin s // A j₁ i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j₁) (j₂ : Fin m) :
    (multipedeGraph A b).Adj (.parity j₁ α hα) (.clsHub j₂) ↔ j₁ = j₂ := Iff.rfl

@[simp] theorem multipedeGraph_adj_parity_foot (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) (i : Fin s) (x : ZMod 2) :
    (multipedeGraph A b).Adj (.parity j α hα) (.foot i x) ↔
      ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = x := Iff.rfl

@[simp] theorem multipedeGraph_adj_foot_parity (i : Fin s) (x : ZMod 2) (j : Fin m)
    (α : {k : Fin s // A j k ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    (multipedeGraph A b).Adj (.foot i x) (.parity j α hα) ↔
      ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = x := Iff.rfl

@[simp] theorem not_multipedeGraph_adj_tailLeaf_segHub (i : Fin s) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.segHub i) := id

@[simp] theorem not_multipedeGraph_adj_tailLeaf_clsHub (j : Fin m) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.clsHub j) := id

@[simp] theorem not_multipedeGraph_adj_tailLeaf_foot (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.foot i x) := id

@[simp] theorem not_multipedeGraph_adj_tailLeaf_parity (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.parity j α hα) := id

@[simp] theorem not_multipedeGraph_adj_tailMid_clsHub (j : Fin m) :
    ¬ (multipedeGraph A b).Adj .tailMid (.clsHub j) := id

@[simp] theorem not_multipedeGraph_adj_tailMid_foot (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj .tailMid (.foot i x) := id

@[simp] theorem not_multipedeGraph_adj_tailMid_parity (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj .tailMid (.parity j α hα) := id

@[simp] theorem not_multipedeGraph_adj_segHub_tailLeaf (i : Fin s) :
    ¬ (multipedeGraph A b).Adj (.segHub i) .tailLeaf := id

@[simp] theorem not_multipedeGraph_adj_segHub_parity (i : Fin s) (j : Fin m)
    (α : {k : Fin s // A j k ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj (.segHub i) (.parity j α hα) := id

@[simp] theorem not_multipedeGraph_adj_clsHub_tailLeaf (j : Fin m) :
    ¬ (multipedeGraph A b).Adj (.clsHub j) .tailLeaf := id

@[simp] theorem not_multipedeGraph_adj_clsHub_tailMid (j : Fin m) :
    ¬ (multipedeGraph A b).Adj (.clsHub j) .tailMid := id

@[simp] theorem not_multipedeGraph_adj_clsHub_foot (j : Fin m) (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj (.clsHub j) (.foot i x) := id

@[simp] theorem not_multipedeGraph_adj_foot_tailLeaf (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj (.foot i x) .tailLeaf := id

@[simp] theorem not_multipedeGraph_adj_foot_tailMid (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj (.foot i x) .tailMid := id

@[simp] theorem not_multipedeGraph_adj_foot_clsHub (i : Fin s) (x : ZMod 2) (j : Fin m) :
    ¬ (multipedeGraph A b).Adj (.foot i x) (.clsHub j) := id

@[simp] theorem not_multipedeGraph_adj_parity_tailLeaf (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj (.parity j α hα) .tailLeaf := id

@[simp] theorem not_multipedeGraph_adj_parity_tailMid (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj (.parity j α hα) .tailMid := id

@[simp] theorem not_multipedeGraph_adj_parity_segHub (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) (i : Fin s) :
    ¬ (multipedeGraph A b).Adj (.parity j α hα) (.segHub i) := id

@[simp] theorem not_multipedeGraph_adj_parity_parity (j₁ : Fin m)
    (α₁ : {i : Fin s // A j₁ i ≠ 0} → ZMod 2) (hα₁ : ∑ u, α₁ u = b j₁) (j₂ : Fin m)
    (α₂ : {i : Fin s // A j₂ i ≠ 0} → ZMod 2) (hα₂ : ∑ u, α₂ u = b j₂) :
    ¬ (multipedeGraph A b).Adj (.parity j₁ α₁ hα₁) (.parity j₂ α₂ hα₂) := id

end MultipedeAdjSimp

instance {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2} :
    DecidableRel (multipedeGraph A b).Adj
  | .tailLeaf, .tailMid => decidable_of_iff' _ multipedeGraph_adj_tailLeaf_tailMid
  | .tailMid, .tailLeaf => decidable_of_iff' _ multipedeGraph_adj_tailMid_tailLeaf
  | .tailMid, .segHub i => decidable_of_iff' _ (multipedeGraph_adj_tailMid_segHub i)
  | .segHub i, .tailMid => decidable_of_iff' _ (multipedeGraph_adj_segHub_tailMid i)
  | .segHub i₁, .segHub i₂ => decidable_of_iff' _ (multipedeGraph_adj_segHub_segHub i₁ i₂)
  | .segHub i, .clsHub j => decidable_of_iff' _ (multipedeGraph_adj_segHub_clsHub i j)
  | .clsHub j, .segHub i => decidable_of_iff' _ (multipedeGraph_adj_clsHub_segHub j i)
  | .clsHub j₁, .clsHub j₂ => decidable_of_iff' _ (multipedeGraph_adj_clsHub_clsHub j₁ j₂)
  | .segHub i₁, .foot i₂ x => decidable_of_iff' _ (multipedeGraph_adj_segHub_foot i₁ i₂ x)
  | .foot i₁ x, .segHub i₂ => decidable_of_iff' _ (multipedeGraph_adj_foot_segHub i₁ x i₂)
  | .foot i₁ x₁, .foot i₂ x₂ => decidable_of_iff' _ (multipedeGraph_adj_foot_foot i₁ x₁ i₂ x₂)
  | .clsHub j₁, .parity j₂ α hα => decidable_of_iff' _ (multipedeGraph_adj_clsHub_parity j₁ j₂ α hα)
  | .parity j₁ α hα, .clsHub j₂ => decidable_of_iff' _ (multipedeGraph_adj_parity_clsHub j₁ α hα j₂)
  | .parity j α hα, .foot i bit =>
    decidable_of_iff' _ (multipedeGraph_adj_parity_foot j α hα i bit)
  | .foot i bit, .parity j α hα =>
    decidable_of_iff' _ (multipedeGraph_adj_foot_parity i bit j α hα)
  | .tailLeaf, .tailLeaf => isFalse ((multipedeGraph A b).loopless.irrefl _)
  | .tailLeaf, .segHub i => isFalse (not_multipedeGraph_adj_tailLeaf_segHub i)
  | .tailLeaf, .clsHub j => isFalse (not_multipedeGraph_adj_tailLeaf_clsHub j)
  | .tailLeaf, .foot i x => isFalse (not_multipedeGraph_adj_tailLeaf_foot i x)
  | .tailLeaf, .parity j α hα => isFalse (not_multipedeGraph_adj_tailLeaf_parity j α hα)
  | .tailMid, .tailMid => isFalse ((multipedeGraph A b).loopless.irrefl _)
  | .tailMid, .clsHub j => isFalse (not_multipedeGraph_adj_tailMid_clsHub j)
  | .tailMid, .foot i x => isFalse (not_multipedeGraph_adj_tailMid_foot i x)
  | .tailMid, .parity j α hα => isFalse (not_multipedeGraph_adj_tailMid_parity j α hα)
  | .segHub i, .tailLeaf => isFalse (not_multipedeGraph_adj_segHub_tailLeaf i)
  | .segHub i, .parity j α hα => isFalse (not_multipedeGraph_adj_segHub_parity i j α hα)
  | .clsHub j, .tailLeaf => isFalse (not_multipedeGraph_adj_clsHub_tailLeaf j)
  | .clsHub j, .tailMid => isFalse (not_multipedeGraph_adj_clsHub_tailMid j)
  | .clsHub j, .foot i x => isFalse (not_multipedeGraph_adj_clsHub_foot j i x)
  | .foot i x, .tailLeaf => isFalse (not_multipedeGraph_adj_foot_tailLeaf i x)
  | .foot i x, .tailMid => isFalse (not_multipedeGraph_adj_foot_tailMid i x)
  | .foot i x, .clsHub j => isFalse (not_multipedeGraph_adj_foot_clsHub i x j)
  | .parity j α hα, .tailLeaf => isFalse (not_multipedeGraph_adj_parity_tailLeaf j α hα)
  | .parity j α hα, .tailMid => isFalse (not_multipedeGraph_adj_parity_tailMid j α hα)
  | .parity j α hα, .segHub i => isFalse (not_multipedeGraph_adj_parity_segHub j α hα i)
  | .parity j₁ α₁ hα₁, .parity j₂ α₂ hα₂ =>
    isFalse (not_multipedeGraph_adj_parity_parity j₁ α₁ hα₁ j₂ α₂ hα₂)

/-! ### Explicit flip isomorphisms and spine-fixing classification -/

private theorem mulVec_eq_sum_support {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (γ : Fin s → ZMod 2) (j : Fin m) :
    A.mulVec γ j = ∑ u : {i : Fin s // A j i ≠ 0}, γ u.val := by
  rw [Matrix.mulVec, dotProduct]
  have hsub : (∑ u : {i : Fin s // A j i ≠ 0}, γ u.val) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s => A j i ≠ 0), γ i := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun i : Fin s => A j i ≠ 0))
      (p := fun i : Fin s => A j i ≠ 0) (fun i => by simp)]
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_eq_zero_or_one (A j i) with h | h <;> simp [h]

/-- Any solution `γ` of `A.mulVec γ = b₁ - b₂` induces an explicit graph isomorphism
`multipedeGraph A b₁ ≃g multipedeGraph A b₂` fixing the spine and flipping each foot pair `i`
by `γ i`. -/
def multipedeFlipIso {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) (γ : Fin s → ZMod 2) (hγ : A.mulVec γ = b₁ - b₂) :
    multipedeGraph A b₁ ≃g multipedeGraph A b₂ where
  toFun
    | .foot i x => .foot i (x + γ i)
    | .parity j α hα =>
      .parity j (fun u => α u + γ u.val) (by
        rw [Finset.sum_add_distrib, hα, ← mulVec_eq_sum_support A γ j, hγ, Pi.sub_apply,
          sub_eq_add_neg, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, CharTwo.neg_eq])
    | .segHub i => .segHub i
    | .clsHub j => .clsHub j
    | .tailMid => .tailMid
    | .tailLeaf => .tailLeaf
  invFun
    | .foot i x => .foot i (x + γ i)
    | .parity j α hα =>
      .parity j (fun u => α u + γ u.val) (by
        rw [Finset.sum_add_distrib, hα, ← mulVec_eq_sum_support A γ j, hγ, Pi.sub_apply,
          sub_eq_add_neg, CharTwo.neg_eq, add_comm (b₁ j) (b₂ j), ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add])
    | .segHub i => .segHub i
    | .clsHub j => .clsHub j
    | .tailMid => .tailMid
    | .tailLeaf => .tailLeaf
  left_inv x := by
    cases x with
    | foot i bit => simp [add_assoc, CharTwo.add_self_eq_zero]
    | parity j α hα =>
      simp only [MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
      funext u
      simp [add_assoc, CharTwo.add_self_eq_zero]
    | segHub _ | clsHub _ | tailMid | tailLeaf => rfl
  right_inv x := by
    cases x with
    | foot i bit => simp [add_assoc, CharTwo.add_self_eq_zero]
    | parity j α hα =>
      simp only [MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
      funext u
      simp [add_assoc, CharTwo.add_self_eq_zero]
    | segHub _ | clsHub _ | tailMid | tailLeaf => rfl
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp only [multipedeGraph, multipedeAdj] <;> try exact Iff.rfl
    · constructor
      · rintro ⟨rfl, hne⟩
        exact ⟨rfl, fun h => hne (by rw [h])⟩
      · rintro ⟨rfl, hne⟩
        exact ⟨rfl, fun h => hne (add_right_cancel h)⟩
    · constructor
      · rintro ⟨hi, h⟩
        exact ⟨hi, add_right_cancel h⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, by dsimp only; rw [h]⟩
    · constructor
      · rintro ⟨hi, h⟩
        exact ⟨hi, add_right_cancel h⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, by dsimp only; rw [h]⟩

/-- `multipedeFlipIso` shifts each foot `foot i x` by `γ i`. -/
@[simp] theorem multipedeFlipIso_foot {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) (γ : Fin s → ZMod 2) (hγ : A.mulVec γ = b₁ - b₂)
    (i : Fin s) (x : ZMod 2) :
    multipedeFlipIso A b₁ b₂ γ hγ (.foot i x) = .foot i (x + γ i) := by rfl

private theorem fin_succ_of_adj_chain {n k : ℕ} (hk : k + 1 < n) {idx : Fin n}
    (hadj : k + 1 = idx.val ∨ idx.val + 1 = k)
    (hne : ∀ t : Fin n, t.val < k + 1 → idx ≠ t) :
    idx = ⟨k + 1, hk⟩ := by
  rcases hadj with h1 | h2
  · exact Fin.ext h1.symm
  · exact absurd rfl (hne idx (by omega))

private theorem multipede_exists_two_neighbors_of_ne_tailLeaf {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) {x : MultipedeVertex m s A b} (hx : x ≠ .tailLeaf) :
    ∃ u v : MultipedeVertex m s A b, u ≠ v ∧
      (multipedeGraph A b).Adj x u ∧ (multipedeGraph A b).Adj x v := by
  cases x with
  | tailLeaf => exact absurd rfl hx
  | tailMid =>
    exact ⟨.tailLeaf, .segHub ⟨0, hs⟩, (fun h => by cases h), trivial, rfl⟩
  | segHub i =>
    refine ⟨.foot i 0, .foot i 1, ?_, rfl, rfl⟩
    intro h
    injection h with _ h01
    exact zero_ne_one h01
  | foot i bit =>
    exact ⟨.segHub i, .foot i (bit + 1), (fun h => by cases h), rfl, rfl, zmod2_ne_add_one bit⟩
  | clsHub j =>
    have hc : 2 ≤ Fintype.card {i : Fin s // A j i ≠ 0} := by
      rw [Fintype.card_subtype]; exact hrow j
    have ⟨u₀, u₁, hne⟩ : ∃ u₀ u₁ : {i : Fin s // A j i ≠ 0}, u₀ ≠ u₁ :=
      Fintype.one_lt_card_iff.1 (by omega)
    let α₀ : {i : Fin s // A j i ≠ 0} → ZMod 2 :=
      fun u => if u = u₀ then b j else 0
    have hα₀ : ∑ u, α₀ u = b j := by simp [α₀]
    let α₁ : {i : Fin s // A j i ≠ 0} → ZMod 2 :=
      fun u => if u = u₀ then b j + 1 else if u = u₁ then 1 else 0
    have hα₁ : ∑ u, α₁ u = b j := by
      rw [Fintype.sum_eq_add_sum_subtype_ne α₁ u₀]
      simp only [α₁, ↓reduceIte]
      have hrest : (∑ u : {u : {i : Fin s // A j i ≠ 0} // u ≠ u₀},
          if u.val = u₀ then b j + 1 else if u.val = u₁ then 1 else 0) = 1 := by
        have h1 : ∀ u : {u : {i : Fin s // A j i ≠ 0} // u ≠ u₀},
            (if u.val = u₀ then b j + 1 else if u.val = u₁ then 1 else 0) =
              if u = ⟨u₁, hne.symm⟩ then 1 else 0 := by
          intro u
          simp only [u.property, ↓reduceIte]
          by_cases hu : u.val = u₁
          · have : u = ⟨u₁, hne.symm⟩ := Subtype.ext hu
            simp [this]
          · have : u ≠ ⟨u₁, hne.symm⟩ := fun h => hu (congrArg Subtype.val h)
            simp [hu, this]
        simp [h1]
      rw [hrest, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine ⟨.parity j α₀ hα₀, .parity j α₁ hα₁, ?_, rfl, rfl⟩
    intro h
    injection h with _ hαeq
    have hval := congrFun hαeq u₁
    simp only [α₀, α₁, hne.symm, ↓reduceIte] at hval
    exact zero_ne_one hval
  | parity j α hα =>
    have hc : 2 ≤ Fintype.card {i : Fin s // A j i ≠ 0} := by
      rw [Fintype.card_subtype]; exact hrow j
    obtain ⟨u₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card {i : Fin s // A j i ≠ 0})
    exact ⟨.clsHub j, .foot u₀.val (α u₀), (fun h => by cases h), rfl, ⟨u₀.property, rfl⟩⟩

private theorem multipede_iso_tailLeaf {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂) :
    φ .tailLeaf = .tailLeaf := by
  by_contra hne
  obtain ⟨u, v, huv, hadju, hadjv⟩ :=
    multipede_exists_two_neighbors_of_ne_tailLeaf A hs hrow b₂ hne
  have hu : (multipedeGraph A b₁).Adj .tailLeaf (φ.symm u) := by
    rw [← φ.map_adj_iff, RelIso.apply_symm_apply]; exact hadju
  have hv : (multipedeGraph A b₁).Adj .tailLeaf (φ.symm v) := by
    rw [← φ.map_adj_iff, RelIso.apply_symm_apply]; exact hadjv
  have htu : φ.symm u = .tailMid := by
    cases h : φ.symm u <;> rw [h] at hu <;> cases hu
  have htv : φ.symm v = .tailMid := by
    cases h : φ.symm v <;> rw [h] at hv <;> cases hv
  exact huv (φ.symm.injective (htu.trans htv.symm))

private theorem multipede_iso_tailMid {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂) :
    φ .tailMid = .tailMid := by
  have hadj : (multipedeGraph A b₂).Adj .tailLeaf (φ .tailMid) := by
    rw [← multipede_iso_tailLeaf A hs hrow φ, φ.map_adj_iff]
    trivial
  cases h : φ .tailMid <;> rw [h] at hadj <;> cases hadj

private theorem multipede_commonNeighbor_segHub_iff {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2} (i : Fin s)
    {v : MultipedeVertex m s A b} (hv : (multipedeGraph A b).Adj (.segHub i) v) :
    (∃ w, (multipedeGraph A b).Adj (.segHub i) w ∧ (multipedeGraph A b).Adj v w) ↔
      ∃ x : ZMod 2, v = .foot i x := by
  constructor
  · rintro ⟨w, hsw, hvw⟩
    cases v with
    | foot i' x =>
      have : i = i' := hv
      subst this
      exact ⟨x, rfl⟩
    | tailMid =>
      cases w <;> simp only [multipedeGraph, multipedeAdj] at hv hsw hvw
      · rcases hsw with h1 | h2 <;> omega
    | segHub i' =>
      cases w <;> simp only [multipedeGraph, multipedeAdj] at hv hsw hvw
      · rcases hv with h1 | h2 <;> omega
      · rcases hv with h1 | h2 <;> rcases hsw with h3 | h4 <;> rcases hvw with h5 | h6 <;> omega
      · rcases hv with h1 | h2 <;> omega
      · have heq : i = i' := Fin.ext (hsw.trans hvw.symm)
        subst heq
        rcases hv with h1 | h2 <;> omega
    | clsHub j =>
      cases w <;> simp only [multipedeGraph, multipedeAdj] at hv hsw hvw
      · rcases hsw with h1 | h2 <;> omega
      · rcases hvw with h1 | h2 <;> omega
    | parity _ _ _ => cases hv
    | tailLeaf => cases hv
  · rintro ⟨x, rfl⟩
    exact ⟨.foot i (x + 1), rfl, rfl, zmod2_ne_add_one x⟩

private theorem multipede_iso_segHub {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂) :
    ∀ i : Fin s, φ (.segHub i) = .segHub i := by
  intro ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      have hadj : (multipedeGraph A b₂).Adj .tailMid (φ (.segHub ⟨0, hk⟩)) := by
        rw [← multipede_iso_tailMid A hs hrow φ, φ.map_adj_iff]
        rfl
      have hne : φ (.segHub ⟨0, hk⟩) ≠ .tailLeaf := by
        intro h
        have h' := φ.injective (h.trans (multipede_iso_tailLeaf A hs hrow φ).symm)
        cases h'
      cases h : φ (.segHub ⟨0, hk⟩) with
      | tailLeaf => exact absurd h hne
      | segHub i' =>
        rw [h] at hadj
        have hi0 : i'.val = 0 := hadj
        exact congrArg MultipedeVertex.segHub (Fin.ext hi0)
      | tailMid | clsHub _ | foot _ _ | parity _ _ _ =>
        rw [h] at hadj; cases hadj
    | succ k =>
      have hk' : k < s := Nat.lt_of_succ_lt hk
      have hprev : φ (.segHub ⟨k, hk'⟩) = .segHub ⟨k, hk'⟩ := ih k (Nat.lt_succ_self k) hk'
      have hss : (multipedeGraph A b₁).Adj (.segHub ⟨k, hk'⟩) (.segHub ⟨k + 1, hk⟩) := Or.inl rfl
      have hadj : (multipedeGraph A b₂).Adj (.segHub ⟨k, hk'⟩) (φ (.segHub ⟨k + 1, hk⟩)) := by
        rw [← hprev, φ.map_adj_iff]
        exact hss
      have hnotfoot : ¬ ∃ x : ZMod 2, φ (.segHub ⟨k + 1, hk⟩) = .foot ⟨k, hk'⟩ x := by
        rw [← multipede_commonNeighbor_segHub_iff ⟨k, hk'⟩ hadj]
        rintro ⟨w, hsw, hvw⟩
        have hsw' : (multipedeGraph A b₁).Adj (.segHub ⟨k, hk'⟩) (φ.symm w) := by
          rw [← φ.map_adj_iff, hprev, RelIso.apply_symm_apply]; exact hsw
        have hvw' : (multipedeGraph A b₁).Adj (.segHub ⟨k + 1, hk⟩) (φ.symm w) := by
          rw [← φ.map_adj_iff, RelIso.apply_symm_apply]; exact hvw
        have hfoot := (multipede_commonNeighbor_segHub_iff ⟨k, hk'⟩ hss).1
          ⟨φ.symm w, hsw', hvw'⟩
        rcases hfoot with ⟨_, hcontra⟩
        cases hcontra
      cases h : φ (.segHub ⟨k + 1, hk⟩) with
      | foot i' x =>
        rw [h] at hadj
        have hi' : (⟨k, hk'⟩ : Fin s) = i' := hadj
        subst hi'
        exact absurd ⟨x, h⟩ hnotfoot
      | tailMid =>
        have h' := φ.injective (h.trans (multipede_iso_tailMid A hs hrow φ).symm)
        cases h'
      | clsHub j =>
        rw [h] at hadj
        have : k + 1 = s ∧ j.val = 0 := hadj
        omega
      | segHub i' =>
        rw [h] at hadj
        exact congrArg MultipedeVertex.segHub (fin_succ_of_adj_chain hk hadj fun t ht heq => by
          rcases heq with rfl
          have hprev2 : φ (.segHub i') = .segHub i' := by simpa using ih i'.val ht i'.isLt
          have h' := φ.injective (h.trans hprev2.symm)
          injection h' with hfin'
          have hval := congrArg Fin.val hfin'; dsimp only at hval; omega)
      | tailLeaf | parity _ _ _ =>
        rw [h] at hadj; cases hadj

private theorem multipede_iso_foot_exists {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂)
    (i : Fin s) (x : ZMod 2) :
    ∃ y : ZMod 2, φ (.foot i x) = .foot i y := by
  have hadj : (multipedeGraph A b₂).Adj (.segHub i) (φ (.foot i x)) := by
    rw [← multipede_iso_segHub A hs hrow φ i, φ.map_adj_iff]
    rfl
  rw [← multipede_commonNeighbor_segHub_iff i hadj]
  refine ⟨φ (.foot i (x + 1)), ?_, ?_⟩
  · rw [← multipede_iso_segHub A hs hrow φ i, φ.map_adj_iff]; rfl
  · rw [φ.map_adj_iff]
    exact ⟨rfl, zmod2_ne_add_one x⟩

private theorem multipede_iso_clsHub {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂) :
    ∀ j : Fin m, φ (.clsHub j) = .clsHub j := by
  intro ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      let lastSeg : Fin s := ⟨s - 1, by omega⟩
      have hsc : (multipedeGraph A b₁).Adj (.segHub lastSeg) (.clsHub ⟨0, hk⟩) :=
        ⟨by dsimp [lastSeg]; omega, rfl⟩
      have hadj : (multipedeGraph A b₂).Adj (.segHub lastSeg) (φ (.clsHub ⟨0, hk⟩)) := by
        rw [← multipede_iso_segHub A hs hrow φ lastSeg, φ.map_adj_iff]
        exact hsc
      have hnotfoot : ¬ ∃ x : ZMod 2, φ (.clsHub ⟨0, hk⟩) = .foot lastSeg x := by
        rw [← multipede_commonNeighbor_segHub_iff lastSeg hadj]
        rintro ⟨w, hsw, hvw⟩
        have hsw' : (multipedeGraph A b₁).Adj (.segHub lastSeg) (φ.symm w) := by
          rw [← φ.map_adj_iff, multipede_iso_segHub A hs hrow φ lastSeg, RelIso.apply_symm_apply]
          exact hsw
        have hvw' : (multipedeGraph A b₁).Adj (.clsHub ⟨0, hk⟩) (φ.symm w) := by
          rw [← φ.map_adj_iff, RelIso.apply_symm_apply]; exact hvw
        have hfoot := (multipede_commonNeighbor_segHub_iff lastSeg hsc).1
          ⟨φ.symm w, hsw', hvw'⟩
        rcases hfoot with ⟨_, hcontra⟩
        cases hcontra
      cases h : φ (.clsHub ⟨0, hk⟩) with
      | clsHub j' =>
        rw [h] at hadj
        have hj' : lastSeg.val + 1 = s ∧ j'.val = 0 := hadj
        exact congrArg MultipedeVertex.clsHub (Fin.ext hj'.2)
      | foot i' x =>
        rw [h] at hadj
        have hi' : lastSeg = i' := hadj
        subst hi'
        exact absurd ⟨x, h⟩ hnotfoot
      | tailMid =>
        have h' := φ.injective (h.trans (multipede_iso_tailMid A hs hrow φ).symm)
        cases h'
      | segHub i' =>
        have h' := φ.injective (h.trans (multipede_iso_segHub A hs hrow φ i').symm)
        cases h'
      | tailLeaf | parity _ _ _ =>
        rw [h] at hadj; cases hadj
    | succ k =>
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hprev : φ (.clsHub ⟨k, hk'⟩) = .clsHub ⟨k, hk'⟩ := ih k (Nat.lt_succ_self k) hk'
      have hadj : (multipedeGraph A b₂).Adj (.clsHub ⟨k, hk'⟩) (φ (.clsHub ⟨k + 1, hk⟩)) := by
        rw [← hprev, φ.map_adj_iff]
        exact Or.inl rfl
      cases h : φ (.clsHub ⟨k + 1, hk⟩) with
      | clsHub j' =>
        rw [h] at hadj
        exact congrArg MultipedeVertex.clsHub (fin_succ_of_adj_chain hk hadj fun t ht heq => by
          rcases heq with rfl
          have hprev2 : φ (.clsHub j') = .clsHub j' := by simpa using ih j'.val ht j'.isLt
          have h' := φ.injective (h.trans hprev2.symm)
          injection h' with hfin'
          have hval := congrArg Fin.val hfin'; dsimp only at hval; omega)
      | segHub i' =>
        have h' := φ.injective (h.trans (multipede_iso_segHub A hs hrow φ i').symm)
        cases h'
      | parity j' α hα =>
        obtain ⟨u₀⟩ := nonempty_row_support hrow j'
        obtain ⟨y, hy⟩ := multipede_iso_foot_exists A hs hrow φ.symm u₀.val (α u₀)
        have hfootadj : (multipedeGraph A b₁).Adj (.clsHub ⟨k + 1, hk⟩) (.foot u₀.val y) := by
          rw [← hy, ← φ.map_adj_iff, h, RelIso.apply_symm_apply]
          exact ⟨u₀.property, rfl⟩
        cases hfootadj
      | tailLeaf | tailMid | foot _ _ =>
        rw [h] at hadj; cases hadj

private theorem multipede_iso_eq_flipIso {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂) :
    ∃ (γ : Fin s → ZMod 2) (hγ : A.mulVec γ = b₁ - b₂), φ = multipedeFlipIso A b₁ b₂ γ hγ := by
  have hfoot : ∀ i : Fin s, ∃ y : ZMod 2, φ (.foot i 0) = .foot i y :=
    fun i => multipede_iso_foot_exists A hs hrow φ i 0
  let γ : Fin s → ZMod 2 := fun i =>
    if φ (.foot i 0) = .foot i 0 then 0 else 1
  have hγ_foot : ∀ (i : Fin s) (x : ZMod 2), φ (.foot i x) = .foot i (x + γ i) := by
    intro i x
    obtain ⟨y₀, hy₀⟩ := hfoot i
    have hγi : γ i = y₀ := by
      dsimp only [γ]
      rw [hy₀]
      rcases zmod2_eq_zero_or_one y₀ with rfl | rfl <;> simp
    rw [hγi]
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simpa using hy₀
    · obtain ⟨y₁, hy₁⟩ := multipede_iso_foot_exists A hs hrow φ i 1
      have hne : y₀ ≠ y₁ := by
        intro heq
        have h01 := φ.injective (hy₀.trans (by rw [heq]; exact hy₁.symm))
        injection h01 with _ hbit
        exact zero_ne_one hbit
      have hy1_eq : y₁ = 1 + y₀ := by
        rcases zmod2_eq_zero_or_one y₀ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one y₁ with rfl | rfl <;>
          first | exact absurd rfl hne | rfl
      rw [hy1_eq] at hy₁
      exact hy₁
  have hparity_exists : ∀ (j : Fin m) (α : {i : Fin s // A j i ≠ 0} → ZMod 2)
      (hα : ∑ u, α u = b₁ j),
      ∃ (α' : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα' : ∑ u, α' u = b₂ j),
        φ (.parity j α hα) = .parity j α' hα' ∧ ∀ u, α' u = α u + γ u.val := by
    intro j α hα
    have hadj : (multipedeGraph A b₂).Adj (.clsHub j) (φ (.parity j α hα)) := by
      rw [← multipede_iso_clsHub A hs hrow φ j, φ.map_adj_iff]
      rfl
    cases h : φ (.parity j α hα) with
    | parity j' α' hα' =>
      rw [h] at hadj
      have hjj' : j = j' := hadj
      subst hjj'
      refine ⟨α', hα', rfl, fun u => ?_⟩
      have hfadj : (multipedeGraph A b₂).Adj (.parity j α' hα') (.foot u.val (α u + γ u.val)) := by
        rw [← h, ← hγ_foot u.val (α u), φ.map_adj_iff]
        exact ⟨u.property, rfl⟩
      rcases hfadj with ⟨_, heq⟩
      exact heq
    | segHub i' =>
      have h' := φ.injective (h.trans (multipede_iso_segHub A hs hrow φ i').symm)
      cases h'
    | clsHub j' =>
      have h' := φ.injective (h.trans (multipede_iso_clsHub A hs hrow φ j').symm)
      cases h'
    | tailLeaf | tailMid | foot _ _ =>
      rw [h] at hadj; cases hadj
  have hγ : A.mulVec γ = b₁ - b₂ := by
    funext j
    have hc : 2 ≤ Fintype.card {i : Fin s // A j i ≠ 0} := by
      rw [Fintype.card_subtype]; exact hrow j
    obtain ⟨u₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card {i : Fin s // A j i ≠ 0})
    let α : {i : Fin s // A j i ≠ 0} → ZMod 2 := fun u => if u = u₀ then b₁ j else 0
    have hα : ∑ u, α u = b₁ j := by simp [α]
    obtain ⟨α', hα', -, hα'eq⟩ := hparity_exists j α hα
    have hsum : ∑ u, (α u + γ u.val) = b₂ j := by
      simpa [hα'eq] using hα'
    rw [Finset.sum_add_distrib, hα, ← mulVec_eq_sum_support A γ j] at hsum
    rw [Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq]
    have := congrArg (b₁ j + ·) hsum
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using this
  refine ⟨γ, hγ, ?_⟩
  ext x
  cases x with
  | foot i bit => exact hγ_foot i bit
  | parity j α hα =>
    obtain ⟨α', hα', hφeq, hα'eq⟩ := hparity_exists j α hα
    rw [hφeq]
    dsimp only [multipedeFlipIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp only [MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
    funext u
    exact hα'eq u
  | segHub i => exact multipede_iso_segHub A hs hrow φ i
  | clsHub j => exact multipede_iso_clsHub A hs hrow φ j
  | tailMid => exact multipede_iso_tailMid A hs hrow φ
  | tailLeaf => exact multipede_iso_tailLeaf A hs hrow φ

/-- Explicit group isomorphism between the automorphism group `multipedeGraph A b ≃g
multipedeGraph A b` and `Multiplicative (LinearMap.ker A.mulVecLin)`. -/
def multipedeAutMulEquiv {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) :
    (multipedeGraph A b ≃g multipedeGraph A b) ≃*
      Multiplicative (LinearMap.ker A.mulVecLin) where
  toFun φ := Multiplicative.ofAdd ⟨fun i => if φ (.foot i 0) = .foot i 0 then 0 else 1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    obtain ⟨γ, hγ, hφ⟩ := multipede_iso_eq_flipIso A hs hrow φ
    have hγeq : (fun i => if φ (.foot i 0) = .foot i 0 then (0 : ZMod 2) else 1) = γ := by
      funext i
      have h1 : φ (.foot i 0) = .foot i (γ i) := by
        have := congrArg (fun f : multipedeGraph A b ≃g multipedeGraph A b => f (.foot i 0)) hφ
        simpa [multipedeFlipIso] using this
      rw [h1]
      rcases zmod2_eq_zero_or_one (γ i) with hgi | hgi <;> simp [hgi]
    rw [hγeq, hγ, sub_self]⟩
  invFun g :=
    multipedeFlipIso A b b (Multiplicative.toAdd g).val (by
      rw [sub_self]
      exact LinearMap.mem_ker.1 (Multiplicative.toAdd g).property)
  left_inv φ := by
    ext x
    obtain ⟨γ, hγ, hφ⟩ := multipede_iso_eq_flipIso A hs hrow φ
    have hγeq : (fun i => if φ (.foot i 0) = .foot i 0 then (0 : ZMod 2) else 1) = γ := by
      funext i
      have h1 : φ (.foot i 0) = .foot i (γ i) := by
        have := congrArg (fun f : multipedeGraph A b ≃g multipedeGraph A b => f (.foot i 0)) hφ
        simpa [multipedeFlipIso] using this
      rw [h1]
      rcases zmod2_eq_zero_or_one (γ i) with hgi | hgi <;> simp [hgi]
    have hφx : φ x = multipedeFlipIso A b b γ hγ x :=
      congrArg (fun f : multipedeGraph A b ≃g multipedeGraph A b => f x) hφ
    rw [hφx]
    cases x with
    | foot i bit => simp [multipedeFlipIso, hγeq]
    | parity j α hα =>
      simp only [multipedeFlipIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
        MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
      funext u
      simp [hγeq]
    | segHub _ | clsHub _ | tailMid | tailLeaf => rfl
  right_inv g := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext i
    have hfoot0 : multipedeFlipIso A b b (Multiplicative.toAdd g).val
        (by rw [sub_self]; exact LinearMap.mem_ker.1 (Multiplicative.toAdd g).property)
        (.foot i 0) = .foot i ((Multiplicative.toAdd g).val i) := by
      simp [multipedeFlipIso]
    dsimp only [toAdd_ofAdd]
    rw [hfoot0]
    rcases zmod2_eq_zero_or_one ((Multiplicative.toAdd g).val i) with hgi | hgi <;>
      simp [hgi]
  map_mul' φ ψ := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext i
    obtain ⟨γφ, _, hφ⟩ := multipede_iso_eq_flipIso A hs hrow φ
    obtain ⟨γψ, _, hψ⟩ := multipede_iso_eq_flipIso A hs hrow ψ
    have hφf : ∀ x, φ (.foot i x) = .foot i (x + γφ i) := fun x => by
      have := congrArg (fun f : multipedeGraph A b ≃g multipedeGraph A b => f (.foot i x)) hφ
      simpa [multipedeFlipIso] using this
    have hψf : ∀ x, ψ (.foot i x) = .foot i (x + γψ i) := fun x => by
      have := congrArg (fun f : multipedeGraph A b ≃g multipedeGraph A b => f (.foot i x)) hψ
      simpa [multipedeFlipIso] using this
    have hmul : (φ * ψ) (.foot i 0) = .foot i (γψ i + γφ i) := by
      rw [RelIso.mul_apply, hψf 0, zero_add, hφf]
    have hφ0 : φ (.foot i 0) = .foot i (γφ i) := by simpa using hφf 0
    have hψ0 : ψ (.foot i 0) = .foot i (γψ i) := by simpa using hψf 0
    simp only [toAdd_mul, toAdd_ofAdd, Submodule.coe_add, Pi.add_apply]
    rw [hmul, hφ0, hψ0]
    simp only [MultipedeVertex.foot.injEq, true_and]
    have hcheck : ∀ x y : ZMod 2,
        (if y + x = 0 then (0 : ZMod 2) else 1) =
          (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) := by decide
    exact hcheck (γφ i) (γψ i)

/-- The inverse of `multipedeAutMulEquiv` shifts each foot `foot i x` by `(toAdd γ).val i`. -/
@[simp] theorem multipedeAutMulEquiv_symm_foot {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (γ : Multiplicative (LinearMap.ker A.mulVecLin))
    (i : Fin s) (x : ZMod 2) :
    (multipedeAutMulEquiv A hs hrow b).symm γ (.foot i x) =
      MultipedeVertex.foot i (x + (Multiplicative.toAdd γ).val i) := by rfl

/-- **Strict rigidity of full-column-rank multipedes:** when `A.mulVecLin` is injective,
`multipedeGraph A b` has no nontrivial automorphisms (`|Aut| = 1`). -/
theorem subsingleton_aut_multipedeGraph_of_injective {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (hinj : Function.Injective A.mulVecLin) (b : Fin m → ZMod 2) :
    Subsingleton (multipedeGraph A b ≃g multipedeGraph A b) := by
  refine ⟨fun φ₁ φ₂ => ?_⟩
  obtain ⟨γ₁, hγ₁, rfl⟩ := multipede_iso_eq_flipIso A hs hrow φ₁
  obtain ⟨γ₂, hγ₂, rfl⟩ := multipede_iso_eq_flipIso A hs hrow φ₂
  have h1 : γ₁ = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hγ₁)
  have h2 : γ₂ = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hγ₂)
  subst h1; subst h2; rfl

/-- **Exact isomorphism classification of uncolored multipedes:** `multipedeGraph A b₁` and
`multipedeGraph A b₂` are isomorphic iff `b₁ - b₂ ∈ LinearMap.range A.mulVecLin`. -/
theorem nonempty_iso_multipedeGraph_iff_sub_mem_range {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) :
    Nonempty (multipedeGraph A b₁ ≃g multipedeGraph A b₂) ↔
      b₁ - b₂ ∈ LinearMap.range A.mulVecLin := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨γ, hγ, -⟩ := multipede_iso_eq_flipIso A hs hrow φ
    exact ⟨γ, hγ⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨multipedeFlipIso A b₁ b₂ γ hγ⟩

/-! ## Rational fractional isomorphism, `2`-WL obstructions, and rigid `STS(9)` witness -/

/-- `S` is a rational doubly-stochastic fractional isomorphism from `G` to `H`: all entries are
nonnegative, all rows and columns sum to `1`, and `S * H.adjMatrix ℚ = G.adjMatrix ℚ * S`. -/
@[expose] def IsFractionalIso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S : Matrix V W ℚ) : Prop :=
  (∀ u v, 0 ≤ S u v) ∧
  (∀ u, ∑ v, S u v = 1) ∧
  (∀ v, ∑ u, S u v = 1) ∧
  S * H.adjMatrix ℚ = G.adjMatrix ℚ * S

/-- The block-uniform rational matrix intertwining the fiber partitions of `multipedeGraph A b₁`
and `multipedeGraph A b₂`. -/
@[expose] def multipedeFractionalIsoMatrix {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) :
    Matrix (MultipedeVertex m s A b₁) (MultipedeVertex m s A b₂) ℚ :=
  fun u v =>
    match u, v with
    | .tailLeaf, .tailLeaf => 1
    | .tailMid, .tailMid => 1
    | .segHub i₁, .segHub i₂ => if i₁ = i₂ then 1 else 0
    | .clsHub j₁, .clsHub j₂ => if j₁ = j₂ then 1 else 0
    | .foot i₁ _, .foot i₂ _ => if i₁ = i₂ then (1 : ℚ) / 2 else 0
    | .parity j₁ _ _, .parity j₂ _ _ =>
      if j₁ = j₂ then
        (1 : ℚ) / (2 ^ ((Finset.univ.filter fun i : Fin s => A j₁ i ≠ 0).card - 1))
      else 0
    | _, _ => 0

/-- Every entry of `multipedeFractionalIsoMatrix` is nonnegative. -/
theorem multipedeFractionalIsoMatrix_nonneg {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) (u : MultipedeVertex m s A b₁) (v : MultipedeVertex m s A b₂) :
    0 ≤ multipedeFractionalIsoMatrix A b₁ b₂ u v := by
  cases u <;> cases v <;> simp only [multipedeFractionalIsoMatrix] <;> positivity

private theorem sum_multipedeVertex {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} {R : Type*} [AddCommMonoid R]
    (f : MultipedeVertex m s A b → R) :
    ∑ v : MultipedeVertex m s A b, f v =
      (∑ i : Fin s, (f (.foot i 0) + f (.foot i 1))) +
      (∑ j : Fin m, ∑ α : ParityAssign A b j,
        f (.parity j α.val α.property)) +
      (∑ i : Fin s, f (.segHub i)) +
      (∑ j : Fin m, f (.clsHub j)) +
      f .tailMid + f .tailLeaf := by
  rw [← Fintype.sum_equiv (multipedeVertexEquivSum A b) _ f (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma,
    Fintype.sum_bool, multipedeVertexEquivSum, Equiv.coe_fn_mk]
  have hfoot : ∀ i : Fin s, (∑ x : ZMod 2, f (.foot i x)) = f (.foot i 0) + f (.foot i 1) := by
    intro i
    have h2 : (∑ x : ZMod 2, f (.foot i x)) = ∑ x : Fin 2, f (.foot i x) := rfl
    rw [h2, Fin.sum_univ_two]
    rfl
  simp only [hfoot]
  abel

private theorem card_parityAssign {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b : Fin m → ZMod 2) (j : Fin m) (u₀ : {i : Fin s // A j i ≠ 0}) :
    Fintype.card (ParityAssign A b j) =
      2 ^ ((Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1) := by
  change Fintype.card {α : {i : Fin s // A j i ≠ 0} → ZMod 2 // ∑ u, α u = b j} = _
  rw [card_parity_subtype_eq u₀ (b j), Fintype.card_subtype]

/-- Every row of `multipedeFractionalIsoMatrix` sums to `1`. -/
theorem multipedeFractionalIsoMatrix_row_sum {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) (u : MultipedeVertex m s A b₁) :
    ∑ v : MultipedeVertex m s A b₂, multipedeFractionalIsoMatrix A b₁ b₂ u v = 1 := by
  rw [sum_multipedeVertex]
  cases u with
  | tailLeaf => simp [multipedeFractionalIsoMatrix]
  | tailMid => simp [multipedeFractionalIsoMatrix]
  | segHub i => simp [multipedeFractionalIsoMatrix]
  | clsHub j => simp [multipedeFractionalIsoMatrix]
  | foot i bit =>
    simp only [multipedeFractionalIsoMatrix, Finset.sum_const_zero, add_zero]
    have hsum : (∑ i' : Fin s, ((if i = i' then (1 : ℚ) / 2 else 0) +
        (if i = i' then (1 : ℚ) / 2 else 0))) = (1 : ℚ) / 2 + 1 / 2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    norm_num
  | parity j α hα =>
    simp only [multipedeFractionalIsoMatrix, Finset.sum_const_zero, add_zero, zero_add]
    have hsum : (∑ j' : Fin m,
        ∑ _ : ParityAssign A b₂ j',
          if j = j' then
            (1 : ℚ) / 2 ^ ((Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1)
          else 0) =
        (Fintype.card (ParityAssign A b₂ j) : ℚ) *
          ((1 : ℚ) / 2 ^ ((Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum]
    obtain ⟨u₀⟩ := nonempty_row_support hrow j
    rw [card_parityAssign A b₂ j u₀]
    have hpow : ((2 : ℚ) ^ ((Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1)) ≠ 0 := by
      positivity
    push_cast
    exact mul_one_div_cancel hpow

private theorem multipedeFractionalIsoMatrix_symm {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) (u : MultipedeVertex m s A b₁) (v : MultipedeVertex m s A b₂) :
    multipedeFractionalIsoMatrix A b₁ b₂ u v = multipedeFractionalIsoMatrix A b₂ b₁ v u := by
  cases u <;> cases v <;> simp only [multipedeFractionalIsoMatrix]
  · simp [eq_comm]
  · rename_i j₁ _ _ j₂ _ _
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp [eq_comm]
  · simp [eq_comm]

/-- Every column of `multipedeFractionalIsoMatrix` sums to `1`. -/
theorem multipedeFractionalIsoMatrix_col_sum {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) (v : MultipedeVertex m s A b₂) :
    ∑ u : MultipedeVertex m s A b₁, multipedeFractionalIsoMatrix A b₁ b₂ u v = 1 := by
  simp_rw [multipedeFractionalIsoMatrix_symm A b₁ b₂ _ v]
  exact multipedeFractionalIsoMatrix_row_sum A hrow b₂ b₁ v

private theorem card_parity_adj_foot {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (j : Fin m) (i : Fin s) (hi : A j i ≠ 0) (bit : ZMod 2) :
    (∑ α : {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j},
      (if (multipedeGraph A b).Adj (.parity j α.val α.property) (.foot i bit)
        then (1 : ℚ) else 0)) =
      (2 : ℚ) ^ ((Finset.univ.filter fun k : Fin s => A j k ≠ 0).card - 2) := by
  have hc : 2 ≤ Fintype.card {k : Fin s // A j k ≠ 0} := by
    rw [Fintype.card_subtype]; exact hrow j
  have hne_exists : ∃ u₁ : {k : Fin s // A j k ≠ 0}, (⟨i, hi⟩ : {k : Fin s // A j k ≠ 0}) ≠ u₁ := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card {k : Fin s // A j k ≠ 0} ≤ 1 := by
      have : Subsingleton {k : Fin s // A j k ≠ 0} :=
        ⟨fun a b => (hall a).symm.trans (hall b)⟩
      exact Fintype.card_le_one_iff_subsingleton.2 this
    omega
  obtain ⟨u₁, hne⟩ := hne_exists
  have hpred : ∀ α : {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j},
      (multipedeGraph A b).Adj (.parity j α.val α.property) (.foot i bit) ↔
        α.val ⟨i, hi⟩ = bit :=
    fun α => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
  simp_rw [hpred]
  rw [Finset.sum_boole, ← Fintype.card_subtype,
    card_parity_subtype_fixed_coord ⟨i, hi⟩ u₁ hne (b j) bit, Fintype.card_subtype]
  push_cast
  rfl

private theorem multipedeFractionalIsoMatrix_mul_adj_foot_parity {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) (i₁ : Fin s) (x₁ : ZMod 2) (j : Fin m)
    (α : {k : Fin s // A j k ≠ 0} → ZMod 2) (hα : ∑ u, α u = b₂ j) :
    (multipedeFractionalIsoMatrix A b₁ b₂ * (multipedeGraph A b₂).adjMatrix ℚ)
        (.foot i₁ x₁) (.parity j α hα) =
      ((multipedeGraph A b₁).adjMatrix ℚ * multipedeFractionalIsoMatrix A b₁ b₂)
        (.foot i₁ x₁) (.parity j α hα) := by
  simp only [Matrix.mul_apply, adjMatrix_apply]
  rw [sum_multipedeVertex, sum_multipedeVertex]
  simp only [multipedeFractionalIsoMatrix, not_multipedeGraph_adj_segHub_parity,
    ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single i₁ (fun i' _ hne => by simp [hne.symm])
    (fun h => absurd (mem_univ _) h)]
  rw [Finset.sum_eq_single j (fun j' _ hne => by simp [hne])
    (fun h => absurd (mem_univ _) h)]
  simp only [↓reduceIte, ← Finset.sum_mul]
  by_cases hi : A j i₁ ≠ 0
  · have hcard := card_parity_adj_foot A hrow b₁ j i₁ hi x₁
    have hsym : ∀ α' : ParityAssign A b₁ j,
        (if (multipedeGraph A b₁).Adj (.foot i₁ x₁) (.parity j α'.val α'.property)
          then (1 : ℚ) else 0) =
        (if (multipedeGraph A b₁).Adj (.parity j α'.val α'.property) (.foot i₁ x₁)
          then (1 : ℚ) else 0) :=
      fun _ => ite_congr (propext ((multipedeGraph A b₁).adj_comm _ _))
        (fun _ => rfl) (fun _ => rfl)
    simp_rw [hsym]
    change ((1 : ℚ) / 2 * (if (multipedeGraph A b₂).Adj (.foot i₁ 0) (.parity j α hα)
          then 1 else 0) +
        (1 : ℚ) / 2 * (if (multipedeGraph A b₂).Adj (.foot i₁ 1) (.parity j α hα)
          then 1 else 0)) =
        (∑ α' : {α' : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α' u = b₁ j},
          if (multipedeGraph A b₁).Adj (.parity j α'.val α'.property) (.foot i₁ x₁)
            then (1 : ℚ) else 0) *
          (1 / 2 ^ ((Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1))
    rw [hcard]
    have hge : 2 ≤ (Finset.univ.filter fun k : Fin s => A j k ≠ 0).card := hrow j
    set d := (Finset.univ.filter fun k : Fin s => A j k ≠ 0).card
    have hd : d - 1 = (d - 2) + 1 := by omega
    rw [hd, pow_succ]
    have h0 : (multipedeGraph A b₂).Adj (.foot i₁ 0) (.parity j α hα) ↔ α ⟨i₁, hi⟩ = 0 :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
    have h1 : (multipedeGraph A b₂).Adj (.foot i₁ 1) (.parity j α hα) ↔ α ⟨i₁, hi⟩ = 1 :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
    have hL : ((1 : ℚ) / 2 * (if (multipedeGraph A b₂).Adj (.foot i₁ 0) (.parity j α hα)
          then 1 else 0) +
        (1 : ℚ) / 2 * (if (multipedeGraph A b₂).Adj (.foot i₁ 1) (.parity j α hα)
          then 1 else 0)) =
        (1 : ℚ) / 2 := by
      simp only [h0, h1]
      rcases zmod2_eq_zero_or_one (α ⟨i₁, hi⟩) with hval | hval <;> simp [hval]
    rw [hL]
    have hpos : ((2 : ℚ) ^ (d - 2)) ≠ 0 := by positivity
    field_simp [hpos]
  · simp [multipedeGraph_adj_foot_parity, hi]

/-- **Exact rational fractional isomorphism commutation across arbitrary twists:**
`S * A(G_{b₂}) = A(G_{b₁}) * S` holds identically over `ℚ` for every `b₁, b₂`, defeating fractional
isomorphism (LP, Sinkhorn, and Sherali–Adams level-1) relaxations even when `G_{b₁} ≄g G_{b₂}` and
both graphs are strictly rigid. -/
theorem multipedeFractionalIsoMatrix_mul_adj {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) :
    multipedeFractionalIsoMatrix A b₁ b₂ * (multipedeGraph A b₂).adjMatrix ℚ =
      (multipedeGraph A b₁).adjMatrix ℚ * multipedeFractionalIsoMatrix A b₁ b₂ := by
  ext u v
  cases u with
  | foot i₁ x₁ =>
    cases v with
    | parity j α hα =>
      exact multipedeFractionalIsoMatrix_mul_adj_foot_parity A hrow b₁ b₂ i₁ x₁ j α hα
    | foot i₂ x₂ =>
      simp only [Matrix.mul_apply, adjMatrix_apply]
      rw [sum_multipedeVertex, sum_multipedeVertex]
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i₁ (fun i' _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      rw [Finset.sum_eq_single i₁ (fun i' _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      by_cases hi : i₁ = i₂
      · subst hi
        rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one x₂ with rfl | rfl <;> norm_num
      · simp [hi]
    | segHub i₂ =>
      simp only [Matrix.mul_apply, adjMatrix_apply]
      rw [sum_multipedeVertex, sum_multipedeVertex]
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        ite_mul, mul_ite, mul_one, zero_mul, mul_zero, Finset.sum_add_distrib,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, add_zero, zero_add]
      by_cases hi : i₁ = i₂ <;> simp [hi]; norm_num
    | clsHub _ | tailMid | tailLeaf =>
      simp only [Matrix.mul_apply, adjMatrix_apply]
      rw [sum_multipedeVertex, sum_multipedeVertex]
      simp [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj]
  | parity j₁ α₁ hα₁ =>
    cases v with
    | foot i₂ x₂ =>
      have hfp := multipedeFractionalIsoMatrix_mul_adj_foot_parity A hrow b₂ b₁ i₂ x₂ j₁ α₁ hα₁
      simp only [Matrix.mul_apply, adjMatrix_apply] at hfp ⊢
      have hL : (∑ w, multipedeFractionalIsoMatrix A b₁ b₂ (.parity j₁ α₁ hα₁) w *
          (if (multipedeGraph A b₂).Adj w (.foot i₂ x₂) then (1 : ℚ) else 0)) =
          ∑ w, (if (multipedeGraph A b₂).Adj (.foot i₂ x₂) w then (1 : ℚ) else 0) *
            multipedeFractionalIsoMatrix A b₂ b₁ w (.parity j₁ α₁ hα₁) :=
        Finset.sum_congr rfl fun w _ => by
          rw [multipedeFractionalIsoMatrix_symm A b₁ b₂, mul_comm]
          congr 2; exact propext ((multipedeGraph A b₂).adj_comm _ _)
      have hR : (∑ w, (if (multipedeGraph A b₁).Adj (.parity j₁ α₁ hα₁) w then (1 : ℚ) else 0) *
          multipedeFractionalIsoMatrix A b₁ b₂ w (.foot i₂ x₂)) =
          ∑ w, multipedeFractionalIsoMatrix A b₂ b₁ (.foot i₂ x₂) w *
            (if (multipedeGraph A b₁).Adj w (.parity j₁ α₁ hα₁) then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun w _ => by
          rw [multipedeFractionalIsoMatrix_symm A b₁ b₂, mul_comm]
          congr 2; exact propext ((multipedeGraph A b₁).adj_comm _ _)
      rw [hL, hR, hfp]
    | clsHub j₂ =>
      simp only [Matrix.mul_apply, adjMatrix_apply]
      rw [sum_multipedeVertex, sum_multipedeVertex]
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single j₁ (fun j' _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      rw [Finset.sum_eq_single j₁ (fun j' _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        obtain ⟨u₀⟩ := nonempty_row_support hrow j₁
        rw [card_parityAssign A b₂ j₁ u₀]
        push_cast
        exact mul_one_div_cancel (by positivity)
      · simp [hj]
    | parity _ _ _ | segHub _ | tailMid | tailLeaf =>
      simp only [Matrix.mul_apply, adjMatrix_apply]
      rw [sum_multipedeVertex, sum_multipedeVertex]
      simp [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj]
  | segHub i₁ =>
    simp only [Matrix.mul_apply, adjMatrix_apply]
    rw [sum_multipedeVertex, sum_multipedeVertex]
    cases v with
    | foot i₂ x₂ =>
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_add_distrib,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, add_zero, zero_add]
      by_cases hi : i₁ = i₂ <;> simp [hi]; norm_num
    | segHub _ | clsHub _ | tailMid =>
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, add_zero, zero_add]
      split_ifs <;> rfl
    | parity _ _ _ | tailLeaf =>
      simp [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj]
  | clsHub j₁ =>
    simp only [Matrix.mul_apply, adjMatrix_apply]
    rw [sum_multipedeVertex, sum_multipedeVertex]
    cases v with
    | parity j₂ α₂ hα₂ =>
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single j₁ (fun j' _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      rw [Finset.sum_eq_single j₁ (fun j' _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, mul_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        obtain ⟨u₀⟩ := nonempty_row_support hrow j₁
        rw [card_parityAssign A b₁ j₁ u₀]
        push_cast
        exact (mul_one_div_cancel (by positivity)).symm
      · simp [hj]
    | segHub _ | clsHub _ =>
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, add_zero, zero_add]
      split_ifs <;> rfl
    | foot _ _ | tailMid | tailLeaf =>
      simp [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj]
  | tailMid =>
    simp only [Matrix.mul_apply, adjMatrix_apply]
    rw [sum_multipedeVertex, sum_multipedeVertex]
    cases v with
    | segHub _ =>
      simp only [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj,
        mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, zero_add]
      split_ifs <;> rfl
    | foot _ _ | parity _ _ _ | clsHub _ | tailMid | tailLeaf =>
      simp [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj]
  | tailLeaf =>
    simp only [Matrix.mul_apply, adjMatrix_apply]
    rw [sum_multipedeVertex, sum_multipedeVertex]
    cases v <;> simp [multipedeFractionalIsoMatrix, multipedeGraph, multipedeAdj]

/-- `multipedeFractionalIsoMatrix A b₁ b₂` is an exact rational doubly-stochastic fractional
isomorphism between `multipedeGraph A b₁` and `multipedeGraph A b₂` whenever every row of `A`
has weight at least `2`. -/
theorem isFractionalIso_multipedeFractionalIsoMatrix {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) :
    IsFractionalIso (multipedeGraph A b₁) (multipedeGraph A b₂)
      (multipedeFractionalIsoMatrix A b₁ b₂) :=
  ⟨multipedeFractionalIsoMatrix_nonneg A b₁ b₂,
   multipedeFractionalIsoMatrix_row_sum A hrow b₁ b₂,
   multipedeFractionalIsoMatrix_col_sum A hrow b₁ b₂,
   multipedeFractionalIsoMatrix_mul_adj A hrow b₁ b₂⟩

/-! ### 2-WL single-graph foot collapse & two-graph histogram indistinguishability -/

private inductive MultipedeFiber (m s : ℕ) : Type
  | foot (seg : Fin s)
  | parity (cls : Fin m)
  | segHub (seg : Fin s)
  | clsHub (cls : Fin m)
  | tailMid
  | tailLeaf
  deriving DecidableEq

private def vertexFiber {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → MultipedeFiber m s
  | .foot i _ => .foot i
  | .parity j _ _ => .parity j
  | .segHub i => .segHub i
  | .clsHub j => .clsHub j
  | .tailMid => .tailMid
  | .tailLeaf => .tailLeaf

private def vertexVal {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → Fin s → Option (ZMod 2)
  | .foot i x, k => if k = i then some x else none
  | .parity j α _, k => if h : A j k ≠ 0 then some (α ⟨k, h⟩) else none
  | .segHub _, _ => none
  | .clsHub _, _ => none
  | .tailMid, _ => none
  | .tailLeaf, _ => none

private def localShift {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2} (u : MultipedeVertex m s A b₁) (w : MultipedeVertex m s A b₂)
    (k : Fin s) : Option (ZMod 2) :=
  match vertexVal u k, vertexVal w k with
  | some x, some y => some (x + y)
  | _, _ => none

private def PairRel {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    (u : Fin 2 → MultipedeVertex m s A b₁) (w : Fin 2 → MultipedeVertex m s A b₂) : Prop :=
  (∀ t : Fin 2, vertexFiber (u t) = vertexFiber (w t)) ∧
    ∀ k : Fin s, ∀ d₀ d₁ : ZMod 2,
      localShift (u 0) (w 0) k = some d₀ → localShift (u 1) (w 1) k = some d₁ → d₀ = d₁

private theorem zmod2_add_eq_iff {x₁ y₁ x₂ y₂ : ZMod 2} (h : x₁ + y₁ = x₂ + y₂) :
    x₁ = x₂ ↔ y₁ = y₂ := by
  rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one x₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y₂ with rfl | rfl <;>
    revert h <;> decide

private theorem pairRel_tupleAtom {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    (hR : PairRel u w) :
    (multipedeGraph A b₁).tupleAtom u = (multipedeGraph A b₂).tupleAtom w := by
  rw [tupleAtom_eq_iff]
  intro t₁ t₂
  obtain ⟨hf, hcons⟩ := hR
  have hshift_eq : ∀ k d₁ d₂,
      localShift (u t₁) (w t₁) k = some d₁ → localShift (u t₂) (w t₂) k = some d₂ → d₁ = d₂ := by
    intro k d₁ d₂ h1 h2
    fin_cases t₁ <;> fin_cases t₂
    · exact Option.some.inj (h1.symm.trans h2)
    · exact hcons k d₁ d₂ h1 h2
    · exact (hcons k d₂ d₁ h2 h1).symm
    · exact Option.some.inj (h1.symm.trans h2)
  have hf1 := hf t₁
  have hf2 := hf t₂
  cases hu1 : u t₁ with
  | foot i₁ x₁ =>
    cases hw1 : w t₁ <;> rw [hu1, hw1] at hf1 <;> simp only [vertexFiber] at hf1 <;> cases hf1
    rename_i y₁
    cases hu2 : u t₂ with
    | foot i₂ x₂ =>
      cases hw2 : w t₂ <;> rw [hu2, hw2] at hf2 <;> simp only [vertexFiber] at hf2 <;> cases hf2
      rename_i y₂
      by_cases hi : i₁ = i₂
      · subst hi
        have h1 : localShift (u t₁) (w t₁) i₁ = some (x₁ + y₁) := by
          simp [hu1, hw1, localShift, vertexVal]
        have h2 : localShift (u t₂) (w t₂) i₁ = some (x₂ + y₂) := by
          simp [hu2, hw2, localShift, vertexVal]
        have hbit : x₁ = x₂ ↔ y₁ = y₂ := zmod2_add_eq_iff (hshift_eq i₁ _ _ h1 h2)
        simp [multipedeGraph, multipedeAdj, hbit]
      · simp [multipedeGraph, multipedeAdj, hi]
    | parity j α hα =>
      cases hw2 : w t₂ <;> rw [hu2, hw2] at hf2 <;> simp only [vertexFiber] at hf2 <;> cases hf2
      rename_i β hβ
      refine ⟨by simp, ?_⟩
      by_cases hi : A j i₁ ≠ 0
      · have h1 : localShift (u t₁) (w t₁) i₁ = some (x₁ + y₁) := by
          simp [hu1, hw1, localShift, vertexVal]
        have h2 : localShift (u t₂) (w t₂) i₁ = some (α ⟨i₁, hi⟩ + β ⟨i₁, hi⟩) := by
          simp [hu2, hw2, localShift, vertexVal, hi]
        have hbit : α ⟨i₁, hi⟩ = x₁ ↔ β ⟨i₁, hi⟩ = y₁ :=
          eq_comm.trans ((zmod2_add_eq_iff (hshift_eq i₁ _ _ h1 h2)).trans eq_comm)
        simp [multipedeGraph, multipedeAdj, hi, hbit]
      · simp [multipedeGraph, multipedeAdj, hi]
    | segHub _ | clsHub _ | tailMid | tailLeaf =>
      cases hw2 : w t₂ <;> rw [hu2, hw2] at hf2 <;> simp only [vertexFiber] at hf2 <;> cases hf2
      simp [multipedeGraph, multipedeAdj]
  | parity j₁ α₁ hα₁ =>
    cases hw1 : w t₁ <;> rw [hu1, hw1] at hf1 <;> simp only [vertexFiber] at hf1 <;> cases hf1
    rename_i β₁ hβ₁
    cases hu2 : u t₂ with
    | foot i x =>
      cases hw2 : w t₂ <;> rw [hu2, hw2] at hf2 <;> simp only [vertexFiber] at hf2 <;> cases hf2
      rename_i y
      refine ⟨by simp, ?_⟩
      by_cases hi : A j₁ i ≠ 0
      · have h1 : localShift (u t₁) (w t₁) i = some (α₁ ⟨i, hi⟩ + β₁ ⟨i, hi⟩) := by
          simp [hu1, hw1, localShift, vertexVal, hi]
        have h2 : localShift (u t₂) (w t₂) i = some (x + y) := by
          simp [hu2, hw2, localShift, vertexVal]
        have hbit : α₁ ⟨i, hi⟩ = x ↔ β₁ ⟨i, hi⟩ = y :=
          zmod2_add_eq_iff (hshift_eq i _ _ h1 h2)
        simp [multipedeGraph, multipedeAdj, hi, hbit]
      · simp [multipedeGraph, multipedeAdj, hi]
    | parity j₂ α₂ hα₂ =>
      cases hw2 : w t₂ <;> rw [hu2, hw2] at hf2 <;> simp only [vertexFiber] at hf2 <;> cases hf2
      rename_i β₂ hβ₂
      refine ⟨?_, by simp [multipedeGraph, multipedeAdj]⟩
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [MultipedeVertex.parity.injEq, true_and, heq_eq_eq]
        constructor
        · intro hαeq
          funext k
          have h1 : localShift (u t₁) (w t₁) k.val = some (α₁ k + β₁ k) := by
            simp [hu1, hw1, localShift, vertexVal, k.property]
          have h2 : localShift (u t₂) (w t₂) k.val = some (α₂ k + β₂ k) := by
            simp [hu2, hw2, localShift, vertexVal, k.property]
          have hd : α₁ k + β₁ k = α₂ k + β₂ k := hshift_eq k.val _ _ h1 h2
          rw [hαeq] at hd
          exact add_left_cancel hd
        · intro hβeq
          funext k
          have h1 : localShift (u t₁) (w t₁) k.val = some (α₁ k + β₁ k) := by
            simp [hu1, hw1, localShift, vertexVal, k.property]
          have h2 : localShift (u t₂) (w t₂) k.val = some (α₂ k + β₂ k) := by
            simp [hu2, hw2, localShift, vertexVal, k.property]
          have hd : α₁ k + β₁ k = α₂ k + β₂ k := hshift_eq k.val _ _ h1 h2
          rw [hβeq] at hd
          exact add_right_cancel hd
      · simp [hj]
    | segHub _ | clsHub _ | tailMid | tailLeaf =>
      cases hw2 : w t₂ <;> rw [hu2, hw2] at hf2 <;> simp only [vertexFiber] at hf2 <;> cases hf2
      simp [multipedeGraph, multipedeAdj]
  | segHub _ | clsHub _ | tailMid | tailLeaf =>
    cases hw1 : w t₁ <;> rw [hu1, hw1] at hf1 <;> simp only [vertexFiber] at hf1 <;> cases hf1
    cases hu2 : u t₂ <;> cases hw2 : w t₂ <;> rw [hu2, hw2] at hf2 <;>
      simp only [vertexFiber] at hf2 <;> cases hf2
    all_goals simp [multipedeGraph, multipedeAdj]

private def combinedShift {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    (u : Fin 2 → MultipedeVertex m s A b₁) (w : Fin 2 → MultipedeVertex m s A b₂)
    (k : Fin s) : Option (ZMod 2) :=
  match localShift (u 0) (w 0) k with
  | some d => some d
  | none => localShift (u 1) (w 1) k

private def shiftDom {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → Finset (Fin s)
  | .foot i _ => {i}
  | .parity j _ _ => Finset.univ.filter fun i : Fin s => A j i ≠ 0
  | .segHub _ | .clsHub _ | .tailMid | .tailLeaf => ∅

private theorem localShift_isSome_iff_mem_shiftDom {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b₁ b₂ : Fin m → ZMod 2}
    {u : MultipedeVertex m s A b₁} {w : MultipedeVertex m s A b₂}
    (hf : vertexFiber u = vertexFiber w) (k : Fin s) :
    (localShift u w k).isSome ↔ k ∈ shiftDom u := by
  cases u <;> cases w <;> simp only [vertexFiber] at hf <;> cases hf
  · rename_i i x y
    by_cases hki : k = i <;> simp [hki, localShift, vertexVal, shiftDom]
  · rename_i j α hα β hβ
    by_cases hjk : A j k ≠ 0 <;> simp [hjk, localShift, vertexVal, shiftDom]
  all_goals simp [localShift, vertexVal, shiftDom]

private theorem exists_clause_shift {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hlin : IsLinearThreeUniform A) {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    (hR : PairRel u w) (j : Fin m) :
    ∃ δ : {i : Fin s // A j i ≠ 0} → ZMod 2,
      (∑ k, δ k = b₁ j + b₂ j) ∧
      ∀ k : {i : Fin s // A j i ≠ 0}, ∀ d : ZMod 2,
        combinedShift u w k.val = some d → δ k = d := by
  let suppJ : Finset (Fin s) := Finset.univ.filter fun i : Fin s => A j i ≠ 0
  by_cases hfull : suppJ ⊆ shiftDom (u 0) ∪ shiftDom (u 1)
  · have hcase : ∃ (t : Fin 2) (α : _) (hα : _), u t = .parity j α hα := by
      by_contra hneither
      push Not at hneither
      have hcard_inter : ∀ v : MultipedeVertex m s A b₁,
          (∀ α hα, v ≠ .parity j α hα) → (suppJ ∩ shiftDom v).card ≤ 1 := by
        intro v hv
        cases v with
        | foot i _ =>
          refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
          simp [shiftDom]
        | parity j' α hα =>
          have hne : j ≠ j' := fun h => by subst h; exact hv α hα rfl
          have heq : suppJ ∩ shiftDom (.parity j' α hα) =
              Finset.univ.filter fun i : Fin s => A j i ≠ 0 ∧ A j' i ≠ 0 := by
            ext i; simp [suppJ, shiftDom]
          rw [heq]
          exact hlin.2 j j' hne
        | segHub _ | clsHub _ | tailMid | tailLeaf => simp [shiftDom]
      have hle2 : suppJ.card ≤ 2 := by
        have hsub : suppJ ⊆ (suppJ ∩ shiftDom (u 0)) ∪ (suppJ ∩ shiftDom (u 1)) := by
          intro i hi
          rcases Finset.mem_union.1 (hfull hi) with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hi, h0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hi, h1⟩)
        calc suppJ.card
            ≤ ((suppJ ∩ shiftDom (u 0)) ∪ (suppJ ∩ shiftDom (u 1))).card := Finset.card_le_card hsub
          _ ≤ (suppJ ∩ shiftDom (u 0)).card + (suppJ ∩ shiftDom (u 1)).card :=
              Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (hcard_inter (u 0) (hneither 0))
              (hcard_inter (u 1) (hneither 1))
          _ = 2 := rfl
      have h3 : suppJ.card = 3 := hlin.1 j
      omega
    obtain ⟨t, α, hα, hut⟩ := hcase
    have hft := hR.1 t
    cases hwt : w t <;> rw [hut, hwt] at hft <;> simp only [vertexFiber] at hft <;> cases hft
    rename_i β hβ
    refine ⟨fun k => α k + β k, by rw [Finset.sum_add_distrib, hα, hβ], fun k d hcomb => ?_⟩
    fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one] at hut hwt
    · have hls0 : localShift (u 0) (w 0) k.val = some (α k + β k) := by
        rw [hut, hwt]; simp [localShift, vertexVal, k.property]
      unfold combinedShift at hcomb
      rw [hls0] at hcomb
      exact Option.some.inj hcomb
    · have hls1 : localShift (u 1) (w 1) k.val = some (α k + β k) := by
        rw [hut, hwt]; simp [localShift, vertexVal, k.property]
      unfold combinedShift at hcomb
      cases hls0 : localShift (u 0) (w 0) k.val with
      | none =>
        rw [hls0, hls1] at hcomb
        exact Option.some.inj hcomb
      | some d₀ =>
        rw [hls0] at hcomb
        exact (hR.2 k.val d₀ (α k + β k) hls0 hls1).symm.trans (Option.some.inj hcomb)
  · have hex : ∃ i ∈ suppJ, i ∉ shiftDom (u 0) ∪ shiftDom (u 1) := by
      simpa [Finset.subset_iff] using hfull
    obtain ⟨iStar, hiStar_supp, hiStar_not⟩ := hex
    have hiStar_nz : A j iStar ≠ 0 := (Finset.mem_filter.1 hiStar_supp).2
    let uStar : {i : Fin s // A j i ≠ 0} := ⟨iStar, hiStar_nz⟩
    let base : {i : Fin s // A j i ≠ 0} → ZMod 2 :=
      fun k => (combinedShift u w k.val).getD 0
    refine ⟨fun k => if k = uStar then
        b₁ j + b₂ j + ∑ r : {r : {i : Fin s // A j i ≠ 0} // r ≠ uStar}, base r.val
      else base k, ?_, ?_⟩
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ uStar]
      simp only [↓reduceIte]
      have hrest : (∑ r : {r : {i : Fin s // A j i ≠ 0} // r ≠ uStar},
          if r.val = uStar then
            b₁ j + b₂ j + ∑ q : {q : {i : Fin s // A j i ≠ 0} // q ≠ uStar}, base q.val
          else base r.val) =
          ∑ r : {r : {i : Fin s // A j i ≠ 0} // r ≠ uStar}, base r.val :=
        Fintype.sum_congr _ _ fun r => by simp [r.property]
      rw [hrest, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · intro k d hcomb
      have hne : k ≠ uStar := by
        intro heq
        subst heq
        unfold combinedShift at hcomb
        cases h0 : localShift (u 0) (w 0) iStar with
        | some d₀ =>
          have hmem : iStar ∈ shiftDom (u 0) :=
            (localShift_isSome_iff_mem_shiftDom (hR.1 0) iStar).1 (by rw [h0]; rfl)
          exact hiStar_not (Finset.mem_union_left _ hmem)
        | none =>
          dsimp only [combinedShift, uStar] at hcomb
          rw [h0] at hcomb
          dsimp only at hcomb
          have hmem : iStar ∈ shiftDom (u 1) :=
            (localShift_isSome_iff_mem_shiftDom (hR.1 1) iStar).1 (by rw [hcomb]; rfl)
          exact hiStar_not (Finset.mem_union_right _ hmem)
      simp [hne, base, hcomb]

private theorem fin2_eq_zero_or_one (t : Fin 2) : t = 0 ∨ t = 1 :=
  match t with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 :=
  match t with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private theorem exists_bijection_pairRel {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hlin : IsLinearThreeUniform A) {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    (hR : PairRel u w) :
    ∃ f : MultipedeVertex m s A b₁ ≃ MultipedeVertex m s A b₂,
      ∀ v : MultipedeVertex m s A b₁,
        (multipedeGraph A b₁).tupleAtom (Fin.snoc u v) =
          (multipedeGraph A b₂).tupleAtom (Fin.snoc w (f v)) ∧
        ∀ t : Fin 2, PairRel (Function.update u t v) (Function.update w t (f v)) := by
  let δClause : (j : Fin m) → {i : Fin s // A j i ≠ 0} → ZMod 2 :=
    fun j => Classical.choose (exists_clause_shift A hlin hR j)
  have hδSum : ∀ j, ∑ k, δClause j k = b₁ j + b₂ j :=
    fun j => (Classical.choose_spec (exists_clause_shift A hlin hR j)).1
  have hδAgree : ∀ j (k : {i : Fin s // A j i ≠ 0}) (d : ZMod 2),
      combinedShift u w k.val = some d → δClause j k = d :=
    fun j => (Classical.choose_spec (exists_clause_shift A hlin hR j)).2
  let f : MultipedeVertex m s A b₁ ≃ MultipedeVertex m s A b₂ :=
    { toFun
        | .foot i x => .foot i (x + (combinedShift u w i).getD 0)
        | .parity j α hα =>
          .parity j (fun k => α k + δClause j k) (by
            rw [Finset.sum_add_distrib, hα, hδSum j, ← add_assoc, CharTwo.add_self_eq_zero,
              zero_add])
        | .segHub i => .segHub i
        | .clsHub j => .clsHub j
        | .tailMid => .tailMid
        | .tailLeaf => .tailLeaf
      invFun
        | .foot i x => .foot i (x + (combinedShift u w i).getD 0)
        | .parity j α hα =>
          .parity j (fun k => α k + δClause j k) (by
            rw [Finset.sum_add_distrib, hα, hδSum j, add_comm (b₁ j) (b₂ j), ← add_assoc,
              CharTwo.add_self_eq_zero, zero_add])
        | .segHub i => .segHub i
        | .clsHub j => .clsHub j
        | .tailMid => .tailMid
        | .tailLeaf => .tailLeaf
      left_inv v := by
        cases v with
        | foot i x => simp [add_assoc, CharTwo.add_self_eq_zero]
        | parity j α hα =>
          simp only [MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
          funext k
          simp [add_assoc, CharTwo.add_self_eq_zero]
        | segHub _ | clsHub _ | tailMid | tailLeaf => rfl
      right_inv v := by
        cases v with
        | foot i x => simp [add_assoc, CharTwo.add_self_eq_zero]
        | parity j α hα =>
          simp only [MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
          funext k
          simp [add_assoc, CharTwo.add_self_eq_zero]
        | segHub _ | clsHub _ | tailMid | tailLeaf => rfl }
  have hfiber : ∀ v, vertexFiber v = vertexFiber (f v) := by
    intro v; cases v <;> rfl
  have hcompat : ∀ v (t : Fin 2) (k : Fin s) (d₁ d₂ : ZMod 2),
      localShift (u t) (w t) k = some d₁ → localShift v (f v) k = some d₂ → d₁ = d₂ := by
    intro v t k d₁ d₂ h1 h2
    have hcomb : combinedShift u w k = some d₁ := by
      unfold combinedShift
      rcases fin2_eq_zero_or_one t with rfl | rfl
      · rw [h1]
      · cases h0 : localShift (u 0) (w 0) k with
        | none => exact h1
        | some d₀ =>
          have heq := hR.2 k d₀ d₁ h0 h1
          simp [heq]
    cases v with
    | foot i x =>
      dsimp only [f, Equiv.coe_fn_mk, localShift, vertexVal] at h2
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, Option.some.injEq] at h2
        have hsum : x + (x + (combinedShift u w k).getD 0) = d₁ := by
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hcomb]
          rfl
        exact hsum.symm.trans h2
      · simp [hki] at h2
    | parity j α hα =>
      dsimp only [f, Equiv.coe_fn_mk, localShift, vertexVal] at h2
      by_cases hjk : A j k ≠ 0
      · simp only [dite_eq_left_of_eq_true (eq_true hjk), Option.some.injEq] at h2
        have hsum : α ⟨k, hjk⟩ + (α ⟨k, hjk⟩ + δClause j ⟨k, hjk⟩) = d₁ := by
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hδAgree j ⟨k, hjk⟩ d₁ hcomb]
        exact hsum.symm.trans h2
      · simp [hjk] at h2
    | segHub _ | clsHub _ | tailMid | tailLeaf =>
      dsimp only [f, localShift, vertexVal] at h2
      cases h2
  refine ⟨f, fun v => ?_⟩
  have hupd : ∀ t : Fin 2, PairRel (Function.update u t v) (Function.update w t (f v)) := by
    intro t
    refine ⟨fun t' => ?_, fun k d₀ d₁ h0 h1 => ?_⟩
    · by_cases htt' : t' = t
      · subst htt'; simp [hfiber]
      · simp [htt', hR.1 t']
    · rcases fin2_eq_zero_or_one t with rfl | rfl
      · have hu0 : Function.update u 0 v 0 = v := rfl
        have hw0 : Function.update w 0 (f v) 0 = f v := rfl
        have hu1 : Function.update u 0 v 1 = u 1 := rfl
        have hw1 : Function.update w 0 (f v) 1 = w 1 := rfl
        rw [hu0, hw0] at h0
        rw [hu1, hw1] at h1
        exact (hcompat v 1 k d₁ d₀ h1 h0).symm
      · have hu0 : Function.update u 1 v 0 = u 0 := rfl
        have hw0 : Function.update w 1 (f v) 0 = w 0 := rfl
        have hu1 : Function.update u 1 v 1 = v := rfl
        have hw1 : Function.update w 1 (f v) 1 = f v := rfl
        rw [hu0, hw0] at h0
        rw [hu1, hw1] at h1
        exact hcompat v 0 k d₀ d₁ h0 h1
  refine ⟨?_, hupd⟩
  rw [tupleAtom_eq_iff]
  intro i j
  have hat0 := tupleAtom_eq_iff.1 (pairRel_tupleAtom hR)
  have hatU0 := tupleAtom_eq_iff.1 (pairRel_tupleAtom (hupd 0))
  have hatU1 := tupleAtom_eq_iff.1 (pairRel_tupleAtom (hupd 1))
  have hsnocu0 : (Fin.snoc u v : Fin 3 → _) 0 = u 0 := by simp [Fin.snoc]
  have hsnocu1 : (Fin.snoc u v : Fin 3 → _) 1 = u 1 := by simp [Fin.snoc]
  have hsnocu2 : (Fin.snoc u v : Fin 3 → _) 2 = v := by simp [Fin.snoc]
  have hsnocw0 : (Fin.snoc w (f v) : Fin 3 → _) 0 = w 0 := by simp [Fin.snoc]
  have hsnocw1 : (Fin.snoc w (f v) : Fin 3 → _) 1 = w 1 := by simp [Fin.snoc]
  have hsnocw2 : (Fin.snoc w (f v) : Fin 3 → _) 2 = f v := by simp [Fin.snoc]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl
  · rw [hsnocu0, hsnocw0]; exact hat0 0 0
  · rw [hsnocu0, hsnocu1, hsnocw0, hsnocw1]; exact hat0 0 1
  · rw [hsnocu0, hsnocu2, hsnocw0, hsnocw2]; exact hatU1 0 1
  · rw [hsnocu1, hsnocu0, hsnocw1, hsnocw0]; exact hat0 1 0
  · rw [hsnocu1, hsnocw1]; exact hat0 1 1
  · rw [hsnocu1, hsnocu2, hsnocw1, hsnocw2]; exact hatU0 1 0
  · rw [hsnocu2, hsnocu0, hsnocw2, hsnocw0]; exact hatU1 1 0
  · rw [hsnocu2, hsnocu1, hsnocw2, hsnocw1]; exact hatU0 0 1
  · rw [hsnocu2, hsnocw2]; exact hatU0 0 0

private theorem wlColoring_eq_of_pairRel {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hlin : IsLinearThreeUniform A) {b₁ b₂ : Fin m → ZMod 2} :
    ∀ (r : ℕ) (u : Fin 2 → MultipedeVertex m s A b₁) (w : Fin 2 → MultipedeVertex m s A b₂),
      PairRel u w →
      (multipedeGraph A b₁).wlColoring r u = (multipedeGraph A b₂).wlColoring r w
  | 0, _, _, hR => by rw [wlColoring_zero, wlColoring_zero]; exact pairRel_tupleAtom hR
  | r + 1, u, w, hR => by
    rw [wlColoring_succ_eq_iff]
    refine ⟨wlColoring_eq_of_pairRel A hlin r u w hR, ?_⟩
    obtain ⟨f, hf⟩ := exists_bijection_pairRel A hlin hR
    rw [← Equiv.exists_apply_eq_iff_map_univ_eq]
    refine ⟨f, fun v => ?_⟩
    rw [wlStepProfile_eq_iff]
    exact ⟨(hf v).1.symm, fun t => (wlColoring_eq_of_pairRel A hlin r _ _ ((hf v).2 t)).symm⟩

/-- **Single-graph `2`-WL foot-pair collapse under linear `3`-uniformity:** for every segment `i`
and every round `r`, `foot i 0` and `foot i 1` receive identical `2`-WL colors inside
`multipedeGraph A b`, even when `A` is injective and `|Aut(multipedeGraph A b)| = 1`. -/
theorem wlColoring_two_feet_eq_of_isLinearThreeUniform {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hlin : IsLinearThreeUniform A)
    (b : Fin m → ZMod 2) (i : Fin s) (r : ℕ) :
    (multipedeGraph A b).wlColoring r (![MultipedeVertex.foot i 0, MultipedeVertex.foot i 0]) =
      (multipedeGraph A b).wlColoring r
        (![MultipedeVertex.foot i 1, MultipedeVertex.foot i 1]) := by
  refine wlColoring_eq_of_pairRel A hlin r _ _ ⟨fun t => by fin_cases t <;> rfl, ?_⟩
  intro k d₀ d₁ h0 h1
  exact Option.some.inj (h0.symm.trans h1)

/-- **Two-graph `2`-WL histogram indistinguishability:** for every linear `3`-uniform `A`, any
two twists `b₁, b₂` produce identical `2`-WL histograms in every round `r`, even when
`b₁ - b₂ ∉ im(A)` so the graphs are non-isomorphic. -/
theorem wlHistogram_two_multipedeGraph_eq {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hlin : IsLinearThreeUniform A)
    (b₁ b₂ : Fin m → ZMod 2) (r : ℕ) :
    (multipedeGraph A b₁).wlHistogram 2 r = (multipedeGraph A b₂).wlHistogram 2 r := by
  have hBaseRel : PairRel (A := A) (b₁ := b₁) (b₂ := b₂)
      (![MultipedeVertex.tailLeaf, MultipedeVertex.tailLeaf])
      (![MultipedeVertex.tailLeaf, MultipedeVertex.tailLeaf]) :=
    ⟨fun t => by fin_cases t <;> rfl, fun k d₀ d₁ h0 _ => by simp [localShift, vertexVal] at h0⟩
  obtain ⟨g, hg⟩ := exists_bijection_pairRel A hlin hBaseRel
  have hPair : ∀ v₁ : MultipedeVertex m s A b₁,
      PairRel (![v₁, v₁]) (![g v₁, g v₁]) := by
    intro v₁
    have h1 := (hg v₁).2 0
    refine ⟨fun t => ?_, fun k d₀ d₁ h0 h1 => Option.some.inj (h0.symm.trans h1)⟩
    have hf := h1.1 0
    simp only [Function.update_self] at hf
    fin_cases t <;> exact hf
  let f2 : (v₁ : MultipedeVertex m s A b₁) →
      MultipedeVertex m s A b₁ ≃ MultipedeVertex m s A b₂ :=
    fun v₁ => Classical.choose (exists_bijection_pairRel A hlin (hPair v₁))
  have hf2 : ∀ v₁ v₂,
      PairRel (Function.update (![v₁, v₁]) 1 v₂) (Function.update (![g v₁, g v₁]) 1 (f2 v₁ v₂)) :=
    fun v₁ v₂ => (Classical.choose_spec (exists_bijection_pairRel A hlin (hPair v₁)) v₂).2 1
  let Φ : (Fin 2 → MultipedeVertex m s A b₁) ≃ (Fin 2 → MultipedeVertex m s A b₂) :=
    { toFun := fun p => ![g (p 0), f2 (p 0) (p 1)]
      invFun := fun q => ![g.symm (q 0), (f2 (g.symm (q 0))).symm (q 1)]
      left_inv := fun p => by
        funext t
        fin_cases t <;> simp
      right_inv := fun q => by
        funext t
        fin_cases t <;> simp }
  rw [wlHistogram_eq, wlHistogram_eq, ← Equiv.exists_apply_eq_iff_map_univ_eq]
  refine ⟨Φ, fun p => ?_⟩
  have hrel : PairRel p (Φ p) := by
    have hspec := hf2 (p 0) (p 1)
    have hp1 : Function.update (![p 0, p 0]) 1 (p 1) = p := by
      funext t; fin_cases t <;> rfl
    have hp2 : Function.update (![g (p 0), g (p 0)]) 1 (f2 (p 0) (p 1)) = Φ p := by
      funext t; fin_cases t <;> rfl
    rw [hp1, hp2] at hspec
    exact hspec
  exact (wlColoring_eq_of_pairRel A hlin r p (Φ p) hrel).symm

/-! ### Concrete 89-vertex strictly rigid `STS(9)` (`AG(2, 3)`) witness -/

/-- The `12 × 9` incidence matrix of the affine plane `AG(2, 3)` (`STS(9)`): `12` lines of size
`3` on `9` points over `ZMod 2`, forming a full-column-rank linear `3`-uniform hypergraph. -/
@[expose] def sts9Matrix : Matrix (Fin 12) (Fin 9) (ZMod 2) :=
  Matrix.of fun j i =>
    match j.val with
    | 0 => if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 then 1 else 0
    | 1 => if i.val = 3 ∨ i.val = 4 ∨ i.val = 5 then 1 else 0
    | 2 => if i.val = 6 ∨ i.val = 7 ∨ i.val = 8 then 1 else 0
    | 3 => if i.val = 0 ∨ i.val = 3 ∨ i.val = 6 then 1 else 0
    | 4 => if i.val = 1 ∨ i.val = 4 ∨ i.val = 7 then 1 else 0
    | 5 => if i.val = 2 ∨ i.val = 5 ∨ i.val = 8 then 1 else 0
    | 6 => if i.val = 0 ∨ i.val = 4 ∨ i.val = 8 then 1 else 0
    | 7 => if i.val = 1 ∨ i.val = 5 ∨ i.val = 6 then 1 else 0
    | 8 => if i.val = 2 ∨ i.val = 3 ∨ i.val = 7 then 1 else 0
    | 9 => if i.val = 0 ∨ i.val = 5 ∨ i.val = 7 then 1 else 0
    | 10 => if i.val = 1 ∨ i.val = 3 ∨ i.val = 8 then 1 else 0
    | _ => if i.val = 2 ∨ i.val = 4 ∨ i.val = 6 then 1 else 0

/-- `sts9Matrix` is linear `3`-uniform (`12` triples on `9` points). -/
theorem isLinearThreeUniform_sts9Matrix : IsLinearThreeUniform sts9Matrix := by
  constructor
  · intro j
    fin_cases j <;> decide
  · intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide

/-- `sts9Matrix` has full column rank `9` over `ZMod 2` (`ker = {0}`). -/
theorem injective_mulVecLin_sts9Matrix : Function.Injective sts9Matrix.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro γ hγ
  have hrows : ∀ j : Fin 12, sts9Matrix.mulVec γ j = 0 := fun j => congrFun hγ j
  have hsum : ∀ i : Fin 9, γ i = 0 := by
    intro i
    have h012 : (∑ j ∈ ({0, 1, 2} : Finset (Fin 12)), sts9Matrix.mulVec γ j) =
        ∑ k : Fin 9, γ k := by
      have hswap : (∑ j ∈ ({0, 1, 2} : Finset (Fin 12)), sts9Matrix.mulVec γ j) =
          ∑ k : Fin 9, (∑ j ∈ ({0, 1, 2} : Finset (Fin 12)), sts9Matrix j k) * γ k := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hswap]
      have hone : ∀ k : Fin 9,
          (∑ j ∈ ({0, 1, 2} : Finset (Fin 12)), sts9Matrix j k) = 1 := by
        intro k; fin_cases k <;> decide
      simp [hone]
    have htot : ∑ k : Fin 9, γ k = 0 := by
      rw [← h012]
      simp [hrows]
    have hlines : (∑ j : Fin 12, sts9Matrix j i * sts9Matrix.mulVec γ j) = 0 := by
      simp [hrows]
    have hcoeff : ∀ k : Fin 9, (∑ j : Fin 12, sts9Matrix j i * sts9Matrix j k) =
        if k = i then 0 else 1 := by
      intro k
      fin_cases i <;> fin_cases k <;> decide
    have hswap : (∑ j : Fin 12, sts9Matrix j i * sts9Matrix.mulVec γ j) =
        ∑ k : Fin 9, (∑ j : Fin 12, sts9Matrix j i * sts9Matrix j k) * γ k := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hswap] at hlines
    simp_rw [hcoeff] at hlines
    have hsub : (∑ k : Fin 9, (if k = i then (0 : ZMod 2) else 1) * γ k) =
        (∑ k : Fin 9, γ k) + γ i := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne γ i]
      simp only [↓reduceIte, zero_mul, zero_add]
      have hrest : (∑ k : {k : Fin 9 // k ≠ i}, (if k.val = i then (0 : ZMod 2) else 1) * γ k.val) =
          ∑ k : {k : Fin 9 // k ≠ i}, γ k.val :=
        Fintype.sum_congr _ _ fun k => by simp [k.property]
      rw [hrest, add_comm (γ i), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hsub, htot, zero_add] at hlines
    exact hlines
  exact funext hsum

/-- `Pi.single 0 1` lies outside the column space of `sts9Matrix`, witnessed by the parity relation
`(row 0 + row 1 + row 2) + (row 3 + row 4 + row 5) = 0`. -/
theorem single_zero_notMem_range_sts9Matrix :
    (Pi.single (0 : Fin 12) (1 : ZMod 2)) ∉ LinearMap.range sts9Matrix.mulVecLin := by
  rintro ⟨γ, hγ⟩
  have hsum : (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), sts9Matrix.mulVec γ j) = 0 := by
    have hswap : (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), sts9Matrix.mulVec γ j) =
        ∑ k : Fin 9, (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), sts9Matrix j k) * γ k := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hswap]
    have hzero : ∀ k : Fin 9,
        (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), sts9Matrix j k) = 0 := by
      intro k; fin_cases k <;> decide
    simp [hzero]
  have h1 : (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)),
      (Pi.single (0 : Fin 12) (1 : ZMod 2) : Fin 12 → ZMod 2) j) = 1 := by
    decide
  rw [Matrix.mulVecLin_apply] at hγ
  rw [hγ] at hsum
  exact zero_ne_one (hsum.symm.trans h1)

/-- **Concrete 89-vertex rigid multipede obstruction bundle:** `G₀ = multipedeGraph sts9Matrix 0`
and `G₁ = multipedeGraph sts9Matrix (Pi.single 0 1)` each have `89` vertices, trivial automorphism
group (`|Aut| = 1`), are non-isomorphic (`G₀ ≄g G₁`), admit an exact rational doubly-stochastic
fractional isomorphism (`IsFractionalIso`), have identical `2`-WL histograms in every round, and
exhibit single-graph `2`-WL foot-pair collapse on every segment despite strict rigidity. -/
theorem sts9_multipede_obstruction :
    Fintype.card (MultipedeVertex 12 9 sts9Matrix 0) = 89 ∧
    Subsingleton (multipedeGraph sts9Matrix 0 ≃g multipedeGraph sts9Matrix 0) ∧
    Subsingleton (multipedeGraph sts9Matrix (Pi.single 0 1) ≃g
      multipedeGraph sts9Matrix (Pi.single 0 1)) ∧
    IsEmpty (multipedeGraph sts9Matrix 0 ≃g multipedeGraph sts9Matrix (Pi.single 0 1)) ∧
    IsFractionalIso (multipedeGraph sts9Matrix 0)
      (multipedeGraph sts9Matrix (Pi.single 0 1))
      (multipedeFractionalIsoMatrix sts9Matrix 0 (Pi.single 0 1)) ∧
    (∀ r : ℕ, (multipedeGraph sts9Matrix 0).wlHistogram 2 r =
      (multipedeGraph sts9Matrix (Pi.single 0 1)).wlHistogram 2 r) ∧
    (∀ (i : Fin 9) (r : ℕ),
      (multipedeGraph sts9Matrix 0).wlColoring r
        (![MultipedeVertex.foot i 0, MultipedeVertex.foot i 0]) =
      (multipedeGraph sts9Matrix 0).wlColoring r
        (![MultipedeVertex.foot i 1, MultipedeVertex.foot i 1])) := by
  have hlin := isLinearThreeUniform_sts9Matrix
  have hrow : ∀ j : Fin 12, 2 ≤ (Finset.univ.filter fun i : Fin 9 => sts9Matrix j i ≠ 0).card :=
    fun j => by rw [hlin.1 j]; decide
  have hinj := injective_mulVecLin_sts9Matrix
  refine ⟨by rw [card_multipedeVertex_of_isThreeUniform sts9Matrix hlin.1 0],
    subsingleton_aut_multipedeGraph_of_injective sts9Matrix (by decide) hrow hinj 0,
    subsingleton_aut_multipedeGraph_of_injective sts9Matrix (by decide) hrow hinj _,
    ?_,
    isFractionalIso_multipedeFractionalIsoMatrix sts9Matrix hrow 0 (Pi.single 0 1),
    wlHistogram_two_multipedeGraph_eq sts9Matrix hlin 0 (Pi.single 0 1),
    wlColoring_two_feet_eq_of_isLinearThreeUniform sts9Matrix hlin 0⟩
  rw [← not_nonempty_iff, nonempty_iso_multipedeGraph_iff_sub_mem_range sts9Matrix (by decide) hrow]
  simpa [CharTwo.neg_eq] using single_zero_notMem_range_sts9Matrix

/-! ## Twin-affine coset Graph Isomorphism solver -/

/-- Stable 1-WL color class of vertex `u` in a finite simple graph `G`. -/
@[expose] def wl1Class {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v =>
    G.stableColoring (fun _ => ()) v = G.stableColoring (fun _ => ()) u

/-- `u` belongs to a 2-vertex `K₂` twin-pair color class under stable 1-WL. -/
@[expose] def IsWL1Twin {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  (wl1Class G u).card = 2 ∧ ∃ v ∈ wl1Class G u, G.Adj u v

/-- `u` belongs to a multi-vertex non-twin gadget color class under stable 1-WL. -/
@[expose] def IsWL1Gadget {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  2 ≤ (wl1Class G u).card ∧ ¬ IsWL1Twin G u

/-- Structural predicate characterizing finite simple graphs whose stable 1-WL color classes
decompose into singletons, `K₂` twin pairs, and independent `𝔽₂`-affine-flat parity gadgets. -/
structure IsTwinAffineResolved {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  /-- No edges occur within or between non-twin multi-vertex gadget classes. -/
  gadget_indep : ∀ u v, IsWL1Gadget G u → IsWL1Gadget G v → ¬ G.Adj u v
  /-- Any edge between twin vertices stays inside a single 2-element twin pair. -/
  twin_adj_same_class : ∀ u v, IsWL1Twin G u → IsWL1Twin G v → G.Adj u v →
    G.stableColoring (fun _ => ()) u = G.stableColoring (fun _ => ()) v
  /-- Vertices of each gadget class are uniquely addressed by their active twin incidences. -/
  gadget_twin_inj : ∀ u₁ u₂, IsWL1Gadget G u₁ →
    G.stableColoring (fun _ => ()) u₂ = G.stableColoring (fun _ => ()) u₁ →
    (∀ t, IsWL1Twin G t → (wl1Class G t ∩ G.neighborFinset u₁).card = 1 →
      (G.Adj u₁ t ↔ G.Adj u₂ t)) → u₁ = u₂
  /-- Active twin incidences of each gadget class are closed under `x ⊕ y ⊕ z` over `𝔽₂`. -/
  gadget_affine_closed : ∀ u₁ u₂ u₃, IsWL1Gadget G u₁ →
    G.stableColoring (fun _ => ()) u₂ = G.stableColoring (fun _ => ()) u₁ →
    G.stableColoring (fun _ => ()) u₃ = G.stableColoring (fun _ => ()) u₁ →
    ∃ u₄, G.stableColoring (fun _ => ()) u₄ = G.stableColoring (fun _ => ()) u₁ ∧
      ∀ t, IsWL1Twin G t → (wl1Class G t ∩ G.neighborFinset u₁).card = 1 →
        decide (G.Adj u₄ t) =
          (decide (G.Adj u₁ t) ^^ decide (G.Adj u₂ t) ^^ decide (G.Adj u₃ t))

/-- A `GraphIsomorphismInstance` is twin-affine resolved when the induced simple graph of its
first input graph satisfies `IsTwinAffineResolved`. -/
@[expose] def TwinAffineResolvedGI (x : Cslib.Complexity.GraphIsomorphismInstance) : Prop :=
  IsTwinAffineResolved x.first.induced

section TwinAffineIsoTransport

private theorem isWL1Twin_of_stableColoring_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hcol : G.stableColoring (fun _ => ()) u = G.stableColoring (fun _ => ()) v) :
    IsWL1Twin G u ↔ IsWL1Twin G v := by
  classical
  have hcls : wl1Class G u = wl1Class G v := by ext y; simp [wl1Class, hcol]
  have heq := isEquitable_iff_card_filter.1
    (G.isEquitable_stableColoring (χ₀ := fun _ => ())) hcol (G.stableColoring (fun _ => ()) u)
  have hex : ∀ x : V, (∃ y ∈ wl1Class G u, G.Adj x y) ↔
      0 < ((G.neighborFinset x).filter fun y =>
        G.stableColoring (fun _ => ()) y = G.stableColoring (fun _ => ()) u).card := by
    intro x
    rw [Finset.card_pos]
    refine ⟨fun ⟨y, hy, hadj⟩ => ⟨y, Finset.mem_filter.2
        ⟨(G.mem_neighborFinset x y).2 hadj, (Finset.mem_filter.1 hy).2⟩⟩,
      fun ⟨y, hy⟩ => ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩,
        (G.mem_neighborFinset x y).1 (Finset.mem_filter.1 hy).1⟩⟩
  simp only [IsWL1Twin, ← hcls, hex u, hex v, heq]

private theorem isWL1Gadget_of_stableColoring_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hcol : G.stableColoring (fun _ => ()) u = G.stableColoring (fun _ => ()) v) :
    IsWL1Gadget G u ↔ IsWL1Gadget G v := by
  have hcls : wl1Class G u = wl1Class G v := by ext y; simp [wl1Class, hcol]
  simp only [IsWL1Gadget, hcls, isWL1Twin_of_stableColoring_eq hcol]

private theorem iso_stableColoring_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u v : V) :
    H.stableColoring (fun _ => ()) (e u) = H.stableColoring (fun _ => ()) (e v) ↔
      G.stableColoring (fun _ => ()) u = G.stableColoring (fun _ => ()) v := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  rw [stableColoring_eq, stableColoring_eq, hcard]
  rw [e.refinementColoring_apply (fun _ => rfl) (Fintype.card V) u,
    e.refinementColoring_apply (fun _ => rfl) (Fintype.card V) v]

private theorem wl1Class_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u : V) :
    wl1Class H (e u) = (wl1Class G u).map e.toEquiv.toEmbedding := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  erw [e.toEquiv.symm_apply_apply]
  exact iso_stableColoring_eq_iff e v u

private theorem isWL1Twin_map_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u : V) :
    IsWL1Twin H (e u) ↔ IsWL1Twin G u := by
  simp only [IsWL1Twin, wl1Class_map_iso e u, Finset.card_map]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨w, hw, hadj⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
    exact ⟨v, hv, e.map_adj_iff.1 hadj⟩
  · rintro ⟨v, hv, hadj⟩
    exact ⟨e v, Finset.mem_map.2 ⟨v, hv, rfl⟩, e.map_adj_iff.2 hadj⟩

private theorem isWL1Gadget_map_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u : V) :
    IsWL1Gadget H (e u) ↔ IsWL1Gadget G u := by
  simp only [IsWL1Gadget, wl1Class_map_iso e u, Finset.card_map, isWL1Twin_map_iff e u]

/-- `IsTwinAffineResolved` is invariant under graph isomorphism. -/
theorem isTwinAffineResolved_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (hG : IsTwinAffineResolved G) : IsTwinAffineResolved H where
  gadget_indep w₁ w₂ hw₁ hw₂ hadj := by
    obtain ⟨u₁, rfl⟩ := e.surjective w₁
    obtain ⟨u₂, rfl⟩ := e.surjective w₂
    exact hG.gadget_indep u₁ u₂ ((isWL1Gadget_map_iff e u₁).1 hw₁)
      ((isWL1Gadget_map_iff e u₂).1 hw₂) (e.map_adj_iff.1 hadj)
  twin_adj_same_class w₁ w₂ hw₁ hw₂ hadj := by
    obtain ⟨u₁, rfl⟩ := e.surjective w₁
    obtain ⟨u₂, rfl⟩ := e.surjective w₂
    exact (iso_stableColoring_eq_iff e u₁ u₂).2
      (hG.twin_adj_same_class u₁ u₂ ((isWL1Twin_map_iff e u₁).1 hw₁)
        ((isWL1Twin_map_iff e u₂).1 hw₂) (e.map_adj_iff.1 hadj))
  gadget_twin_inj w₁ w₂ hw₁ hcol hinc := by
    obtain ⟨u₁, rfl⟩ := e.surjective w₁
    obtain ⟨u₂, rfl⟩ := e.surjective w₂
    congr 1
    refine hG.gadget_twin_inj u₁ u₂ ((isWL1Gadget_map_iff e u₁).1 hw₁)
      ((iso_stableColoring_eq_iff e u₂ u₁).1 hcol) fun t ht hcard => ?_
    have hmap : wl1Class H (e t) ∩ H.neighborFinset (e u₁) =
        (wl1Class G t ∩ G.neighborFinset u₁).map e.toEquiv.toEmbedding := by
      rw [wl1Class_map_iso e t, e.neighborFinset_apply u₁, Finset.map_inter]
    have hcardH : (wl1Class H (e t) ∩ H.neighborFinset (e u₁)).card = 1 := by
      rw [hmap, Finset.card_map]; exact hcard
    have := hinc (e t) ((isWL1Twin_map_iff e t).2 ht) hcardH
    rwa [e.map_adj_iff, e.map_adj_iff] at this
  gadget_affine_closed w₁ w₂ w₃ hw₁ hcol₂ hcol₃ := by
    obtain ⟨u₁, rfl⟩ := e.surjective w₁
    obtain ⟨u₂, rfl⟩ := e.surjective w₂
    obtain ⟨u₃, rfl⟩ := e.surjective w₃
    obtain ⟨u₄, hcol₄, hxor⟩ := hG.gadget_affine_closed u₁ u₂ u₃
      ((isWL1Gadget_map_iff e u₁).1 hw₁)
      ((iso_stableColoring_eq_iff e u₂ u₁).1 hcol₂)
      ((iso_stableColoring_eq_iff e u₃ u₁).1 hcol₃)
    refine ⟨e u₄, (iso_stableColoring_eq_iff e u₄ u₁).2 hcol₄, fun wt hwt hcard => ?_⟩
    obtain ⟨t, rfl⟩ := e.surjective wt
    have hmap : wl1Class H (e t) ∩ H.neighborFinset (e u₁) =
        (wl1Class G t ∩ G.neighborFinset u₁).map e.toEquiv.toEmbedding := by
      rw [wl1Class_map_iso e t, e.neighborFinset_apply u₁, Finset.map_inter]
    rw [hmap, Finset.card_map] at hcard
    have hxt := hxor t ((isWL1Twin_map_iff e t).1 hwt) hcard
    simp only [e.map_adj_iff]
    exact hxt

end TwinAffineIsoTransport

/-! ### Every spine-anchored multipede is twin-affine resolved -/

private theorem isEquitable_multipede_vertexFiber {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) :
    (multipedeGraph A b).IsEquitable (vertexFiber (A := A) (b := b)) := by
  rw [isEquitable_iff_card_filter]
  intro u w huw f
  have hcount : ∀ z : MultipedeVertex m s A b,
      (((multipedeGraph A b).neighborFinset z).filter (vertexFiber · = f)).card =
        ∑ y : MultipedeVertex m s A b,
          if (multipedeGraph A b).Adj z y ∧ vertexFiber y = f then 1 else 0 := by
    intro z
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine congrArg (fun S => ∑ _ ∈ S, 1) ?_
    ext y
    simp [mem_neighborFinset]
  rw [hcount u, hcount w, sum_multipedeVertex, sum_multipedeVertex]
  cases u <;> cases w <;> simp only [vertexFiber] at huw <;> cases huw
  · rename_i i x₁ x₂
    cases f with
    | foot i' =>
      simp only [vertexFiber, reduceCtorEq, and_false, ↓reduceIte, Finset.sum_const_zero,
        add_zero, multipedeGraph_adj_foot_foot, MultipedeFiber.foot.injEq]
      rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne.symm])
        (fun h => absurd (mem_univ _) h)]
      by_cases hi : i = i'
      · subst hi
        simp only [true_and, and_true]
        rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one x₂ with rfl | rfl <;> decide
      · simp [hi]
    | parity j =>
      simp only [vertexFiber, reduceCtorEq, and_false, ↓reduceIte, Finset.sum_const_zero,
        add_zero, zero_add, MultipedeFiber.parity.injEq]
      rw [Finset.sum_eq_single j (fun j' _ hne => by simp [hne])
        (fun h => absurd (mem_univ _) h)]
      rw [Finset.sum_eq_single j (fun j' _ hne => by simp [hne])
        (fun h => absurd (mem_univ _) h)]
      simp only [and_true]
      by_cases hi : A j i ≠ 0
      · apply Nat.cast_injective (R := ℚ)
        push_cast
        have hsym : ∀ (x : ZMod 2) (α : ParityAssign A b j),
            (if (multipedeGraph A b).Adj (.foot i x) (.parity j α.val α.property)
              then (1 : ℚ) else 0) =
            (if (multipedeGraph A b).Adj (.parity j α.val α.property) (.foot i x)
              then (1 : ℚ) else 0) :=
          fun _ _ => ite_congr (propext ((multipedeGraph A b).adj_comm _ _))
            (fun _ => rfl) (fun _ => rfl)
        simp_rw [hsym]
        change (∑ α : {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j},
            if (multipedeGraph A b).Adj (.parity j α.val α.property) (.foot i x₁)
              then (1 : ℚ) else 0) =
          (∑ α : {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j},
            if (multipedeGraph A b).Adj (.parity j α.val α.property) (.foot i x₂)
              then (1 : ℚ) else 0)
        rw [card_parity_adj_foot A hrow b j i hi x₁, card_parity_adj_foot A hrow b j i hi x₂]
      · simp [multipedeGraph_adj_foot_parity, hi]
    | segHub i' =>
      simp only [vertexFiber, reduceCtorEq, and_false, ↓reduceIte, Finset.sum_const_zero,
        add_zero, zero_add, multipedeGraph_adj_foot_segHub, MultipedeFiber.segHub.injEq]
    | clsHub _ | tailMid | tailLeaf =>
      simp [vertexFiber]
  · rename_i j α₁ hα₁ α₂ hα₂
    cases f with
    | foot i =>
      simp only [vertexFiber, reduceCtorEq, and_false, ↓reduceIte, Finset.sum_const_zero,
        add_zero, multipedeGraph_adj_parity_foot, MultipedeFiber.foot.injEq]
      rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne])
        (fun h => absurd (mem_univ _) h)]
      rw [Finset.sum_eq_single i (fun k _ hne => by simp [hne])
        (fun h => absurd (mem_univ _) h)]
      simp only [and_true]
      by_cases hi : A j i ≠ 0
      · have h0 : ∀ α : {k : Fin s // A j k ≠ 0} → ZMod 2,
            ((∃ hi' : A j i ≠ 0, α ⟨i, hi'⟩ = 0) ↔ α ⟨i, hi⟩ = 0) ∧
            ((∃ hi' : A j i ≠ 0, α ⟨i, hi'⟩ = 1) ↔ α ⟨i, hi⟩ = 1) :=
          fun _ => ⟨⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩, ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩⟩
        simp only [(h0 α₁).1, (h0 α₁).2, (h0 α₂).1, (h0 α₂).2]
        rcases zmod2_eq_zero_or_one (α₁ ⟨i, hi⟩) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (α₂ ⟨i, hi⟩) with h2 | h2 <;>
          simp [h1, h2]
      · simp [hi]
    | clsHub j' =>
      simp only [vertexFiber, reduceCtorEq, and_false, ↓reduceIte, Finset.sum_const_zero,
        add_zero, zero_add, multipedeGraph_adj_parity_clsHub, MultipedeFiber.clsHub.injEq]
    | parity _ | segHub _ | tailMid | tailLeaf =>
      simp [vertexFiber]
  all_goals rfl

private theorem multipedeGraph_stableColoring_eq_iff {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u w : MultipedeVertex m s A b) :
    (multipedeGraph A b).stableColoring (fun _ => ()) u =
      (multipedeGraph A b).stableColoring (fun _ => ()) w ↔
      vertexFiber u = vertexFiber w := by
  let G := multipedeGraph A b
  let χ := G.stableColoring (fun _ => ())
  have hker_le : ∀ x y : MultipedeVertex m s A b, vertexFiber x = vertexFiber y → χ x = χ y :=
    fun x y hxy => (isEquitable_multipede_vertexFiber A hrow b).ker_le_ker_stableColoring
      (fun _ _ _ => rfl) hxy
  refine ⟨fun huw => ?_, hker_le u w⟩
  have hEq : G.IsEquitable χ := isEquitable_stableColoring
  have hcnt : ∀ {x y : MultipedeVertex m s A b}, χ x = χ y → ∀ c,
      ((G.neighborFinset x).filter (χ · = c)).card =
        ((G.neighborFinset y).filter (χ · = c)).card :=
    fun hxy c => isEquitable_iff_card_filter.1 hEq hxy c
  have hpos_iff : ∀ (x : MultipedeVertex m s A b) c,
      0 < ((G.neighborFinset x).filter (χ · = c)).card ↔ ∃ y, G.Adj x y ∧ χ y = c := by
    intro x c
    rw [Finset.card_pos, Finset.Nonempty]
    simp [mem_neighborFinset]
  have hdeg_eq : ∀ {x y : MultipedeVertex m s A b}, χ x = χ y →
      (G.neighborFinset x).card = (G.neighborFinset y).card := by
    intro x y hxy
    have hm := congrArg Multiset.card (isEquitable_iff.1 hEq hxy)
    simpa only [Multiset.card_map, Finset.card_val] using hm
  have htailLeaf : ∀ v : MultipedeVertex m s A b, χ v = χ .tailLeaf ↔ v = .tailLeaf := by
    intro v
    refine ⟨fun hv => ?_, fun hv => by rw [hv]⟩
    by_contra hne
    obtain ⟨z₁, z₂, hz12, hadj1, hadj2⟩ :=
      multipede_exists_two_neighbors_of_ne_tailLeaf A hs hrow b hne
    have h2 : 2 ≤ (G.neighborFinset v).card := by
      have hsub : ({z₁, z₂} : Finset (MultipedeVertex m s A b)) ⊆ G.neighborFinset v := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · simpa [mem_neighborFinset] using hadj1
        · rw [Finset.mem_singleton.1 hz']
          simpa [mem_neighborFinset] using hadj2
      exact (by simp [Finset.card_pair hz12] : 2 = ({z₁, z₂} : Finset _).card).le.trans
        (Finset.card_le_card hsub)
    have h1 : (G.neighborFinset .tailLeaf).card = 1 := by
      have hset : G.neighborFinset .tailLeaf = {.tailMid} := by
        ext z
        cases z <;> simp [G, mem_neighborFinset]
      rw [hset, Finset.card_singleton]
    have := hdeg_eq hv
    omega
  have htailMid : ∀ v : MultipedeVertex m s A b, χ v = χ .tailMid ↔ v = .tailMid := by
    intro v
    refine ⟨fun hv => ?_, fun hv => by rw [hv]⟩
    have hpos : 0 < ((G.neighborFinset .tailMid).filter (χ · = χ .tailLeaf)).card :=
      (hpos_iff .tailMid (χ .tailLeaf)).2 ⟨.tailLeaf, trivial, rfl⟩
    rw [← hcnt hv] at hpos
    obtain ⟨y, hadj, hy⟩ := (hpos_iff v (χ .tailLeaf)).1 hpos
    rw [(htailLeaf y).1 hy] at hadj
    cases v <;> cases hadj; rfl
  have hseg : ∀ k (hk : k < s),
      (∀ v, χ v = χ (.segHub ⟨k, hk⟩) ↔ v = .segHub ⟨k, hk⟩) ∧
      (∀ v, χ v = χ (.foot ⟨k, hk⟩ 0) ↔ ∃ x, v = .foot ⟨k, hk⟩ x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hhub : ∀ v, χ v = χ (.segHub ⟨k, hk⟩) ↔ v = .segHub ⟨k, hk⟩ := by
        intro v
        refine ⟨fun hv => ?_, fun hv => by rw [hv]⟩
        cases k with
        | zero =>
          have hpos : 0 < ((G.neighborFinset (.segHub ⟨0, hk⟩)).filter
              (χ · = χ .tailMid)).card :=
            (hpos_iff _ _).2 ⟨.tailMid, rfl, rfl⟩
          rw [← hcnt hv] at hpos
          obtain ⟨y, hadj, hy⟩ := (hpos_iff v _).1 hpos
          rw [(htailMid y).1 hy] at hadj
          cases v with
          | tailLeaf =>
            have := (htailLeaf (.segHub ⟨0, hk⟩)).1 hv.symm
            cases this
          | segHub i' =>
            have hi0 : i'.val = 0 := hadj
            exact congrArg MultipedeVertex.segHub (Fin.ext hi0)
          | foot _ _ | parity _ _ _ | clsHub _ | tailMid => cases hadj
        | succ k' =>
          have hk' : k' < s := Nat.lt_of_succ_lt hk
          obtain ⟨ihHub, ihFoot⟩ := ih k' (Nat.lt_succ_self k') hk'
          have hpos : 0 < ((G.neighborFinset (.segHub ⟨k' + 1, hk⟩)).filter
              (χ · = χ (.segHub ⟨k', hk'⟩))).card :=
            (hpos_iff _ _).2 ⟨.segHub ⟨k', hk'⟩, Or.inr rfl, rfl⟩
          rw [← hcnt hv] at hpos
          obtain ⟨y, hadj, hy⟩ := (hpos_iff v _).1 hpos
          rw [ihHub y |>.1 hy] at hadj
          have hadj' : G.Adj (.segHub ⟨k', hk'⟩) v := hadj.symm
          cases v with
          | tailMid =>
            have := (htailMid (.segHub ⟨k' + 1, hk⟩)).1 hv.symm
            cases this
          | foot i' x =>
            have hi' : (⟨k', hk'⟩ : Fin s) = i' := hadj'
            subst hi'
            have hf : χ (.foot ⟨k', hk'⟩ x) = χ (.foot ⟨k', hk'⟩ 0) := hker_le _ _ rfl
            obtain ⟨_, hcontra⟩ := (ihFoot (.segHub ⟨k' + 1, hk⟩)).1 (hv.symm.trans hf)
            cases hcontra
          | clsHub j' =>
            have hcj : k' + 1 = s ∧ j'.val = 0 := hadj'
            omega
          | segHub i' =>
            exact congrArg MultipedeVertex.segHub (fin_succ_of_adj_chain hk hadj' fun t ht heq => by
              rcases heq with rfl
              have hprev : ∀ v, χ v = χ (.segHub i') ↔ v = .segHub i' := by
                simpa using (ih i'.val ht i'.isLt).1
              have h' := (hprev (.segHub ⟨k' + 1, hk⟩)).1 hv.symm
              injection h' with hfin'
              have hval := congrArg Fin.val hfin'; dsimp only at hval; omega)
          | tailLeaf | parity _ _ _ => cases hadj'
      refine ⟨hhub, fun v => ⟨fun hv => ?_, ?_⟩⟩
      · have hadj_sv : ∀ z, χ z = χ (.foot ⟨k, hk⟩ 0) → G.Adj (.segHub ⟨k, hk⟩) z := by
          intro z hz
          have hpos : 0 < ((G.neighborFinset (.foot ⟨k, hk⟩ 0)).filter
              (χ · = χ (.segHub ⟨k, hk⟩))).card :=
            (hpos_iff _ _).2 ⟨.segHub ⟨k, hk⟩, rfl, rfl⟩
          rw [← hcnt hz] at hpos
          obtain ⟨y, hadj, hy⟩ := (hpos_iff z _).1 hpos
          rw [(hhub y).1 hy] at hadj
          exact hadj.symm
        have hpos_f : 0 < ((G.neighborFinset (.foot ⟨k, hk⟩ 0)).filter
            (χ · = χ (.foot ⟨k, hk⟩ 0))).card :=
          (hpos_iff _ _).2 ⟨.foot ⟨k, hk⟩ 1, ⟨rfl, by decide⟩, hker_le _ _ rfl⟩
        rw [← hcnt hv] at hpos_f
        obtain ⟨y, hadj_vy, hy⟩ := (hpos_iff v _).1 hpos_f
        exact (multipede_commonNeighbor_segHub_iff ⟨k, hk⟩ (hadj_sv v hv)).1
          ⟨y, hadj_sv y hy, hadj_vy⟩
      · rintro ⟨x, rfl⟩
        exact hker_le _ _ rfl
  have hcls : ∀ k (hk : k < m),
      (∀ v, χ v = χ (.clsHub ⟨k, hk⟩) ↔ v = .clsHub ⟨k, hk⟩) ∧
      (∀ (p₀ : ParityAssign A b ⟨k, hk⟩) v,
        χ v = χ (.parity ⟨k, hk⟩ p₀.val p₀.property) ↔
          ∃ α hα, v = .parity ⟨k, hk⟩ α hα) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hhub : ∀ v, χ v = χ (.clsHub ⟨k, hk⟩) ↔ v = .clsHub ⟨k, hk⟩ := by
        intro v
        refine ⟨fun hv => ?_, fun hv => by rw [hv]⟩
        cases k with
        | zero =>
          let lastSeg : Fin s := ⟨s - 1, by omega⟩
          obtain ⟨hlastHub, hlastFoot⟩ := hseg (s - 1) (by omega)
          have hpos : 0 < ((G.neighborFinset (.clsHub ⟨0, hk⟩)).filter
              (χ · = χ (.segHub lastSeg))).card :=
            (hpos_iff _ _).2 ⟨.segHub lastSeg, ⟨by dsimp [lastSeg]; omega, rfl⟩, rfl⟩
          rw [← hcnt hv] at hpos
          obtain ⟨y, hadj, hy⟩ := (hpos_iff v _).1 hpos
          rw [(hlastHub y).1 hy] at hadj
          have hadj' : G.Adj (.segHub lastSeg) v := hadj.symm
          cases v with
          | clsHub j' =>
            have hj0 : lastSeg.val + 1 = s ∧ j'.val = 0 := hadj'
            exact congrArg MultipedeVertex.clsHub (Fin.ext hj0.2)
          | foot i' x =>
            have hi' : lastSeg = i' := hadj'
            subst hi'
            have hf : χ (.foot lastSeg x) = χ (.foot lastSeg 0) := hker_le _ _ rfl
            obtain ⟨_, hcontra⟩ := (hlastFoot (.clsHub ⟨0, hk⟩)).1 (hv.symm.trans hf)
            cases hcontra
          | tailMid =>
            have := (htailMid (.clsHub ⟨0, hk⟩)).1 hv.symm
            cases this
          | segHub i' =>
            have := ((hseg i'.val i'.isLt).1 (.clsHub ⟨0, hk⟩)).1 hv.symm
            cases this
          | tailLeaf | parity _ _ _ => cases hadj'
        | succ k' =>
          have hk' : k' < m := Nat.lt_of_succ_lt hk
          obtain ⟨ihHub, ihPar⟩ := ih k' (Nat.lt_succ_self k') hk'
          have hpos : 0 < ((G.neighborFinset (.clsHub ⟨k' + 1, hk⟩)).filter
              (χ · = χ (.clsHub ⟨k', hk'⟩))).card :=
            (hpos_iff _ _).2 ⟨.clsHub ⟨k', hk'⟩, Or.inr rfl, rfl⟩
          rw [← hcnt hv] at hpos
          obtain ⟨y, hadj, hy⟩ := (hpos_iff v _).1 hpos
          rw [(ihHub y).1 hy] at hadj
          have hadj' : G.Adj (.clsHub ⟨k', hk'⟩) v := hadj.symm
          cases v with
          | segHub i' =>
            have := ((hseg i'.val i'.isLt).1 (.clsHub ⟨k' + 1, hk⟩)).1 hv.symm
            cases this
          | parity j' α hα =>
            have hj' : (⟨k', hk'⟩ : Fin m) = j' := hadj'
            subst hj'
            obtain ⟨_, _, hcontra⟩ :=
              (ihPar ⟨α, hα⟩ (.clsHub ⟨k' + 1, hk⟩)).1 hv.symm
            cases hcontra
          | clsHub j' =>
            exact congrArg MultipedeVertex.clsHub (fin_succ_of_adj_chain hk hadj' fun t ht heq => by
              rcases heq with rfl
              have hprev : ∀ v, χ v = χ (.clsHub j') ↔ v = .clsHub j' := by
                simpa using (ih j'.val ht j'.isLt).1
              have h' := (hprev (.clsHub ⟨k' + 1, hk⟩)).1 hv.symm
              injection h' with hfin'
              have hval := congrArg Fin.val hfin'; dsimp only at hval; omega)
          | tailLeaf | tailMid | foot _ _ => cases hadj'
      refine ⟨hhub, fun p₀ v => ⟨fun hv => ?_, ?_⟩⟩
      · have hpos : 0 < ((G.neighborFinset (.parity ⟨k, hk⟩ p₀.val p₀.property)).filter
            (χ · = χ (.clsHub ⟨k, hk⟩))).card :=
          (hpos_iff _ _).2 ⟨.clsHub ⟨k, hk⟩, rfl, rfl⟩
        rw [← hcnt hv] at hpos
        obtain ⟨y, hadj, hy⟩ := (hpos_iff v _).1 hpos
        rw [(hhub y).1 hy] at hadj
        have hadj' : G.Adj (.clsHub ⟨k, hk⟩) v := hadj.symm
        obtain ⟨u₀⟩ := nonempty_row_support hrow ⟨k, hk⟩
        have hpos_foot : 0 < ((G.neighborFinset (.parity ⟨k, hk⟩ p₀.val p₀.property)).filter
            (χ · = χ (.foot u₀.val 0))).card :=
          (hpos_iff _ _).2 ⟨.foot u₀.val (p₀.val u₀), ⟨u₀.property, rfl⟩, hker_le _ _ rfl⟩
        rw [← hcnt hv] at hpos_foot
        obtain ⟨zf, hadj_vf, hzf⟩ := (hpos_iff v _).1 hpos_foot
        obtain ⟨xf, rfl⟩ := ((hseg u₀.val.val u₀.val.isLt).2 zf).1 hzf
        cases v with
        | parity j' α hα =>
          have hj' : (⟨k, hk⟩ : Fin m) = j' := hadj'
          subst hj'
          exact ⟨α, hα, rfl⟩
        | segHub i' =>
          have := ((hseg i'.val i'.isLt).1 (.parity ⟨k, hk⟩ p₀.val p₀.property)).1 hv.symm
          cases this
        | clsHub _ => cases hadj_vf
        | tailLeaf | tailMid | foot _ _ => cases hadj'
      · rintro ⟨α, hα, rfl⟩
        exact hker_le _ _ rfl
  cases u with
  | tailLeaf =>
    rw [(htailLeaf w).1 huw.symm]
  | tailMid =>
    rw [(htailMid w).1 huw.symm]
  | segHub i =>
    rw [((hseg i.val i.isLt).1 w).1 huw.symm]
  | clsHub j =>
    rw [((hcls j.val j.isLt).1 w).1 huw.symm]
  | foot i x =>
    have hw0 : χ w = χ (.foot i 0) := huw.symm.trans (hker_le _ _ rfl)
    obtain ⟨y, rfl⟩ := ((hseg i.val i.isLt).2 w).1 hw0
    rfl
  | parity j α hα =>
    obtain ⟨α', hα', rfl⟩ := ((hcls j.val j.isLt).2 ⟨α, hα⟩ w).1 huw.symm
    rfl

/-- **Every spine-anchored multipede is twin-affine resolved:** for every `A` with `0 < s` and
row weights `≥ 2` and every twist `b`, `multipedeGraph A b` satisfies `IsTwinAffineResolved`. -/
theorem isTwinAffineResolved_multipedeGraph {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) :
    IsTwinAffineResolved (multipedeGraph A b) := by
  let G := multipedeGraph A b
  have hcls_eq : ∀ u : MultipedeVertex m s A b,
      wl1Class G u = Finset.univ.filter (fun v => vertexFiber v = vertexFiber u) := by
    intro u
    ext v
    simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and]
    exact multipedeGraph_stableColoring_eq_iff A hs hrow b v u
  have hcard_foot : ∀ (i : Fin s) (x : ZMod 2), (wl1Class G (.foot i x)).card = 2 := by
    intro i x
    have hset : wl1Class G (.foot i x) = {.foot i 0, .foot i 1} := by
      ext v
      rw [hcls_eq, Finset.mem_filter]
      cases v with
      | foot i' y =>
        rcases zmod2_eq_zero_or_one y with rfl | rfl <;> simp [vertexFiber, eq_comm]
      | parity _ _ _ | segHub _ | clsHub _ | tailMid | tailLeaf =>
        simp [vertexFiber]
    rw [hset, Finset.card_pair (by intro h; injection h with _ h01; exact zero_ne_one h01)]
  have htwin_iff : ∀ u : MultipedeVertex m s A b,
      IsWL1Twin G u ↔ ∃ (i : Fin s) (x : ZMod 2), u = .foot i x := by
    intro u
    refine ⟨fun ⟨_, v, hv, hadj⟩ => ?_, ?_⟩
    · rw [hcls_eq, Finset.mem_filter] at hv
      cases u <;> cases v <;> simp only [vertexFiber] at hv <;> cases hv.2
      · exact ⟨_, _, rfl⟩
      · cases hadj
      · simp only [G, multipedeGraph, multipedeAdj] at hadj; omega
      · simp only [G, multipedeGraph, multipedeAdj] at hadj; omega
      · cases hadj
      · cases hadj
    · rintro ⟨i, x, rfl⟩
      refine ⟨hcard_foot i x, .foot i (x + 1), ?_, rfl, zmod2_ne_add_one x⟩
      rw [hcls_eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
  have hgadget_iff : ∀ u : MultipedeVertex m s A b,
      IsWL1Gadget G u ↔ ∃ j α hα, u = .parity j α hα := by
    have hnot_spine : ∀ {u : MultipedeVertex m s A b},
        (∀ v, vertexFiber v = vertexFiber u → v = u) → ¬ 2 ≤ (wl1Class G u).card := by
      intro u huniq h2
      have h1 : wl1Class G u = {u} := by
        ext v; rw [hcls_eq, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hf⟩ => huniq v hf, fun h => ⟨Finset.mem_univ _, h ▸ rfl⟩⟩
      rw [h1, Finset.card_singleton] at h2; omega
    intro u
    refine ⟨fun ⟨h2, hnt⟩ => ?_, ?_⟩
    · cases u with
      | foot i x => exact absurd ((htwin_iff _).2 ⟨i, x, rfl⟩) hnt
      | parity j α hα => exact ⟨j, α, hα, rfl⟩
      | segHub i =>
        exact absurd h2 (hnot_spine fun v hf => by cases v <;> cases hf; rfl)
      | clsHub j =>
        exact absurd h2 (hnot_spine fun v hf => by cases v <;> cases hf; rfl)
      | tailMid =>
        exact absurd h2 (hnot_spine fun v hf => by cases v <;> cases hf; rfl)
      | tailLeaf =>
        exact absurd h2 (hnot_spine fun v hf => by cases v <;> cases hf; rfl)
    · rintro ⟨j, α, hα, rfl⟩
      refine ⟨?_, fun ht => ?_⟩
      · obtain ⟨u₀⟩ := nonempty_row_support hrow j
        have hmap : wl1Class G (.parity j α hα) =
            (Finset.univ : Finset (ParityAssign A b j)).map
              ⟨fun p => .parity j p.val p.property, fun p₁ p₂ h => by
                injection h with _ heq
                exact Subtype.ext heq⟩ := by
          ext z
          rw [hcls_eq, Finset.mem_filter]
          cases z with
          | parity j' β hβ =>
            simp only [Finset.mem_univ, true_and, vertexFiber, MultipedeFiber.parity.injEq,
              Finset.mem_map]
            refine ⟨fun h => ?_, fun ⟨p, hp⟩ => ?_⟩
            · subst h; exact ⟨⟨β, hβ⟩, rfl⟩
            · injection hp with hj _; exact hj.symm
          | foot _ _ | segHub _ | clsHub _ | tailMid | tailLeaf =>
            simp [vertexFiber]
        rw [hmap, Finset.card_map, Finset.card_univ, card_parityAssign A b j u₀]
        have hge : 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card := hrow j
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ ((Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
      · obtain ⟨_, _, hc⟩ := (htwin_iff _).1 ht
        cases hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    obtain ⟨j₁, α₁, hα₁, rfl⟩ := (hgadget_iff u).1 hu
    obtain ⟨j₂, α₂, hα₂, rfl⟩ := (hgadget_iff v).1 hv
    exact not_multipedeGraph_adj_parity_parity j₁ α₁ hα₁ j₂ α₂ hα₂
  · intro u v hu hv hadj
    obtain ⟨i₁, x₁, rfl⟩ := (htwin_iff u).1 hu
    obtain ⟨i₂, x₂, rfl⟩ := (htwin_iff v).1 hv
    have hi : i₁ = i₂ := hadj.1
    subst hi
    exact (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).2 rfl
  · intro u₁ u₂ hu₁ hcol hinc
    obtain ⟨j, α₁, hα₁, rfl⟩ := (hgadget_iff u₁).1 hu₁
    have hf := (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).1 hcol
    cases u₂ <;> simp only [vertexFiber] at hf <;> cases hf
    rename_i α₂ hα₂
    simp only [MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
    funext k
    have hact : (wl1Class G (.foot k.val (α₁ k)) ∩
        G.neighborFinset (.parity j α₁ hα₁)).card = 1 := by
      have hset : wl1Class G (.foot k.val (α₁ k)) ∩ G.neighborFinset (.parity j α₁ hα₁) =
          {.foot k.val (α₁ k)} := by
        ext z
        simp only [Finset.mem_inter, hcls_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_neighborFinset, Finset.mem_singleton]
        cases z with
        | foot i' y =>
          simp only [vertexFiber, MultipedeFiber.foot.injEq, G, multipedeGraph_adj_parity_foot,
            MultipedeVertex.foot.injEq]
          refine ⟨fun ⟨hi', ⟨_, hy⟩⟩ => ?_, fun ⟨hi', hy⟩ => ?_⟩
          · subst hi'; exact ⟨rfl, hy.symm⟩
          · subst hi'; subst hy; exact ⟨rfl, k.property, rfl⟩
        | parity _ _ _ | segHub _ | clsHub _ | tailMid | tailLeaf =>
          simp [vertexFiber]
      rw [hset, Finset.card_singleton]
    have hadj₂ := (hinc (.foot k.val (α₁ k)) ((htwin_iff _).2 ⟨k.val, α₁ k, rfl⟩) hact).1
      ⟨k.property, rfl⟩
    rcases hadj₂ with ⟨_, heq⟩
    exact heq.symm
  · intro u₁ u₂ u₃ hu₁ hcol₂ hcol₃
    obtain ⟨j, α₁, hα₁, rfl⟩ := (hgadget_iff u₁).1 hu₁
    have hf₂ := (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).1 hcol₂
    have hf₃ := (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).1 hcol₃
    cases u₂ <;> simp only [vertexFiber] at hf₂ <;> cases hf₂
    rename_i α₂ hα₂
    cases u₃ <;> simp only [vertexFiber] at hf₃ <;> cases hf₃
    rename_i α₃ hα₃
    have hα₄ : ∑ u, (α₁ u + α₂ u + α₃ u) = b j := by
      simp only [Finset.sum_add_distrib, hα₁, hα₂, hα₃, CharTwo.add_self_eq_zero, zero_add]
    refine ⟨.parity j (fun u => α₁ u + α₂ u + α₃ u) hα₄,
      (multipedeGraph_stableColoring_eq_iff A hs hrow b _ _).2 rfl, fun t ht hcard => ?_⟩
    obtain ⟨i, x, rfl⟩ := (htwin_iff t).1 ht
    have hi : A j i ≠ 0 := by
      by_contra hz
      have hempty : wl1Class G (.foot i x) ∩ G.neighborFinset (.parity j α₁ hα₁) = ∅ := by
        ext z
        simp only [Finset.mem_inter, hcls_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
        intro hzf hadj
        cases z <;> simp only [vertexFiber] at hzf <;> cases hzf
        rcases hadj with ⟨hji, _⟩
        exact hji hz
      rw [hempty, Finset.card_empty] at hcard
      omega
    have hp : ∀ α (hα : ∑ u, α u = b j),
        decide (G.Adj (.parity j α hα) (.foot i x)) = decide (α ⟨i, hi⟩ = x) :=
      fun _ _ => Bool.eq_iff_iff.2
        ⟨fun h => decide_eq_true (of_decide_eq_true h).2,
         fun h => decide_eq_true ⟨hi, of_decide_eq_true h⟩⟩
    rw [hp, hp, hp, hp]
    have hxor_zmod2 : ∀ a₁ a₂ a₃ c : ZMod 2,
        decide (a₁ + a₂ + a₃ = c) =
          (decide (a₁ = c) ^^ decide (a₂ = c) ^^ decide (a₃ = c)) := by decide
    exact hxor_zmod2 (α₁ ⟨i, hi⟩) (α₂ ⟨i, hi⟩) (α₃ ⟨i, hi⟩) x

/-! ### Self-reducible witness extraction for dense `𝔽₂` systems -/

section TwinAffineSolver

open Cslib.Complexity
open Cslib.Complexity.XORSAT.Dense
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Single-variable parity equation row `x_{idx} = val` of width `w`. -/
@[expose] def prefixUnitRow (w idx : ℕ) (val : Bool) : Row :=
  ⟨(List.range w).map (fun j => decide (j = idx)), val⟩

/-- Dense `𝔽₂` system `q` augmented with unit equations fixing a prefix `acc` of variables. -/
@[expose] def withPrefix (q : Input) (acc : List Bool) : Input :=
  ⟨q.width, q.rows ++ (List.range acc.length).map (fun idx =>
    prefixUnitRow q.width idx (acc.getD idx false))⟩

/-- One self-reducible bit-extension step for `XORSAT.Dense.decide`. -/
@[expose] def solveBitsStep (q : Input) (acc : List Bool) (_ : ℕ) : List Bool :=
  if XORSAT.Dense.decide (withPrefix q (acc ++ [false])) then acc ++ [false] else acc ++ [true]

/-- Lexicographically first satisfying assignment of `q` extracted by self-reducibility. -/
@[expose] def solveBits (q : Input) : List Bool :=
  (List.range q.width).foldl (solveBitsStep q) []

private theorem dot_rangeFrom (k : ℕ) :
    ∀ (a : List Bool) (idx : ℕ),
      Cslib.BitString.listDot ((List.range a.length).map fun j => decide (k + j = idx)) a =
        if k ≤ idx ∧ idx < k + a.length then a.getD (idx - k) false else false
  | [], idx => by
    simp
  | b :: bs, idx => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Cslib.BitString.listDot_cons]
    have hrec : List.map ((fun j => decide (k + j = idx)) ∘ Nat.succ) (List.range bs.length) =
        (List.range bs.length).map (fun j => decide ((k + 1) + j = idx)) := by
      refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_apply]
      exact decide_eq_decide.2 (by omega)
    rw [hrec, dot_rangeFrom (k + 1) bs idx]
    by_cases heq : k = idx
    · subst heq
      have hnot : ¬ (k + 1 ≤ k ∧ k < (k + 1) + bs.length) := by omega
      have hok : k ≤ k ∧ k < k + (bs.length + 1) := by omega
      simp only [decide_true, hnot, ↓reduceIte, hok, Nat.sub_self, List.getD_cons_zero]
      cases b <;> rfl
    · have hdec : decide (k = idx) = false := decide_eq_false heq
      rw [hdec]
      by_cases hlt : k + 1 ≤ idx ∧ idx < (k + 1) + bs.length
      · have hok : k ≤ idx ∧ idx < k + (bs.length + 1) := by omega
        have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
        simp only [hlt, hok, hsub, List.getD_cons_succ]
        cases bs.getD (idx - (k + 1)) false <;> rfl
      · have hnot : ¬ (k ≤ idx ∧ idx < k + (bs.length + 1)) := by omega
        simp only [hlt, ↓reduceIte, hnot]
        rfl

private theorem dot_prefixUnitRow {w idx : ℕ} {a : List Bool} (ha : a.length = w) (hidx : idx < w) :
    Cslib.BitString.listDot (prefixUnitRow w idx false).coeffs a = a.getD idx false := by
  dsimp only [prefixUnitRow]
  rw [← ha]
  have h := dot_rangeFrom 0 a idx
  have hlt : idx < a.length := by omega
  simpa [hlt] using h

private theorem width_withPrefix {q : Input} (hq : Width q.width q.rows) (acc : List Bool) :
    Width q.width (withPrefix q acc).rows := by
  intro e he
  dsimp only [withPrefix] at he
  rcases List.mem_append.1 he with h1 | h2
  · exact hq e h1
  · obtain ⟨idx, _, rfl⟩ := List.mem_map.1 h2
    simp [prefixUnitRow]

private theorem holds_withPrefix_iff {q : Input} {acc a : List Bool}
    (ha : a.length = q.width) (hacc : acc.length ≤ q.width) :
    Holds (withPrefix q acc).rows a ↔
      Holds q.rows a ∧ ∀ idx < acc.length, a.getD idx false = acc.getD idx false := by
  dsimp only [withPrefix, Holds]
  constructor
  · intro h
    refine ⟨fun e he => h e (List.mem_append_left _ he), fun idx hidx => ?_⟩
    have hmem : prefixUnitRow q.width idx (acc.getD idx false) ∈
        q.rows ++ (List.range acc.length).map
          (fun i => prefixUnitRow q.width i (acc.getD i false)) :=
      List.mem_append_right _ (List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩)
    have heq := h _ hmem
    have hdot := dot_prefixUnitRow ha (Nat.lt_of_lt_of_le hidx hacc)
    exact hdot.symm.trans heq
  · rintro ⟨hrows, hpref⟩ e he
    rcases List.mem_append.1 he with h1 | h2
    · exact hrows e h1
    · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.1 h2
      have hidx : idx < acc.length := List.mem_range.1 hidx_mem
      have hdot := dot_prefixUnitRow ha (Nat.lt_of_lt_of_le hidx hacc)
      exact hdot.trans (hpref idx hidx)

private theorem solveBits_spec {q : Input}
    (hq : Width q.width q.rows) (hsat : Satisfiable q.width q.rows) :
    (solveBits q).length = q.width ∧ Holds q.rows (solveBits q) := by
  have hinv : ∀ k ≤ q.width,
      let acc := ((List.range q.width).take k).foldl (solveBitsStep q) []
      acc.length = k ∧ Satisfiable q.width (withPrefix q acc).rows := by
    intro k
    induction k with
    | zero =>
      intro _
      dsimp only [List.take_zero, List.foldl_nil]
      refine ⟨rfl, ?_⟩
      obtain ⟨a, ha, hh⟩ := hsat
      exact ⟨a, ha, (holds_withPrefix_iff ha (Nat.zero_le _)).2
        ⟨hh, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨hlen, a, ha, hh⟩ := ih (Nat.le_of_succ_le hk)
      set acc := ((List.range q.width).take k).foldl (solveBitsStep q) []
      have htake : (List.range q.width).take (k + 1) =
          (List.range q.width).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_range]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (solveBitsStep q acc k).length = k + 1 ∧
        Satisfiable q.width (withPrefix q (solveBitsStep q acc k)).rows
      obtain ⟨hrows, hpref⟩ := (holds_withPrefix_iff ha (by omega)).1 hh
      unfold solveBitsStep
      by_cases hd : XORSAT.Dense.decide (withPrefix q (acc ++ [false])) = true
      · simp only [hd, ↓reduceIte]
        refine ⟨by simp [hlen], ((XORSAT.Dense.decide_eq_true_iff _).1 hd).2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [hlen], a, ha, (holds_withPrefix_iff ha (by simp [hlen]; omega)).2
          ⟨hrows, fun idx hidx => ?_⟩⟩
        rw [List.length_append, List.length_singleton, hlen] at hidx
        rcases Nat.lt_succ_iff_lt_or_eq.1 hidx with hlt | h_eq
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact hpref idx (by omega)
        · subst h_eq
          have hget_acc : (acc ++ [true]).getD idx false = true := by
            rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
            rfl
          rw [hget_acc]
          by_contra hnot
          have haf : a.getD idx false = false := Bool.eq_false_of_not_eq_true hnot
          have hsat0 : Satisfiable q.width (withPrefix q (acc ++ [false])).rows := by
            refine ⟨a, ha, (holds_withPrefix_iff ha (by simp [hlen]; omega)).2
              ⟨hrows, fun idx' hidx' => ?_⟩⟩
            rw [List.length_append, List.length_singleton, hlen] at hidx'
            rcases Nat.lt_succ_iff_lt_or_eq.1 hidx' with hlt' | h_eq'
            · rw [List.getD_append _ _ _ _ (by omega)]
              exact hpref idx' (by omega)
            · subst h_eq'
              rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
              exact haf
          have hd' : XORSAT.Dense.decide (withPrefix q (acc ++ [false])) = true :=
            (XORSAT.Dense.decide_eq_true_iff _).2 ⟨width_withPrefix hq _, hsat0⟩
          exact hd hd'
  obtain ⟨hlen, a, ha, hh⟩ := hinv q.width le_rfl
  have htake_all : (List.range q.width).take q.width = List.range q.width := by
    simp
  rw [htake_all] at hlen hh
  change (solveBits q).length = q.width at hlen
  obtain ⟨hrows, hpref⟩ := (holds_withPrefix_iff (acc := solveBits q) ha (by omega)).1 hh
  have ha_eq : a = solveBits q := by
    apply List.ext_getElem (ha.trans hlen.symm)
    intro i hi₁ hi₂
    have := hpref i hi₂
    simpa only [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] using this
  rw [ha_eq] at hrows
  exact ⟨hlen, hrows⟩

/-! ### Joint 1-WL color refinement and Twin-Affine GI solver -/

/-- Joint 1-WL color arrays `(colorsG, colorsH)` on an `n`-vertex graph pair. -/
@[ext] structure WL1PairState where
  /-- Color IDs `< 2 * n` of positions `0, …, n - 1` of `first`. -/
  colorsG : List ℕ
  /-- Color IDs `< 2 * n` of positions `0, …, n - 1` of `second`. -/
  colorsH : List ℕ
  deriving DecidableEq

/-- 1-WL neighbor-color histogram signature of position `u` in `G`. -/
@[expose] def wl1Sig (G : Graph) (n : ℕ) (c : List ℕ) (u : ℕ) : List ℕ :=
  c.getD u 0 :: (List.range (n + n)).map fun k =>
    (List.range n).countP fun v => G.adjIndex u v && decide (c.getD v 0 = k)

/-- One round of joint 1-WL color refinement on `(x.first, x.second)`. -/
@[expose] def jointWL1Step (x : GraphIsomorphismInstance) (st : WL1PairState) : WL1PairState :=
  let n := x.first.distinctVertices.length
  let sigsG := (List.range n).map (wl1Sig x.first n st.colorsG)
  let sigsH := (List.range n).map (wl1Sig x.second n st.colorsH)
  let palette := sigsG ++ sigsH
  ⟨sigsG.map palette.idxOf, sigsH.map palette.idxOf⟩

/-- Initial uniform `0`-coloring of `(x.first, x.second)`. -/
@[expose] def jointWL1Init (x : GraphIsomorphismInstance) : WL1PairState :=
  let n := x.first.distinctVertices.length
  ⟨List.replicate n 0, List.replicate n 0⟩

/-- Joint 1-WL coloring after `2 * n` stabilization rounds. -/
@[expose] def jointWL1Final (x : GraphIsomorphismInstance) : WL1PairState :=
  (jointWL1Step x)^[x.first.distinctVertices.length + x.first.distinctVertices.length]
    (jointWL1Init x)

/-- Sorted list of vertex positions `< n` having color `k` in `c`. -/
@[expose] def classVerts (n : ℕ) (c : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).filter fun u => decide (c.getD u 0 = k)

/-- Whether color `k` forms a 2-vertex `K₂` twin clique in `G`. -/
@[expose] def isTwinColor (G : Graph) (n : ℕ) (c : List ℕ) (k : ℕ) : Bool :=
  let vs := classVerts n c k
  decide (vs.length = 2) && G.adjIndex (vs.getD 0 0) (vs.getD 1 0)

/-- Whether color `k` forms a multi-vertex non-twin gadget class in `G`. -/
@[expose] def isGadgetColor (G : Graph) (n : ℕ) (c : List ℕ) (k : ℕ) : Bool :=
  let vs := classVerts n c k
  decide (2 ≤ vs.length) && !isTwinColor G n c k

/-- Color IDs `< 2 * n` of `K₂` twin pairs in `G`. -/
@[expose] def twinColors (G : Graph) (n : ℕ) (c : List ℕ) : List ℕ :=
  (List.range (n + n)).filter (isTwinColor G n c)

/-- Color IDs `< 2 * n` of multi-vertex non-twin gadget classes in `G`. -/
@[expose] def gadgetColors (G : Graph) (n : ℕ) (c : List ℕ) : List ℕ :=
  (List.range (n + n)).filter (isGadgetColor G n c)

/-- Primal `𝔽₂` affine-shift equation row for gadget class `gk` and active twin pair `tk`. -/
@[expose] def twinAffineEqRow (G H : Graph) (n : ℕ) (cG cH : List ℕ) (gk tk : ℕ) : Row :=
  let CG := classVerts n cG gk
  let CH := classVerts n cH gk
  let TG := classVerts n cG tk
  let TH := classVerts n cH tk
  let v₀ := CG.headD 0
  let z₀ := CH.headD 0
  let u₀ := TG.getD 0 0
  let u₁ := TG.getD 1 0
  let w₁ := TH.getD 1 0
  ⟨(List.range n).map (fun i => decide (i = u₀)) ++
     (List.range n).map (fun v =>
       CG.any (fun w => decide (v = w)) && (G.adjIndex v u₁ != G.adjIndex v₀ u₁)),
   G.adjIndex v₀ u₁ != H.adjIndex z₀ w₁⟩

/-- Dense `𝔽₂` linear system of width `2 * n` encoding twin-flip compatibility across all
non-twin multi-vertex 1-WL color classes of `x`. -/
@[expose] def twinAffineSystem (x : GraphIsomorphismInstance) : Input :=
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  ⟨n + n,
   (gadgetColors G n st.colorsG).flatMap fun gk =>
     let v₀ := (classVerts n st.colorsG gk).headD 0
     ((twinColors G n st.colorsG).filter fun tk =>
       let TG := classVerts n st.colorsG tk
       G.adjIndex v₀ (TG.getD 0 0) != G.adjIndex v₀ (TG.getD 1 0)).map
         (twinAffineEqRow G H n st.colorsG st.colorsH gk)⟩

/-- Every row of `twinAffineSystem x` has exact width `2 * n`. -/
theorem width_twinAffineSystem (x : GraphIsomorphismInstance) :
    Width (twinAffineSystem x).width (twinAffineSystem x).rows := by
  intro e he
  dsimp only [twinAffineSystem] at he ⊢
  rw [List.mem_flatMap] at he
  obtain ⟨gk, _, he'⟩ := he
  rw [List.mem_map] at he'
  obtain ⟨tk, _, rfl⟩ := he'
  simp [twinAffineEqRow]

/-- Well-formed Word-RAM dense `𝔽₂` system instance extracted from `x`. -/
@[expose] def twinAffineXORSATInstance (x : GraphIsomorphismInstance) :
    Cslib.Algorithms.WordRAM.XORSATDense.Instance :=
  ⟨twinAffineSystem x, width_twinAffineSystem x⟩

/-- Candidate vertex-position bijection reconstructed from a solution `a` of `twinAffineSystem`. -/
@[expose] def twinAffineCandidatePerm (x : GraphIsomorphismInstance) (a : List Bool) : List ℕ :=
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  let tCols := twinColors G n st.colorsG
  (List.range n).map fun u =>
    let k := st.colorsG.getD u 0
    let CG := classVerts n st.colorsG k
    let CH := classVerts n st.colorsH k
    if decide (CG.length = 1) then CH.headD 0
    else if isTwinColor G n st.colorsG k then
      let u₀ := CG.getD 0 0
      if ((!decide (u = u₀)) ^^ a.getD u₀ false) then CH.getD 1 0 else CH.getD 0 0
    else
      (CH.find? fun z => tCols.all fun tk =>
        let TG := classVerts n st.colorsG tk
        let TH := classVerts n st.colorsH tk
        let u₀ := TG.getD 0 0
        let u₁ := TG.getD 1 0
        let w₁ := TH.getD 1 0
        if G.adjIndex (CG.headD 0) u₀ != G.adjIndex (CG.headD 0) u₁ then
          H.adjIndex z w₁ == (G.adjIndex u u₁ ^^ a.getD u₀ false)
        else true).getD 0

/-- Exact `O(n²)` bijection and adjacency check on vertex-position map `perm`. -/
@[expose] def verifyPermIdx (G H : Graph) (perm : List ℕ) : Bool :=
  let n := G.distinctVertices.length
  decide (H.distinctVertices.length = n) &&
    decide (perm.length = n) &&
    (List.range n).all (fun i =>
      decide (perm.getD i 0 < n) &&
        (List.range n).all (fun j => decide (i = j) || decide (perm.getD i 0 ≠ perm.getD j 0))) &&
    (List.range n).all (fun i =>
      (List.range n).all (fun j =>
        H.adjIndex (perm.getD i 0) (perm.getD j 0) == G.adjIndex i j))

/-- Deterministic polynomial-time Twin-Affine Coset Graph Isomorphism decider: runs joint 1-WL,
solves the `𝔽₂` twin-flip affine coset system via `XORSAT.Dense.decide`, reconstructs the unique
candidate bijection across singletons, flipped twins, and affine gadgets, and verifies exact
`n × n` adjacency preservation. -/
@[expose] def twinAffineGIDecide (x : GraphIsomorphismInstance) : Bool :=
  XORSAT.Dense.decide (twinAffineSystem x) &&
    verifyPermIdx x.first x.second (twinAffineCandidatePerm x (solveBits (twinAffineSystem x)))

/-- **Unconditional soundness of `twinAffineGIDecide` on ALL graph pairs:** acceptance certifies
an explicit adjacency-preserving bijection, hence `x ∈ GraphIsomorphism`. -/
theorem twinAffineGIDecide_sound {x : GraphIsomorphismInstance}
    (h : twinAffineGIDecide x = true) : x ∈ GraphIsomorphism := by
  simp only [twinAffineGIDecide, verifyPermIdx, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨_, ⟨⟨hnH, hplen⟩, hbij⟩, hadj⟩ := h
  set n := x.first.distinctVertices.length
  set perm := twinAffineCandidatePerm x (solveBits (twinAffineSystem x))
  let f : Fin n → Fin x.second.distinctVertices.length :=
    fun i => ⟨perm.getD i.val 0, by rw [hnH]; exact (hbij i.val i.isLt).1⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    have hval : perm.getD i₁.val 0 = perm.getD i₂.val 0 := congrArg Fin.val heq
    rcases (hbij i₁.val i₁.isLt).2 i₂.val i₂.isLt with hij | hne
    · exact Fin.ext hij
    · exact absurd hval hne
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin x.second.distinctVertices.length) := by
    simp [hnH]
  let σ : Fin n ≃ Fin x.second.distinctVertices.length :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  exact mem_GraphIsomorphism_iff.2 ⟨σ, fun i j => hadj i.val i.isLt j.val j.isLt⟩

/-! ### Polynomial-time `MultiTapeTM` and `WordRAM` (`Basis.standard`) certificates -/

private theorem computableInPolyTime_withPrefix :
    ComputableInPolyTime (fun p : Input × List Bool => withPrefix p.1 p.2)
      (encProd encInput encBits) encInput := by
  have hw : ComputableInPolyTime (fun p : Input × List Bool => p.1.width)
      (encProd encInput encBits) encUnary := by fun_prop
  have hlen : ComputableInPolyTime (fun p : Input × List Bool => p.2.length)
      (encProd encInput encBits) encUnary := by fun_prop
  have hextra : ComputableInPolyTime
      (fun p : Input × List Bool =>
        (List.range p.2.length).map (fun idx =>
          prefixUnitRow p.1.width idx (p.2.getD idx false)))
      (encProd encInput encBits) encSystem := by
    refine mapWithInput (range.comp hlen) ?_
    unfold prefixUnitRow
    have hcoeffs : ComputableInPolyTime
        (fun q : (Input × List Bool) × ℕ =>
          (List.range q.1.1.width).map (fun j => decide (j = q.2)))
        (encProd (encProd encInput encBits) encUnary) encBits :=
      mapToBitsWithInput (range.comp (hw.comp (fst _ _))) (by fun_prop)
    have hrhs : ComputableInPolyTime
        (fun q : (Input × List Bool) × ℕ => q.1.2.getD q.2 false)
        (encProd (encProd encInput encBits) encUnary) encBool := by fun_prop
    exact encRow_mk_polyTime hcoeffs hrhs
  unfold withPrefix
  have hrows : ComputableInPolyTime (fun p : Input × List Bool => p.1.rows)
      (encProd encInput encBits) encSystem := by fun_prop
  exact encInput_mk_polyTime hw (listAppend' hrows hextra)

private theorem computableInPolyTime_solveBits :
    ComputableInPolyTime solveBits encInput encBits := by
  have hw : ComputableInPolyTime Input.width encInput encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : (Input × List Bool) × ℕ => solveBitsStep p.1.1 p.1.2 p.2)
      (encProd (encProd encInput encBits) encUnary) encBits := by
    unfold solveBitsStep
    have hcand : ∀ b : Bool, ComputableInPolyTime
        (fun p : (Input × List Bool) × ℕ => p.1.2 ++ [b])
        (encProd (encProd encInput encBits) encUnary) encBits :=
      fun b => bitsAppend (by fun_prop) (const [b])
    have hcond : ComputableInPolyTime
        (fun p : (Input × List Bool) × ℕ =>
          XORSAT.Dense.decide (withPrefix p.1.1 (p.1.2 ++ [false])))
        (encProd (encProd encInput encBits) encUnary) encBool :=
      XORSAT.Dense.computableInPolyTime_decide.comp
        (computableInPolyTime_withPrefix.comp ((by fun_prop : ComputableInPolyTime
          (fun p : (Input × List Bool) × ℕ => p.1.1) _ encInput).prod (hcand false)))
    exact ite hcond (hcand false) (hcand true)
  exact foldlWith_of_bounded_growth id' (range.comp hw) (const []) hstep
    (growth := fun _ => 1) (PolyBounded.const 1) fun q state _ _ => by
      unfold solveBitsStep
      split <;> simp

private theorem length_encList_unary_le {c : List ℕ} {B : ℕ} (hB : ∀ x ∈ c, x ≤ B) :
    (encList encUnary c).length ≤ c.length * (2 * B + 2) := by
  induction c with
  | nil => simp
  | cons a cs ih =>
    have ha : a ≤ B := hB a (List.mem_cons_self ..)
    have hcs := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    simp only [encList_cons, List.length_append, length_delimit, encUnary_apply,
      List.length_replicate, List.length_cons]
    calc 2 * a + 1 + (encList encUnary cs).length
        ≤ (2 * B + 2) + cs.length * (2 * B + 2) :=
          Nat.add_le_add (by omega) hcs
      _ = (cs.length + 1) * (2 * B + 2) := by ring

private theorem jointWL1_iter_bounds (x : GraphIsomorphismInstance) (r : ℕ) :
    let n := x.first.distinctVertices.length
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    st.colorsG.length = n ∧ st.colorsH.length = n ∧
      (∀ c ∈ st.colorsG, c ≤ n + n) ∧ (∀ c ∈ st.colorsH, c ≤ n + n) := by
  induction r with
  | zero =>
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    refine ⟨List.length_replicate, List.length_replicate, fun c hc => ?_, fun c hc => ?_⟩
    · rw [List.eq_of_mem_replicate hc]; omega
    · rw [List.eq_of_mem_replicate hc]; omega
  | succ r _ =>
    dsimp only
    rw [Function.iterate_succ_apply']
    dsimp only [jointWL1Step]
    refine ⟨by simp, by simp, fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨s, _, rfl⟩ := List.mem_map.1 hc
      exact (List.idxOf_le_length).trans (by simp)
    · obtain ⟨s, _, rfl⟩ := List.mem_map.1 hc
      exact (List.idxOf_le_length).trans (by simp)

private theorem idxOf_instBEq {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List α, @List.idxOf α instBEqOfDecidableEq a l = l.idxOf a
  | [] => rfl
  | x :: xs => by
    simp only [List.idxOf_cons]
    by_cases h : x = a <;> simp [h, idxOf_instBEq a xs]

private def jointWL1StepPair (x : GraphIsomorphismInstance) (p : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  let st := jointWL1Step x ⟨p.1, p.2⟩
  (st.colorsG, st.colorsH)

private theorem jointWL1StepPair_iterate (x : GraphIsomorphismInstance) :
    ∀ r : ℕ,
      (jointWL1StepPair x)^[r]
        (List.replicate x.first.distinctVertices.length 0,
         List.replicate x.first.distinctVertices.length 0) =
      (((jointWL1Step x)^[r] (jointWL1Init x)).colorsG,
       ((jointWL1Step x)^[r] (jointWL1Init x)).colorsH)
  | 0 => rfl
  | r + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', jointWL1StepPair_iterate x r]
    rfl

private theorem computableInPolyTime_first_numVerts :
    ComputableInPolyTime (fun x : GraphIsomorphismInstance => x.first.distinctVertices.length)
      encGraphIsomorphism encUnary :=
  (length_list encNat).comp (by fun_prop)

private theorem computableInPolyTime_jointWL1Final_pair :
    ComputableInPolyTime
      (fun x : GraphIsomorphismInstance => ((jointWL1Final x).colorsG, (jointWL1Final x).colorsH))
      encGraphIsomorphism (encProd (encList encUnary) (encList encUnary)) := by
  let encSt := encProd (encList encUnary) (encList encUnary)
  have hn := computableInPolyTime_first_numVerts
  have h2n : ComputableInPolyTime (fun x : GraphIsomorphismInstance =>
      x.first.distinctVertices.length + x.first.distinctVertices.length)
      encGraphIsomorphism encUnary := unary_add.comp (hn.prod hn)
  have hinit : ComputableInPolyTime
      (fun x : GraphIsomorphismInstance =>
        (List.replicate x.first.distinctVertices.length 0,
         List.replicate x.first.distinctVertices.length 0))
      encGraphIsomorphism encSt := by
    have hrep : ComputableInPolyTime
        (fun x : GraphIsomorphismInstance => List.replicate x.first.distinctVertices.length 0)
        encGraphIsomorphism (encList encUnary) := by fun_prop
    exact hrep.prod hrep
  have hsig : ∀ {fG : GraphIsomorphismInstance → Graph} {fc : List ℕ × List ℕ → List ℕ},
      ComputableInPolyTime fG encGraphIsomorphism encGraph →
      ComputableInPolyTime fc encSt (encList encUnary) →
      ComputableInPolyTime
        (fun p : (GraphIsomorphismInstance × (List ℕ × List ℕ)) × ℕ =>
          wl1Sig (fG p.1.1) p.1.1.first.distinctVertices.length (fc p.1.2) p.2)
        (encProd (encProd encGraphIsomorphism encSt) encUnary) (encList encUnary) :=
    fun hfG hfc => by
      unfold wl1Sig
      let enc3 := encProd (encProd encGraphIsomorphism encSt) encUnary
      have hp1 : ComputableInPolyTime (fun p : (GraphIsomorphismInstance × _) × ℕ => p.1)
          enc3 (encProd encGraphIsomorphism encSt) := fst _ _
      have hfx : ComputableInPolyTime (fun p : (GraphIsomorphismInstance × _) × ℕ => p.1.1)
          enc3 encGraphIsomorphism := (fst _ _).comp hp1
      have hst_p := (snd _ _).comp hp1
      have hn_p := hn.comp hfx
      have h2n_p := unary_add.comp (hn_p.prod hn_p)
      have hc_p := hfc.comp hst_p
      have hu_p := snd (encProd encGraphIsomorphism encSt) encUnary
      refine cons' (listGetDWithInput hc_p hu_p 0) (mapWithInput (range.comp h2n_p) ?_)
      let enc4 := encProd enc3 encUnary
      have hp4_3 := fst enc3 encUnary
      refine countPWithInput (range.comp (hn_p.comp hp4_3)) ?_
      let enc5 := encProd enc4 encUnary
      have hp5_4 := fst enc4 encUnary
      have hp5_3 := hp4_3.comp hp5_4
      have hv5 := snd enc4 encUnary
      have hk5 := (snd enc3 encUnary).comp hp5_4
      refine bool_and'
        (Graph.computableInPolyTime_adjIndex (hfG.comp (hfx.comp hp5_3)) (hu_p.comp hp5_3) hv5) ?_
      exact (listGetDWithInput (hc_p.comp hp5_3) hv5 0).decide_eq' hk5
  have hsigG := hsig (encGraphIsomorphism_first_polyTime id')
    (fst (encList encUnary) (encList encUnary))
  have hsigH := hsig (encGraphIsomorphism_second_polyTime id')
    (snd (encList encUnary) (encList encUnary))
  have hstep : ComputableInPolyTime
      (fun p : GraphIsomorphismInstance × (List ℕ × List ℕ) => jointWL1StepPair p.1 p.2)
      (encProd encGraphIsomorphism encSt) encSt := by
    unfold jointWL1StepPair jointWL1Step
    have hn_q := hn.comp (fst encGraphIsomorphism encSt)
    have hsigsG := mapWithInput (f := fun p : GraphIsomorphismInstance × (List ℕ × List ℕ) =>
      wl1Sig p.1.first p.1.first.distinctVertices.length p.2.1) (range.comp hn_q) hsigG
    have hsigsH := mapWithInput (f := fun p : GraphIsomorphismInstance × (List ℕ × List ℕ) =>
      wl1Sig p.1.second p.1.first.distinctVertices.length p.2.2) (range.comp hn_q) hsigH
    have hpal := listAppend' hsigsG hsigsH
    have hidx : ComputableInPolyTime
        (fun q : (GraphIsomorphismInstance × (List ℕ × List ℕ)) × List ℕ =>
          (let n := q.1.1.first.distinctVertices.length
           (List.range n).map (wl1Sig q.1.1.first n q.1.2.1) ++
             (List.range n).map (wl1Sig q.1.1.second n q.1.2.2)).idxOf q.2)
        (encProd (encProd encGraphIsomorphism encSt) (encList encUnary)) encUnary := by
      have hidx0 : ComputableInPolyTime
          (fun q : (GraphIsomorphismInstance × (List ℕ × List ℕ)) × List ℕ =>
            @List.idxOf (List ℕ) instBEqOfDecidableEq q.2
              (let n := q.1.1.first.distinctVertices.length
               (List.range n).map (wl1Sig q.1.1.first n q.1.2.1) ++
                 (List.range n).map (wl1Sig q.1.1.second n q.1.2.2)))
          (encProd (encProd encGraphIsomorphism encSt) (encList encUnary)) encUnary :=
        idxOfWithInput (hpal.comp (fst _ _)) (snd _ _)
      have heq : (fun q : (GraphIsomorphismInstance × (List ℕ × List ℕ)) × List ℕ =>
          @List.idxOf (List ℕ) instBEqOfDecidableEq q.2
            (let n := q.1.1.first.distinctVertices.length
             (List.range n).map (wl1Sig q.1.1.first n q.1.2.1) ++
               (List.range n).map (wl1Sig q.1.1.second n q.1.2.2))) =
          (fun q : (GraphIsomorphismInstance × (List ℕ × List ℕ)) × List ℕ =>
            (let n := q.1.1.first.distinctVertices.length
             (List.range n).map (wl1Sig q.1.1.first n q.1.2.1) ++
               (List.range n).map (wl1Sig q.1.1.second n q.1.2.2)).idxOf q.2) :=
        funext fun q => idxOf_instBEq q.2 _
      rwa [heq] at hidx0
    exact (mapWithInput hsigsG hidx).prod (mapWithInput hsigsH hidx)
  have hiter : ComputableInPolyTime
      (fun x : GraphIsomorphismInstance =>
        (jointWL1StepPair x)^[x.first.distinctVertices.length + x.first.distinctVertices.length]
          (List.replicate x.first.distinctVertices.length 0,
           List.replicate x.first.distinctVertices.length 0))
      encGraphIsomorphism encSt := by
    refine iterateWith id' h2n hinit hstep
      (bound := fun x => 16 * ((encGraphIsomorphism x).length + 1) ^ 2)
      (PolyBounded.of_forall_le 16 2 fun _ => le_rfl) fun x i _ => ?_
    rw [jointWL1StepPair_iterate x i]
    obtain ⟨hlenG, hlenH, hbG, hbH⟩ := jointWL1_iter_bounds x i
    set n := x.first.distinctVertices.length
    have hn_le : n ≤ (encGraphIsomorphism x).length :=
      x.first.length_distinctVertices_le.trans
        (by simp only [encGraphIsomorphism_apply, length_encProd]; omega)
    have h1 := length_encList_unary_le hbG
    have h2 := length_encList_unary_le hbH
    rw [hlenG] at h1
    rw [hlenH] at h2
    simp only [encSt, length_encProd]
    nlinarith
  have heq_fn : (fun x : GraphIsomorphismInstance =>
      (jointWL1StepPair x)^[x.first.distinctVertices.length + x.first.distinctVertices.length]
        (List.replicate x.first.distinctVertices.length 0,
         List.replicate x.first.distinctVertices.length 0)) =
      (fun x : GraphIsomorphismInstance =>
        ((jointWL1Final x).colorsG, (jointWL1Final x).colorsH)) :=
    funext fun x => jointWL1StepPair_iterate x _
  rwa [heq_fn] at hiter

/-- **`twinAffineGIDecide` is computable in polynomial time on multi-tape Turing machines** with
respect to the canonical `encGraphIsomorphism` encoding (`0 TimeM`). -/
theorem computableInPolyTime_twinAffineGIDecide :
    ComputableInPolyTime twinAffineGIDecide encGraphIsomorphism encBool := by
  have hn := computableInPolyTime_first_numVerts
  have hnH : ComputableInPolyTime (fun x : GraphIsomorphismInstance =>
      x.second.distinctVertices.length) encGraphIsomorphism encUnary :=
    (length_list encNat).comp (by fun_prop)
  have h2n : ComputableInPolyTime (fun x : GraphIsomorphismInstance =>
      x.first.distinctVertices.length + x.first.distinctVertices.length)
      encGraphIsomorphism encUnary := unary_add.comp (hn.prod hn)
  have hst := computableInPolyTime_jointWL1Final_pair
  have hcG : ComputableInPolyTime (fun x => (jointWL1Final x).colorsG)
      encGraphIsomorphism (encList encUnary) :=
    (fst (encList encUnary) (encList encUnary)).comp hst
  have hcH : ComputableInPolyTime (fun x => (jointWL1Final x).colorsH)
      encGraphIsomorphism (encList encUnary) :=
    (snd (encList encUnary) (encList encUnary)).comp hst
  have hcls : ∀ {fc : GraphIsomorphismInstance → List ℕ}
      {γ : Type} {enc : γ ↪ List Bool} {fx : γ → GraphIsomorphismInstance} {fk : γ → ℕ},
      ComputableInPolyTime fc encGraphIsomorphism (encList encUnary) →
      ComputableInPolyTime fx enc encGraphIsomorphism →
      ComputableInPolyTime fk enc encUnary →
      ComputableInPolyTime
        (fun a => classVerts (fx a).first.distinctVertices.length (fc (fx a)) (fk a))
        enc (encList encUnary) := fun hfc hfx hfk => by
    unfold classVerts
    refine filterWithInput (range.comp (hn.comp hfx)) ?_
    have hcol := listGetDWithInput (hfc.comp (hfx.comp (fst _ _))) (snd _ _) 0
    exact hcol.decide_eq' (hfk.comp (fst _ _))
  have htwinPred : ∀ {γ : Type} {enc : γ ↪ List Bool} {fx : γ → GraphIsomorphismInstance}
      {fk : γ → ℕ},
      ComputableInPolyTime fx enc encGraphIsomorphism →
      ComputableInPolyTime fk enc encUnary →
      ComputableInPolyTime
        (fun a => isTwinColor (fx a).first (fx a).first.distinctVertices.length
          (jointWL1Final (fx a)).colorsG (fk a))
        enc encBool := fun hfx hfk => by
    unfold isTwinColor
    have hvs := hcls hcG hfx hfk
    refine bool_and' (((length_list encUnary).comp hvs).decide_eq' (const 2)) ?_
    exact Graph.computableInPolyTime_adjIndex (by fun_prop)
      (listGetDWithInput hvs (const 0) 0) (listGetDWithInput hvs (const 1) 0)
  have htCols : ComputableInPolyTime
      (fun x : GraphIsomorphismInstance =>
        twinColors x.first x.first.distinctVertices.length (jointWL1Final x).colorsG)
      encGraphIsomorphism (encList encUnary) := by
    unfold twinColors
    exact filterWithInput (range.comp h2n) (htwinPred (fst _ _) (snd _ _))
  have hgCols : ComputableInPolyTime
      (fun x : GraphIsomorphismInstance =>
        gadgetColors x.first x.first.distinctVertices.length (jointWL1Final x).colorsG)
      encGraphIsomorphism (encList encUnary) := by
    unfold gadgetColors isGadgetColor
    refine filterWithInput (range.comp h2n) ?_
    have hvs := hcls hcG (fst _ _) (snd _ _)
    exact bool_and'
      ((const 2).unary_le' ((length_list encUnary).comp hvs))
      (bool_not.comp (htwinPred (fst _ _) (snd _ _)))
  have hsys : ComputableInPolyTime twinAffineSystem encGraphIsomorphism encInput := by
    unfold twinAffineSystem
    refine encInput_mk_polyTime h2n ?_
    refine flatMapWithInput hgCols ?_
    have hCG1 := hcls hcG (fst _ _) (snd _ _)
    have hv0_1 := listHeadDWithInput hCG1 (const 0)
    have hfilt : ComputableInPolyTime
        (fun p : GraphIsomorphismInstance × ℕ =>
          (twinColors p.1.first p.1.first.distinctVertices.length
            (jointWL1Final p.1).colorsG).filter fun tk =>
            let TG := classVerts p.1.first.distinctVertices.length
              (jointWL1Final p.1).colorsG tk
            p.1.first.adjIndex
              ((classVerts p.1.first.distinctVertices.length
                (jointWL1Final p.1).colorsG p.2).headD 0) (TG.getD 0 0) !=
            p.1.first.adjIndex
              ((classVerts p.1.first.distinctVertices.length
                (jointWL1Final p.1).colorsG p.2).headD 0) (TG.getD 1 0))
        (encProd encGraphIsomorphism encUnary) (encList encUnary) := by
      refine filterWithInput (htCols.comp (fst encGraphIsomorphism encUnary)) ?_
      have hq1 := fst (encProd encGraphIsomorphism encUnary) encUnary
      have hTG := hcls hcG ((fst encGraphIsomorphism encUnary).comp hq1)
        (snd (encProd encGraphIsomorphism encUnary) encUnary)
      have hv0_q := hv0_1.comp hq1
      have hG_q := encGraphIsomorphism_first_polyTime ((fst encGraphIsomorphism encUnary).comp hq1)
      have hadj0 := Graph.computableInPolyTime_adjIndex hG_q hv0_q
        (listGetDWithInput hTG (const 0) 0)
      have hadj1 := Graph.computableInPolyTime_adjIndex hG_q hv0_q
        (listGetDWithInput hTG (const 1) 0)
      exact bool_not.comp (hadj0.beq hadj1)
    refine mapWithInput hfilt ?_
    unfold twinAffineEqRow
    have hp12 := fst (encProd encGraphIsomorphism encUnary) encUnary
    have hfx := (fst encGraphIsomorphism encUnary).comp hp12
    have hgk := (snd encGraphIsomorphism encUnary).comp hp12
    have htk := snd (encProd encGraphIsomorphism encUnary) encUnary
    have hG := encGraphIsomorphism_first_polyTime hfx
    have hH := encGraphIsomorphism_second_polyTime hfx
    have hCG := hcls hcG hfx hgk
    have hCH := hcls hcH hfx hgk
    have hTG := hcls hcG hfx htk
    have hTH := hcls hcH hfx htk
    have hv0 := listHeadDWithInput hCG (const 0)
    have hz0 := listHeadDWithInput hCH (const 0)
    have hu0 := listGetDWithInput hTG (const 0) 0
    have hu1 := listGetDWithInput hTG (const 1) 0
    have hw1 := listGetDWithInput hTH (const 1) 0
    let enc3 := encProd (encProd encGraphIsomorphism encUnary) encUnary
    have hc1 := mapToBitsWithInput
      (f := fun (q : (GraphIsomorphismInstance × ℕ) × ℕ) (i : ℕ) =>
        decide (i = (classVerts q.1.1.first.distinctVertices.length
          (jointWL1Final q.1.1).colorsG q.2).getD 0 0))
      (range.comp (hn.comp hfx))
      ((snd enc3 encUnary).decide_eq' (hu0.comp (fst enc3 encUnary)))
    have hc2 := mapToBitsWithInput
      (f := fun (q : (GraphIsomorphismInstance × ℕ) × ℕ) (v : ℕ) =>
        let G := q.1.1.first
        let n := G.distinctVertices.length
        let cG := (jointWL1Final q.1.1).colorsG
        let CG := classVerts n cG q.1.2
        let u₁ := (classVerts n cG q.2).getD 1 0
        CG.any (fun w => decide (v = w)) && (G.adjIndex v u₁ != G.adjIndex (CG.headD 0) u₁))
      (range.comp (hn.comp hfx)) (by
      have hp3 := fst enc3 encUnary
      have hv_idx := snd enc3 encUnary
      refine bool_and' (anyWithInput
        (test := fun (r : ((GraphIsomorphismInstance × ℕ) × ℕ) × ℕ) (w : ℕ) => decide (r.2 = w))
        (hCG.comp hp3)
        ((hv_idx.comp (fst (encProd enc3 encUnary) encUnary)).decide_eq'
          (snd (encProd enc3 encUnary) encUnary))) ?_
      have hadj_v := Graph.computableInPolyTime_adjIndex (hG.comp hp3) hv_idx (hu1.comp hp3)
      have hadj_v0 := Graph.computableInPolyTime_adjIndex (hG.comp hp3)
        (hv0.comp hp3) (hu1.comp hp3)
      exact bool_not.comp (hadj_v.beq hadj_v0))
    have hrhs := bool_not.comp
      ((Graph.computableInPolyTime_adjIndex hG hv0 hu1).beq
        (Graph.computableInPolyTime_adjIndex hH hz0 hw1))
    exact encRow_mk_polyTime (bitsAppend hc1 hc2) hrhs
  have hbits : ComputableInPolyTime (fun x => solveBits (twinAffineSystem x))
      encGraphIsomorphism encBits :=
    computableInPolyTime_solveBits.comp hsys
  have hperm : ComputableInPolyTime
      (fun x => twinAffineCandidatePerm x (solveBits (twinAffineSystem x)))
      encGraphIsomorphism (encList encUnary) := by
    unfold twinAffineCandidatePerm
    refine mapWithInput (range.comp hn) ?_
    have hfx := fst encGraphIsomorphism encUnary
    have hu := snd encGraphIsomorphism encUnary
    have hk := listGetDWithInput (hcG.comp hfx) hu 0
    have hCG := hcls hcG hfx hk
    have hCH := hcls hcH hfx hk
    have hcond1 := ((length_list encUnary).comp hCG).decide_eq' (const 1)
    have hbr1 := listHeadDWithInput hCH (const 0)
    have hcond2 := htwinPred hfx hk
    have hu0 := listGetDWithInput hCG (const 0) 0
    have hflip := bool_xor.comp
      ((bool_not.comp (hu.decide_eq' hu0)).prod
        (bitsGetDWithInput (hbits.comp hfx) hu0 false))
    have hbr2 := ite hflip (listGetDWithInput hCH (const 1) 0)
      (listGetDWithInput hCH (const 0) 0)
    have htCols2 : ComputableInPolyTime
        (fun q : (GraphIsomorphismInstance × ℕ) × ℕ =>
          twinColors q.1.1.first q.1.1.first.distinctVertices.length
            (jointWL1Final q.1.1).colorsG)
        (encProd (encProd encGraphIsomorphism encUnary) encUnary) (encList encUnary) :=
      htCols.comp (hfx.comp (fst _ _))
    have hfound := findWithInput (test := fun (p : GraphIsomorphismInstance × ℕ) (z : ℕ) =>
        let G := p.1.first
        let H := p.1.second
        let n := G.distinctVertices.length
        let st := jointWL1Final p.1
        let CG := classVerts n st.colorsG (st.colorsG.getD p.2 0)
        (twinColors G n st.colorsG).all fun tk =>
          let TG := classVerts n st.colorsG tk
          let TH := classVerts n st.colorsH tk
          let u₀ := TG.getD 0 0
          let u₁ := TG.getD 1 0
          let w₁ := TH.getD 1 0
          if G.adjIndex (CG.headD 0) u₀ != G.adjIndex (CG.headD 0) u₁ then
            H.adjIndex z w₁ ==
              (G.adjIndex p.2 u₁ ^^ (solveBits (twinAffineSystem p.1)).getD u₀ false)
          else true) hCH (by
      refine allWithInput (test := fun (q : (GraphIsomorphismInstance × ℕ) × ℕ) (tk : ℕ) =>
        let G := q.1.1.first
        let H := q.1.1.second
        let n := G.distinctVertices.length
        let st := jointWL1Final q.1.1
        let CG := classVerts n st.colorsG (st.colorsG.getD q.1.2 0)
        let TG := classVerts n st.colorsG tk
        let TH := classVerts n st.colorsH tk
        let u₀ := TG.getD 0 0
        let u₁ := TG.getD 1 0
        let w₁ := TH.getD 1 0
        if G.adjIndex (CG.headD 0) u₀ != G.adjIndex (CG.headD 0) u₁ then
          H.adjIndex q.2 w₁ ==
            (G.adjIndex q.1.2 u₁ ^^ (solveBits (twinAffineSystem q.1.1)).getD u₀ false)
        else true) htCols2 ?_
      let enc2 := encProd encGraphIsomorphism encUnary
      let enc3 := encProd enc2 encUnary
      have hq3_1 := fst enc3 encUnary
      have hq2_1 := (fst enc2 encUnary).comp hq3_1
      have hfx3 := hfx.comp hq2_1
      have hG3 := encGraphIsomorphism_first_polyTime hfx3
      have hH3 := encGraphIsomorphism_second_polyTime hfx3
      have hu3 := hu.comp hq2_1
      have hz3 := (snd enc2 encUnary).comp hq3_1
      have htk3 := snd enc3 encUnary
      have hCG3 := hCG.comp hq2_1
      have hTG3 := hcls hcG hfx3 htk3
      have hTH3 := hcls hcH hfx3 htk3
      have hv0_3 := listHeadDWithInput hCG3 (const 0)
      have hu0_3 := listGetDWithInput hTG3 (const 0) 0
      have hu1_3 := listGetDWithInput hTG3 (const 1) 0
      have hw1_3 := listGetDWithInput hTH3 (const 1) 0
      have hact := bool_not.comp
        ((Graph.computableInPolyTime_adjIndex hG3 hv0_3 hu0_3).beq
          (Graph.computableInPolyTime_adjIndex hG3 hv0_3 hu1_3))
      have heq_bit := (Graph.computableInPolyTime_adjIndex hH3 hz3 hw1_3).beq
        (bool_xor.comp ((Graph.computableInPolyTime_adjIndex hG3 hu3 hu1_3).prod
          (bitsGetDWithInput (hbits.comp hfx3) hu0_3 false)))
      exact ite hact heq_bit (const true))
    have hbr3 := optionGetDWithInput hfound (const 0)
    exact ite hcond1 hbr1 (ite hcond2 hbr2 hbr3)
  have hver : ComputableInPolyTime
      (fun x => verifyPermIdx x.first x.second
        (twinAffineCandidatePerm x (solveBits (twinAffineSystem x))))
      encGraphIsomorphism encBool := by
    unfold verifyPermIdx
    refine bool_and' (bool_and' (bool_and' (hnH.decide_eq' hn)
      (((length_list encUnary).comp hperm).decide_eq' hn)) ?_) ?_
    · let enc2 := encProd encGraphIsomorphism encUnary
      refine allWithInput (range.comp hn) ?_
      have hp_i := listGetDWithInput (hperm.comp (fst encGraphIsomorphism encUnary))
        (snd encGraphIsomorphism encUnary) 0
      refine bool_and' (hp_i.unary_lt' (hn.comp (fst encGraphIsomorphism encUnary))) ?_
      refine allWithInput (range.comp (hn.comp (fst encGraphIsomorphism encUnary))) ?_
      have hq1 := fst enc2 encUnary
      have hi := (snd encGraphIsomorphism encUnary).comp hq1
      have hj := snd enc2 encUnary
      have hp_i2 := hp_i.comp hq1
      have hp_j2 := listGetDWithInput (hperm.comp ((fst encGraphIsomorphism encUnary).comp hq1))
        hj 0
      exact bool_or' (hi.decide_eq' hj) (bool_not.comp (hp_i2.decide_eq' hp_j2))
    · let enc2 := encProd encGraphIsomorphism encUnary
      refine allWithInput (range.comp hn) ?_
      refine allWithInput (range.comp (hn.comp (fst encGraphIsomorphism encUnary))) ?_
      have hq1 := fst enc2 encUnary
      have hfx2 := (fst encGraphIsomorphism encUnary).comp hq1
      have hG2 := encGraphIsomorphism_first_polyTime hfx2
      have hH2 := encGraphIsomorphism_second_polyTime hfx2
      have hi := (snd encGraphIsomorphism encUnary).comp hq1
      have hj := snd enc2 encUnary
      have hp_i := listGetDWithInput (hperm.comp hfx2) hi 0
      have hp_j := listGetDWithInput (hperm.comp hfx2) hj 0
      exact (Graph.computableInPolyTime_adjIndex hH2 hp_i hp_j).beq
        (Graph.computableInPolyTime_adjIndex hG2 hi hj)
  unfold twinAffineGIDecide
  exact bool_and' (XORSAT.Dense.computableInPolyTime_decide.comp hsys) hver

end TwinAffineSolver

/-- **`twinAffineGIDecide` lies in canonical `MultiTapeTM` polynomial time `P`** over
`encGraphIsomorphism` (`0 TimeM`). -/
theorem mem_P_twinAffineGIDecide :
    {x : Cslib.Complexity.GraphIsomorphismInstance | twinAffineGIDecide x = true} ∈
      Cslib.Complexity.P Cslib.Complexity.encGraphIsomorphism :=
  ⟨twinAffineGIDecide, computableInPolyTime_twinAffineGIDecide, fun _ => Iff.rfl⟩

/-- **Packed Word-RAM (`Basis.standard`) elimination of the pre-extracted `𝔽₂` coset system:**
`XORSATDense.program` decides `Satisfiable (twinAffineSystem x).width (twinAffineSystem x).rows`
in at most
`30 * ((twinAffineSystem x).rows.length + 1) * (2 * x.first.distinctVertices.length + 1)`
standard-basis instructions at every fitting word width `w ≥ 2 * n + 1` when
`twinAffineXORSATInstance x` is placed in memory via `encode` (`1`-WL refinement and row
extraction occur inside `encode`, outside this instruction count, and `XORSATDense.program`
decides coset satisfiability rather than full `twinAffineGIDecide`). -/
theorem decidesInTime_twinAffineXORSAT :
    Cslib.Algorithms.WordRAM.XORSATDense.program.DecidesInTime
      (fun _ x => Cslib.Algorithms.WordRAM.XORSATDense.encode (twinAffineXORSATInstance x))
      {x : Cslib.Complexity.GraphIsomorphismInstance |
        Cslib.Complexity.XORSAT.Dense.Satisfiable
          (twinAffineSystem x).width (twinAffineSystem x).rows}
      (fun x _ => 30 * ((twinAffineSystem x).rows.length + 1) *
        (2 * x.first.distinctVertices.length + 1))
      (fun x w => Cslib.Algorithms.WordRAM.XORSATDense.FitsWidth
        (twinAffineXORSATInstance x) w) := by
  refine Cslib.WordRAM.WordSizeDependentProgram.DecidesInTime.recode
    twinAffineXORSATInstance (fun _ _ => rfl) (fun _ => Iff.rfl)
    (fun x _ => ?_) (fun _ _ h => h) Cslib.Algorithms.WordRAM.XORSATDense.decidesInTime_decide
  dsimp only [twinAffineXORSATInstance]
  have hw : (twinAffineSystem x).width = 2 * x.first.distinctVertices.length := by
    change x.first.distinctVertices.length + x.first.distinctVertices.length =
      2 * x.first.distinctVertices.length
    omega
  rw [hw]

section PackedCalls

open Cslib.Complexity Cslib.Complexity.XORSAT.Dense Cslib.Algorithms.WordRAM

/-- There is at most one equation per gadget/twin pair. These lists select disjoint
colors from a common palette of size `2n`, even on inputs outside the promise. -/
theorem length_rows_twinAffineSystem_le (x : GraphIsomorphismInstance) :
    (twinAffineSystem x).rows.length ≤ x.first.distinctVertices.length ^ 2 := by
  let n := x.first.distinctVertices.length
  let c := (jointWL1Final x).colorsG
  let gs := gadgetColors x.first n c
  let ts := twinColors x.first n c
  have hs : gs.length + ts.length ≤ n + n := by
    have hp := List.length_eq_length_filter_add (l := List.range (n + n))
      (isTwinColor x.first n c)
    rw [List.length_range] at hp
    have hg : gs.length ≤
        ((List.range (n + n)).filter fun i => !isTwinColor x.first n c i).length := by
      dsimp only [gs, gadgetColors]
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left fun _ _ h => (Bool.and_eq_true _ _).mp h |>.2
    dsimp only [ts, twinColors]
    omega
  have hp := (four_mul_le_sq_add gs.length ts.length).trans (Nat.pow_le_pow_left hs 2)
  have hprod : gs.length * ts.length ≤ n ^ 2 := by nlinarith only [hp]
  refine le_trans ?_ hprod
  dsimp only [twinAffineSystem]
  rw [List.length_flatMap]
  refine le_trans (b := (gs.map fun _ => ts.length).sum) ?_ ?_
  · refine List.sum_le_sum fun g _ => ?_
    rw [List.length_map]
    exact List.length_filter_le _ _
  · rw [List.map_const', List.sum_replicate_nat]

/-- The initial decision and the false-bit trials of the self-reduction, in order.
On rejection the list can overestimate demand since witness recovery can be skipped. -/
@[expose] def twinAffineProbes (x : GraphIsomorphismInstance) : List (List Bool) :=
  let q := twinAffineSystem x
  [] :: (List.range q.width).map fun i =>
    ((List.range q.width).take i).foldl (solveBitsStep q) [] ++ [false]

private theorem probe_length_le {x : GraphIsomorphismInstance} {acc : List Bool}
    (h : acc ∈ twinAffineProbes x) : acc.length ≤ (twinAffineSystem x).width := by
  let q := twinAffineSystem x
  have hfold : ∀ (l : List ℕ) (a : List Bool),
      (l.foldl (solveBitsStep q) a).length = a.length + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      intro a
      rw [List.foldl_cons, ih, List.length_cons]
      unfold solveBitsStep
      split <;> simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rcases List.mem_cons.mp h with rfl | h
  · exact Nat.zero_le _
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  rw [List.length_append, hfold, List.length_take, List.length_range]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem packed_end_fits {n w : ℕ} (hw : max 2 (2 * n + 1) ≤ w) :
    Cslib.WordRAM.Fits w (n ^ 2 + (n + n) + 3) := by
  by_cases hz : n = 0
  · subst n
    exact (show Cslib.WordRAM.Fits 2 (0 ^ 2 + (0 + 0) + 3) by decide).mono (by omega)
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  refine Cslib.WordRAM.fits_iff.mpr (lt_of_lt_of_le ?_
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 * n + 1 ≤ w)))
  have hn1 : 1 ≤ n := by omega
  rw [pow_succ (2 : ℕ) (2 * n), Nat.mul_comm 2 n, pow_mul]
  nlinarith [Nat.pow_le_pow_left hn 2]

/-- At `w ≥ max 2 (2n+1)` every decision and bit-recovery call fits, including its
addresses. Each decides extendibility of the proposed prefix. The sum of the separate
packed machine instruction bounds is at most `30 (2n+1)² (n+1)²`. This excludes
refinement, packing, inter-call control and permutation verification. -/
theorem twinAffinePackedCalls_spec (x : GraphIsomorphismInstance) {w : ℕ}
    (hw : max 2 (2 * x.first.distinctVertices.length + 1) ≤ w) :
    let n := x.first.distinctVertices.length
    let q := twinAffineSystem x
    let rows := fun acc => withPrefix q acc
    let input := fun acc => XORSATDense.encode ⟨rows acc,
      width_withPrefix (width_twinAffineSystem x) acc⟩
    let cost := fun acc => 30 * ((rows acc).rows.length + 1) * (q.width + 1)
    (∀ acc ∈ twinAffineProbes x, Cslib.WordRAM.InputFits w (input acc) ∧
      XORSATDense.program.Answers w (input acc)
        (∃ a : List Bool, a.length = q.width ∧ Holds q.rows a ∧
          ∀ i < acc.length, a.getD i false = acc.getD i false) (cost acc)) ∧
    ((twinAffineProbes x).map cost).sum ≤ 30 * (2 * n + 1) ^ 2 * (n + 1) ^ 2 := by
  intro n q rows input cost
  have hwidth : q.width = n + n := rfl
  have hlen (acc) (ha : acc ∈ twinAffineProbes x) :
      (rows acc).rows.length ≤ n ^ 2 + (n + n) := by
    have hp : acc.length ≤ q.width := probe_length_le ha
    have hm : q.rows.length ≤ n ^ 2 := length_rows_twinAffineSystem_le x
    simp only [rows, withPrefix, List.length_append, List.length_map, List.length_range]
    omega
  constructor
  · intro acc ha
    let inst : XORSATDense.Instance :=
      ⟨rows acc, width_withPrefix (width_twinAffineSystem x) acc⟩
    have hfit : XORSATDense.FitsWidth inst w :=
      ⟨show q.width + 1 ≤ w by omega, (packed_end_fits hw).of_le
        (Nat.add_le_add_right (hlen acc ha) 3)⟩
    refine ⟨hfit.inputFits, (XORSATDense.decidesInTime_decide inst w hfit hfit.inputFits).congr ?_⟩
    change Satisfiable q.width (withPrefix q acc).rows ↔ _
    constructor
    · rintro ⟨a, hl, hh⟩
      exact ⟨a, hl, (holds_withPrefix_iff hl (probe_length_le ha)).mp hh⟩
    · rintro ⟨a, hl, hh⟩
      exact ⟨a, hl, (holds_withPrefix_iff hl (probe_length_le ha)).mpr hh⟩
  · let B := 30 * (n ^ 2 + (n + n) + 1) * (q.width + 1)
    refine le_trans (b := ((twinAffineProbes x).map fun _ => B).sum) ?_ ?_
    · exact List.sum_le_sum fun acc ha => Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 30 (Nat.succ_le_succ (hlen acc ha)))
    · have hnum : (twinAffineProbes x).length = q.width + 1 := by simp [twinAffineProbes, q]
      rw [List.map_const', List.sum_replicate_nat, hnum]
      dsimp only [B]
      rw [hwidth]
      exact le_of_eq (by ring)

end PackedCalls

/-- **Uniform polynomial-time `WordRAM` (`Basis.standard`) decision of `twinAffineGIDecide`**
on bit-per-word input `(encGraphIsomorphism x).map Bool.toNat`, obtained from
`mem_P_twinAffineGIDecide` via `Cslib.WordRAM.mem_P_iff_uniformPolynomialTime_standard`
(`OfTuring.simProgram` multi-tape Turing machine simulation lifted to `Basis.standard`;
`0 TimeM`). -/
theorem uniformPolynomialTime_twinAffineGIDecide :
    Cslib.WordRAM.UniformPolynomialTime .standard
      {x : Cslib.Complexity.GraphIsomorphismInstance | twinAffineGIDecide x = true}
      (fun _ x => (Cslib.Complexity.encGraphIsomorphism x).map Bool.toNat)
      (fun x => (Cslib.Complexity.encGraphIsomorphism x).length) :=
  Cslib.WordRAM.mem_P_iff_uniformPolynomialTime_standard.1 mem_P_twinAffineGIDecide

/-! ### Exact completeness on `TwinAffineResolvedGI` and encoded multipede instances -/

section TwinAffineCompleteness

open Cslib.Complexity
open Cslib.Complexity.XORSAT.Dense

private theorem headD_mem_of_ne_nil {l : List ℕ} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a _ => exact List.mem_cons_self ..

private theorem list_eq_of_mem_length_one {l : List ℕ} (h1 : l.length = 1) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  rcases l with _ | ⟨w, _ | _⟩
  · cases h1
  · rw [List.mem_singleton] at ha hb; exact ha.trans hb.symm
  · simp at h1

private theorem list_length_eq_two {l : List ℕ} (h2 : l.length = 2) :
    ∃ a b : ℕ, l = [a, b] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · cases h2
  · cases h2
  · exact ⟨a, b, rfl⟩
  · simp at h2

private theorem bool_eq_not_of_toNat_add_eq_one {a b : Bool} (h : a.toNat + b.toNat = 1) :
    a = !b := by
  revert h; cases a <;> cases b <;> decide

private theorem bool_eq_of_toNat_add_eq {x y b : Bool} (h : x.toNat + y.toNat = b.toNat + b.toNat) :
    x = b ∧ y = b := by
  revert h; cases x <;> cases y <;> cases b <;> decide

private theorem adjIndex_eq_false_of_not_adj (K : Graph) {a b : Fin K.distinctVertices.length}
    (h : ¬ K.induced.Adj (K.vertexEquiv a) (K.vertexEquiv b)) :
    K.adjIndex a.val b.val = false :=
  Bool.eq_false_iff.2 fun hadj => h ((Graph.induced_adj_vertexEquiv K a b).2 hadj)

private theorem idxOf_lt_and_inj {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a b : α}, a ∈ l → b ∈ l →
      l.idxOf a < l.length ∧ (l.idxOf a = l.idxOf b ↔ a = b)
  | [], _, _, ha, _ => absurd ha List.not_mem_nil
  | x :: xs, a, b, ha, hb => by
    simp only [List.idxOf_cons, List.length_cons]
    by_cases hxa : (x == a) = true
    · have hxa_eq : x = a := beq_iff_eq.1 hxa
      subst hxa_eq
      by_cases hxb : (x == b) = true
      · have hxb_eq : x = b := beq_iff_eq.1 hxb
        subst hxb_eq
        simp
      · have hxb_f : (x == b) = false := Bool.eq_false_of_not_eq_true hxb
        have hne : x ≠ b := fun h => by rw [h, beq_self_eq_true] at hxb_f; cases hxb_f
        simp [hxb_f, hne]
    · have hxa_f : (x == a) = false := Bool.eq_false_of_not_eq_true hxa
      have hne_xa : x ≠ a := fun h => by rw [h, beq_self_eq_true] at hxa_f; cases hxa_f
      have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left hne_xa.symm
      by_cases hxb : (x == b) = true
      · have hxb_eq : x = b := beq_iff_eq.1 hxb
        subst hxb_eq
        obtain ⟨hlt, _⟩ := idxOf_lt_and_inj ha' ha'
        simp [hxa_f, hlt, hne_xa.symm]
      · have hxb_f : (x == b) = false := Bool.eq_false_of_not_eq_true hxb
        have hne_xb : x ≠ b := fun h => by rw [h, beq_self_eq_true] at hxb_f; cases hxb_f
        have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left hne_xb.symm
        obtain ⟨hlt, hiff⟩ := idxOf_lt_and_inj ha' hb'
        simp [hxa_f, hxb_f, hlt, hiff]

private theorem countP_range_eq_card_filter (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun i : Fin n => p i.val = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range n).filter p).Nodup := List.nodup_range.filter p
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij (fun (i : Fin n) _ => i.val)
    (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h) (fun u hu => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [List.mem_toFinset, List.mem_range, i.isLt, hi]
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
    exact ⟨⟨u, hu.1⟩, by simp [hu.2], rfl⟩

private theorem wl1Sig_mem_palette (x : GraphIsomorphismInstance) (st : WL1PairState)
    (i : Fin x.first.distinctVertices.length) :
    let n := x.first.distinctVertices.length
    wl1Sig x.first n st.colorsG i.val ∈
      (List.range n).map (wl1Sig x.first n st.colorsG) ++
        (List.range n).map (wl1Sig x.second n st.colorsH) :=
  List.mem_append_left _ (List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩)

private theorem card_pair_inter_neighborFinset (K : Graph)
    {a b v : Fin K.distinctVertices.length} (hab : a ≠ b) :
    ({K.vertexEquiv a, K.vertexEquiv b} ∩
      K.induced.neighborFinset (K.vertexEquiv v)).card =
      (K.adjIndex v.val a.val).toNat + (K.adjIndex v.val b.val).toNat := by
  have hne : K.vertexEquiv a ≠ K.vertexEquiv b := fun h => hab (K.vertexEquiv.injective h)
  have hm0 : K.vertexEquiv a ∈ K.induced.neighborFinset (K.vertexEquiv v) ↔
      K.adjIndex v.val a.val = true := by
    rw [mem_neighborFinset, Graph.induced_adj_vertexEquiv]
  have hm1 : K.vertexEquiv b ∈ K.induced.neighborFinset (K.vertexEquiv v) ↔
      K.adjIndex v.val b.val = true := by
    rw [mem_neighborFinset, Graph.induced_adj_vertexEquiv]
  by_cases b0 : K.adjIndex v.val a.val = true <;> by_cases b1 : K.adjIndex v.val b.val = true
  · have heq : ({K.vertexEquiv a, K.vertexEquiv b} ∩
        K.induced.neighborFinset (K.vertexEquiv v)) = {K.vertexEquiv a, K.vertexEquiv b} :=
      Finset.inter_eq_left.2 fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact hm0.2 b0
        · rw [Finset.mem_singleton.1 hz']; exact hm1.2 b1
    rw [heq, Finset.card_pair hne, b0, b1]; rfl
  · have heq : ({K.vertexEquiv a, K.vertexEquiv b} ∩
        K.induced.neighborFinset (K.vertexEquiv v)) = {K.vertexEquiv a} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hz, hnb⟩ => hz.elim id fun h => absurd (h ▸ hnb) (mt hm1.1 b1),
        fun hz => ⟨Or.inl hz, hz ▸ hm0.2 b0⟩⟩
    rw [heq, Finset.card_singleton, b0, Bool.eq_false_of_not_eq_true b1]; rfl
  · have heq : ({K.vertexEquiv a, K.vertexEquiv b} ∩
        K.induced.neighborFinset (K.vertexEquiv v)) = {K.vertexEquiv b} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hz, hnb⟩ => hz.elim (fun h => absurd (h ▸ hnb) (mt hm0.1 b0)) id,
        fun hz => ⟨Or.inr hz, hz ▸ hm1.2 b1⟩⟩
    rw [heq, Finset.card_singleton, Bool.eq_false_of_not_eq_true b0, b1]; rfl
  · have heq : ({K.vertexEquiv a, K.vertexEquiv b} ∩
        K.induced.neighborFinset (K.vertexEquiv v)) = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) hnb
      · exact b0 (hm0.1 hnb)
      · exact b1 (hm1.1 hnb)
    rw [heq, Finset.card_empty, Bool.eq_false_of_not_eq_true b0,
      Bool.eq_false_of_not_eq_true b1]; rfl

private theorem jointWL1_colorsG_lt (x : GraphIsomorphismInstance) :
    ∀ (r : ℕ) (i : Fin x.first.distinctVertices.length),
      ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i.val 0 <
        x.first.distinctVertices.length + x.first.distinctVertices.length
  | 0, i => by
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate]
    have := i.isLt
    omega
  | r + 1, i => by
    rw [Function.iterate_succ_apply']
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    let n := x.first.distinctVertices.length
    dsimp only [jointWL1Step]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    have hlt := (idxOf_lt_and_inj (wl1Sig_mem_palette x st i) (wl1Sig_mem_palette x st i)).1
    simpa [n] using hlt

private theorem jointWL1_equivariant {x : GraphIsomorphismInstance}
    (σ : Equiv.Perm (Fin x.first.distinctVertices.length))
    (hσ : ∀ i j : Fin x.first.distinctVertices.length,
      x.second.adjIndex (σ i).val (σ j).val = x.first.adjIndex i.val j.val) :
    ∀ (r : ℕ) (i : Fin x.first.distinctVertices.length),
      ((jointWL1Step x)^[r] (jointWL1Init x)).colorsH.getD (σ i).val 0 =
        ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i.val 0
  | 0, i => by
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    rw [List.getD_eq_getElem _ _ (by simp),
      List.getD_eq_getElem _ _ (by simp)]
    simp
  | r + 1, i => by
    rw [Function.iterate_succ_apply']
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    let n := x.first.distinctVertices.length
    have ih := jointWL1_equivariant σ hσ r
    have hsig_eq : wl1Sig x.second n st.colorsH (σ i).val = wl1Sig x.first n st.colorsG i.val := by
      unfold wl1Sig
      rw [ih i]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      rw [countP_range_eq_card_filter, countP_range_eq_card_filter]
      refine Finset.card_bij (fun (j : Fin n) _ => σ.symm j)
        (fun j hj => ?_) (fun _ _ _ _ h => σ.symm.injective h)
        (fun j hj => ⟨σ j, ?_, σ.symm_apply_apply j⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have h1 := hσ i (σ.symm j)
        have h2 := ih (σ.symm j)
        rw [σ.apply_symm_apply] at h1 h2
        rwa [← h1, ← h2]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [hσ i j, ih j]
    dsimp only [jointWL1Step]
    rw [List.getD_eq_getElem _ _ (by simp),
      List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    exact congrArg
      (fun s => List.idxOf s
        ((List.range n).map (wl1Sig x.first n st.colorsG) ++
          (List.range n).map (wl1Sig x.second n st.colorsH))) hsig_eq

private theorem jointWL1_colorsG_eq_iff (x : GraphIsomorphismInstance) :
    ∀ (r : ℕ) (i₁ i₂ : Fin x.first.distinctVertices.length),
      ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i₁.val 0 =
        ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i₂.val 0 ↔
      x.first.induced.refinementColoring (fun _ => ()) r (x.first.vertexEquiv i₁) =
        x.first.induced.refinementColoring (fun _ => ()) r (x.first.vertexEquiv i₂)
  | 0, i₁, i₂ => by
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    rw [List.getD_eq_getElem _ _ (by simp),
      List.getD_eq_getElem _ _ (by simp),
      refinementColoring_zero]
    simp only [List.getElem_replicate, true_iff]
    rfl
  | r + 1, i₁, i₂ => by
    rw [Function.iterate_succ_apply', refinementColoring_succ]
    change (jointWL1Step x ((jointWL1Step x)^[r] (jointWL1Init x))).colorsG.getD i₁.val 0 =
        (jointWL1Step x ((jointWL1Step x)^[r] (jointWL1Init x))).colorsG.getD i₂.val 0 ↔
      @Eq (RefinementColor Unit r × Multiset (RefinementColor Unit r))
        (x.first.induced.refineColoring (x.first.induced.refinementColoring (fun _ => ()) r)
          (x.first.vertexEquiv i₁))
        (x.first.induced.refineColoring (x.first.induced.refinementColoring (fun _ => ()) r)
          (x.first.vertexEquiv i₂))
    rw [refineColoring_eq_refineColoring_iff]
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    let G := x.first
    let n := G.distinctVertices.length
    let χ := G.induced.refinementColoring (fun _ => ()) r
    have ih := jointWL1_colorsG_eq_iff x r
    dsimp only [jointWL1Step]
    rw [List.getD_eq_getElem _ _ (by simp),
      List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    rw [(idxOf_lt_and_inj (wl1Sig_mem_palette x st i₁) (wl1Sig_mem_palette x st i₂)).2]
    unfold wl1Sig
    rw [List.cons.injEq, ih i₁ i₂]
    refine and_congr_right fun _ => ?_
    have hcnt_eq : ∀ (i : Fin n) (j₀ : Fin n),
        ((List.range n).countP fun v =>
          G.adjIndex i.val v && decide (st.colorsG.getD v 0 = st.colorsG.getD j₀.val 0)) =
        Multiset.count (χ (G.vertexEquiv j₀))
          ((G.induced.neighborFinset (G.vertexEquiv i)).val.map χ) := by
      intro i j₀
      rw [countP_range_eq_card_filter, Multiset.count_map, Finset.card_def, Finset.filter_val]
      change (Finset.univ.filter fun j : Fin n =>
          (G.adjIndex i.val j.val &&
            decide (st.colorsG.getD j.val 0 = st.colorsG.getD j₀.val 0)) = true).card =
        ((G.induced.neighborFinset (G.vertexEquiv i)).filter
          (fun w => χ (G.vertexEquiv j₀) = χ w)).card
      refine Finset.card_bij (fun (j : Fin n) _ => G.vertexEquiv j)
        (fun j hj => ?_) (fun _ _ _ _ h => G.vertexEquiv.injective h) (fun w hw => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          decide_eq_true_eq] at hj
        simp only [Finset.mem_filter, mem_neighborFinset, Graph.induced_adj_vertexEquiv]
        exact ⟨hj.1, (ih j₀ j).1 hj.2.symm⟩
      · obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective w
        simp only [Finset.mem_filter, mem_neighborFinset, Graph.induced_adj_vertexEquiv] at hw
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hw.1, (ih j j₀).2 hw.2.symm⟩
    constructor
    · intro hmap
      rw [Multiset.ext]
      intro col
      by_cases hex : ∃ j₀ : Fin n, χ (G.vertexEquiv j₀) = col
      · obtain ⟨j₀, rfl⟩ := hex
        have hk_lt : st.colorsG.getD j₀.val 0 < n + n := jointWL1_colorsG_lt x r j₀
        have hget := congrArg (fun l => l.getD (st.colorsG.getD j₀.val 0) 0) hmap
        have hk_l1 : st.colorsG.getD j₀.val 0 <
            ((List.range (x.first.distinctVertices.length +
              x.first.distinctVertices.length)).map fun k =>
                (List.range x.first.distinctVertices.length).countP fun v =>
                  x.first.adjIndex i₁.val v &&
                    decide (st.colorsG.getD v 0 = k)).length := by
          rw [List.length_map, List.length_range]; exact hk_lt
        have hk_l2 : st.colorsG.getD j₀.val 0 <
            ((List.range (x.first.distinctVertices.length +
              x.first.distinctVertices.length)).map fun k =>
                (List.range x.first.distinctVertices.length).countP fun v =>
                  x.first.adjIndex i₂.val v &&
                    decide (st.colorsG.getD v 0 = k)).length := by
          rw [List.length_map, List.length_range]; exact hk_lt
        rw [List.getD_eq_getElem _ _ hk_l1, List.getD_eq_getElem _ _ hk_l2,
          List.getElem_map, List.getElem_map, List.getElem_range] at hget
        rw [← hcnt_eq i₁ j₀, ← hcnt_eq i₂ j₀]
        exact hget
      · push Not at hex
        have hz1 : Multiset.count col
            ((G.induced.neighborFinset (G.vertexEquiv i₁)).val.map χ) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨w, _, hw⟩
          obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective w
          exact hex j hw
        have hz2 : Multiset.count col
            ((G.induced.neighborFinset (G.vertexEquiv i₂)).val.map χ) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨w, _, hw⟩
          obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective w
          exact hex j hw
        rw [hz1, hz2]
    · intro hmset
      refine List.map_congr_left fun k _ => ?_
      by_cases hex : ∃ j₀ : Fin n, st.colorsG.getD j₀.val 0 = k
      · obtain ⟨j₀, rfl⟩ := hex
        have hmset_c := congrArg (Multiset.count (χ (G.vertexEquiv j₀))) hmset
        change ((List.range n).countP fun v =>
            G.adjIndex i₁.val v && decide (st.colorsG.getD v 0 = st.colorsG.getD j₀.val 0)) =
          ((List.range n).countP fun v =>
            G.adjIndex i₂.val v && decide (st.colorsG.getD v 0 = st.colorsG.getD j₀.val 0))
        rw [hcnt_eq i₁ j₀, hcnt_eq i₂ j₀]
        exact hmset_c
      · push Not at hex
        have hz : ∀ i : Fin n, ((List.range n).countP fun v =>
            G.adjIndex i.val v && decide (st.colorsG.getD v 0 = k)) = 0 := by
          intro i
          rw [countP_range_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro _ hjk
          exact hex j hjk
        change ((List.range n).countP fun v =>
            G.adjIndex i₁.val v && decide (st.colorsG.getD v 0 = k)) =
          ((List.range n).countP fun v =>
            G.adjIndex i₂.val v && decide (st.colorsG.getD v 0 = k))
        rw [hz i₁, hz i₂]

private theorem jointWL1Final_colorsG_eq_iff (x : GraphIsomorphismInstance)
    (i₁ i₂ : Fin x.first.distinctVertices.length) :
    (jointWL1Final x).colorsG.getD i₁.val 0 = (jointWL1Final x).colorsG.getD i₂.val 0 ↔
      x.first.induced.stableColoring (fun _ => ()) (x.first.vertexEquiv i₁) =
        x.first.induced.stableColoring (fun _ => ()) (x.first.vertexEquiv i₂) := by
  unfold jointWL1Final
  rw [jointWL1_colorsG_eq_iff]
  have hcard : Fintype.card {v // v ∈ x.first.vertices} ≤
      x.first.distinctVertices.length + x.first.distinctVertices.length := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    omega
  have hker := x.first.induced.ker_stableColoring (χ₀ := fun _ => ()) hcard
  exact Setoid.ext_iff.1 hker (x.first.vertexEquiv i₁) (x.first.vertexEquiv i₂)

private theorem dot_append : ∀ {c₁ c₂ a₁ a₂ : List Bool},
    c₁.length = a₁.length →
    Cslib.BitString.listDot (c₁ ++ c₂) (a₁ ++ a₂) =
      (Cslib.BitString.listDot c₁ a₁ ^^ Cslib.BitString.listDot c₂ a₂)
  | [], c₂, [], a₂, _ => by simp
  | _ :: _, _, [], _, h => by cases h
  | [], _, _ :: _, _, h => by cases h
  | x :: xs, c₂, y :: ys, a₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, Cslib.BitString.listDot_cons, dot_append h, ← Bool.add_eq_xor]
    exact (add_assoc _ _ _).symm

private theorem dot_range_foldr (k : ℕ) :
    ∀ (a : List Bool) (f : ℕ → Bool),
      Cslib.BitString.listDot ((List.range a.length).map fun j => f (k + j)) a =
        (List.range a.length).foldr (fun j acc => (f (k + j) && a.getD j false) ^^ acc) false
  | [], _ => rfl
  | b :: bs, f => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.foldr_cons, List.foldr_map]
    simp only [Nat.add_zero, Cslib.BitString.listDot_cons, List.getD_cons_zero]
    have hrec1 : List.map ((fun j => f (k + j)) ∘ Nat.succ) (List.range bs.length) =
        (List.range bs.length).map (fun j => f ((k + 1) + j)) :=
      List.map_congr_left fun j _ => by dsimp only [Function.comp_apply]; congr 1; omega
    have hrec2 : (List.range bs.length).foldr
        (fun x acc => (f (k + x.succ) && (b :: bs).getD x.succ false) ^^ acc) false =
        (List.range bs.length).foldr
          (fun j acc => (f ((k + 1) + j) && bs.getD j false) ^^ acc) false := by
      congr 1; funext j acc
      have h1 : k + j.succ = (k + 1) + j := by omega
      rw [h1, List.getD_cons_succ]
    rw [hrec1, dot_range_foldr (k + 1) bs f, hrec2]
    have hmul : ∀ x y z : Bool, x * y + z = ((x && y) ^^ z) := by decide
    exact hmul (f k) b _

private theorem foldr_filter_xor (p g : ℕ → Bool) :
    ∀ l : List ℕ,
      l.foldr (fun v acc => (if p v then g v else false) ^^ acc) false =
        (l.filter p).foldr (fun v acc => g v ^^ acc) false
  | [] => rfl
  | v :: vs => by
    cases hp : p v
    · simp only [List.foldr_cons, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
        Bool.false_xor, foldr_filter_xor p g vs]
    · simp only [List.foldr_cons, List.filter_cons, hp, ↓reduceIte, foldr_filter_xor p g vs]

private theorem mem_classVerts_iff {n : ℕ} {c : List ℕ} {k u : ℕ} :
    u ∈ classVerts n c k ↔ u < n ∧ c.getD u 0 = k := by
  simp [classVerts]

private theorem classVerts_any_eq_decide {n : ℕ} {c : List ℕ} {k j : ℕ} (hj : j < n) :
    (classVerts n c k).any (fun w => decide (j = w)) = decide (c.getD j 0 = k) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, hjw⟩ => (of_decide_eq_true hjw) ▸ (mem_classVerts_iff.1 hw).2,
    fun hc => ⟨j, mem_classVerts_iff.2 ⟨hj, hc⟩, decide_eq_true rfl⟩⟩

private theorem range_filter_decide_eq (n idx : ℕ) (h : idx < n) :
    (List.range n).filter (fun j => decide (j = idx)) = [idx] := by
  induction n with
  | zero => cases h
  | succ m ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hm | rfl
    · simp [ih hm, Nat.ne_of_gt hm]
    · simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil]
      rw [List.filter_eq_nil_iff.2 (fun y hy => by
        simp [Nat.ne_of_lt (List.mem_range.1 hy)]), List.nil_append]

private theorem foldr_xor_congr {α : Type*} (f g : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, f x = g x) →
      l.foldr (fun x acc => f x ^^ acc) false = l.foldr (fun x acc => g x ^^ acc) false
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldr_cons, h x (List.mem_cons_self ..),
      foldr_xor_congr f g xs fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem dot_range_xor_filter (n : ℕ) (p g a : ℕ → Bool) (b : List Bool)
    (hb : b.length = n) (hp : ∀ j < n, p j = g j) :
    Cslib.BitString.listDot ((List.range n).map fun v => p v && a v) b =
      ((List.range n).filter fun j => g j && b.getD j false).foldr
        (fun v acc => a v ^^ acc) false := by
  have hfr := dot_range_foldr 0 b (fun v => p v && a v)
  rw [hb] at hfr
  simp only [Nat.zero_add] at hfr
  rw [hfr, ← foldr_filter_xor (fun j => g j && b.getD j false) a (List.range n)]
  refine foldr_xor_congr _ _ _ fun j hj => ?_
  rw [hp j (List.mem_range.1 hj)]
  cases g j <;> cases b.getD j false <;> cases a j <;> rfl

private theorem classVerts_bij_wl1Class {x : GraphIsomorphismInstance}
    (i : Fin x.first.distinctVertices.length) :
    let G := x.first
    let n := G.distinctVertices.length
    let cG := (jointWL1Final x).colorsG
    let CG := classVerts n cG (cG.getD i.val 0)
    CG.Nodup ∧
      (∀ u, u ∈ CG ↔ ∃ j : Fin n, j.val = u ∧
        G.vertexEquiv j ∈ wl1Class G.induced (G.vertexEquiv i)) ∧
      CG.length = (wl1Class G.induced (G.vertexEquiv i)).card := by
  dsimp only
  let G := x.first
  let n := G.distinctVertices.length
  let cG := (jointWL1Final x).colorsG
  let CG := classVerts n cG (cG.getD i.val 0)
  have hnd : CG.Nodup := List.nodup_range.filter _
  have hmem : ∀ u, u ∈ CG ↔ ∃ j : Fin n, j.val = u ∧
      G.vertexEquiv j ∈ wl1Class G.induced (G.vertexEquiv i) := by
    intro u
    simp only [CG, classVerts, List.mem_filter, List.mem_range, decide_eq_true_eq,
      wl1Class, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, heq⟩
      exact ⟨⟨u, hu⟩, rfl, (jointWL1Final_colorsG_eq_iff x ⟨u, hu⟩ i).1 heq⟩
    · rintro ⟨j, rfl, hcol⟩
      exact ⟨j.isLt, (jointWL1Final_colorsG_eq_iff x j i).2 hcol⟩
  refine ⟨hnd, hmem, ?_⟩
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun u hu => G.vertexEquiv ⟨u, (List.mem_range.1 (List.mem_filter.1
      (List.mem_toFinset.1 hu)).1)⟩)
    (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ h => ?_) (fun w hw => ?_)
  · obtain ⟨j, hj_eq, hj_mem⟩ := (hmem u).1 (List.mem_toFinset.1 hu)
    have hu_lt : u < n := List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hu)).1
    have hfin : (⟨u, hu_lt⟩ : Fin n) = j := Fin.ext hj_eq.symm
    rwa [hfin]
  · exact congrArg Fin.val (G.vertexEquiv.injective h)
  · obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective w
    exact ⟨j.val, List.mem_toFinset.2 ((hmem j.val).2 ⟨j, rfl, hw⟩), rfl⟩

private theorem adjIndex_comm (K : Graph) (a b : ℕ) :
    K.adjIndex a b = K.adjIndex b a := by
  rw [Bool.eq_iff_iff, Graph.adjIndex, Graph.adjIndex, Graph.adjBool_eq_true_iff,
    Graph.adjBool_eq_true_iff]
  exact K.toSimpleGraph.adj_comm _ _

private theorem adjIndex_self (K : Graph) (a : ℕ) :
    K.adjIndex a a = false := by
  rw [Graph.adjIndex, Graph.adjBool_eq_false_iff]
  exact K.toSimpleGraph.loopless.irrefl _

private theorem adjIndex_eq_true_of_pair_mem (K : Graph) {a b x y : ℕ}
    (hadj : K.adjIndex a b = true) (hx : x ∈ [a, b]) (hy : y ∈ [a, b]) (hne : x ≠ y) :
    K.adjIndex x y = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · exact hadj
  · rwa [adjIndex_comm]
  · exact absurd rfl hne

private theorem bne_eq_true_iff_toNat_add_eq_one {a b : Bool} :
    (a != b) = true ↔ a.toNat + b.toNat = 1 := by
  cases a <;> cases b <;> decide

private theorem twinAffine_xor_step (s a₀ f b₀ bS bU : Bool)
    (h : (a₀ ^^ f) = (b₀ != (s ^^ bS))) :
    (s ^^ (bU ^^ bS ^^ (b₀ ^^ f))) = (bU ^^ a₀) := by
  revert h; cases s <;> cases a₀ <;> cases f <;> cases b₀ <;> cases bS <;> cases bU <;> decide

private theorem card_wl1Class_inter_neighborFinset_eq (K : Graph)
    {v₁ v₂ u : Fin K.distinctVertices.length}
    (hcol : K.induced.stableColoring (fun _ => ()) (K.vertexEquiv v₁) =
      K.induced.stableColoring (fun _ => ()) (K.vertexEquiv v₂)) :
    (wl1Class K.induced (K.vertexEquiv u) ∩ K.induced.neighborFinset (K.vertexEquiv v₁)).card =
      (wl1Class K.induced (K.vertexEquiv u) ∩
        K.induced.neighborFinset (K.vertexEquiv v₂)).card := by
  have heq := isEquitable_iff_card_filter.1
    (K.induced.isEquitable_stableColoring (χ₀ := fun _ => ())) hcol
    (K.induced.stableColoring (fun _ => ()) (K.vertexEquiv u))
  have hint : ∀ v, (K.induced.neighborFinset (K.vertexEquiv v)).filter
      (fun y => K.induced.stableColoring (fun _ => ()) y =
        K.induced.stableColoring (fun _ => ()) (K.vertexEquiv u)) =
      wl1Class K.induced (K.vertexEquiv u) ∩ K.induced.neighborFinset (K.vertexEquiv v) := by
    intro v; ext y; simp [wl1Class, and_comm]
  simpa only [hint] using heq

private theorem twinPair_equitable (K : Graph) {c : List ℕ}
    (hc : ∀ i₁ i₂ : Fin K.distinctVertices.length, c.getD i₁.val 0 = c.getD i₂.val 0 ↔
      K.induced.stableColoring (fun _ => ()) (K.vertexEquiv i₁) =
        K.induced.stableColoring (fun _ => ()) (K.vertexEquiv i₂))
    {k : ℕ} {a b : Fin K.distinctVertices.length} (hab : a ≠ b)
    (hcls : classVerts K.distinctVertices.length c k = [a.val, b.val])
    {v₁ v₂ : Fin K.distinctVertices.length} (hv : c.getD v₁.val 0 = c.getD v₂.val 0) :
    ((K.adjIndex v₁.val a.val).toNat + (K.adjIndex v₁.val b.val).toNat =
      (K.adjIndex v₂.val a.val).toNat + (K.adjIndex v₂.val b.val).toNat) ∧
    (wl1Class K.induced (K.vertexEquiv a) ∩
      K.induced.neighborFinset (K.vertexEquiv v₁)).card =
      (K.adjIndex v₁.val a.val).toNat + (K.adjIndex v₁.val b.val).toNat := by
  have hka : c.getD a.val 0 = k := (mem_classVerts_iff.1 (by rw [hcls]; simp)).2
  have hpair : wl1Class K.induced (K.vertexEquiv a) = {K.vertexEquiv a, K.vertexEquiv b} := by
    ext z
    obtain ⟨j, rfl⟩ := K.vertexEquiv.surjective z
    have hj_mem : c.getD j.val 0 = k ↔ j.val ∈ [a.val, b.val] := by
      rw [← hcls, mem_classVerts_iff]
      exact ⟨fun h => ⟨j.isLt, h⟩, fun h => h.2⟩
    simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and, ← hc j a, hka, hj_mem,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton,
      K.vertexEquiv.injective.eq_iff, Fin.ext_iff]
  have hcard : ∀ v, (wl1Class K.induced (K.vertexEquiv a) ∩
      K.induced.neighborFinset (K.vertexEquiv v)).card =
      (K.adjIndex v.val a.val).toNat + (K.adjIndex v.val b.val).toNat := by
    intro v; rw [hpair]; exact card_pair_inter_neighborFinset K hab
  have heq := card_wl1Class_inter_neighborFinset_eq K (u := a) ((hc v₁ v₂).1 hv)
  rw [hcard v₁, hcard v₂] at heq
  exact ⟨heq, hcard v₁⟩

private theorem isTwinColor_iff (x : GraphIsomorphismInstance)
    (i : Fin x.first.distinctVertices.length) :
    isTwinColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD i.val 0) = true ↔
      IsWL1Twin x.first.induced (x.first.vertexEquiv i) := by
  obtain ⟨_, hmem, hlen_eq⟩ := classVerts_bij_wl1Class i
  unfold isTwinColor IsWL1Twin
  simp only [Bool.and_eq_true, decide_eq_true_eq, hlen_eq]
  refine and_congr_right fun hcard2 => ?_
  rw [← hlen_eq] at hcard2
  obtain ⟨u₀, u₁, hCG⟩ := list_length_eq_two hcard2
  rw [hCG] at hmem ⊢
  obtain ⟨j₀, rfl, hj0⟩ := (hmem u₀).1 (by simp)
  obtain ⟨j₁, rfl, hj1⟩ := (hmem u₁).1 (by simp)
  have hi_mem : i.val ∈ [j₀.val, j₁.val] := (hmem i.val).2 ⟨i, rfl, by simp [wl1Class]⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, ← Graph.induced_adj_vertexEquiv]
  constructor
  · intro hadj01
    rcases List.mem_cons.1 hi_mem with hi0 | hi1
    · exact ⟨x.first.vertexEquiv j₁, hj1, (Fin.ext hi0).symm ▸ hadj01⟩
    · rw [List.mem_singleton] at hi1
      exact ⟨x.first.vertexEquiv j₀, hj0, (Fin.ext hi1).symm ▸ hadj01.symm⟩
  · rintro ⟨w, hw, hadj⟩
    obtain ⟨jw, rfl⟩ := x.first.vertexEquiv.surjective w
    have hjw_mem : jw.val ∈ [j₀.val, j₁.val] := (hmem jw.val).2 ⟨jw, rfl, hw⟩
    have hne := x.first.induced.ne_of_adj hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem hjw_mem
    rcases hi_mem with hi | hi <;> rcases hjw_mem with hjw | hjw
    · exact absurd (congrArg x.first.vertexEquiv (Fin.ext (hi.trans hjw.symm))) hne
    · exact (Fin.ext hi).symm ▸ (Fin.ext hjw).symm ▸ hadj
    · exact (Fin.ext hi).symm ▸ (Fin.ext hjw).symm ▸ hadj.symm
    · exact absurd (congrArg x.first.vertexEquiv (Fin.ext (hi.trans hjw.symm))) hne

private theorem isGadgetColor_iff (x : GraphIsomorphismInstance)
    (i : Fin x.first.distinctVertices.length) :
    isGadgetColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD i.val 0) = true ↔
      IsWL1Gadget x.first.induced (x.first.vertexEquiv i) := by
  obtain ⟨_, _, hlen_eq⟩ := classVerts_bij_wl1Class i
  unfold isGadgetColor IsWL1Gadget
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, isTwinColor_iff, hlen_eq]

private theorem isGadgetColor_of_len_ne_one_of_not_twin (G : Graph) {n : ℕ}
    {c : List ℕ} {i : ℕ} (hi : i < n)
    (h1 : (classVerts n c (c.getD i 0)).length ≠ 1)
    (ht : isTwinColor G n c (c.getD i 0) ≠ true) :
    isGadgetColor G n c (c.getD i 0) = true := by
  have hpos : 1 ≤ (classVerts n c (c.getD i 0)).length :=
    List.length_pos_of_mem (mem_classVerts_iff.2 ⟨hi, rfl⟩)
  simp only [isGadgetColor, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨by omega, Bool.eq_false_of_not_eq_true ht⟩

private structure TwinPair (G H : Graph) {n : ℕ} (cG cH : List ℕ)
    (σ₀ : Equiv.Perm (Fin n)) (tk : ℕ) where
  u₀ : Fin n
  u₁ : Fin n
  w₀ : Fin n
  w₁ : Fin n
  hTG : classVerts n cG tk = [u₀.val, u₁.val]
  hTH : classVerts n cH tk = [w₀.val, w₁.val]
  hne_u : u₀ ≠ u₁
  hne_w : w₀ ≠ w₁
  hadjG : G.adjIndex u₀.val u₁.val = true
  hadjH : H.adjIndex w₀.val w₁.val = true
  hcol_u0 : cG.getD u₀.val 0 = tk
  hcol_u1 : cG.getD u₁.val 0 = tk
  hor : (σ₀ u₀ = w₀ ∧ σ₀ u₁ = w₁) ∨ (σ₀ u₀ = w₁ ∧ σ₀ u₁ = w₀)

private def gadgetMatchPred (G H : Graph) (n : ℕ) (cG cH : List ℕ) (a : List Bool)
    (u v₀ z : ℕ) : Bool :=
  (twinColors G n cG).all fun tk =>
    let TG := classVerts n cG tk
    let TH := classVerts n cH tk
    let u₀ := TG.getD 0 0
    let u₁ := TG.getD 1 0
    let w₁ := TH.getD 1 0
    if G.adjIndex v₀ u₀ != G.adjIndex v₀ u₁ then
      H.adjIndex z w₁ == (G.adjIndex u u₁ ^^ a.getD u₀ false)
    else true

/-- **Exact completeness on `TwinAffineResolvedGI`:** whenever `x` is twin-affine resolved,
`twinAffineGIDecide x = true` iff `x ∈ GraphIsomorphism`. -/
theorem twinAffineGIDecide_eq_true_iff_of_twinAffineResolved
    {x : GraphIsomorphismInstance} (hx : TwinAffineResolvedGI x) :
    twinAffineGIDecide x = true ↔ x ∈ GraphIsomorphism := by
  refine ⟨twinAffineGIDecide_sound, fun hiso => ?_⟩
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  have hnH : H.distinctVertices.length = n :=
    length_distinctVertices_eq_of_mem_GraphIsomorphism hiso
  obtain ⟨σ₀, hσ₀⟩ := (mem_GraphIsomorphism_iff_exists_perm hnH).1 hiso
  let ψ : G.induced ≃g H.induced :=
    ⟨G.vertexEquiv.symm.trans (σ₀.trans ((finCongr hnH.symm).trans H.vertexEquiv)),
      fun {u v} => by
        obtain ⟨a, rfl⟩ := G.vertexEquiv.surjective u
        obtain ⟨b, rfl⟩ := G.vertexEquiv.surjective v
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        rw [Graph.induced_adj_vertexEquiv, Graph.induced_adj_vertexEquiv]
        exact Bool.eq_iff_iff.1 (hσ₀ a b)⟩
  have hψ_apply : ∀ i : Fin n,
      ψ (G.vertexEquiv i) = H.vertexEquiv ⟨(σ₀ i).val, (σ₀ i).isLt.trans_eq hnH.symm⟩ := by
    intro i
    simp only [ψ, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply, finCongr_apply]
    rfl
  let st := jointWL1Final x
  have hequiv : ∀ i : Fin n, st.colorsH.getD (σ₀ i).val 0 = st.colorsG.getD i.val 0 :=
    jointWL1_equivariant σ₀ hσ₀ (n + n)
  have hCH_mem : ∀ (k w : ℕ), w ∈ classVerts n st.colorsH k ↔
      ∃ i : Fin n, (σ₀ i).val = w ∧ i.val ∈ classVerts n st.colorsG k := by
    intro k w
    simp only [mem_classVerts_iff]
    constructor
    · rintro ⟨hw, hcol⟩
      let i := σ₀.symm ⟨w, hw⟩
      have hval : (σ₀ i).val = w := congrArg Fin.val (σ₀.apply_symm_apply _)
      refine ⟨i, hval, i.isLt, ?_⟩
      rw [← hequiv i, hval, hcol]
    · rintro ⟨i, rfl, _, hcol⟩
      exact ⟨(σ₀ i).isLt, (hequiv i).trans hcol⟩
  have hCH_len : ∀ k, (classVerts n st.colorsH k).length = (classVerts n st.colorsG k).length := by
    intro k
    simp only [classVerts, ← List.countP_eq_length_filter, countP_range_eq_card_filter,
      decide_eq_true_eq]
    refine Finset.card_bij (fun (j : Fin n) _ => σ₀.symm j)
      (fun j hj => ?_) (fun _ _ _ _ h => σ₀.symm.injective h)
      (fun j hj => ⟨σ₀ j, ?_, σ₀.symm_apply_apply j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [← hequiv (σ₀.symm j), σ₀.apply_symm_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [hequiv j]
  have htwin_iff := isTwinColor_iff x
  have hgadget_iff := isGadgetColor_iff x
  have htwin_pair : ∀ {tk : ℕ}, isTwinColor G n st.colorsG tk = true →
      TwinPair G H st.colorsG st.colorsH σ₀ tk := by
    intro tk htk
    have hndG : (classVerts n st.colorsG tk).Nodup := List.nodup_range.filter _
    have hndH : (classVerts n st.colorsH tk).Nodup := List.nodup_range.filter _
    simp only [isTwinColor, Bool.and_eq_true, decide_eq_true_eq] at htk
    let TG := classVerts n st.colorsG tk; let TH := classVerts n st.colorsH tk
    have hTG : classVerts n st.colorsG tk = [TG.getD 0 0, TG.getD 1 0] := by
      obtain ⟨a, b, hab⟩ := list_length_eq_two htk.1; dsimp only [TG]; rw [hab]; rfl
    have hTH : classVerts n st.colorsH tk = [TH.getD 0 0, TH.getD 1 0] := by
      obtain ⟨a, b, hab⟩ := list_length_eq_two ((hCH_len tk).trans htk.1)
      dsimp only [TH]; rw [hab]; rfl
    have hTG_mem : ∀ z ∈ [TG.getD 0 0, TG.getD 1 0], z < n ∧ st.colorsG.getD z 0 = tk :=
      fun z hz => mem_classVerts_iff.1 (by rw [hTG]; exact hz)
    have hTH_mem : ∀ z ∈ [TH.getD 0 0, TH.getD 1 0], z < n ∧ st.colorsH.getD z 0 = tk :=
      fun z hz => mem_classVerts_iff.1 (by rw [hTH]; exact hz)
    have hm_u0 := hTG_mem (TG.getD 0 0) (by simp); have hm_u1 := hTG_mem (TG.getD 1 0) (by simp)
    have hm_w0 := hTH_mem (TH.getD 0 0) (by simp); have hm_w1 := hTH_mem (TH.getD 1 0) (by simp)
    let u₀ : Fin n := ⟨TG.getD 0 0, hm_u0.1⟩; let u₁ : Fin n := ⟨TG.getD 1 0, hm_u1.1⟩
    let w₀ : Fin n := ⟨TH.getD 0 0, hm_w0.1⟩; let w₁ : Fin n := ⟨TH.getD 1 0, hm_w1.1⟩
    have hne_u : u₀ ≠ u₁ := fun h => by
      rw [hTG, List.nodup_cons, List.mem_singleton] at hndG; exact hndG.1 (congrArg Fin.val h)
    have hne_w : w₀ ≠ w₁ := fun h => by
      rw [hTH, List.nodup_cons, List.mem_singleton] at hndH; exact hndH.1 (congrArg Fin.val h)
    have hs_mem : ∀ u : Fin n, u.val ∈ [u₀.val, u₁.val] → σ₀ u = w₀ ∨ σ₀ u = w₁ := by
      intro u hu
      have hm : (σ₀ u).val ∈ [w₀.val, w₁.val] := by
        rw [← hTH]; exact (hCH_mem tk _).2 ⟨u, rfl, by rw [hTG]; exact hu⟩
      simpa only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] using hm
    have hor : (σ₀ u₀ = w₀ ∧ σ₀ u₁ = w₁) ∨ (σ₀ u₀ = w₁ ∧ σ₀ u₁ = w₀) := by
      rcases hs_mem u₀ (by simp) with h0 | h0 <;> rcases hs_mem u₁ (by simp) with h1 | h1
      · exact absurd (σ₀.injective (h0.trans h1.symm)) hne_u
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact absurd (σ₀.injective (h0.trans h1.symm)) hne_u
    have hadjH : H.adjIndex w₀.val w₁.val = true := by
      rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [← h0, ← h1, hσ₀]; exact htk.2
      · rw [adjIndex_comm, ← h0, ← h1, hσ₀]; exact htk.2
    exact ⟨u₀, u₁, w₀, w₁, hTG, hTH, hne_u, hne_w, htk.2, hadjH, hm_u0.2, hm_u1.2, hor⟩
  have htwin_equit_G : ∀ {tk : ℕ} (tp : TwinPair G H st.colorsG st.colorsH σ₀ tk)
      {v₁ v₂ : Fin n}, st.colorsG.getD v₁.val 0 = st.colorsG.getD v₂.val 0 →
      ((G.adjIndex v₁.val tp.u₀.val).toNat + (G.adjIndex v₁.val tp.u₁.val).toNat =
        (G.adjIndex v₂.val tp.u₀.val).toNat + (G.adjIndex v₂.val tp.u₁.val).toNat) ∧
      (wl1Class G.induced (G.vertexEquiv tp.u₀) ∩
        G.induced.neighborFinset (G.vertexEquiv v₁)).card =
        (G.adjIndex v₁.val tp.u₀.val).toNat + (G.adjIndex v₁.val tp.u₁.val).toNat :=
    fun {tk} tp {v₁ v₂} hv =>
      twinPair_equitable G (jointWL1Final_colorsG_eq_iff x) tp.hne_u tp.hTG hv
  have htwin_opp : ∀ {tk : ℕ} (tp : TwinPair G H st.colorsG st.colorsH σ₀ tk)
      {v₁ v₂ : Fin n}, st.colorsG.getD v₁.val 0 = st.colorsG.getD v₂.val 0 →
      (G.adjIndex v₂.val tp.u₀.val != G.adjIndex v₂.val tp.u₁.val) = true →
      G.adjIndex v₁.val tp.u₀.val = !G.adjIndex v₁.val tp.u₁.val :=
    fun {tk} tp {v₁ v₂} hv hact => bool_eq_not_of_toNat_add_eq_one
      ((htwin_equit_G tp hv).1.trans (bne_eq_true_iff_toNat_add_eq_one.1 hact))
  have hgadget_heads : ∀ {gk : ℕ}, isGadgetColor G n st.colorsG gk = true →
      (classVerts n st.colorsG gk).headD 0 ∈ classVerts n st.colorsG gk ∧
      (classVerts n st.colorsG gk).headD 0 < n ∧
      st.colorsG.getD ((classVerts n st.colorsG gk).headD 0) 0 = gk ∧
      ∃ iStar : Fin n, (σ₀ iStar).val = (classVerts n st.colorsH gk).headD 0 ∧
        iStar.val ∈ classVerts n st.colorsG gk := by
    intro gk hgk
    have hCG_ge2 : 2 ≤ (classVerts n st.colorsG gk).length := by
      simp only [isGadgetColor, Bool.and_eq_true, decide_eq_true_eq] at hgk; exact hgk.1
    have hCG_ne : classVerts n st.colorsG gk ≠ [] := by
      intro h; rw [h] at hCG_ge2; cases hCG_ge2
    have hCH_ne : classVerts n st.colorsH gk ≠ [] := by
      intro h; have h2 := hCH_len gk; rw [h, List.length_nil] at h2; omega
    have hv0 := headD_mem_of_ne_nil hCG_ne
    exact ⟨hv0, (mem_classVerts_iff.1 hv0).1, (mem_classVerts_iff.1 hv0).2,
      (hCH_mem gk _).1 (headD_mem_of_ne_nil hCH_ne)⟩
  -- Step 1: Construct a satisfying assignment `aStar` of `twinAffineSystem x` from `σ₀`
  let aStar₁ : List Bool := (List.range n).map fun i =>
    let CH := classVerts n st.colorsH (st.colorsG.getD i 0)
    if hi : i < n then decide ((σ₀ ⟨i, hi⟩).val = CH.getD 1 0) else false
  let aStar₂ : List Bool := (List.range n).map fun v =>
    let CH := classVerts n st.colorsH (st.colorsG.getD v 0)
    if hv : v < n then decide ((σ₀ ⟨v, hv⟩).val = CH.headD 0) else false
  have hsat_sys : Satisfiable (twinAffineSystem x).width (twinAffineSystem x).rows := by
    refine ⟨aStar₁ ++ aStar₂, by simp [twinAffineSystem, aStar₁, aStar₂, G, n], ?_⟩
    intro e he
    dsimp only [twinAffineSystem] at he
    rw [List.mem_flatMap] at he
    obtain ⟨gk, hgk_mem, he'⟩ := he
    rw [List.mem_map] at he'
    obtain ⟨tk, htk_filt, rfl⟩ := he'
    simp only [List.mem_filter, twinColors, gadgetColors, List.mem_range] at hgk_mem htk_filt
    obtain ⟨_, hgk⟩ := hgk_mem
    obtain ⟨⟨_, htk⟩, hact_v0⟩ := htk_filt
    have tp := htwin_pair htk
    obtain ⟨_, hv0_lt, hv0_col, iStar, hiStar_eq, hiStar_mem⟩ := hgadget_heads hgk
    let CG := classVerts n st.colorsG gk
    let v₀ := CG.headD 0
    let z₀ := (classVerts n st.colorsH gk).headD 0
    change Cslib.BitString.listDot (twinAffineEqRow G H n st.colorsG st.colorsH gk tk).coeffs
        (aStar₁ ++ aStar₂) =
      (twinAffineEqRow G H n st.colorsG st.colorsH gk tk).rhs
    dsimp only [twinAffineEqRow]
    rw [tp.hTG] at hact_v0
    rw [tp.hTG, tp.hTH]
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hact_v0 ⊢
    rw [dot_append (by rw [List.length_map, List.length_range]; simp [aStar₁])]
    have hd1 : Cslib.BitString.listDot ((List.range n).map fun i => decide (i = tp.u₀.val)) aStar₁ =
        decide ((σ₀ tp.u₀).val = tp.w₁.val) := by
      have hlen1 : aStar₁.length = n := by simp [aStar₁]
      rw [show ((List.range n).map fun i => decide (i = tp.u₀.val)) =
          (prefixUnitRow n tp.u₀.val false).coeffs from rfl,
        dot_prefixUnitRow hlen1 tp.u₀.isLt,
        List.getD_eq_getElem _ _ (by rw [hlen1]; exact tp.u₀.isLt)]
      dsimp only [aStar₁]
      rw [List.getElem_map, List.getElem_range, dite_eq_left tp.u₀.isLt,
        tp.hcol_u0, tp.hTH]
      rfl
    have hd2 : Cslib.BitString.listDot ((List.range n).map fun v =>
        CG.any (fun w => decide (v = w)) && (G.adjIndex v tp.u₁.val != G.adjIndex v₀ tp.u₁.val))
        aStar₂ = (G.adjIndex iStar.val tp.u₁.val != G.adjIndex v₀ tp.u₁.val) := by
      have hlen2 : aStar₂.length = n := by simp [aStar₂]
      rw [dot_range_xor_filter n _ (fun j => decide (st.colorsG.getD j 0 = gk)) _ aStar₂ hlen2
        fun _ hj => classVerts_any_eq_decide hj]
      have hfilt : (List.range n).filter (fun j => decide (st.colorsG.getD j 0 = gk) &&
          aStar₂.getD j false) = [iStar.val] := by
        rw [← range_filter_decide_eq n iStar.val iStar.isLt]
        refine List.filter_congr fun j hj => ?_
        have hj_lt : j < n := List.mem_range.1 hj
        rw [List.getD_eq_getElem (l := aStar₂) (n := j) (hn := by rw [hlen2]; exact hj_lt)]
        dsimp only [aStar₂]
        rw [List.getElem_map, List.getElem_range, dite_eq_left hj_lt]
        by_cases hc : st.colorsG.getD j 0 = gk
        · rw [decide_eq_true hc, Bool.true_and, hc, ← hiStar_eq]
          exact decide_eq_decide.2
            ⟨fun h => congrArg Fin.val (σ₀.injective (Fin.ext h)), fun h => by subst h; rfl⟩
        · rw [decide_eq_false hc, Bool.false_and, eq_comm, decide_eq_false]
          intro h; exact hc (h ▸ (mem_classVerts_iff.1 hiStar_mem).2)
      rw [hfilt, List.foldr_cons, List.foldr_nil, Bool.xor_false]
    rw [hd1, hd2]
    have hiStar_opp : G.adjIndex iStar.val tp.u₀.val = !G.adjIndex iStar.val tp.u₁.val :=
      htwin_opp tp (v₁ := iStar) (v₂ := ⟨v₀, hv0_lt⟩)
        ((mem_classVerts_iff.1 hiStar_mem).2.trans hv0_col.symm) hact_v0
    change (decide ((σ₀ tp.u₀).val = tp.w₁.val) ^^
        (G.adjIndex iStar.val tp.u₁.val != G.adjIndex v₀ tp.u₁.val)) =
      (G.adjIndex v₀ tp.u₁.val != H.adjIndex z₀ tp.w₁.val)
    rcases tp.hor with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
    · have hz0_w1 : H.adjIndex z₀ tp.w₁.val = G.adjIndex iStar.val tp.u₁.val := by
        dsimp only [z₀]; rw [← hiStar_eq, ← hs1, hσ₀]
      rw [hs0, decide_eq_false (Fin.val_ne_of_ne tp.hne_w), hz0_w1]
      cases G.adjIndex iStar.val tp.u₁.val <;> cases G.adjIndex v₀ tp.u₁.val <;> rfl
    · have hz0_w1 : H.adjIndex z₀ tp.w₁.val = !G.adjIndex iStar.val tp.u₁.val := by
        dsimp only [z₀]; rw [← hiStar_eq, ← hs0, hσ₀]; exact hiStar_opp
      rw [hs0, decide_eq_true rfl, hz0_w1]
      cases G.adjIndex iStar.val tp.u₁.val <;> cases G.adjIndex v₀ tp.u₁.val <;> rfl
  -- Step 2: `XORSAT.Dense.decide` accepts `twinAffineSystem x`, and `solveBits` gives a solution
  have hw_sys : Width (twinAffineSystem x).width (twinAffineSystem x).rows :=
    width_twinAffineSystem x
  have hdec_true : XORSAT.Dense.decide (twinAffineSystem x) = true :=
    (XORSAT.Dense.decide_eq_true_iff _).2 ⟨hw_sys, hsat_sys⟩
  obtain ⟨ha_len, ha_holds⟩ := solveBits_spec hw_sys hsat_sys
  let a := solveBits (twinAffineSystem x)
  let perm := twinAffineCandidatePerm x a
  have hperm_len : perm.length = n := by simp [perm, twinAffineCandidatePerm, G, n]
  have hperm_get : ∀ i : Fin n, perm.getD i.val 0 =
      (let k := st.colorsG.getD i.val 0
       let CG := classVerts n st.colorsG k
       let CH := classVerts n st.colorsH k
       if decide (CG.length = 1) then CH.headD 0
       else if isTwinColor G n st.colorsG k then
         let u₀ := CG.getD 0 0
         if ((!decide (i.val = u₀)) ^^ a.getD u₀ false) then CH.getD 1 0 else CH.getD 0 0
       else
         (CH.find? (gadgetMatchPred G H n st.colorsG st.colorsH a i.val (CG.headD 0))).getD 0) := by
    intro i
    change ((List.range n).map _).getD i.val 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    rfl
  have hperm_twin : ∀ {i : Fin n} {tk : ℕ} (htk : st.colorsG.getD i.val 0 = tk)
      (tp : TwinPair G H st.colorsG st.colorsH σ₀ tk),
      isTwinColor G n st.colorsG tk = true →
      perm.getD i.val 0 =
        if ((!decide (i.val = tp.u₀.val)) ^^ a.getD tp.u₀.val false) then
          tp.w₁.val else tp.w₀.val := by
    intro i tk htk tp ht
    have hlen2 : (classVerts n st.colorsG tk).length = 2 := by rw [tp.hTG]; rfl
    rw [hperm_get i]
    dsimp only
    rw [htk]
    simp only [hlen2, show decide (2 = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, ht]
    rw [tp.hTG, tp.hTH]
    rfl
  have hperm_gadget : ∀ {i : Fin n},
      isGadgetColor G n st.colorsG (st.colorsG.getD i.val 0) = true →
      perm.getD i.val 0 =
        ((classVerts n st.colorsH (st.colorsG.getD i.val 0)).find?
          (gadgetMatchPred G H n st.colorsG st.colorsH a i.val
            ((classVerts n st.colorsG (st.colorsG.getD i.val 0)).headD 0))).getD 0 := by
    intro i hug
    simp only [isGadgetColor, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hug
    rw [hperm_get i]
    simp only [show decide ((classVerts n st.colorsG (st.colorsG.getD i.val 0)).length = 1) =
        false from decide_eq_false (by omega),
      hug.2, Bool.false_eq_true, ↓reduceIte]
  -- Step 3: Every gadget vertex `u` maps into `CH` and matches all active twins under `a`
  have hperm_gadget_ok : ∀ {u : Fin n},
      isGadgetColor G n st.colorsG (st.colorsG.getD u.val 0) = true →
      perm.getD u.val 0 ∈ classVerts n st.colorsH (st.colorsG.getD u.val 0) ∧
      ∀ {tk : ℕ} (tp : TwinPair G H st.colorsG st.colorsH σ₀ tk),
        tk ∈ twinColors G n st.colorsG →
        (G.adjIndex ((classVerts n st.colorsG (st.colorsG.getD u.val 0)).headD 0) tp.u₀.val !=
          G.adjIndex ((classVerts n st.colorsG (st.colorsG.getD u.val 0)).headD 0)
            tp.u₁.val) = true →
        H.adjIndex (perm.getD u.val 0) tp.w₁.val =
          (G.adjIndex u.val tp.u₁.val ^^ a.getD tp.u₀.val false) := by
    intro u hug
    let gk := st.colorsG.getD u.val 0
    let CG := classVerts n st.colorsG gk
    let CH := classVerts n st.colorsH gk
    let v₀ := CG.headD 0
    let z₀ := CH.headD 0
    obtain ⟨_, hv0_lt, hv0_col, iStar, hiStar_eq, hiStar_mem⟩ := hgadget_heads hug
    have hug_ind : IsWL1Gadget G.induced (G.vertexEquiv u) := (hgadget_iff u).1 hug
    have hv0_ind_col : G.induced.stableColoring (fun _ => ()) (G.vertexEquiv ⟨v₀, hv0_lt⟩) =
        G.induced.stableColoring (fun _ => ()) (G.vertexEquiv u) :=
      (jointWL1Final_colorsG_eq_iff x ⟨v₀, hv0_lt⟩ u).1 hv0_col
    have hiStar_ind_col : G.induced.stableColoring (fun _ => ()) (G.vertexEquiv iStar) =
        G.induced.stableColoring (fun _ => ()) (G.vertexEquiv u) :=
      (jointWL1Final_colorsG_eq_iff x iStar u).1 (mem_classVerts_iff.1 hiStar_mem).2
    have hadj_dec : ∀ (x₁ x₂ : Fin n)
        (inst : Decidable (G.induced.Adj (G.vertexEquiv x₁) (G.vertexEquiv x₂))),
        @decide _ inst = G.adjIndex x₁.val x₂.val := fun x₁ x₂ inst => by
      rw [Bool.eq_iff_iff, @decide_eq_true_eq _ inst, Graph.induced_adj_vertexEquiv]
    let vs : List ℕ := CG.filter fun v => (a.drop n).getD v false
    have hcomb_exists : ∀ l : List ℕ, (∀ v ∈ l, v ∈ CG) →
        ∃ uComb : Fin n,
          G.induced.stableColoring (fun _ => ()) (G.vertexEquiv uComb) =
            G.induced.stableColoring (fun _ => ()) (G.vertexEquiv u) ∧
          ∀ jt : Fin n, IsWL1Twin G.induced (G.vertexEquiv jt) →
            (wl1Class G.induced (G.vertexEquiv jt) ∩
              G.induced.neighborFinset (G.vertexEquiv u)).card = 1 →
            G.adjIndex uComb.val jt.val =
              (G.adjIndex v₀ jt.val ^^
                l.foldr (fun v acc =>
                  (G.adjIndex v jt.val ^^ G.adjIndex v₀ jt.val) ^^ acc) false) := by
      intro l hl
      induction l with
      | nil => exact ⟨⟨v₀, hv0_lt⟩, hv0_ind_col, fun _ _ _ => by simp⟩
      | cons v ls ih =>
        obtain ⟨uPrev, hPrev_col, hPrev_adj⟩ := ih fun y hy => hl y (List.mem_cons_of_mem v hy)
        obtain ⟨hv_lt, hv_col_eq⟩ := mem_classVerts_iff.1 (hl v (List.mem_cons_self ..))
        have hv_col : G.induced.stableColoring (fun _ => ()) (G.vertexEquiv ⟨v, hv_lt⟩) =
            G.induced.stableColoring (fun _ => ()) (G.vertexEquiv u) :=
          (jointWL1Final_colorsG_eq_iff x ⟨v, hv_lt⟩ u).1 hv_col_eq
        have hug_v : IsWL1Gadget G.induced (G.vertexEquiv ⟨v, hv_lt⟩) :=
          (hgadget_iff ⟨v, hv_lt⟩).1 (by rwa [hv_col_eq])
        obtain ⟨w₄, hw₄_col, hw₄_xor⟩ := hx.gadget_affine_closed
          (G.vertexEquiv ⟨v, hv_lt⟩) (G.vertexEquiv ⟨v₀, hv0_lt⟩) (G.vertexEquiv uPrev)
          hug_v (hv0_ind_col.trans hv_col.symm) (hPrev_col.trans hv_col.symm)
        obtain ⟨u₄, rfl⟩ := G.vertexEquiv.surjective w₄
        refine ⟨u₄, hw₄_col.trans hv_col, fun jt hjt hcard_u => ?_⟩
        have hcard_v : (wl1Class G.induced (G.vertexEquiv jt) ∩
            G.induced.neighborFinset (G.vertexEquiv ⟨v, hv_lt⟩)).card = 1 :=
          (card_wl1Class_inter_neighborFinset_eq G hv_col).trans hcard_u
        have hxor := hw₄_xor (G.vertexEquiv jt) hjt hcard_v
        rw [hadj_dec u₄ jt _, hadj_dec ⟨v, hv_lt⟩ jt _, hadj_dec ⟨v₀, hv0_lt⟩ jt _,
          hadj_dec uPrev jt _] at hxor
        rw [hxor, hPrev_adj jt hjt hcard_u, List.foldr_cons]
        cases G.adjIndex v jt.val <;> cases G.adjIndex v₀ jt.val <;>
          cases ls.foldr _ false <;> rfl
    obtain ⟨uComb, huComb_col, huComb_adj⟩ :=
      hcomb_exists vs fun v hv => (List.mem_filter.1 hv).1
    obtain ⟨wTarget, hwTarget_col, hwTarget_xor⟩ :=
      hx.gadget_affine_closed (G.vertexEquiv u) (G.vertexEquiv iStar) (G.vertexEquiv uComb)
        hug_ind hiStar_ind_col huComb_col
    obtain ⟨uTarget, rfl⟩ := G.vertexEquiv.surjective wTarget
    have huTarget_mem_CG : uTarget.val ∈ CG :=
      mem_classVerts_iff.2 ⟨uTarget.isLt, (jointWL1Final_colorsG_eq_iff x uTarget u).2 hwTarget_col⟩
    let zTarget := (σ₀ uTarget).val
    have hzTarget_mem : zTarget ∈ CH := (hCH_mem gk zTarget).2 ⟨uTarget, rfl, huTarget_mem_CG⟩
    have hzTarget_ok : ∀ {tk : ℕ} (tp : TwinPair G H st.colorsG st.colorsH σ₀ tk),
        tk ∈ twinColors G n st.colorsG →
        (G.adjIndex v₀ tp.u₀.val != G.adjIndex v₀ tp.u₁.val) = true →
        H.adjIndex zTarget tp.w₁.val = (G.adjIndex u.val tp.u₁.val ^^ a.getD tp.u₀.val false) := by
      intro tk tp htk_mem hact
      have htk : isTwinColor G n st.colorsG tk = true := (List.mem_filter.1 htk_mem).2
      have ht_u1 : IsWL1Twin G.induced (G.vertexEquiv tp.u₁) :=
        (htwin_iff tp.u₁).1 (by rwa [tp.hcol_u1])
      have hcls_u0_u1 : wl1Class G.induced (G.vertexEquiv tp.u₁) =
          wl1Class G.induced (G.vertexEquiv tp.u₀) := by
        ext y; simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(jointWL1Final_colorsG_eq_iff x tp.u₁ tp.u₀).1 (tp.hcol_u1.trans tp.hcol_u0.symm)]
      have hcard1_u : (wl1Class G.induced (G.vertexEquiv tp.u₁) ∩
          G.induced.neighborFinset (G.vertexEquiv u)).card = 1 := by
        obtain ⟨hcnt_eq, hcnt_card⟩ := htwin_equit_G tp (v₁ := u) (v₂ := ⟨v₀, hv0_lt⟩) hv0_col.symm
        rw [hcls_u0_u1, hcnt_card, hcnt_eq, bne_eq_true_iff_toNat_add_eq_one.1 hact]
      have hrow_mem : twinAffineEqRow G H n st.colorsG st.colorsH gk tk ∈
          (twinAffineSystem x).rows := by
        dsimp only [twinAffineSystem]
        refine List.mem_flatMap.2 ⟨gk, List.mem_filter.2
          ⟨List.mem_range.2 (jointWL1_colorsG_lt x (n + n) u), hug⟩,
          List.mem_map.2 ⟨tk, List.mem_filter.2 ⟨htk_mem, ?_⟩, rfl⟩⟩
        rw [tp.hTG]; exact hact
      have hrow_eq := ha_holds _ hrow_mem
      dsimp only [twinAffineEqRow] at hrow_eq
      rw [tp.hTG, tp.hTH] at hrow_eq
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hrow_eq
      have ha_len' : a.length = n + n := ha_len
      have htake_len : (a.take n).length = n := by simp [ha_len']
      have hdrop_len : (a.drop n).length = n := by simp [ha_len']
      change Cslib.BitString.listDot _ a = _ at hrow_eq
      rw [← List.take_append_drop n a,
        dot_append (by rw [List.length_map, List.length_range, htake_len])] at hrow_eq
      have hd1 : Cslib.BitString.listDot
          ((List.range n).map fun i => decide (i = tp.u₀.val)) (a.take n) =
          a.getD tp.u₀.val false := by
        rw [show ((List.range n).map fun i => decide (i = tp.u₀.val)) =
            (prefixUnitRow n tp.u₀.val false).coeffs from rfl,
          dot_prefixUnitRow htake_len tp.u₀.isLt,
          List.getD_eq_getElem _ _ (by omega), List.getElem_take,
          List.getD_eq_getElem _ _ (by omega)]
      have hd2 : Cslib.BitString.listDot ((List.range n).map fun v =>
          CG.any (fun w => decide (v = w)) && (G.adjIndex v tp.u₁.val != G.adjIndex v₀ tp.u₁.val))
          (a.drop n) = vs.foldr
          (fun v acc => (G.adjIndex v tp.u₁.val ^^ G.adjIndex v₀ tp.u₁.val) ^^ acc) false := by
        rw [dot_range_xor_filter n _ (fun j => decide (st.colorsG.getD j 0 = gk)) _ (a.drop n)
          hdrop_len fun _ hj => classVerts_any_eq_decide hj]
        have hvs : (List.range n).filter (fun j => decide (st.colorsG.getD j 0 = gk) &&
            (a.drop n).getD j false) = vs := by
          dsimp only [vs, CG, classVerts]
          rw [List.filter_filter]
          congr 1; funext j; exact Bool.and_comm _ _
        rw [hvs]
      rw [hd1, hd2] at hrow_eq
      have hcomb_bit := huComb_adj tp.u₁ ht_u1 hcard1_u
      have htarg_bit := hwTarget_xor (G.vertexEquiv tp.u₁) ht_u1 hcard1_u
      rw [hadj_dec uTarget tp.u₁ _, hadj_dec u tp.u₁ _, hadj_dec iStar tp.u₁ _,
        hadj_dec uComb tp.u₁ _] at htarg_bit
      rw [hcomb_bit] at htarg_bit
      have hiStar_opp := htwin_opp tp (v₁ := iStar) (v₂ := ⟨v₀, hv0_lt⟩)
        ((mem_classVerts_iff.1 hiStar_mem).2.trans hv0_col.symm) hact
      have huTarget_opp := htwin_opp tp (v₁ := uTarget) (v₂ := ⟨v₀, hv0_lt⟩)
        ((mem_classVerts_iff.1 huTarget_mem_CG).2.trans hv0_col.symm) hact
      rcases tp.hor with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
      · have hz0_w1 : H.adjIndex z₀ tp.w₁.val = G.adjIndex iStar.val tp.u₁.val := by
          dsimp only [z₀]; rw [← hiStar_eq, ← hs1, hσ₀]
        have hzT_w1 : H.adjIndex zTarget tp.w₁.val = G.adjIndex uTarget.val tp.u₁.val := by
          dsimp only [zTarget]; rw [← hs1, hσ₀]
        change (a.getD tp.u₀.val false ^^ _) = (G.adjIndex v₀ tp.u₁.val != H.adjIndex z₀ tp.w₁.val)
          at hrow_eq
        rw [hz0_w1] at hrow_eq
        rw [hzT_w1, htarg_bit]
        simpa only [Bool.false_xor] using
          twinAffine_xor_step false _ _ _ _ _ (by simpa only [Bool.false_xor] using hrow_eq)
      · have hz0_w1 : H.adjIndex z₀ tp.w₁.val = !G.adjIndex iStar.val tp.u₁.val := by
          dsimp only [z₀]; rw [← hiStar_eq, ← hs0, hσ₀]; exact hiStar_opp
        have hzT_w1 : H.adjIndex zTarget tp.w₁.val = !G.adjIndex uTarget.val tp.u₁.val := by
          dsimp only [zTarget]; rw [← hs0, hσ₀]; exact huTarget_opp
        change (a.getD tp.u₀.val false ^^ _) = (G.adjIndex v₀ tp.u₁.val != H.adjIndex z₀ tp.w₁.val)
          at hrow_eq
        rw [hz0_w1] at hrow_eq
        rw [hzT_w1, htarg_bit]
        simpa only [Bool.true_xor] using
          twinAffine_xor_step true _ _ _ _ _ (by simpa only [Bool.true_xor] using hrow_eq)
    have hpred_zT : gadgetMatchPred G H n st.colorsG st.colorsH a u.val v₀ zTarget = true := by
      rw [gadgetMatchPred, List.all_eq_true]
      intro tk htk_mem
      by_cases hact : (G.adjIndex v₀ ((classVerts n st.colorsG tk).getD 0 0) !=
          G.adjIndex v₀ ((classVerts n st.colorsG tk).getD 1 0)) = true
      · have tp := htwin_pair (List.mem_filter.1 htk_mem).2
        dsimp only; rw [tp.hTG] at hact; rw [tp.hTG, tp.hTH]
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hact ⊢
        simp only [hact, ↓reduceIte, beq_iff_eq]
        exact hzTarget_ok tp htk_mem hact
      · dsimp only [gadgetMatchPred]
        simp only [Bool.eq_false_of_not_eq_true hact, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨zFound, hzFound⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨zTarget, hzTarget_mem, hpred_zT⟩)
    refine ⟨?_, fun tp htk_mem hact => ?_⟩
    · rw [hperm_gadget hug, hzFound]; exact List.mem_of_find?_eq_some hzFound
    · have hzF_pred := List.find?_some hzFound
      dsimp only [gadgetMatchPred] at hzF_pred
      have hsp := (List.all_eq_true.1 hzF_pred) _ htk_mem
      have hact' : (G.adjIndex v₀ tp.u₀.val != G.adjIndex v₀ tp.u₁.val) = true := hact
      rw [tp.hTG, tp.hTH] at hsp
      simp only [List.getD_cons_zero, List.getD_cons_succ, hact', ↓reduceIte, beq_iff_eq] at hsp
      rw [hperm_gadget hug, hzFound]
      exact hsp
  -- Step 4: Verify `perm` maps into `CH`, is injective, and preserves adjacency
  have hperm_mem_CH : ∀ i : Fin n,
      perm.getD i.val 0 ∈ classVerts n st.colorsH (st.colorsG.getD i.val 0) := by
    intro i
    let k := st.colorsG.getD i.val 0
    by_cases h1 : (classVerts n st.colorsG k).length = 1
    · rw [hperm_get i]; dsimp only
      rw [show (classVerts n st.colorsG (st.colorsG.getD i.val 0)).length = 1 from h1]
      simp only [decide_true, ↓reduceIte]
      have hCH1 : (classVerts n st.colorsH k).length = 1 := (hCH_len k).trans h1
      have hCH_ne : classVerts n st.colorsH k ≠ [] := by intro h; rw [h] at hCH1; cases hCH1
      exact headD_mem_of_ne_nil hCH_ne
    · by_cases ht : isTwinColor G n st.colorsG k = true
      · have tp := htwin_pair ht
        rw [hperm_twin rfl tp ht, tp.hTH]
        split <;> simp
      · exact (hperm_gadget_ok (isGadgetColor_of_len_ne_one_of_not_twin G i.isLt h1 ht)).1
  have hperm_lt : ∀ i : Fin n, perm.getD i.val 0 < n :=
    fun i => (mem_classVerts_iff.1 (hperm_mem_CH i)).1
  have hperm_colH : ∀ i : Fin n, st.colorsH.getD (perm.getD i.val 0) 0 = st.colorsG.getD i.val 0 :=
    fun i => (mem_classVerts_iff.1 (hperm_mem_CH i)).2
  have hperm_single : ∀ {i : Fin n},
      (classVerts n st.colorsG (st.colorsG.getD i.val 0)).length = 1 →
      perm.getD i.val 0 = (σ₀ i).val := by
    intro i h1
    exact list_eq_of_mem_length_one ((hCH_len _).trans h1) (hperm_mem_CH i)
      ((hCH_mem _ _).2 ⟨i, rfl, mem_classVerts_iff.2 ⟨i.isLt, rfl⟩⟩)
  have hperm_inj : ∀ i₁ i₂ : Fin n, perm.getD i₁.val 0 = perm.getD i₂.val 0 → i₁ = i₂ := by
    intro i₁ i₂ heq_p
    have hcol_eq : st.colorsG.getD i₁.val 0 = st.colorsG.getD i₂.val 0 := by
      rw [← hperm_colH i₁, heq_p, hperm_colH i₂]
    let k := st.colorsG.getD i₁.val 0
    have hi1_CG : i₁.val ∈ classVerts n st.colorsG k := mem_classVerts_iff.2 ⟨i₁.isLt, rfl⟩
    have hi2_CG : i₂.val ∈ classVerts n st.colorsG k :=
      mem_classVerts_iff.2 ⟨i₂.isLt, hcol_eq.symm⟩
    by_cases h1 : (classVerts n st.colorsG k).length = 1
    · exact Fin.ext (list_eq_of_mem_length_one h1 hi1_CG hi2_CG)
    · by_cases ht : isTwinColor G n st.colorsG k = true
      · have tp := htwin_pair ht
        rw [hperm_twin rfl tp ht, hperm_twin hcol_eq.symm tp ht] at heq_p
        have hite_inj : ∀ b₁ b₂ : Bool, (if b₁ then tp.w₁.val else tp.w₀.val) =
            (if b₂ then tp.w₁.val else tp.w₀.val) → b₁ = b₂ := by
          rintro (_ | _) (_ | _) h
          · rfl
          · exact absurd h (Fin.val_ne_of_ne tp.hne_w)
          · exact absurd h.symm (Fin.val_ne_of_ne tp.hne_w)
          · rfl
        have hd_eq : decide (i₁.val = tp.u₀.val) = decide (i₂.val = tp.u₀.val) :=
          Bool.not_inj (Bool.xor_left_inj.1 (hite_inj _ _ heq_p))
        rw [tp.hTG] at hi1_CG hi2_CG
        rcases List.mem_cons.1 hi1_CG with h1a | h1b <;>
          rcases List.mem_cons.1 hi2_CG with h2a | h2b
        · exact Fin.ext (h1a.trans h2a.symm)
        · simp only [h1a, decide_true] at hd_eq
          exact Fin.ext (h1a.trans (of_decide_eq_true hd_eq.symm).symm)
        · simp only [h2a, decide_true] at hd_eq
          exact Fin.ext ((of_decide_eq_true hd_eq).trans h2a.symm)
        · exact Fin.ext ((List.mem_singleton.1 h1b).trans (List.mem_singleton.1 h2b).symm)
      · have hug1 := isGadgetColor_of_len_ne_one_of_not_twin G i₁.isLt h1 ht
        have hug2 : isGadgetColor G n st.colorsG (st.colorsG.getD i₂.val 0) = true :=
          hcol_eq ▸ hug1
        apply G.vertexEquiv.injective
        refine hx.gadget_twin_inj (G.vertexEquiv i₁) (G.vertexEquiv i₂)
          ((hgadget_iff i₁).1 hug1) ((jointWL1Final_colorsG_eq_iff x i₂ i₁).1 hcol_eq.symm)
          fun t ht_ind hcard1 => ?_
        obtain ⟨jt, rfl⟩ := G.vertexEquiv.surjective t
        have htk : isTwinColor G n st.colorsG (st.colorsG.getD jt.val 0) = true :=
          (htwin_iff jt).2 ht_ind
        let tk := st.colorsG.getD jt.val 0
        have tp := htwin_pair htk
        have htk_mem : tk ∈ twinColors G n st.colorsG :=
          List.mem_filter.2 ⟨List.mem_range.2 (jointWL1_colorsG_lt x (n + n) jt), htk⟩
        have hcls_jt : wl1Class G.induced (G.vertexEquiv jt) =
            wl1Class G.induced (G.vertexEquiv tp.u₀) := by
          ext y; simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(jointWL1Final_colorsG_eq_iff x jt tp.u₀).1 tp.hcol_u0.symm]
        obtain ⟨_, hv0_lt, hv0_col, _⟩ := hgadget_heads hug1
        have hcnt_v0 := htwin_equit_G tp (v₁ := i₁)
          (v₂ := ⟨(classVerts n st.colorsG k).headD 0, hv0_lt⟩) hv0_col.symm
        rw [hcls_jt] at hcard1
        rw [hcard1] at hcnt_v0
        have hact : (G.adjIndex ((classVerts n st.colorsG k).headD 0) tp.u₀.val !=
            G.adjIndex ((classVerts n st.colorsG k).headD 0) tp.u₁.val) = true :=
          bne_eq_true_iff_toNat_add_eq_one.2 (hcnt_v0.1.symm.trans hcnt_v0.2.symm)
        have heq1 := (hperm_gadget_ok hug1).2 tp htk_mem hact
        have heq2 := (hperm_gadget_ok hug2).2 tp htk_mem
          (by dsimp only [k] at hact; rw [← hcol_eq]; exact hact)
        rw [heq_p] at heq1
        have hu1_eq : G.adjIndex i₁.val tp.u₁.val = G.adjIndex i₂.val tp.u₁.val :=
          Bool.xor_left_inj.1 (heq1.symm.trans heq2)
        have hjt_mem : jt.val ∈ [tp.u₀.val, tp.u₁.val] := by
          rw [← tp.hTG]; exact mem_classVerts_iff.2 ⟨jt.isLt, rfl⟩
        have hi1_opp := bool_eq_not_of_toNat_add_eq_one hcnt_v0.2.symm
        have hi2_opp := bool_eq_not_of_toNat_add_eq_one
          ((htwin_equit_G tp (v₁ := i₂) (v₂ := i₁) hcol_eq.symm).1.trans hcnt_v0.2.symm)
        rw [Graph.induced_adj_vertexEquiv, Graph.induced_adj_vertexEquiv]
        rcases List.mem_cons.1 hjt_mem with hjt0 | hjt1
        · rw [hjt0, hi1_opp, hi2_opp, hu1_eq]
        · rw [List.mem_singleton.1 hjt1, hu1_eq]
  -- Adjacency preservation across all `(i, j)`
  have hH_resolved : IsTwinAffineResolved H.induced := isTwinAffineResolved_of_iso ψ hx
  let toH : Fin n → Fin H.distinctVertices.length := fun i => ⟨i.val, i.isLt.trans_eq hnH.symm⟩
  let pH : Fin n → Fin H.distinctVertices.length := fun i => toH ⟨perm.getD i.val 0, hperm_lt i⟩
  have hcolH_eq_iff : ∀ j₁ j₂ : Fin H.distinctVertices.length,
      st.colorsH.getD j₁.val 0 = st.colorsH.getD j₂.val 0 ↔
        H.induced.stableColoring (fun _ => ()) (H.vertexEquiv j₁) =
          H.induced.stableColoring (fun _ => ()) (H.vertexEquiv j₂) := by
    intro j₁ j₂
    have hψ_j : ∀ j : Fin H.distinctVertices.length,
        ψ (G.vertexEquiv (σ₀.symm ⟨j.val, j.isLt.trans_eq hnH⟩)) = H.vertexEquiv j := by
      intro j; rw [hψ_apply]
      exact congrArg H.vertexEquiv (Fin.ext (by simp))
    have h1 := congrArg Fin.val (σ₀.apply_symm_apply ⟨j₁.val, j₁.isLt.trans_eq hnH⟩)
    have h2 := congrArg Fin.val (σ₀.apply_symm_apply ⟨j₂.val, j₂.isLt.trans_eq hnH⟩)
    dsimp only at h1 h2
    rw [← hψ_j j₁, ← hψ_j j₂, iso_stableColoring_eq_iff ψ, ← jointWL1Final_colorsG_eq_iff,
      ← hequiv, ← hequiv, h1, h2]
  have hcolH_perm_ψ : ∀ k : Fin n,
      H.induced.stableColoring (fun _ => ()) (H.vertexEquiv (pH k)) =
        H.induced.stableColoring (fun _ => ()) (ψ (G.vertexEquiv k)) := by
    intro k; rw [hψ_apply k]
    exact (hcolH_eq_iff (pH k) (toH (σ₀ k))).1 ((hperm_colH k).trans (hequiv k).symm)
  have hadj_pair : ∀ i j : Fin n,
      H.adjIndex (perm.getD i.val 0) (perm.getD j.val 0) = G.adjIndex i.val j.val := by
    have hsingle_left : ∀ (i j : Fin n),
        (classVerts n st.colorsG (st.colorsG.getD i.val 0)).length = 1 →
        H.adjIndex (perm.getD i.val 0) (perm.getD j.val 0) = G.adjIndex i.val j.val := by
      intro i j h1
      rw [hperm_single h1, ← hσ₀ i j]
      have hCH1 : (classVerts n st.colorsH (st.colorsG.getD i.val 0)).length = 1 :=
        (hCH_len _).trans h1
      let s_i := toH (σ₀ i)
      have hcol_H : H.induced.stableColoring (fun _ => ()) (H.vertexEquiv (pH j)) =
          H.induced.stableColoring (fun _ => ()) (H.vertexEquiv (toH (σ₀ j))) :=
        (hcolH_perm_ψ j).trans (congrArg _ (hψ_apply j))
      have heq_cnt := isEquitable_iff_card_filter.1
        (H.induced.isEquitable_stableColoring (χ₀ := fun _ => ())) hcol_H
        (H.induced.stableColoring (fun _ => ()) (H.vertexEquiv s_i))
      have hsing : ∀ z : Fin H.distinctVertices.length,
          H.induced.stableColoring (fun _ => ()) (H.vertexEquiv z) =
            H.induced.stableColoring (fun _ => ()) (H.vertexEquiv s_i) ↔ z = s_i := by
        intro z
        refine ⟨fun hz => ?_, fun hz => by rw [hz]⟩
        have hzc := (hcolH_eq_iff z s_i).2 hz
        rw [hequiv i] at hzc
        exact Fin.ext (list_eq_of_mem_length_one hCH1
          (mem_classVerts_iff.2 ⟨z.isLt.trans_eq hnH, hzc⟩)
          ((hCH_mem _ _).2 ⟨i, rfl, mem_classVerts_iff.2 ⟨i.isLt, rfl⟩⟩))
      have hadj_iff_pos : ∀ u : Fin H.distinctVertices.length,
          H.adjIndex s_i.val u.val = true ↔
            0 < ((H.induced.neighborFinset (H.vertexEquiv u)).filter fun y =>
              H.induced.stableColoring (fun _ => ()) y =
                H.induced.stableColoring (fun _ => ()) (H.vertexEquiv s_i)).card := by
        intro u
        rw [Finset.card_pos, adjIndex_comm, ← Graph.induced_adj_vertexEquiv]
        refine ⟨fun hadj => ⟨H.vertexEquiv s_i, Finset.mem_filter.2
            ⟨(H.induced.mem_neighborFinset _ _).2 hadj, rfl⟩⟩, fun ⟨y, hy⟩ => ?_⟩
        obtain ⟨z, rfl⟩ := H.vertexEquiv.surjective y
        obtain ⟨hmem, hz⟩ := Finset.mem_filter.1 hy
        rw [(hsing z).1 hz] at hmem
        exact (H.induced.mem_neighborFinset _ _).1 hmem
      rw [Bool.eq_iff_iff, hadj_iff_pos (pH j), hadj_iff_pos (toH (σ₀ j)), heq_cnt]
    have hgt_left : ∀ (i j : Fin n),
        isGadgetColor G n st.colorsG (st.colorsG.getD i.val 0) = true →
        isTwinColor G n st.colorsG (st.colorsG.getD j.val 0) = true →
        H.adjIndex (perm.getD i.val 0) (perm.getD j.val 0) = G.adjIndex i.val j.val := by
      intro i j hug_i htk_j
      let gk := st.colorsG.getD i.val 0
      let tk := st.colorsG.getD j.val 0
      let v₀ := (classVerts n st.colorsG gk).headD 0
      obtain ⟨_, hv0_lt, hv0_col, _⟩ := hgadget_heads hug_i
      have tp := htwin_pair htk_j
      have hj_mem : j.val ∈ [tp.u₀.val, tp.u₁.val] := by
        rw [← tp.hTG]; exact mem_classVerts_iff.2 ⟨j.isLt, rfl⟩
      have hcnt_G := (htwin_equit_G tp (v₁ := i) (v₂ := ⟨v₀, hv0_lt⟩) hv0_col.symm).1
      have hcnt_H : (H.adjIndex (perm.getD i.val 0) tp.w₀.val).toNat +
            (H.adjIndex (perm.getD i.val 0) tp.w₁.val).toNat =
          (G.adjIndex v₀ tp.u₀.val).toNat + (G.adjIndex v₀ tp.u₁.val).toNat := by
        have hcol_pi : st.colorsH.getD (pH i).val 0 =
            st.colorsH.getD (toH (σ₀ ⟨v₀, hv0_lt⟩)).val 0 :=
          (hperm_colH i).trans (hv0_col.symm.trans (hequiv ⟨v₀, hv0_lt⟩).symm)
        have heq := (twinPair_equitable H hcolH_eq_iff (a := toH tp.w₀) (b := toH tp.w₁)
          (fun h => tp.hne_w (Fin.ext (congrArg (Fin.val : Fin H.distinctVertices.length → ℕ) h)))
          (by dsimp only [toH]; rw [hnH]; exact tp.hTH) hcol_pi).1
        dsimp only [pH, toH] at heq
        rw [heq]
        rcases tp.hor with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
        · rw [← hs0, ← hs1, hσ₀, hσ₀]
        · rw [← hs0, ← hs1, hσ₀, hσ₀, Nat.add_comm]
      have hperm_j := hperm_twin rfl tp htk_j
      by_cases hact : (G.adjIndex v₀ tp.u₀.val != G.adjIndex v₀ tp.u₁.val) = true
      · have htk_mem : tk ∈ twinColors G n st.colorsG :=
          List.mem_filter.2 ⟨List.mem_range.2 (jointWL1_colorsG_lt x (n + n) j), htk_j⟩
        have hz_w1 := (hperm_gadget_ok hug_i).2 tp htk_mem hact
        have hc1 := bne_eq_true_iff_toNat_add_eq_one.1 hact
        rw [hc1] at hcnt_G hcnt_H
        have hi_opp := bool_eq_not_of_toNat_add_eq_one hcnt_G
        have hpi_opp := bool_eq_not_of_toNat_add_eq_one hcnt_H
        rw [hperm_j]
        rcases List.mem_cons.1 hj_mem with hj0 | hj1
        · rw [congrArg (G.adjIndex i.val) hj0, decide_eq_true hj0, Bool.not_true, Bool.false_xor]
          cases ha : a.getD tp.u₀.val false
          · simp only [ha, Bool.xor_false] at hz_w1
            change H.adjIndex (perm.getD i.val 0) tp.w₀.val = G.adjIndex i.val tp.u₀.val
            rw [hpi_opp, hz_w1, hi_opp]
          · simp only [ha, Bool.xor_true] at hz_w1
            change H.adjIndex (perm.getD i.val 0) tp.w₁.val = G.adjIndex i.val tp.u₀.val
            rw [hz_w1, hi_opp]
        · have hj1' := List.mem_singleton.1 hj1
          rw [congrArg (G.adjIndex i.val) hj1',
            decide_eq_false (fun h => tp.hne_u (Fin.ext (hj1'.symm.trans h).symm)),
            Bool.not_false, Bool.true_xor]
          cases ha : a.getD tp.u₀.val false
          · simp only [ha, Bool.xor_false] at hz_w1
            change H.adjIndex (perm.getD i.val 0) tp.w₁.val = G.adjIndex i.val tp.u₁.val
            exact hz_w1
          · simp only [ha, Bool.xor_true] at hz_w1
            change H.adjIndex (perm.getD i.val 0) tp.w₀.val = G.adjIndex i.val tp.u₁.val
            rw [hpi_opp, hz_w1, Bool.not_not]
      · have hv0_same : G.adjIndex v₀ tp.u₀.val = G.adjIndex v₀ tp.u₁.val := by
          revert hact; cases G.adjIndex v₀ tp.u₀.val <;> cases G.adjIndex v₀ tp.u₁.val <;> decide
        rw [← hv0_same] at hcnt_G hcnt_H
        have hi_eq := bool_eq_of_toNat_add_eq hcnt_G
        have hpi_eq := bool_eq_of_toNat_add_eq hcnt_H
        rw [hperm_j]
        split <;> rcases List.mem_cons.1 hj_mem with hj0 | hj1
        · rw [congrArg (G.adjIndex i.val) hj0, hpi_eq.2, hi_eq.1]
        · rw [congrArg (G.adjIndex i.val) (List.mem_singleton.1 hj1), hpi_eq.2, hi_eq.2]
        · rw [congrArg (G.adjIndex i.val) hj0, hpi_eq.1, hi_eq.1]
        · rw [congrArg (G.adjIndex i.val) (List.mem_singleton.1 hj1), hpi_eq.1, hi_eq.2]
    intro i j
    by_cases hs_i : (classVerts n st.colorsG (st.colorsG.getD i.val 0)).length = 1
    · exact hsingle_left i j hs_i
    · by_cases hs_j : (classVerts n st.colorsG (st.colorsG.getD j.val 0)).length = 1
      · rw [adjIndex_comm H, adjIndex_comm G]; exact hsingle_left j i hs_j
      · by_cases ht_i : isTwinColor G n st.colorsG (st.colorsG.getD i.val 0) = true
        · by_cases ht_j : isTwinColor G n st.colorsG (st.colorsG.getD j.val 0) = true
          · by_cases hsame : st.colorsG.getD i.val 0 = st.colorsG.getD j.val 0
            · by_cases hij : i = j
              · subst hij; rw [adjIndex_self, adjIndex_self]
              · have hp_ne : perm.getD i.val 0 ≠ perm.getD j.val 0 :=
                  fun h => hij (hperm_inj i j h)
                have tp := htwin_pair ht_i
                have hG_true := adjIndex_eq_true_of_pair_mem G tp.hadjG
                  (by rw [← tp.hTG]; exact mem_classVerts_iff.2 ⟨i.isLt, rfl⟩)
                  (by rw [← tp.hTG]; exact mem_classVerts_iff.2 ⟨j.isLt, hsame.symm⟩)
                  (Fin.val_ne_of_ne hij)
                have hH_true := adjIndex_eq_true_of_pair_mem H tp.hadjH
                  (by rw [← tp.hTH]; exact hperm_mem_CH i)
                  (by rw [← tp.hTH, hsame]; exact hperm_mem_CH j) hp_ne
                rw [hG_true, hH_true]
            · have hGf := adjIndex_eq_false_of_not_adj G (a := i) (b := j) fun hadj =>
                hsame ((jointWL1Final_colorsG_eq_iff x i j).2
                  (hx.twin_adj_same_class _ _ ((htwin_iff i).1 ht_i) ((htwin_iff j).1 ht_j) hadj))
              have ht_H : ∀ k : Fin n,
                  isTwinColor G n st.colorsG (st.colorsG.getD k.val 0) = true →
                  IsWL1Twin H.induced (H.vertexEquiv (pH k)) := fun k htk =>
                (isWL1Twin_of_stableColoring_eq (hcolH_perm_ψ k)).2
                  ((isWL1Twin_map_iff ψ (G.vertexEquiv k)).2 ((htwin_iff k).1 htk))
              have hHf := adjIndex_eq_false_of_not_adj H (a := pH i) (b := pH j) fun hadj =>
                hsame (by
                  have hcol_same :=
                    hH_resolved.twin_adj_same_class _ _ (ht_H i ht_i) (ht_H j ht_j) hadj
                  have hcH := (hcolH_eq_iff (pH i) (pH j)).2 hcol_same
                  rwa [hperm_colH i, hperm_colH j] at hcH)
              rw [hGf, hHf]
          · rw [adjIndex_comm H, adjIndex_comm G]
            exact hgt_left j i (isGadgetColor_of_len_ne_one_of_not_twin G j.isLt hs_j ht_j) ht_i
        · have hug_i := isGadgetColor_of_len_ne_one_of_not_twin G i.isLt hs_i ht_i
          by_cases ht_j : isTwinColor G n st.colorsG (st.colorsG.getD j.val 0) = true
          · exact hgt_left i j hug_i ht_j
          · have hug_j := isGadgetColor_of_len_ne_one_of_not_twin G j.isLt hs_j ht_j
            have hGf := adjIndex_eq_false_of_not_adj G (a := i) (b := j)
              (hx.gadget_indep _ _ ((hgadget_iff i).1 hug_i) ((hgadget_iff j).1 hug_j))
            have hg_H : ∀ k : Fin n,
                isGadgetColor G n st.colorsG (st.colorsG.getD k.val 0) = true →
                IsWL1Gadget H.induced (H.vertexEquiv (pH k)) := fun k hug =>
              (isWL1Gadget_of_stableColoring_eq (hcolH_perm_ψ k)).2
                ((isWL1Gadget_map_iff ψ (G.vertexEquiv k)).2 ((hgadget_iff k).1 hug))
            have hHf := adjIndex_eq_false_of_not_adj H (a := pH i) (b := pH j)
              (hH_resolved.gadget_indep _ _ (hg_H i hug_i) (hg_H j hug_j))
            rw [hGf, hHf]
  unfold twinAffineGIDecide
  rw [hdec_true, Bool.true_and]
  change verifyPermIdx G H perm = true
  simp only [verifyPermIdx, hnH, hperm_len, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨rfl, rfl⟩, fun i hi => ⟨hperm_lt ⟨i, hi⟩, fun j hj => ?_⟩⟩,
    fun i hi j hj => hadj_pair ⟨i, hi⟩ ⟨j, hj⟩⟩
  by_cases hij : i = j
  · exact Or.inl hij
  · exact Or.inr fun heq => hij (congrArg Fin.val (hperm_inj ⟨i, hi⟩ ⟨j, hj⟩ heq))

/-- Canonical `Cslib.Complexity.Graph` serialization of a finite `SimpleGraph V` along an
enumeration `e : Fin n ≃ V`. -/
@[expose] def encodeSimpleGraph {n : ℕ} {V : Type*} (e : Fin n ≃ V)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Graph where
  vertices := List.range n
  edges := (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      if hi : i < n then if hj : j < n then decide (G.Adj (e ⟨i, hi⟩) (e ⟨j, hj⟩))
      else false else false).map fun j => (i, j)

/-- The induced simple graph of `encodeSimpleGraph e G` is canonically isomorphic to `G`. -/
def encodeSimpleGraphInducedIso {n : ℕ} {V : Type*} (e : Fin n ≃ V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (encodeSimpleGraph e G).induced ≃g G where
  toFun u := e ⟨u.val, List.mem_range.1 u.property⟩
  invFun v := ⟨(e.symm v).val, List.mem_range.2 (e.symm v).isLt⟩
  left_inv u := by
    apply Subtype.ext
    simp
  right_inv v := by simp
  map_rel_iff' {u w} := by
    have hu : u.val < n := List.mem_range.1 u.property
    have hw : w.val < n := List.mem_range.1 w.property
    simp only [Equiv.coe_fn_mk, Graph.induced_adj, Graph.toSimpleGraph_adj]
    have hmem_edge : ∀ a b : ℕ, (ha : a < n) → (hb : b < n) →
        ((a, b) ∈ (encodeSimpleGraph e G).edges ↔ G.Adj (e ⟨a, ha⟩) (e ⟨b, hb⟩)) := by
      intro a b ha hb
      simp only [encodeSimpleGraph, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨i, _, j, ⟨_, hcond⟩, rfl, rfl⟩
        simp only [ha, hb, ↓reduceDIte, decide_eq_true_eq] at hcond
        exact hcond
      · intro hadj
        refine ⟨a, ha, b, ⟨hb, ?_⟩, rfl, rfl⟩
        simp [ha, hb, hadj]
    rw [hmem_edge u.val w.val hu hw, hmem_edge w.val u.val hw hu]
    constructor
    · intro hadj
      refine ⟨fun h => ?_, Or.inl hadj⟩
      have hfin : (⟨u.val, hu⟩ : Fin n) = ⟨w.val, hw⟩ := Fin.ext h
      rw [hfin] at hadj
      exact G.loopless.irrefl _ hadj
    · rintro ⟨_, hadj | hadj⟩
      · exact hadj
      · exact hadj.symm

/-- `encodeSimpleGraphInducedIso` maps each encoded vertex `u` to `e ⟨u.val, _⟩`. -/
@[simp] theorem encodeSimpleGraphInducedIso_apply {n : ℕ} {V : Type*} (e : Fin n ≃ V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : {v // v ∈ (encodeSimpleGraph e G).vertices}) :
    encodeSimpleGraphInducedIso e G u = e ⟨u.val, List.mem_range.1 u.property⟩ := by rfl

/-- **End-to-end multipede completeness of `twinAffineGIDecide`:** for any spine-anchored
multipedes `multipedeGraph A b₁` and `multipedeGraph A b₂` (`0 < s`, row weights `≥ 2`) encoded
under arbitrary vertex enumerations `e₁` and `e₂`, `twinAffineGIDecide` returns `true` iff
`b₁ - b₂ ∈ LinearMap.range A.mulVecLin`. -/
theorem twinAffineGIDecide_multipedeInstance_eq_true_iff {m s N : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2)
    (e₁ : Fin N ≃ MultipedeVertex m s A b₁)
    (e₂ : Fin N ≃ MultipedeVertex m s A b₂) :
    twinAffineGIDecide ⟨encodeSimpleGraph e₁ (multipedeGraph A b₁),
      encodeSimpleGraph e₂ (multipedeGraph A b₂)⟩ = true ↔
      b₁ - b₂ ∈ LinearMap.range A.mulVecLin := by
  let x : GraphIsomorphismInstance :=
    ⟨encodeSimpleGraph e₁ (multipedeGraph A b₁), encodeSimpleGraph e₂ (multipedeGraph A b₂)⟩
  have hx : TwinAffineResolvedGI x :=
    isTwinAffineResolved_of_iso (encodeSimpleGraphInducedIso e₁ (multipedeGraph A b₁)).symm
      (isTwinAffineResolved_multipedeGraph A hs hrow b₁)
  rw [twinAffineGIDecide_eq_true_iff_of_twinAffineResolved hx,
    ← nonempty_iso_multipedeGraph_iff_sub_mem_range A hs hrow b₁ b₂]
  dsimp only [GraphIsomorphism, Set.mem_ofPred_eq, x]
  let φ₁ := encodeSimpleGraphInducedIso e₁ (multipedeGraph A b₁)
  let φ₂ := encodeSimpleGraphInducedIso e₂ (multipedeGraph A b₂)
  exact ⟨fun ⟨ψ⟩ => ⟨φ₁.symm.trans (ψ.trans φ₂)⟩, fun ⟨ψ⟩ => ⟨φ₁.trans (ψ.trans φ₂.symm)⟩⟩

end TwinAffineCompleteness

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
